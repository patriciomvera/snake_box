import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s42239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13724918087123332661300) (lf 6272532573176966791180) (lf 57349)) (node (lf 10403094669) (lf 954870333587488792) (lf 7674692312553558081592) (lf 10403094669)) (node (lf 93696104730989123407757334) (lf 927825091357048856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858317001) (lf 927843783054671924) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 79791760605869320014209030) (lf 3293443) (lf 6493920524759159963662) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 109964249595968) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124558541550600218) (lf 7379535385880762466334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 9150485882748046737466) (lf 8120901717) (lf 8120901717))) (node (node (lf 43433863553039) (lf 3244337) (lf 9002812830075578630164) (lf 43433863553039)) (node (lf 26941055131661) (lf 774698304234946576) (lf 26941055131661) (lf 26941055131661)) (node (lf 55531042086981) (lf 927833887450071080) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 9150666037728258162766) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3375457) (lf 7674692302657953431590) (lf 46732801155093)) (node (lf 35737416572945) (lf 9150539902853831098384) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893197963) (lf 7822338316140471222316) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 936849883133509688) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1089541) (lf 2023667) (lf 6789140486433576091660) (lf 1089541)) (node (lf 12819095703) (lf 878296496611885096) (lf 8781695117560772362300) (lf 12819095703)) (node (lf 9076626847213796245654) (lf 8265069170114444247064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 1117002666804314164) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 7379454317793297612932) (lf 3293455) (lf 6789194530728616263694) (lf 7379454317793297612932)) (node (lf 57728186064937) (lf 1080976073842098252) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222026797) (lf 8265042151815214858270) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711884953) (lf 918844280247222336) (lf 16711884953) (lf 16711884953))) (node (node (lf 927828394254614662) (lf 3178813) (lf 6494019616045590200356) (lf 927828394254614662)) (node (lf 103915728511141) (lf 1008885487811018768) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 837764092583591980) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1044951121422778380) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080563207) (lf 3285391) (lf 6936804527508742930474) (lf 2080563207)) (node (lf 131953274978448) (lf 756688303771942936) (lf 131953274978448) (lf 131953274978448)) (node (lf 13758980237) (lf 4295393326) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929871) (lf 6493893499862860808200) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 13221601413) (lf 136905641238713) (lf 7231889365801174908940) (lf 13221601413)) (node (lf 417827) (lf 1008913530458210348) (lf 417827) (lf 417827)) (node (lf 31339638497305) (lf 7379472335485979164702) (lf 31339638497305) (lf 31339638497305)) (node (lf 1744981) (lf 8264979114614571089974) (lf 1744981) (lf 1744981))) (node (node (lf 13624500363) (lf 3490073) (lf 7674728318260832927758) (lf 13624500363)) (node (lf 101716168319113) (lf 6715299469142098378768) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356211759) (lf 9150666011339979096094) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 1080980466318344256) (lf 6241820749) (lf 6241820749))) (node (node (lf 79724190736521) (lf 3227973) (lf 6936777502612443775012) (lf 79724190736521)) (node (lf 34637904994319) (lf 9150404794865009737744) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259970569) (lf 1080958476085526572) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 950357388916310052) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330573028832560988180) (lf 3449251) (lf 6936777509209513541680) (lf 10330573028832560988180)) (node (lf 1089973376620322962) (lf 8855211858086892765208) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131405666967695) (lf 927843783054671918) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210993) (lf 7674593206973476683784) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13355835527) (lf 2015422) (lf 7010591487311040937996) (lf 13355835527)) (node (lf 30239724216359) (lf 123151745310772) (lf 30239724216359) (lf 30239724216359)) (node (lf 136351858475160) (lf 86865713987614) (lf 136351858475160) (lf 136351858475160)) (node (lf 974871) (lf 8855392018564662329398) (lf 974871) (lf 974871))) (node (node (lf 9731940485) (lf 3227943) (lf 6789167512429386874900) (lf 9731940485)) (node (lf 58827831894059) (lf 7379409277394614468624) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362592317) (lf 927833887449923624) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 9150593976835685220424) (lf 1892581) (lf 1892581))) (node (node (lf 11879456905) (lf 3490127) (lf 7674728330355460833316) (lf 11879456905)) (node (lf 91277957943850287122137102) (lf 7600959357463881646096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668971721) (lf 8855274919476792344620) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 1071972721200316458) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269787) (lf 918841536031588368) (lf 8560172052492199690288) (lf 1269787)) (node (lf 64325255864341) (lf 1080947480969248792) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523123217) (lf 1117004865827602478) (lf 44535523123217) (lf 44535523123217)) (node (lf 132506789224625) (lf 7010609499510527197192) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712114389) (lf 7010402336126691033100) (lf 77978150488493595035746308)) (node (lf 1548437) (lf 878296495940796446) (lf 7674701319752812838968) (lf 1548437)) (node (lf 135802102669491) (lf 1116976278525181976) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 109955995140148) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 110511187370119) (lf 3547567) (lf 7010501416418004992014) (lf 110511187370119)) (node (lf 26940786663433) (lf 123158389325888) (lf 26940786663433) (lf 26940786663433)) (node (lf 103916399648939) (lf 8855274911780210950174) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 8855355991966666555450) (lf 6510288921) (lf 6510288921))) (node (node (lf 81605370723237347941498886) (lf 3375413) (lf 7674692292762348781588) (lf 81605370723237347941498886)) (node (lf 33538393350181) (lf 7600833256674315042832) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 1116985074618204200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981059645284720644) (lf 3490145) (lf 8560226090190170095654) (lf 10182981059645284720644)) (node (lf 91880723694654925561987088) (lf 6346391613663047041048) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 42336231399437) (lf 7822347323339725979692) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925293) (lf 1044951124644003900) (lf 1925293) (lf 1925293)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 7674584201973245181964) (lf 4630585349)) (node (lf 855771350710796430) (lf 1008913530189774888) (lf 9002947961154144174142) (lf 855771350710796430)) (node (lf 35737953558581) (lf 8855392002071987912728) (lf 35737953558581) (lf 35737953558581)) (node (lf 8855446076609906966728) (lf 1080976068271767604) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 1006739467) (lf 3457297) (lf 6789203537927871021070) (lf 1006739467)) (node (lf 101716168335525) (lf 1080977173353726030) (lf 101716168335525) (lf 101716168335525)) (node (lf 11658630518499585720364) (lf 7822338308443889827870) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 680011) (lf 1080973869248479296) (lf 680011) (lf 680011))) (node (node (lf 44531361898509) (lf 3162431) (lf 7674611236765148987428) (lf 44531361898509)) (node (lf 11879686285) (lf 79169132593168) (lf 11879686285) (lf 11879686285)) (node (lf 13893181639) (lf 927836086473179180) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 950357387439915022) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893319) (lf 3482023) (lf 9002839863767970807850) (lf 10268893319)) (node (lf 32439284424723) (lf 8855193843688383250456) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758931085) (lf 116553870114862) (lf 13758931085) (lf 13758931085)) (node (lf 13503516619794991923246) (lf 7674485120582419595272) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 7231862348606289805445) (lf 1121531563521933496) (lf 9002776796880513089548) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 1116999921515298860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 66524816023593) (lf 8264916051025648255006) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632852) (lf 918834384642506806) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 42332338626565) (lf 3440927) (lf 6272631656766815633428) (lf 42332338626565)) (node (lf 128105521225897) (lf 7526956208386795044880) (lf 128105521225897) (lf 128105521225897)) (node (lf 34638576148511) (lf 6862963506918730334248) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1117024657037197376) (lf 1843297) (lf 1843297))) (node (node (lf 9731956873) (lf 3375433) (lf 6936804524210208047140) (lf 9731956873)) (node (lf 25841409253391) (lf 7822257235954015617040) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485877768) (lf 7379517379178834346028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 1098994318561935396) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893333) (lf 3187075) (lf 7231952435987167510576) (lf 10268893333)) (node (lf 64325255864371) (lf 927825091356901400) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656582) (lf 109955995140142) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 7231889363602151653384) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1122313) (lf 8121098337) (lf 7010609501709550452748) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 107214598045750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1531963) (lf 954849988058710046) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 900822184887844922) (lf 2023641) (lf 2023641))) (node (node (lf 13758505101) (lf 3195179) (lf 9002776801278559600660) (lf 13758505101)) (node (lf 90068884532266470469812234) (lf 8855148803294062952464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738222010417) (lf 819747494782468136) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 8855365009061525962828) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3391829) (lf 6494019617145101828134) (lf 1204243)) (node (lf 26941189365777) (lf 9150485859658302554128) (lf 26941189365777) (lf 26941189365777)) (node (lf 7969930299079227113608) (lf 927836086473326636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 950362887279837232) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1302683) (lf 1080971122617221136) (lf 6936804531906789441586) (lf 1302683)) (node (lf 64324987297813) (lf 8855256894083166552088) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1008922871206674478) (lf 53331750395977) (lf 53331750395977)) (node (lf 8255348851) (lf 8781496930589865377800) (lf 8255348851) (lf 8255348851))))) (node (node (node (node (lf 1597573) (lf 8121147447) (lf 6493920523659648335884) (lf 1597573)) (node (lf 1302559) (lf 107212987432990) (lf 9002947957855609290808) (lf 1302559)) (node (lf 101717107859607) (lf 8855337958876459368472) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573265) (lf 123151745286196) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 110511187370117) (lf 3227913) (lf 7674593210272011567118) (lf 110511187370117)) (node (lf 57727112241161) (lf 927851487487967304) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911276699) (lf 927828389891932190) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 8855364999165921312826) (lf 15101272277) (lf 15101272277))) (node (node (lf 113810124972175) (lf 3424567) (lf 9002866873271107174420) (lf 113810124972175)) (node (lf 11068316686594672508964) (lf 9150359758868735950864) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 125908377215173) (lf 8855364989270316662824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876133) (lf 950362884595482632) (lf 1876133) (lf 1876133))) (node (node (lf 14295441557) (lf 3260771) (lf 7010555475006696325162) (lf 14295441557)) (node (lf 91882494649641645356941328) (lf 711652308303462424) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100344237589254090412032012) (lf 8265096202707324796972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974477) (lf 1044951125180874820) (lf 1974477) (lf 1974477)))) (node (node (node (lf 4630683653) (lf 8121131065) (lf 6936723446222775697420) (lf 4630683653)) (node (lf 1253521) (lf 878301994438541356) (lf 1253521) (lf 1253521)) (node (lf 35737953558553) (lf 9150666008041444212760) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609906933904) (lf 1117005965339246644) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 9597722763) (lf 3195157) (lf 7674674275065304383502) (lf 9597722763)) (node (lf 97318121824393) (lf 1117009268907638868) (lf 97318121824393) (lf 97318121824393)) (node (lf 12685107373) (lf 7822347315643144585246) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 1008918473160097856) (lf 1007643) (lf 1007643))) (node (node (lf 26939175837705) (lf 3408193) (lf 6567833613938326896676) (lf 26939175837705)) (node (lf 6936768500368374268044) (lf 954842291477315600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893165191) (lf 1116987273641312300) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 950373880114577422) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282224791) (lf 3228021) (lf 8560136020396645777450) (lf 12282224791)) (node (lf 92487031319405306755432466) (lf 6715389545532692463640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 837769590141796398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 6272631650169745866760) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4764803079) (lf 1121530463204868280) (lf 7010555458514021908492) (lf 4764803079)) (node (lf 95119098552453) (lf 112163272884270) (lf 95119098552453) (lf 95119098552453)) (node (lf 94300641436780481776877608) (lf 819741997224280094) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 972894631594852500) (lf 1080963973643763766) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 6936714443421567451156) (lf 81000834017446539126980612)) (node (lf 8560118009301034123428) (lf 8855121781696298680336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11732417495893667069982) (lf 7600833269868454576168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 843877) (lf 8855355999663247949896) (lf 843877) (lf 843877))) (node (node (lf 14026940559) (lf 3539273) (lf 9002839860469435924516) (lf 14026940559)) (node (lf 61026049810447) (lf 900799095143661584) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 950356289807319082) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12416393365) (lf 3211649) (lf 7010609521500759752752) (lf 12416393365)) (node (lf 29140480991253) (lf 819738698689445912) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071970524325265550) (lf 123151745286190) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194321) (lf 6936768480020026228744) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 40133852209157) (lf 211114286514240) (lf 8781496932788888633356) (lf 40133852209157)) (node (lf 127004935774343) (lf 107214866481210) (lf 127004935774343) (lf 127004935774343)) (node (lf 33539064487963) (lf 6863008537417445982238) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 1008908577555349562) (lf 1728663) (lf 1728663))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 7231916391796985692180) (lf 7527046280383705464964)) (node (lf 102266125508746) (lf 756683906530738192) (lf 102266125508746) (lf 102266125508746)) (node (lf 11806208975238779568176) (lf 1080956277062271016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 9150539935839179931724) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3359063) (lf 7674638259462424887334) (lf 10134659219)) (node (lf 62125695688745) (lf 8855355968876922372112) (lf 62125695688745) (lf 62125695688745)) (node (lf 8560262142083443753096) (lf 1116987273641459756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 950373882396278832) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671579283) (lf 107212584632344) (lf 9002839868166017318962) (lf 10671579283)) (node (lf 34638441930803) (lf 7527109335172172431384) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395921) (lf 1117015860944044078) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204363) (lf 16712130803) (lf 9002677717688710758412) (lf 1204363)) (node (lf 10551960982613777367054) (lf 954870333990141982) (lf 8560172059089269456956) (lf 10551960982613777367054)) (node (lf 135801968418983) (lf 8265060162915189489688) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912724066449) (lf 927851479636181044) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 110512261243017) (lf 3195149) (lf 7231889366900686536718) (lf 110512261243017)) (node (lf 31338833158153) (lf 1117002671837872200) (lf 31338833158153) (lf 31338833158153)) (node (lf 855787295844155546) (lf 1116979577060065310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272265) (lf 9150539925943575281722) (lf 15101272265) (lf 15101272265))) (node (node (lf 7600770206283894702214) (lf 3277113) (lf 6494001601647080685604) (lf 7600770206283894702214)) (node (lf 103915460059301) (lf 900799095143514128) (lf 103915460059301) (lf 103915460059301)) (node (lf 7822338331541218279556) (lf 9150593959243499175976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 950349690724188172) (lf 1892455) (lf 1892455))) (node (node (lf 2080579607) (lf 3228009) (lf 9002803834970951778346) (lf 2080579607)) (node (lf 132503030800529) (lf 7822131139562495524888) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912724082885) (lf 9150593961442522431532) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876141) (lf 6493884492663606050824) (lf 1876141) (lf 1876141)))) (node (node (node (lf 11074084997) (lf 136905775554793) (lf 6494019602851450667020) (lf 11074084997)) (node (lf 123155906756752) (lf 107213926957100) (lf 123155906756752) (lf 123155906756752)) (node (lf 66524279136281) (lf 774706000816341022) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 1080987063388209204) (lf 1745107) (lf 1745107))) (node (node (lf 10403045515) (lf 3375385) (lf 8560136005003482988558) (lf 10403045515)) (node (lf 128104447402121) (lf 5829855753602429288464) (lf 128104447402121) (lf 128104447402121)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1008919572671742016) (lf 1663131) (lf 1663131))) (node (node (lf 10035389073414974177288) (lf 3522881) (lf 7674638258362913259556) (lf 10035389073414974177288)) (node (lf 61026184060971) (lf 819734301314039824) (lf 61026184060971) (lf 61026184060971)) (node (lf 40136939708425) (lf 900814488306352172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 950357387842568212) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3277175) (lf 7674728333653995716650) (lf 31337759285257)) (node (lf 102266796662930) (lf 7527046284777389129752) (lf 102266796662930) (lf 102266796662930)) (node (lf 100949364644899552838074382) (lf 1116992771199516718) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211049) (lf 8560027915313891016712) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 11208302727) (lf 1999036) (lf 9002803818478277361676) (lf 11208302727)) (node (lf 1026915284316102788) (lf 136352529055790) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 136901614297241) (lf 918821190502826014) (lf 136901614297241) (lf 136901614297241)) (node (lf 974937) (lf 7822338321638029361206) (lf 974937) (lf 974937))) (node (node (lf 95117487743115) (lf 3309861) (lf 6494001592850987663380) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 711647909048991760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819292319) (lf 9150359772062875484200) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 9150512912042392404040) (lf 876647) (lf 876647))) (node (node (lf 114908697043081) (lf 3539277) (lf 8781496945983028166692) (lf 114908697043081)) (node (lf 61027123585039) (lf 1008885487811166224) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107132035269) (lf 7379535393577343860780) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 950363986388828202) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416393353) (lf 107212047810576) (lf 8781496952580097933360) (lf 12416393353)) (node (lf 33538930286613) (lf 918817891967991832) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 1080973869248479278) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 8560081958509419560968) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 8560226075896518934540) (lf 40134926082057)) (node (lf 126455112851590) (lf 954870335869190202) (lf 126455112851590) (lf 126455112851590)) (node (lf 34638576115755) (lf 7822239229252087496734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004269683425430) (lf 7600959380553625829434) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 17043571204103) (lf 3457327) (lf 6789203541226405904404) (lf 17043571204103)) (node (lf 128655344099466) (lf 7822176171160722800656) (lf 128655344099466) (lf 128655344099466)) (node (lf 1663171) (lf 7600896320263237877800) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8855392031758801862734) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7674674288259443916838) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 8855364976076177129488) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893214411) (lf 8265042159511796252716) (lf 13893214411) (lf 13893214411)) (node (lf 1925323) (lf 950360688390766642) (lf 1925323) (lf 1925323))) (node (node (lf 12550627467) (lf 107212584779800) (lf 9002866889763781591090) (lf 12550627467)) (node (lf 34638307680295) (lf 8855274908481676066840) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843385361) (lf 1080963973643681844) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724918087124272316500) (lf 8781587002582412951560) (lf 13724918087124272316500) (lf 13724918087124272316500)))))) (node (node (node (node (node (lf 90119) (lf 16712114419) (lf 6493893502061884063756) (lf 90119)) (node (lf 12684845205) (lf 1008913529116033048) (lf 8560136028093227171896) (lf 12684845205)) (node (lf 105015777091763) (lf 954846689523925016) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 1008908577555300404) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 6936642382528994508814) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 112163272884288) (lf 31338833174565) (lf 31338833174565)) (node (lf 105016045559987) (lf 7527109338470707314718) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385241) (lf 7600977394952135344186) (lf 5973385241) (lf 5973385241))) (node (node (lf 43432789794827) (lf 3162419) (lf 6936804515414115024916) (lf 43432789794827)) (node (lf 33538124898341) (lf 6862963493724590800912) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734412128261) (lf 954855485616947240) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 8855446078252865290324) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182836929063844724740) (lf 3408225) (lf 8560136018197622521894) (lf 10182836929063844724740)) (node (lf 62126769446953) (lf 8855446040869469945872) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772246155) (lf 8265060173910305767468) (lf 15772246155) (lf 15772246155)) (node (lf 1974507) (lf 950373882933149752) (lf 1974507) (lf 1974507)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 6936714439023520940044) (lf 872488965)) (node (lf 12819095695) (lf 878304193193394216) (lf 7674728344649111994430) (lf 12819095695)) (node (lf 9076653869361651826838) (lf 8855364980474223640600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085524113) (lf 927853678659469364) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 7379454317793767399558) (lf 3375377) (lf 6936768483318561112078) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 1117004870861127756) (lf 57727649128457) (lf 57727649128457)) (node (lf 33539064504365) (lf 8855337962174994251806) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187708924056) (lf 927851479636181056) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 1187857) (lf 3195197) (lf 6567806592340562624548) (lf 1187857)) (node (lf 11879686309) (lf 1080943082922688528) (lf 11879686309) (lf 11879686309)) (node (lf 5302198343) (lf 94562295332908) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 950349690858405902) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3342703) (lf 7231952432688632627242) (lf 3691241495)) (node (lf 1080961228892078224) (lf 756688304577249304) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432133) (lf 109955995041838) (lf 14027432133) (lf 14027432133)) (node (lf 62129856897103) (lf 6936615357632695353352) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 11074183301) (lf 136905641107641) (lf 7674611223571009454092) (lf 11074183301)) (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 66524279119913) (lf 7527046288075924013086) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327135043605) (lf 8855274924974350483510) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7453250302387237781643) (lf 3522841) (lf 8560172033800502018062) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 6862873421732043227152) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356211743) (lf 774711497971826728) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1117009263874179136) (lf 794719) (lf 794719))) (node (node (lf 9731956877) (lf 3260741) (lf 7010564478907416199204) (lf 9731956877)) (node (lf 61027123601455) (lf 837748699823554576) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874249) (lf 1116987273641361452) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 950360687451242532) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 84628054252196339615170568) (lf 3473785) (lf 7674647272159237783600) (lf 84628054252196339615170568)) (node (lf 33538930286643) (lf 9150359763266782461976) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532717255) (lf 1008908577555300398) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856716849) (lf 8560036922513145774088) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11208417415) (lf 1949886) (lf 7674674273965792755724) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 123158389325876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1116994424628641944) (lf 900806791724957726) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103367511432038938879508502) (lf 8855446061760190873654) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 95117487743109) (lf 3309863) (lf 7231889370199221420052) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 7526983229984559317008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356228145) (lf 954855485616799784) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 9150666034429723279432) (lf 1925349) (lf 1925349))) (node (node (lf 14026940553) (lf 3539279) (lf 8560226089090658467876) (lf 14026940553)) (node (lf 1450033) (lf 7822320286348798918672) (lf 1450033) (lf 1450033)) (node (lf 119311039013001) (lf 9150422824656682041388) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 1098994318964588586) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080595987) (lf 927848735286345744) (lf 8560226095687728234544) (lf 2080595987)) (node (lf 33538661720085) (lf 1116976278525083672) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 1008919572671741998) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367650955440) (lf 7231970428395444469768) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1106053) (lf 16443547861) (lf 7674485122781442850828) (lf 1106053)) (node (lf 1548429) (lf 107212987285534) (lf 7674728341350577111096) (lf 1548429)) (node (lf 105015777091751) (lf 7600959361861928157208) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595529) (lf 112155286831156) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 110512261111943) (lf 3383707) (lf 7674584203072756809742) (lf 110512261111943)) (node (lf 57727649128487) (lf 131954482479168) (lf 57727649128487) (lf 57727649128487)) (node (lf 103916399648923) (lf 9150422816960100646942) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 9150503897146556252218) (lf 8120901705) (lf 8120901705))) (node (node (lf 81605370723245044522893318) (lf 3506485) (lf 8560136008302017871892) (lf 81605370723245044522893318)) (node (lf 26941055082509) (lf 7822194185559232315408) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 7822320299542938452008) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 116009886015530) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876947) (lf 3514795) (lf 6567833617236861780010) (lf 10268876947)) (node (lf 91882494649641645491191848) (lf 711652307095502872) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535388872717) (lf 8265069181109560524844) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772262573) (lf 936853181668393022) (lf 15772262573) (lf 15772262573)))) (node (node (node (lf 2483134469) (lf 2039929) (lf 8560027917512914272268) (lf 2483134469)) (node (lf 1302681) (lf 1080971124227833896) (lf 8560226106682844512324) (lf 1302681)) (node (lf 31339772813337) (lf 9150539907251877609496) (lf 31339772813337) (lf 31339772813337)) (node (lf 8265082710607389065360) (lf 1117004865827602484) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 2885787659) (lf 3490065) (lf 7674647253467540111374) (lf 2885787659)) (node (lf 92919941079177) (lf 1117005970372755534) (lf 92919941079177) (lf 92919941079177)) (node (lf 1423172670715281452) (lf 8265060166213724373022) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 1117002666804314176) (lf 679963) (lf 679963))) (node (node (lf 26939175854089) (lf 3211583) (lf 8560054952304818077732) (lf 26939175854089)) (node (lf 103915460010125) (lf 900799095143563280) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794375) (lf 954857684640055340) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 950360685974847502) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282175639) (lf 3539313) (lf 7010609518202224869418) (lf 12282175639)) (node (lf 92484965266054652776169490) (lf 9150341748868272947224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 936861435992506508) (lf 123151745187886) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194347) (lf 6493920521460625080328) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1105927) (lf 1121531563521802424) (lf 6567833600744187363340) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 107214866432046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66524816023577) (lf 8855211861385427648542) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704738771093) (lf 927841584031465526) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 42334217707533) (lf 3473695) (lf 6493992585651732906004) (lf 42334217707533)) (node (lf 128104984289417) (lf 7600743184681767469072) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576082975) (lf 774711499179786280) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944728738600517712) (lf 7600977402648716738632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 97316511015049) (lf 3408201) (lf 7231952429390097743908) (lf 97316511015049)) (node (lf 61026049810471) (lf 8264979093723850162192) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485861384) (lf 7527091331768779194412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 950352991003951142) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12416393367) (lf 3219847) (lf 7674674293757002055728) (lf 12416393367)) (node (lf 33538661834789) (lf 1008889885857529880) (lf 33538661834789) (lf 33538661834789)) (node (lf 936862535504150670) (lf 112155286831150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7583965233) (lf 7674611221371986198536) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 13745036271623) (lf 8121098305) (lf 7231970430594467725324) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 1008913531129298998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638710399027) (lf 1008893184392462366) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 918836583665762362) (lf 1777815) (lf 1777815))) (node (node (lf 11610988677) (lf 3244331) (lf 6567833605142233874452) (lf 11610988677)) (node (lf 90068884532267569981440010) (lf 9150296708473952649232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362575929) (lf 92363272126504) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 9150512914241415659596) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3473749) (lf 6936741474914936373286) (lf 1543675923)) (node (lf 62125695688749) (lf 7600977371862391160848) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560226109437932765320) (lf 954857684640202796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 950363986791481392) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269907) (lf 1116999919636250640) (lf 7231952437086679138354) (lf 1269907)) (node (lf 93091568025198314593337380) (lf 9150404799263056248856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 1080980466318344238) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 7231979435594699227144) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1138823) (lf 7986896951) (lf 6567707499954620760076) (lf 1138823)) (node (lf 10551960965571011592206) (lf 900827138461597726) (lf 7674701321951836094524) (lf 10551960965571011592206)) (node (lf 105015642841255) (lf 9150485864056349065240) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595473) (lf 131948912050228) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 110512261111941) (lf 3293449) (lf 6494019603950962294798) (lf 110512261111941)) (node (lf 31339370061861) (lf 954873085252239432) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911211163) (lf 954849988058808350) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 9150512904345811009594) (lf 14564368585) (lf 14564368585))) (node (node (lf 113810124955787) (lf 3506487) (lf 7674728321559367811092) (lf 113810124955787)) (node (lf 11068316686594672459788) (lf 79168327237648) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 936823494854443016) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408773) (lf 3309923) (lf 7231916403891613597738) (lf 14295408773)) (node (lf 97318390276241) (lf 7379409281792660979736) (lf 97318390276241) (lf 97318390276241)) (node (lf 12248998395249496195084) (lf 8855392013067104190508) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974445) (lf 1044951125986181200) (lf 1974445) (lf 1974445)))) (node (node (node (lf 4630814725) (lf 66528306077753) (lf 7010510422517748121612) (lf 4630814725)) (node (lf 1843353) (lf 878304193461829676) (lf 1843353) (lf 1843353)) (node (lf 66524816023607) (lf 6346436652957855711262) (lf 66524816023607) (lf 66524816023607)) (node (lf 8855446076609772716176) (lf 1008922871206674484) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 10403029131) (lf 3227925) (lf 7010609502809062080526) (lf 10403029131)) (node (lf 128104984289447) (lf 1080987068958376032) (lf 128104984289447) (lf 128104984289447)) (node (lf 12685107373) (lf 8265069173412979130398) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 1080976068271767616) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44531361882121) (lf 3440961) (lf 6789194542823244169252) (lf 44531361882121)) (node (lf 26941189349415) (lf 1008885487811067920) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503777927) (lf 819749693805723692) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 950349691261059092) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159239) (lf 3277173) (lf 8781496949281563050026) (lf 12282159239)) (node (lf 133603213631667) (lf 6862963498122637312024) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 100059853537326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 6493992579054663139336) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 2617368583) (lf 8255332411) (lf 7231916387398939181068) (lf 2617368583)) (node (lf 125905692598437) (lf 116561319460910) (lf 125905692598437) (lf 125905692598437)) (node (lf 94300641436780481642561560) (lf 837756396002197534) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1098997070630109332) (lf 1116992771199598646) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 7010501419716539875348) (lf 9887797121270128132100)) (node (lf 8560081976655523119240) (lf 9150269686876188377104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11732412989545260630046) (lf 7822194198753371848744) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 876645) (lf 7822347338732888768584) (lf 876645) (lf 876645))) (node (node (lf 114910844559503) (lf 3375437) (lf 7231970443788607258660) (lf 114910844559503)) (node (lf 34637770711055) (lf 918813493921579024) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 8855256905078282829868) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 950357389318963242) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14563877013) (lf 878285499884830736) (lf 7231970450385677025328) (lf 14563877013)) (node (lf 64324987412517) (lf 837753097467363352) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 131948912050222) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 7010555456314998652936) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 22541666230281) (lf 211114286383168) (lf 9002857861673805905932) (lf 22541666230281)) (node (lf 127005875298439) (lf 900827140340645946) (lf 127005875298439) (lf 127005875298439)) (node (lf 67624059232307) (lf 819741997895434270) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 1080966172667019322) (lf 2023623) (lf 2023623))) (node (node (lf 1171471) (lf 3457325) (lf 7674638249566820237332) (lf 1171471)) (node (lf 128655344107691) (lf 7379454313390888255504) (lf 128655344107691) (lf 128655344107691)) (node (lf 565315) (lf 1116985074618105896) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8855446073854818779212) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3424599) (lf 8560081975002093977638) (lf 12013707411)) (node (lf 35737416622097) (lf 9150503874056812068880) (lf 35737416622097) (lf 35737416622097)) (node (lf 1663051) (lf 7527172396562072010796) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1044951123838697520) (lf 1925227) (lf 1925227))) (node (node (lf 10671579275) (lf 107212584681496) (lf 7674692309255023198258) (lf 10671579275)) (node (lf 31339772796967) (lf 7600896311467144855576) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418129) (lf 1117024657037197358) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019665060905138) (lf 8560172030501967134728) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1597579) (lf 2040055) (lf 6272631652368769122316) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1008913529518686238) (lf 8781532987974186729532) (lf 86441664369572064459407374)) (node (lf 105015642742935) (lf 8855355973274968883224) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353741) (lf 954873077803057204) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 6198790635083801870468) (lf 3244301) (lf 7674611224670521081870) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 927853686511222860) (lf 57728185999397) (lf 57728185999397)) (node (lf 846779546229620890) (lf 7527172388865490616350) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711950553) (lf 8855446063959214129210) (lf 16711950553) (lf 16711950553))) (node (node (lf 927820697673220230) (lf 3359035) (lf 6936723459416915230756) (lf 927820697673220230)) (node (lf 11611234469) (lf 918813493921431568) (lf 11611234469) (lf 11611234469)) (node (lf 8412634141899923931268) (lf 9150666016837537234984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 950352989259120652) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677910023) (lf 3309929) (lf 6789203553321033809962) (lf 1677910023)) (node (lf 97318323159184) (lf 8855148807692109463576) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027432139) (lf 9150666019036560490540) (lf 14027432139) (lf 14027432139)) (node (lf 1679533) (lf 6936606350433440595976) (lf 1679533) (lf 1679533)))) (node (node (node (lf 13221568645) (lf 136905775554745) (lf 6567806579146423091212) (lf 13221568645)) (node (lf 303139) (lf 900827139401121836) (lf 303139) (lf 303139)) (node (lf 35737953542185) (lf 6715389548831227346974) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728707) (lf 1117015860944044084) (lf 1728707) (lf 1728707))) (node (node (lf 11476787339) (lf 3408153) (lf 8781496933888400261134) (lf 11476787339)) (node (lf 101716705222821) (lf 6346364587667236257808) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356244535) (lf 9150539910550412492830) (lf 35738356244535) (lf 35738356244535)) (node (lf 14094516378) (lf 1080977167783411776) (lf 14094516378) (lf 14094516378))) (node (node (lf 10035389090457605750796) (lf 3547567) (lf 8560081973902582349860) (lf 10035389090457605750796)) (node (lf 34637904994343) (lf 7822239221555506102288) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259986953) (lf 918828887084269612) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 950362885400789012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 48932092846089) (lf 3375481) (lf 8560172049193664806954) (lf 48932092846089)) (node (lf 133053390700723) (lf 7600833261072361553944) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405666967755) (lf 102258876825646) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856913489) (lf 6494001586253917896712) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355786375) (lf 16577847487) (lf 6789203536828359393292) (lf 13355786375)) (node (lf 125355601207428) (lf 13086752820) (lf 125355601207428) (lf 125355601207428)) (node (lf 136901614182553) (lf 954849988058660894) (lf 136901614182553) (lf 136901614182553)) (node (lf 729111) (lf 9150503894947532996662) (lf 729111) (lf 729111))) (node (node (lf 112709673787531) (lf 3326245) (lf 7674593213570546450452) (lf 112709673787531)) (node (lf 1400875) (lf 711647909451644944) (lf 1400875) (lf 1400875)) (node (lf 105015844192414) (lf 92362466770984) (lf 105015844192414) (lf 105015844192414)) (node (lf 942183) (lf 8855392028460266979400) (lf 942183) (lf 942183))) (node (node (lf 11879456909) (lf 3359055) (lf 9002857874867945439268) (lf 11879456909)) (node (lf 91276186993368266130636814) (lf 1080943082922835984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 7600896322462261133356) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 950367284923760682) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14563877001) (lf 878304191582781456) (lf 9002857881465015205936) (lf 14563877001)) (node (lf 64325524332597) (lf 927825091356950552) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535523155985) (lf 1117002666804314158) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175145169) (lf 7674647250169005228040) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 8781695091172493295628) (lf 79790579942186610048679940)) (node (lf 1035927981128999046) (lf 1008913531397734458) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 67623924949035) (lf 8264961087021922041886) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 7822320309438543102010) (lf 1777753) (lf 1777753))) (node (node (lf 43431850270727) (lf 3506479) (lf 6936777493816350752788) (lf 43431850270727)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 8264979106917989695528) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9150539936938691559502) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3391835) (lf 8560118003799113007142) (lf 1220629)) (node (lf 35737416605713) (lf 9150512881256066826256) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772262603) (lf 8855337969871575646252) (lf 15772262603) (lf 15772262603)) (node (lf 1925291) (lf 950362887414054962) (lf 1925291) (lf 1925291))) (node (node (lf 1269909) (lf 900827138058944536) (lf 8560172053591711318066) (lf 1269909)) (node (lf 93694038668630720082395158) (lf 9150422813661565763608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192721) (lf 1116992771199516724) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316468) (lf 9002947931467330224136) (lf 13724918087124272316468) (lf 13724918087124272316468)))))) (node (node (node (node (node (lf 155655) (lf 16443662549) (lf 6789041407241773760524) (lf 155655)) (node (lf 12684845197) (lf 1080971123154092056) (lf 8781496956978144444472) (lf 12684845197)) (node (lf 101717107957927) (lf 1008889885857677336) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 1080966172666970164) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 92918464454791) (lf 3482023) (lf 7674512145478718750734) (lf 92918464454791)) (node (lf 22542605918217) (lf 113262784528448) (lf 22542605918217) (lf 22542605918217)) (node (lf 105016045559979) (lf 7822257243650597011486) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 7822338323837052616762) (lf 6510288969) (lf 6510288969))) (node (node (lf 43432789794823) (lf 3195187) (lf 7674674278363839266836) (lf 43432789794823)) (node (lf 24741897609229) (lf 774698305040252944) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 1008898681950699560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908965) (lf 9150593983432754987092) (lf 1908965) (lf 1908965))) (node (node (lf 10182981044251920580612) (lf 3440993) (lf 8781496947082539794470) (lf 10182981044251920580612)) (node (lf 62125695639569) (lf 9150593946049359642640) (lf 62125695639569) (lf 62125695639569)) (node (lf 8634004080183119200394) (lf 8855355984270085161004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175161517) (lf 1098994319904112696) (lf 16175161517) (lf 16175161517)))) (node (node (node (lf 1409359877) (lf 2023655) (lf 7010501415318493364236) (lf 1409359877)) (node (lf 105014032031887) (lf 107213658521640) (lf 8560172060188781084734) (lf 105014032031887)) (node (lf 9076653868811560468630) (lf 9150512885654113337368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 954875276826345524) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 7379454317793767399556) (lf 3408145) (lf 7010555459613533536270) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 954876383787122766) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738221977645) (lf 9150485867354883948574) (lf 35738221977645) (lf 35738221977645)) (node (lf 761931) (lf 954873077803057216) (lf 761931) (lf 761931))) (node (node (lf 9346855575561) (lf 3244349) (lf 6789167521225479897124) (lf 9346855575561)) (node (lf 103915728511117) (lf 1116971880478523408) (lf 103915728511117) (lf 103915728511117)) (node (lf 6912860231) (lf 900814488306303020) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 950352989393338382) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893331) (lf 3375473) (lf 7674674290458467172394) (lf 10268893331)) (node (lf 1466419) (lf 7822176175558769311768) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 112155286732846) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 7010402333927667777544) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 13221666949) (lf 136904835801273) (lf 8560054939110678544396) (lf 13221666949)) (node (lf 29140078370853) (lf 1116987273641295907) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279119897) (lf 7600833264370896437278) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632900) (lf 9150422830154240180278) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1155085) (lf 3359007) (lf 8560226076996030562318) (lf 1155085)) (node (lf 128104447385737) (lf 684626312492679184) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356146207) (lf 774711498374479912) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 1080987063388209216) (lf 778319) (lf 778319))) (node (node (lf 97316511015053) (lf 3293509) (lf 7674647265562168016932) (lf 97316511015053)) (node (lf 61026184060943) (lf 7379535378184181071888) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877828) (lf 6863008545114027376684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 950362886474530852) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10330573028832560988168) (lf 3506553) (lf 9002812845468741419056) (lf 10330573028832560988168)) (node (lf 31339638579237) (lf 83566373748760) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 1080966172666970158) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584161873) (lf 6494019600652427411464) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 13356032135) (lf 16510730430) (lf 8560117989505461846028) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 131954482479156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1116994424628641944) (lf 918821190502875166) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1777875) (lf 9150593966940080570422) (lf 1777875) (lf 1777875))) (node (node (lf 112709673787525) (lf 3326247) (lf 7674611227969055965204) (lf 112709673787525)) (node (lf 90068884532267570048622626) (lf 7600770206279531741200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592313) (lf 1008898681950552104) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 7822347340931912024140) (lf 1990885) (lf 1990885))) (node (node (lf 14027202705) (lf 3293521) (lf 9002947946860493013028) (lf 14027202705)) (node (lf 26941189365801) (lf 8265042144118633463824) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035209) (lf 900814488306450476) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 950357389721616432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3959676955) (lf 954870333050617872) (lf 8781587024572645507120) (lf 3959676955)) (node (lf 64325524299813) (lf 819738699360550936) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412305) (lf 1080977167783411758) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 7674692286165279014920) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138821) (lf 1117027414004498644) (lf 6051198665889813790732) (lf 1138821)) (node (lf 12684796045) (lf 107212987334686) (lf 9002893914660080746552) (lf 12684796045)) (node (lf 105015777091735) (lf 7822320290746845429784) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858284177) (lf 113254932676660) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 92918464454789) (lf 3178761) (lf 6936723447322287325198) (lf 92918464454789)) (node (lf 31338833174537) (lf 136352529055808) (lf 31338833174537) (lf 31338833174537)) (node (lf 103916399583387) (lf 900806791725056030) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 7822347331036307374138) (lf 5973286937) (lf 5973286937))) (node (node (lf 113809185431691) (lf 3359031) (lf 9002857866071852417044) (lf 113809185431691)) (node (lf 33538393350157) (lf 8264916043329066860560) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907840344261) (lf 8855337967672552390696) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 950352988990685192) (lf 2007269) (lf 2007269))) (node (node (lf 14295408787) (lf 3539297) (lf 6789194546121779052586) (lf 14295408787)) (node (lf 91882494582086001678942224) (lf 711652307498156056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132458639373) (lf 8855364991469339918380) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974501) (lf 950373883335802942) (lf 1974501) (lf 1974501)))) (node (node (node (lf 4630618117) (lf 8121147497) (lf 8781388846397831544844) (lf 4630618117)) (node (lf 1302673) (lf 107213926809644) (lf 1302673) (lf 1302673)) (node (lf 66524279136309) (lf 8855446045267516456984) (lf 66524279136309) (lf 66524279136309)) (node (lf 8855378520966094717072) (lf 1008919572671742004) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 2885804043) (lf 3522833) (lf 6936804512115580141582) (lf 2885804043)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 1423171021246464044) (lf 8855355976573503766558) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1007691) (lf 927853678659469376) (lf 1007691) (lf 1007691))) (node (node (lf 44531361898505) (lf 3350935) (lf 8781415881189735350308) (lf 44531361898505)) (node (lf 12684992677) (lf 918813493921480720) (lf 12684992677) (lf 12684992677)) (node (lf 13490512007) (lf 1008900880973807660) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 950362884998135822) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671546515) (lf 3178869) (lf 7231970447087142141994) (lf 10671546515)) (node (lf 92487031319406406334308386) (lf 774702701878804504) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 131948911951918) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 7674512142180183867400) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1006706695) (lf 9187586568371679461560) (lf 6789194529629104635916) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 13086752814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524279021593) (lf 9150359766565317345310) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470204565) (lf 954863182198341686) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9887652990688889487364) (lf 3490079) (lf 6567779561946705330196) (lf 9887652990688889487364)) (node (lf 128105521160329) (lf 7822104113566684741648) (lf 128105521160329) (lf 128105521160329)) (node (lf 34638307647519) (lf 7379472340983537303592) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101272273) (lf 7822338331533634011208) (lf 15101272273) (lf 15101272273))) (node (node (lf 114908697059465) (lf 3424585) (lf 7674674287159932289060) (lf 114908697059465)) (node (lf 34637770743823) (lf 8855274904083629555728) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455614661) (lf 7600878308063751618604) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803303) (lf 950356289538883622) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 101715094462601) (lf 3416479) (lf 8560118009296671146032) (lf 101715094462601)) (node (lf 33538661834773) (lf 1080947480969199640) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071971074416656526) (lf 113254932676654) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488242360368) (lf 8560054936911655288840) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 40133852209159) (lf 8120967233) (lf 7674692288364302270476) (lf 40133852209159)) (node (lf 100616656707719) (lf 1080971125167358006) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638710399019) (lf 1080950779504132126) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 927843783054721082) (lf 1728711) (lf 1728711))) (node (node (lf 13758472325) (lf 3309867) (lf 6789194534027151147028) (lf 13758472325)) (node (lf 102815948431499) (lf 6346436645261274316816) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362575921) (lf 954855485616848936) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 8265096220299510841420) (lf 1892547) (lf 1892547))) (node (node (lf 1812111379) (lf 3490133) (lf 6567833615037838524454) (lf 1812111379)) (node (lf 35737416622121) (lf 7822338300747308433424) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262138234951729288) (lf 1008900880973955116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 950367285326413872) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269899) (lf 878288798956634136) (lf 7674674294856513683506) (lf 1269899)) (node (lf 93091568025198314593337364) (lf 837753097870065688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 1117009263874179118) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 7674701293364533772296) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 6789068428839538032652) (lf 1204359)) (node (lf 10551960982613777399830) (lf 918841536971112478) (lf 8781505966376422457404) (lf 10551960982613777399830)) (node (lf 105015642841239) (lf 7600977376260437671960) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 136347495432244) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110511187435657) (lf 3391755) (lf 6789167509130851991566) (lf 110511187435657)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 102816351084699) (lf 1008893184392560670) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 8265096210403906191418) (lf 16711885013) (lf 16711885013))) (node (node (lf 113810124955783) (lf 3178809) (lf 8560226080294565445652) (lf 113810124955783)) (node (lf 97318390292621) (lf 819734300642885648) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 8855392010868080934952) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 950373879711924232) (lf 16443547813) (lf 16443547813))) (node (node (lf 954846693886673028) (lf 3178857) (lf 7674638261661448142890) (lf 954846693886673028)) (node (lf 132503030833321) (lf 7526983234382605828120) (lf 132503030833321) (lf 132503030833321)) (node (lf 12249052440094493458444) (lf 9150539918246993887276) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174915757) (lf 5239505895649074839560) (lf 16174915757) (lf 16174915757)))) (node (node (node (lf 9463472261) (lf 8121032761) (lf 7674593209172499939340) (lf 9463472261)) (node (lf 1843345) (lf 94562295316515) (lf 1843345) (lf 1843345)) (node (lf 31339772715033) (lf 8264898036627138740254) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728595) (lf 1080980466318344244) (lf 1728595) (lf 1728595))) (node (node (lf 11476770955) (lf 3277077) (lf 7231970431693979353102) (lf 11476770955)) (node (lf 101716168335497) (lf 1117015865977405536) (lf 101716168335497) (lf 101716168335497)) (node (lf 1548475) (lf 8855364983772758523934) (lf 1548475) (lf 1548475)) (node (lf 1728715) (lf 1117004865827602496) (lf 1728715) (lf 1728715))) (node (node (lf 44533509398541) (lf 3473729) (lf 6936768495413189017636) (lf 44533509398541)) (node (lf 34637904994347) (lf 1080943082922737680) (lf 34637904994347) (lf 34637904994347)) (node (lf 8486430125394151096454) (lf 837764092583641132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 950352989795991572) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3309941) (lf 9002857878166480322602) (lf 6715326495144419672198)) (node (lf 133602945163411) (lf 774702703086764056) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 1008906378532012078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 6936714436824497684488) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 9597689991) (lf 8255266875) (lf 7674638245168773726220) (lf 9597689991)) (node (lf 94569275629700) (lf 123158389325870) (lf 94569275629700) (lf 94569275629700)) (node (lf 101717107875993) (lf 86865713938462) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098995421161226388) (lf 8855337975369133785142) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 9887797121270329483268) (lf 3227941) (lf 7674584206371291693076) (lf 9887797121270329483268)) (node (lf 8560118005452542083208) (lf 6198817656675055681552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819325111) (lf 8264916056523206393896) (lf 12819325111) (lf 12819325111)) (node (lf 942181) (lf 8265069196502723313736) (lf 942181) (lf 942181))) (node (node (lf 9731940489) (lf 3391821) (lf 7674692301558441803812) (lf 9731940489)) (node (lf 61027123585063) (lf 927820693310537744) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 9150404810258172526636) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 950360687853895722) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101715094446217) (lf 878288798419763216) (lf 7674692308155511570480) (lf 101715094446217)) (node (lf 64324987412501) (lf 83567179104280) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 136347495432238) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074449) (lf 7231916385199915925512) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 40133852274697) (lf 3162371) (lf 8560145011103226118156) (lf 40133852274697)) (node (lf 100066833784966) (lf 918841538850160698) (lf 100066833784966) (lf 100066833784966)) (node (lf 33539064422427) (lf 7379517371482252951582) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 1116994970222854202) (lf 1630359) (lf 1630359))) (node (node (lf 17043571204107) (lf 3359023) (lf 8560081965106489327636) (lf 17043571204107)) (node (lf 128654404575370) (lf 7527028265980833103888) (lf 128654404575370) (lf 128654404575370)) (node (lf 1614019) (lf 7379535391378320605224) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 9150593979034708475980) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 12013723795) (lf 3473751) (lf 9002803832771928522790) (lf 12013723795)) (node (lf 62126769446959) (lf 7822347307946563190800) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231115) (lf 7600959372857044434988) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 1098994319367241776) (lf 7449960491) (lf 7449960491))) (node (node (lf 12550660251) (lf 878301993096364056) (lf 8560136024794692288562) (lf 12550660251)) (node (lf 34638441930791) (lf 7822257240352062128152) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 100059853537332) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8781532959386884407304) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597587) (lf 16712130791) (lf 6493992581253686394892) (lf 1597587)) (node (lf 10671579279) (lf 1080971123556745246) (lf 8560226102284798001212) (lf 10671579279)) (node (lf 135802505322663) (lf 9150503878454858579992) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556881) (lf 1008916274136809524) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 7379382255801213173892) (lf 3293453) (lf 8560054940210190172174) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 1548349) (lf 7600959365160463040542) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9150593969139103825978) (lf 16711885001) (lf 16711885001))) (node (node (lf 927828394321764490) (lf 3391803) (lf 7674593222366639472676) (lf 927828394321764490)) (node (lf 12684992683) (lf 927820693310390288) (lf 12684992683) (lf 12684992683)) (node (lf 8412670170696942895236) (lf 94561490026540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 950356287794053132) (lf 7986815079) (lf 7986815079))) (node (node (lf 3691192343) (lf 3342697) (lf 8560090984400371990570) (lf 3691192343)) (node (lf 131953275011240) (lf 9150296712871999160344) (lf 131953275011240) (lf 131953275011240)) (node (lf 13758980293) (lf 100059182432302) (lf 13758980293) (lf 13758980293)) (node (lf 1080992568731861164) (lf 7010393326728413020168) (lf 1080992568731861164) (lf 1080992568731861164)))) (node (node (node (lf 10000375941) (lf 136905775456441) (lf 6789167508031340363788) (lf 10000375941)) (node (lf 319523) (lf 927848737165393964) (lf 319523) (lf 319523)) (node (lf 35737953542169) (lf 6862963501421172195358) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990867) (lf 1117024657037197364) (lf 1990867) (lf 1990867))) (node (node (lf 13624270987) (lf 3424537) (lf 7674701296663068655630) (lf 13624270987)) (node (lf 97318121808009) (lf 684626311284719632) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356244527) (lf 8855446048566051340318) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 1117005965339246656) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035389090457605750792) (lf 3178821) (lf 9002803831672416895012) (lf 10035389090457605750792)) (node (lf 26941189316623) (lf 8264961079325340647440) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 927836086473228332) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 950352990869733412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 8560226092389193351210) (lf 10330428896601853558792)) (node (lf 133053122240658) (lf 7822194189957278826520) (lf 133053122240658) (lf 133053122240658)) (node (lf 114912858300559) (lf 900822184887795758) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 6936723444023752441864) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10134610055) (lf 2015470) (lf 9002812825677532119052) (lf 10134610055)) (node (lf 125355869642884) (lf 113262784528436) (lf 125355869642884) (lf 125355869642884)) (node (lf 101717040758936) (lf 1080950779504082974) (lf 101717040758936) (lf 101717040758936)) (node (lf 974919) (lf 8855364996966898057270) (lf 974919) (lf 974919))) (node (node (lf 11610988683) (lf 3162407) (lf 6494019607249497178132) (lf 11610988683)) (node (lf 32438747504683) (lf 6715326490739862650896) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356260921) (lf 92363272077352) (lf 35738356260921) (lf 35738356260921)) (node (lf 942187) (lf 9150539933640156676168) (lf 942187) (lf 942187))) (node (node (lf 14026940557) (lf 3440975) (lf 7674701308757696561188) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 1116971880478670864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906181) (lf 7822257251347178405932) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 950373881993625642) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14564139161) (lf 107212047908880) (lf 7674701315354766327856) (lf 14564139161)) (node (lf 31339638464533) (lf 954846689523826712) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 954875276826345518) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175145137) (lf 6936804508817045258248) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 9003056020057410568204) (lf 79791760605864921497911300)) (node (lf 126456052375686) (lf 1080971125435793466) (lf 126456052375686) (lf 126456052375686)) (node (lf 94902964506261946789871642) (lf 8855256897381701435422) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 8265042167208377647162) (lf 6510288981) (lf 6510288981))) (node (node (lf 25840603766799) (lf 3178801) (lf 7010564470111323176980) (lf 25840603766799)) (node (lf 26941055131685) (lf 8855193839290336739344) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 900812289283194920) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8855446074954330406990) (lf 7047258149) (lf 7047258149))) (node (node (lf 29138736029715) (lf 3539291) (lf 7010609516003201613862) (lf 29138736029715)) (node (lf 62126769446957) (lf 8265096187314162008080) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980235) (lf 9150485875051465343020) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 950373882530496562) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269901) (lf 918841536568459288) (lf 9002947954557074407474) (lf 1269901)) (node (lf 93696104730989123407855654) (lf 900803493190172696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298454544) (lf 102258876825652) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 112434528969722038816768052) (lf 5460875833932270125068) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))))) (node (node (node (node (node (lf 155659) (lf 16712114405) (lf 6936615359831718608908) (lf 155659)) (node (lf 1220749) (lf 1116999920173121560) (lf 9002857885863061717048) (lf 1220749)) (node (lf 101717107957911) (lf 1080947480969347096) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858316945) (lf 1116994970222805044) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 92919001325703) (lf 3514795) (lf 6936714440123032567822) (lf 92919001325703)) (node (lf 57727112241189) (lf 116561319460928) (lf 57727112241189) (lf 57727112241189)) (node (lf 105016045559963) (lf 8264979101420431556638) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967257) (lf 8265060181606887161914) (lf 8120967257) (lf 8120967257))) (node (node (lf 43433863667727) (lf 3227955) (lf 9002839851673342902292) (lf 43433863667727)) (node (lf 33538124898317) (lf 7527046280379342618640) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115941660810297348) (lf 1080956277062369320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 9150666041026793046100) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981059645083369476) (lf 3473761) (lf 7674728331454972461094) (lf 10182981059645083369476)) (node (lf 62126769446929) (lf 9150666003643397701648) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 1925325) (lf 950373883201585212) (lf 1925325) (lf 1925325)))) (node (node (node (lf 2483101701) (lf 2023607) (lf 7231862344203410636812) (lf 2483101701)) (node (lf 105014031999119) (lf 918841537642201128) (lf 8560226103384309628990) (lf 105014031999119)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 132506252353681) (lf 1008918473160097844) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 1138699) (lf 3440913) (lf 7674638246268285353998) (lf 1138699)) (node (lf 97318121824421) (lf 1008919579315667022) (lf 97318121824421) (lf 97318121824421)) (node (lf 11658630518499585720364) (lf 7600977379558972555294) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761883) (lf 1008916274136809536) (lf 761883) (lf 761883))) (node (node (lf 26939175854093) (lf 3277117) (lf 6936741473815424745508) (lf 26939175854093)) (node (lf 12685025453) (lf 837748699420852240) (lf 12685025453) (lf 12685025453)) (node (lf 5302181895) (lf 918828887084220460) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 950356287928270862) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671562903) (lf 3457393) (lf 8560118005998136262698) (lf 10671562903)) (node (lf 32439284441139) (lf 8264898033328603856920) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432077) (lf 113254932578350) (lf 14027432077) (lf 14027432077)) (node (lf 13503521126143666995246) (lf 7231763262812585050120) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 13221798021) (lf 1121531563521933528) (lf 8781415867995595816972) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 1116987273641484332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35737953443865) (lf 7822194193255813709854) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762089264516544363790356) (lf 900819985864589366) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 42332338626571) (lf 3408159) (lf 9002947934765865107470) (lf 42332338626571)) (node (lf 101716705222793) (lf 7379382255796850196496) (lf 101716705222793) (lf 101716705222793)) (node (lf 34638576148527) (lf 6715389554328785485864) (lf 34638576148527) (lf 34638576148527)) (node (lf 778271) (lf 1117015860944044096) (lf 778271) (lf 778271))) (node (node (lf 114908697059469) (lf 3342661) (lf 9002812838871671652388) (lf 114908697059469)) (node (lf 34637770743847) (lf 7527109330774125920272) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135164195684672269221896) (lf 819749694476828716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 950373881590972452) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10330573028832560971784) (lf 3539321) (lf 6936804530807277813808) (lf 10330573028832560971784)) (node (lf 31339638579221) (lf 83567179055128) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532684431) (lf 1116994970222805038) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 6936741458422261956616) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 7305658333200028598407) (lf 16510730430) (lf 9002839847275296391180) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 136352529055796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 136351858360472) (lf 927828389891833886) (lf 136351858360472) (lf 136351858360472)) (node (lf 1777863) (lf 9150666024534118629430) (lf 1777863) (lf 1777863))) (node (node (lf 11611021453) (lf 3162411) (lf 8560054943508725055508) (lf 11611021453)) (node (lf 90068884478223274941366282) (lf 7822131135164449013776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362592305) (lf 1080956277062221864) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 8265069198701746569292) (lf 1876163) (lf 1876163))) (node (node (lf 7674638247921714299016) (lf 3375445) (lf 9003056033251550101540) (lf 7674638247921714299016)) (node (lf 35737416622125) (lf 8855337954478412857360) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443769540) (lf 918828887084367916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 950360688256548912) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3959644171) (lf 1008913528579162128) (lf 9002947953457562779696) (lf 3959644171)) (node (lf 64325524299797) (lf 8264961083723387158552) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434513) (lf 1117005965339246638) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 8560136001704948105224) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1204357) (lf 2023543) (lf 6272559594774731063308) (lf 1204357)) (node (lf 103364428988556) (lf 878304192522305566) (lf 8560226100085774745656) (lf 103364428988556)) (node (lf 135802505339063) (lf 8265042148516679974936) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353743) (lf 116553870213172) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 110510650499205) (lf 3211529) (lf 7010510423617259749390) (lf 110510650499205)) (node (lf 57728185999399) (lf 918844288233209928) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911276715) (lf 918821190502973470) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 8265069188806141919290) (lf 8120901657) (lf 8120901657))) (node (node (lf 113809185431687) (lf 3408183) (lf 7674701299961603538964) (lf 113809185431687)) (node (lf 33538124849165) (lf 8855211853688846254096) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713432342661) (lf 8855355982071061905448) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 950356287525617672) (lf 1876165) (lf 1876165))) (node (node (lf 10268876933) (lf 3162467) (lf 6936768498711723900970) (lf 10268876933)) (node (lf 91882494649641645491159056) (lf 6862900447727854010392) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12249052440094493458500) (lf 9150512896649229615148) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175112365) (lf 950373883738456132) (lf 16175112365) (lf 16175112365)))) (node (node (node (lf 2483200005) (lf 8121131113) (lf 9002749775282748817420) (lf 2483200005)) (node (lf 1843359) (lf 107213926858796) (lf 1843359) (lf 1843359)) (node (lf 35737953558569) (lf 9150593950447406153752) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855446076609906966672) (lf 1080977167783411764) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 80396297311661228071944203) (lf 3178773) (lf 7010591488410552565774) (lf 80396297311661228071944203)) (node (lf 101716705222823) (lf 1080980471888609364) (lf 101716705222823) (lf 101716705222823)) (node (lf 1423172670715232300) (lf 9150503881753393463326) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 614427) (lf 954875276826345536) (lf 614427) (lf 614427))) (node (node (lf 44533509398543) (lf 3375425) (lf 9002776810074652622884) (lf 44533509398543)) (node (lf 11611185293) (lf 927820693310439440) (lf 11611185293) (lf 11611185293)) (node (lf 15503843527) (lf 1080958476085477420) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 936826793389326350) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282159251) (lf 3195253) (lf 7674692304856976687146) (lf 12282159251)) (node (lf 92487031301390908245950482) (lf 774702702281457688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 136347495333934) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 6125057697579801018376) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 2617319431) (lf 1121531562716496056) (lf 6936768482219049484300) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 109964249595950) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94298575369917379513745432) (lf 86864908632094) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1098997070630109380) (lf 1008906378532094006) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 9887797105876965343236) (lf 3522847) (lf 6789140490831622602772) (lf 9887797105876965343236)) (node (lf 6789194545579406164104) (lf 8264825971336519286800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11732417495893935570990) (lf 7527046293573482151976) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15101264080) (lf 8265060189303468556360) (lf 15101264080) (lf 15101264080))) (node (node (lf 11879456911) (lf 3457353) (lf 8560118002699601379364) (lf 11879456911)) (node (lf 61027123585067) (lf 9150422809263519252496) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147973) (lf 7822239236948668891180) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 950362886608748582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876937) (lf 3383707) (lf 9002839867066505691184) (lf 10268876937)) (node (lf 64325524299827) (lf 1116976278525034520) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071971074416623758) (lf 116553870213166) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194345) (lf 6789194527430081380360) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13745036271621) (lf 7584096321) (lf 8560136003903971360780) (lf 13745036271621)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 127005875314855) (lf 127005875314855)) (node (lf 33539064487979) (lf 1116979577059967006) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 954865381221597242) (lf 2023635) (lf 2023635))) (node (node (lf 13758734477) (lf 3326251) (lf 6936768486617095995412) (lf 13758734477)) (node (lf 129205167038635) (lf 756683905322778640) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362543153) (lf 1008898681950601256) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 8855392030659290234956) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3539285) (lf 6936768496512700645414) (lf 3422724115)) (node (lf 26941189333009) (lf 8265060158517142978576) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443769480) (lf 1080958476085624876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 936845485086998576) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1532059) (lf 878296495538143256) (lf 8781478939281100046386) (lf 1532059)) (node (lf 1499191) (lf 7379535382582227583000) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 1080987063388209198) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 8560145008904202862600) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1597575) (lf 13798705064518622167094) (lf 7231790286609372577804) (lf 1597575)) (node (lf 10551960982613777399822) (lf 927848736225869854) (lf 7674728343549600366652) (lf 10551960982613777399822)) (node (lf 100617327796375) (lf 7822338305145354944536) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 918844280247222324) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 110512261177481) (lf 3178765) (lf 6936741461720796839950) (lf 110512261177481)) (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 855787295844221082) (lf 1080950779504230430) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368537) (lf 8855392020763685584954) (lf 14564368537) (lf 14564368537))) (node (node (lf 711647915559436422) (lf 3211577) (lf 9002947938064399990804) (lf 711647915559436422)) (node (lf 11879686315) (lf 79169132544016) (lf 11879686315) (lf 11879686315)) (node (lf 8412670172896167502018) (lf 8855446054063609479208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 936823495659749384) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3211625) (lf 8560081977201117233194) (lf 1237015)) (node (lf 132503030833297) (lf 7600770210677578252312) (lf 132503030833297) (lf 132503030833297)) (node (lf 12249052440094493409292) (lf 8855446056262632734764) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1876173) (lf 6272523563778688778248) (lf 1876173) (lf 1876173)))) (node (node (node (lf 10000343173) (lf 113643491687329514818043960) (lf 8560036924712169029644) (lf 10000343173)) (node (lf 15100747921) (lf 94562496806956) (lf 15100747921) (lf 15100747921)) (node (lf 66524279136297) (lf 774706000413687838) (lf 66524279136297) (lf 66524279136297)) (node (lf 696403) (lf 1117009263874179124) (lf 696403) (lf 696403))) (node (node (lf 13624254603) (lf 3293461) (lf 7674692289463813898254) (lf 13624254603)) (node (lf 128105521160359) (lf 1117024662070427760) (lf 128105521160359) (lf 128105521160359)) (node (lf 1548461) (lf 9150512888952648220702) (lf 1548461) (lf 1548461)) (node (lf 1728667) (lf 954876376337989696) (lf 1728667) (lf 1728667))) (node (node (lf 44533509398537) (lf 3506497) (lf 7231916400593078714404) (lf 44533509398537)) (node (lf 26941189349391) (lf 1116971880478572560) (lf 26941189349391) (lf 26941189349391)) (node (lf 1646665) (lf 94562295382060) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 950356288330924052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3252619) (lf 7674701312056231444522) (lf 1253401)) (node (lf 133603213598867) (lf 7379472332187444281368) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 1080963973643681838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 7674584199774221926408) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10134560903) (lf 2007229) (lf 8560081960708442816524) (lf 10134560903)) (node (lf 125355869667493) (lf 131954482479150) (lf 125355869667493) (lf 125355869667493)) (node (lf 136901614297257) (lf 900806791724908574) (lf 136901614297257) (lf 136901614297257)) (node (lf 729159) (lf 9150485880549023481910) (lf 729159) (lf 729159))) (node (node (lf 9731940491) (lf 3260709) (lf 9002749779680795328532) (lf 9731940491)) (node (lf 8560118009301034123400) (lf 6346391609265000529936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819325087) (lf 8855211866882985787432) (lf 12819325087) (lf 12819325087)) (node (lf 827427) (lf 8855365006862502707272) (lf 827427) (lf 827427))) (node (node (lf 97316510998665) (lf 3457357) (lf 8560136017098110894116) (lf 97316510998665)) (node (lf 61026049777679) (lf 954842291477413904) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013061) (lf 837764092986343468) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 950362886877184042) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 119309428007061) (lf 107212047761424) (lf 8560136023695180660784) (lf 119309428007061)) (node (lf 33538930286629) (lf 900803493190074392) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412365) (lf 918844280247222318) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 7674638242969750470664) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 7674728317161321299980) (lf 40134926016521)) (node (lf 126456052383911) (lf 927848738104918074) (lf 126456052383911) (lf 126456052383911)) (node (lf 67624059232299) (lf 7527091324072197799966) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 7527172404258653405242) (lf 2023575) (lf 2023575))) (node (node (lf 25839664226315) (lf 3408175) (lf 9002803822876323872788) (lf 25839664226315)) (node (lf 1053944578930204810) (lf 7600815242275805528080) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1630403) (lf 7527109343968265453608) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9150666036628746534988) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3539287) (lf 6936804525309719674918) (lf 12013756563)) (node (lf 62125695688721) (lf 8265069165716397735952) (lf 62125695688721) (lf 62125695688721)) (node (lf 7181279307) (lf 7822320301741961707564) (lf 7181279307) (lf 7181279307)) (node (lf 1958123) (lf 828760193541537842) (lf 1958123) (lf 1958123))) (node (node (lf 12550627475) (lf 878304192119652376) (lf 9002857882564526833714) (lf 12550627475)) (node (lf 65425170178103) (lf 8264979098121896673304) (lf 65425170178103) (lf 65425170178103)) (node (lf 53331750363153) (lf 1008906378532012084) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528305913909) (lf 8560226073697495678984) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 873778601320824964) (lf 16712130743) (lf 6567779557548658819084) (lf 873778601320824964)) (node (lf 12819095707) (lf 1116999920575774750) (lf 8781587031169715273788) (lf 12819095707)) (node (lf 9076653869361651925142) (lf 7822347312344609701912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579089) (lf 1080973869248479284) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 9002776797980024717326) (lf 7379454313395251101828)) (node (lf 31339370061833) (lf 1008918479804039244) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738222026805) (lf 7822320294045380313118) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564270233) (lf 9150666026733141884986) (lf 14564270233) (lf 14564270233))) (node (node (lf 927828394321764486) (lf 3473723) (lf 8560036937906308562980) (lf 927828394321764486)) (node (lf 11611234445) (lf 954842291477266448) (lf 11611234445) (lf 11611234445)) (node (lf 8412670172895966150788) (lf 819749693805674540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 950362884863918092) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080563219) (lf 3162479) (lf 9002812842170206535722) (lf 2080563219)) (node (lf 131953275011216) (lf 6346436649659320827928) (lf 131953275011216) (lf 131953275011216)) (node (lf 112713566560397) (lf 102258474123310) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074117765) (lf 136905641238745) (lf 6936741460621285212172) (lf 11074117765)) (node (lf 352291) (lf 954870334929666092) (lf 352291) (lf 352291)) (node (lf 66524816023605) (lf 774706001621647390) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728659) (lf 837769590544482358) (lf 1728659) (lf 1728659))) (node (node (lf 11476885643) (lf 3473689) (lf 8560145012202737745934) (lf 11476885643)) (node (lf 128104984289445) (lf 684626311687372816) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356244511) (lf 9150593953745941037086) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1008922871206674496) (lf 6510321741) (lf 6510321741))) (node (node (lf 10035389090457605734408) (lf 3195205) (lf 6789203550022498926628) (lf 10035389090457605734408)) (node (lf 61026184060967) (lf 8855256889685120040976) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 1008900880973856812) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 950356289404665892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330573011789929414664) (lf 3424633) (lf 6789203556619568693296) (lf 10330573011789929414664)) (node (lf 133053390676114) (lf 8264916047727113371672) (lf 133053390676114) (lf 133053390676114)) (node (lf 131405666967751) (lf 918836583665713198) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211025) (lf 7231871349203642138632) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11208351879) (lf 16510730430) (lf 6936804511016068513804) (lf 11208351879)) (node (lf 1368103) (lf 123151745187875) (lf 1368103) (lf 1368103)) (node (lf 136351858475176) (lf 1116979577059917854) (lf 136351858475176) (lf 136351858475176)) (node (lf 581655) (lf 8265096208204882935862) (lf 581655) (lf 581655))) (node (node (lf 13758472331) (lf 3211559) (lf 6567806583544469602324) (lf 13758472331)) (node (lf 32438747488267) (lf 711647910256951312) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738356260913) (lf 918826688060964904) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 8855446071655795523656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559501) (lf 3457359) (lf 9002866882067200196644) (lf 114910844559501)) (node (lf 91277957943850287122169870) (lf 7527172381168909221904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 8264979109117012951084) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1044951123436044330) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7969822186296669536392) (lf 900827137522073616) (lf 7674728336952530599984) (lf 7969822186296669536392)) (node (lf 64325255864357) (lf 1008889885857579032) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434569) (lf 1080976068271767598) (lf 62127843434569) (lf 62127843434569)) (node (lf 16174948529) (lf 7674674271766769500168) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 6272559595874242691086) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 94905178124558541550665770) (lf 837756396404949022) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 8855337977568157040698) (lf 5973385289) (lf 5973385289))) (node (node (lf 43432789811215) (lf 3211569) (lf 7674647256766074994708) (lf 43432789811215)) (node (lf 33538393350187) (lf 774698303832293392) (lf 33538393350187) (lf 33538393350187)) (node (lf 55531042054213) (lf 918826688061112360) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 9150593980134220103758) (lf 7852564549) (lf 7852564549))) (node (node (lf 46730922074131) (lf 3318163) (lf 7231970444888118886438) (lf 46730922074131)) (node (lf 62125695672337) (lf 8855391997673941401616) (lf 62125695672337) (lf 62125695672337)) (node (lf 15772278987) (lf 7600977387255553949740) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1098994319501459506) (lf 16040943787) (lf 16040943787))) (node (node (lf 1548443) (lf 927848735823216664) (lf 7010609525898806263864) (lf 1548443)) (node (lf 93696104730989123407855638) (lf 918817891968090136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553901350691461164236816) (lf 900822184887795764) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13724904574675183108148) (lf 6051171644292049518604) (lf 13724904574675183108148) (lf 13724904574675183108148)))))))
set_option maxRecDepth 524288 in
private def p42239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6601f825c8ffb0c8c95d849d25220c8c69b428f9f820a3c19192bb1fbe1ff47ed83ef07ea3fb44e292d78fea2162969c4f5008e1c5c28d49af89ea011c38b851c916f1dec17b428fa59e3eb4191828f0c8622da147cfc106460a3c45bcff11163011c38b825c851f0a3c15f8ff70e420c8c95d8fdf10661be413f823d259e3eb401888b70f6e1d0c4ca899710ee21ec46e88b10ae200140c348b7851e0afc7fb832325763f7c419827f047a22dc43b88dd0ae2014c96948b78df226b4400428fa59e3eb419192bb1fbe4adc7f886ff0c864b5c7fb8833051e2002441c883116d0a3e1478721135e21ec4cb87430f6e0e7296bc32325ab1c2c12b49059392239a3fec23d259e3eb419192bb1fbe05bc3f583f3075e240c43b89ad120a4adc7f886ff0c8620c43fe490586464aec7ef83f3047a1fac9678fad02de0ebc482887b11be240c43b899504fe0afc7fb86f910661c842b8874300a61edc969cfa925a3053c1cf52cf86464b3602192cb8e220972964c2071f3d4b1e40f84210cd62132962c01305e94b0e92f820e913b25fc44e52c18d26194a95fc89b136e250295ec7ef077d4aee15d92b98e22095a95bc0470e2e096295ac9b711a94ace3c080c105ed4ac62448fe4a55f1c543f783bf001e0972955c89701a54a967d48ff9253f02ec93dc77f05e9271624189c387720eec00786e504b9222e367866910ba271444586cf0d361a6411a822f254a1b3c348869b0d324aac4e18a8d1d563ad494f8ec293871f1c7eb86cf0cd221841cf83a105f60c9c18b8329064609fc9488fcb1f3e3edc157823f00561bf47e0922d0e42234443b88dd255a3ea493e811d24f6270c02581ef04d20fbc26d52ad847e014c1a48266938b222c367869b0d3219a411a89c510ba4a847fb92ab8f8e3f5c94cc79b073d271644586cf0d361a643348235045e271442e886b25423fdc39d8b511d46323407f9298938b1b3c4e29296a54b3fdc950c72525014a5e334885c938b1b3c11782350cce1a6434d869111164a947d4927d10d619a478b8f150b8a1aec0f087b310c24a5c93d92a10972017c1bb89c5027a085c954c8a3254f273c46252a590d603cc2e787b325424a5c1bb80fd1fae32341cf873b096e3fdc9238858a52f2d445a9929716ad4a866e48dcb1b9e4a5e39d84fd1fee3fc4384876691171b3c348869b0d32199c11a822f04664a5c44580f324de172c27c92a1192e2d6c951c0fd1ba54a8695192a106e603f47eb8ca3197232b41cf84fd096e3fc442c87130a2d4a8e5b38b7f253e2dc2950cdd91bd6377c94fc4fd1fe21c3c28b488b9f5208cc11782350d9e1a6434d92970cd23c544458c9710ba171435d81ef03fe32247f2849f18d9222e119822f046a1b3c34c869b252e19a494f8b5b180e21740cc8dd3253a1ec47d486cf1e2e08644e188c524fa07bc445927b05f2228c02f877106c604f294fcfa9046608bc11a86cf0d321a6c94b86691e2e4a7c7f6885d0f62270c93e81e103de07fc10b84db1fca4a4446284ed08060be44458fdb1f96228c237813d16994a7e3678669253b12e4430529b83de12d424c52978cd219ec94b9299a5323ea208fc663119227044b9411d823a004c08f5299a4fa047294bcf17252e4a6465a8ae90202317294cd29916ce2d6c5688b790896066429181c511722174430888b0f3e12e4462895b042a1abc2d8529981fe03f46f2529799822e1c07f8f00a52b1fbc406528f88061182945cfb71fca0f8c7d64b6196c24a3c94585eb0baa2de25b0d29525162d9c2ec8b60a52b4a5476885db1dad4a562f985e71d954a4e949920909c24802949c4e509d6484a948cfe509d63f7a947c5f90bda1784774528d966e2f8c03a8e20a5172dac5b885df16bd4a26027872104cd4a1e7558c13087a3882942c7c50a863b8a941c2d7059e1c2c3b352818e0a1d9a93fc0c10d7549f633280b9017a1aea93dc235022d49e63bb84f90b421bd43d98584a4ef02ec7dfc77b05f1271611a822f1f7e2b7a4e1c5c10b8a230636788878cca1aea442c9c3138a2214443894f1182152432f81c2a4eb26a44a747719f823f5c1998fca8edf1dc4370876ea4e70e1c1b98bcca4e30ddc1b48d6e9feb18e434886789f730a2c1408fb89f7f002c34c80170d22146433280130246047402a8c55191a323c64985ed09fa3fc47df85c11fea0d2c19f8fc91faa0c5c925526f8c0649b62bc85caa4d715742a786789edb3db433c5249891e0f0437782f883e7492411481f3003d15c639082688ad715c4333856aa4d313d432687130a3d499e07e9260a4cb1df435d52638d3e077a930cb8b02022e5a92fc1eb03da007a92ec9830e9727344b447498e961b443a445918aea16424b0c88712c1496e34c86090d9d496629485790c02172a92bc5290b9d495630a86cea4a71dfc17c52518d8e1a3c0cc844b0432493e0e2924d918a273c45c524b85e20bd40f787810d75123624680bf05ed49260d681f10451491e3838766a48b1ba437080e901ce1e72921c7870f2e1bd2920c7890f321bd291fc429097648f61d383fea47719cc3349239813215b21f6c3a7093e0fb2533ca670de948de91c92371ca610ac70a523998122fac2148be2a46f10f42188dfaa46b068c10a40b3816602dc35d523380860972918c23f069e11b4172522f82e60ef2916c23b0495) (ReplayFast.packedGroup 6 0x5b64e4890282d7190c37f8fdf04a60a3c7eb8f171e2605ac25784ad09be11a47f6816d136a05bc7ed87e988060ee20b6c7e50fd63f6c20183bc82d7190c37f84f3124a21fc45989411362061c0c485070a121ffc0b5816d0d1a16342c487e90d6625f40e288899112230a4dac7ff030e220c4da46d78e22096a177d31b1fca1fe47fd828f1fae13a498e8f9f264e1b4c36b86ff1fe24adc18d8fcb05de02ac17388e710ee24847f28253095d4c9e388932704b54ca627a851ea64f0a3c7eb931b1fca13a43fc8ffb04a6011c0218ff11f5a190c257892510fe26c44188800a64b019433c532393664c8641887fa9287250c98fc9a113654c7601f832f04a94c6e388832d04ad1fe63fc831b13854c6602f8278a627272c47f52f39ff23ea4971c0bb24a54b763958ff693871c5412b47f98e2a095c7e58715065a3f943fc846908de3f6c95e800f04b50bbe7e5828f1fae1dc419b82ef00be3ea23fcc32f1f3e0cb47f28fcb047e1c54129828f1fae096c00582ef09da4b8a177cfcb051e3f5c3b8833904f21cc47fc425384a61fe423482ef13861c4412d800f25ba3fec95e831b065a3f6c7e5846f1fc94b76177871104b6010c7d689c307ce4bda4e1d2b905df094c3fc846905de270c7ef93131fb64abc7fd83e12635270e17782530ff211a44e1871504ba003c02192bd1f5a3f6c1e692dc93873fec97989c31fb54bce17783d5259a3eb24e1c2ef04a61fe423489c326324bcc98dcfad008605cc12e86e5077d4c66177845705863fdc7e592cb1ff60a3c7eb8f15007e011c0218f9f1fe23eb432a83010c8620bc6ca42ef84a61fe418d8fcb05de3f6c98c8fdf25ee11a42368fed08060eec1dc87ef02e63fec1f38faca6330bbc7ed82530ff211a41968fe507b20f6c97fcfad1ff60c660b992bc85df094c18d87f91f9611bc25b8fe484e7272446e4253851e3f5c11e823f04823f047e58fdb25fe0aa47ef931904a60c647f283d907b613a47d68ffb02e64af43f782ed05de123c24a8272a63308f47e092ff05523f7c1208fdb047e3f2c9798fad008605cc12e86e50e2a0efc7fd848907b63f9297fc23f1f961c4418d82568ff31fe497f931785f64ae297fc7f9051e3f5c388825704b60cb418d800f00863f947e58fad07ce0f347fd8fdb0fde0ef498292fb11ce21dc97f530f920a0ba2985c0470e2e096a3fcc7f906364c3c3fc8fcb25f6239c43b931926154bfe49092fe8ff31fe47ed92cb00863eb41e6931691c321fc470531985f64b2c3fc8fdb051e3f5c01f80431f3e3eb4186931787aa4bc298ac00d25954c4e1e383c91f5a4c1c7fd530f8ff23f6c147930f0ee20aa47ef83c3078e0f247f28fad1ff6010c38a9311865a0972987c28f1fae4c3c7ef82a91f820cfc19e8ff91f521dfc05d831b05e94c3e1e183c707923f947d68ffb06324c1e02192fd8e2a09723fcc7f91f5a010c97e92caa5634ac47e552fd8ff23eb413f828f1fae0c6c7e593071fbe0aa416192fd1f821dc47fb83ef25f61c8491788e70fde21dc7fd89950df21f1c3a1882b03a21182983d3070ff23eb4987922f0fde3fec1ed84b11fc94c3e18d8fcb05f60a3c98292fb11ce21dc985c921065a4c2c7f2530d8ef21aea985c28f25fe3f5a97dc28f25f63f5a984c92b099d4c167e593051fad4c1e18d87f91f5a05cc95e83b91ff60fbc97e8fdf07b64bda982c771066a104c7f6530381721aea97ecfcb04fe0a3c97e8fd6a5f30e2c299c8dd139223f2139d22f1fda05cc0218f150a6609cc97ac4f90d7509ce37a801f04e61bd400f88290366108a299d22f02e6010c1478fd71e2a0aa4203840908aa3f040ca833b0c96293433c86f50a66007a3fcc7f91f960c6c979d2f30dc61b9438a8ffb07ce3f9424483bf00320bda979c25d001a003c97983bf0dde0bda979c25d007e05ec2448495041d26b601f8f9f001a0a3c7eb830d1fca22de24488b68ff34bcc1f792f926023fec1f08fdf05863fdc16d828f05521dc438893011ff61be41478fd704ba003c01f8047077a3e7c7f887e525ea190c4738877135a20bc3fc53018e2a1fbc12e800f07794be616d827f051e4be47ef82a905861dc47fb82fb051e3f5c196832f1fca3e7c97a88e710ee23f43e384ed07154bfe27684aaa5e70b6c13f828f1fae4bcc97c8fdf25fb0aa41618fc10ee23fdc390826511be21ec47492fba5ea0cbc7cf52f987b24bde1968fe4a5e74bdc7ef83d907c23f949798ffaa5ef0b6c13f828f1fae0aa41618fc10ee23fdc390826511be21ec47492f51f3e00fc96552f581560c0417152f384fe0a3c7eb87150fde09740078011007e4af47cf848301560c047f6833505c623a443d88df25e63f041548fdf09c6348a979c2650e321c8c37a92bb8eee3fe2147c32325763f7c9678fad051e0f641f092f19fca4bbe42b8ffaa5db237c975c9cb11d10a3e14782a725d30c8c95c47fd920621dc4578186851f0a3c7fd87fd25b90eae0b783aaa54b0d1c9528fca8ffb0c8c3fe8fcb25ca0c8c1478ffb25cf1c54006825ca5cb1dec17a52a586aa0d4c95247fd86464aec7ef87fd1fda13747e0828f1ff61c5411e834708da4b6c971c0ab060e4b8625382e3120a24823fec28f1ff61ff496ec8571fc91ff63fe83231e2a4b747e5877b25bf0bcc17a849324fd4b761478ffb0e2a0c8c18392db9f3e)) (q (ReplayFast.packedGroup 6 0x3ea437783370a9d0fe6374873105f23fe419c8fca86773f5c7e083f9067a1dc419f833b1f523fe47f680bb10731dfc24782f887f33f5c0b58fb704760fe44e488d110f63f9441c9331264e092a99cc17302d63edc11d922f077e0fbc234848904c63f2c46f92eb05c54cc60b58fb70e024bba41cc16b1f6e0bec18582fd10723e7a997c16b1f6e4c9e017931b80563eb41068f9e90f705ac7db849d061211e47fd87ef10f605ac7db823b1e2a1c343fe824704964a2c38186fd245e3fc47fb840909ea0114326926b0a391ff6386816b1f6e0084019802f00563fc47d68f9f09ea19343fe447984761c041f2824887f33f047eb84791252239c46e816b1f6e08ec1f783f90806098c36c87231fda000c0298ff91f5222dc1738fcb0efe02ec17c846909123f9426f84ce916f05ac7db82fb06160c2417e8f9f1fca20e67e580b5116d11e67e08fd702d63edc23c83b9077a1fbc7fd883902d63edc3808469047615747e5848f09123fb47f284df07ca1b54124455d91ce237417282e30db2000c133447991ce3f5c0b58fb70476003c00e816902ee05cc7d6802f08f215741dd86e50fde3fec38083e9049a235c4d088b502d63edc1f4802f1e2a061c3208643120f3fc443fc7f90a3d15760b58fb70aba20e618482fd25611576234816b1f6e3eb4017823b05ca3f2c24784891fda3f9494584df0daa091a23cc16b1f6e05cc7d6802f11ce23747e08fd704761b4c36c82670006014c7d4847908d215747e5848f09123fb47f2928b0612137c12686d591aa26dc49284a68abb08ec17e82e288f305ac7db81731f5a05d400c83bb0dca1bac3f887ef1ff60fa423c82d319b5153e17c8fca88f305ac7db83e90ee63c5417c8fcb0eea3fe43e787b50b8e19e4422876724d61a4c7f886431b510fe60b58fb704760fbc2028fc1050209921d6c0ab02d63edc0158fed047623441d682e705c61b4c234846d08f248b47f28fdb04fe0c9c7eb829705260a047fb8fdf1f821cac202827b076300541dc43ad91a205ac7db802b1fda08ec78a88eb10fe241c1d88fc11072093c12386d50dee1c0437e870304fe0a041418ffb1fee3fc47eb8fdf10821f74193876f0ed23f942a7855d0dd61c9c236867910f63f6c1fc83ac90f7101c0ba83bc907323ac43f890707623f04474887b11be23440b58fb7005620e47f653158e12117c23384070812075c97bd26b0cf21ca43b6483982d63edc11d88391ff64bdc91686d104ca0fbc1fc8fdb0fde48bc1dd84b325154bde386816b1f6e3c5413f828105060a1c7eb8fdf1fee1f7419388411fca4a2c3b4876f07961bac39487271fb648bc406840710ef1a4c33c483982d63edc38083e5245a3f9414083271fad0ec6468816b1f6e00ac7f68f1510ee3fdc39583b11fb6105c97b922d04fe20e498a8ffb07be0fa47ef8fad080a09ec917806300ca1fc433c884508bd4c5613f87ef0f261c143b4876b107e15a427b924090731cac0b58fb710723fec1ef8fdf080a09da97dc7cf0ed54bde0b58fb70e021c0c7fd8ff110731fbc27a9240882f1cac0b58fb704763c5412782470dee1c04381827f1ff63fc43f784f50dea1e143b4876b107249ac20b806304f50ec643b8ff70e5623440b58fb7005608ec23c92f1049e091c36a86f70e021c0c13f83ad07623fec7f883ef07e205bc13d8fdf1f5a002c42092690f2a1da2978c16b1f6e0f2c1e992f090ef23440b58fb7005608ec37e922d049e0a5c14d8fd71fbe0c9c14742ef808a49a2147c16b1f6e3f9494583cb07ca3f6c7fd840504a71fbc917416b851e3f5c0b5827f05de3c5c7e5823f265e0aa41568fdf1fee4cec12992f71fca13a498a8fed08da4bec47388e910ee21ec47e838b07121ef47fc8731065e3e7c0938fa900be09f41f79308a62b0a3c7eb816b265e0aa47ef92f71fca13a412982ad1fee0bbc13f933104a64cec9978f171f9608fc99392fb1fb611a4982c41307720eec00a86eb04f94bde196933a84a74cec78b8fcb051e4ce49828fdb25ee094a481c8351fbd094e99e828f1e2e4ce49828fdb1f960fbc99d823f05de094c98d86dd075a240c1968877262a3f9298dd33d1e2e4cec7e5823f05de094c196832f1fca3e7c055931b05d14cf61478fd702d64cbc15484ef1fbd2126424866910a14cc6473887711fa4cc299dc16b265e0aa47ef828f1fae13bc99d49c5882627124ccc901136e266299cd32f1e2e3f2c14793391fad07de0fc81f7003d4cee17782531a6d4ce619c83371ff24cde7d493358e624cce02f827ca6631f1c1c5532f9e2e0a3c3b882ef04a634741968fe51e2e0a3c3b882531fae13b46d0532d847e2374473826700060b9a995c7c1071522664e58898a64f3c5c7e5823f25f64bde23792f6a637239c43b93159242129a43ac87500114b6e1a1838a9e2f0c6c789d2e5136b0c6c98a487990f200224d6c7ef1ff525f6113811685df1c4417d828f1fae0bbc7f2830d25b50bbe17d82ef004209724a0c533071d0bbe17788c384163e7a3ffc4f50ffb16a428f450989e61bfc321850885df0bec9198fad25de0bec1478fd706023f2c3bd82ef04b91fe62ce86ba85df0a3c7eb83011f960bec129800d008e26b417b8ff11fb611a432182410fd605bc3fe83b082d74c5c98d8fe50ff23fec17786d7001e008401f8f9f008e3fc4021816b1f59) (q (ReplayFast.packedGroup 6 0x1dec78a84de935b00ac964464b901a1da43b7864b0e5215a2100c7070401251600589078446045a43dc90511a100860c181ef004105a63f783bc804305a40c1833b02d63edc78a80210b0e1fe428f8ff11f3e1c0c019885f10fe21ea44bc97f128921fe0b58fb7060a0c3c958487b88d205ac7db823b01a6226c44b89b713922354473824b049e09fc48383bd1fca1bac24484831f963fb4171834704ee3f0242fc0a701563f2c18b92e4804305a40c18469067605ac7db823b00420bec193831706523f947e58f9f005602ac42f887b05d21b4c36e87751ff221fc7fb828f11aa26dc49284ad120f05ac7db83e5135a0ef243fc16b1f6e00ac19d82c90e0a1c941d08769024620ac42080cd1ff6226c1f289b713621fea43dc16b1f6e00ac47589b711aa26c41478ff706760b240b4816b077a11743f781d11ff64a2c43d485f862e3f2c1948f9f015605ac7db802b064e0bec11d87dd0fa63fdc7fc828f0eea4c3c46840219e2a00842c1c77b09bf49fc17a431584e62342010c18302d63edc7e58021060612d47f2402189be00840058fcb030611a419d816b1f6e08ec2c1831510be3f0443f88d113920e741cf827f0aba0d240a78fa890ff05a41478ff70e0a1e7437783bc90bf0abc1ce431582d63edc11d87dd0fa63fdc7fc828f0eea23444e488e705ca0d2c18a458382d2060c2c1833a89bf05a40c1833b09be160e24183bd0dca1bbc3f8879d0fa6217a147c16b1f6e1bf411d828e89bf0cec0c18fcb10fe11a497b8f9f09be21fc19d92f702d20e7c0a780c30b06241c3ce52f79e2a02ca43fcfcb06764bdc43f8f9ea5ef22cc0c1846906763c5426f92f7261a1e7297bc169120f1b941de44df815605ac7db802b1fca0c0c11d87dd0fa61e343c18ff71ff2137c3ba82e911d626dc46a828f849e092c147859e916712d40c14169830605ac7db8019001e05dc0b488b31fca1224246c48d1f9522ce17d833b02d63edc78a830f1f3e147c43fc15b01e1147e2d086ba89bf05ac7db8f150e061bf47f88ff70ff21f743ce416982d63edc0b98fad005e060c0bb8169003a003c234823b1e2a137c7f2928b0a3e3fec38684ad124a26dc46a88b3049e061c3818641120d147e0b58fb7005e08ec380824f11ae268445a851f030d15c646a89b7124a12b226fc16b1f6e05cc7d68183002a0cec24484831f963fb426f857107d24bba2cfc2871f8115c61938d1c8a3f3c5432086431fe21c3c43f44df868e0c567e082af04e9080616488410ae1060e18a816b1f6e08ec0c183ef080610147f68fc10402137c28f8ff70dfa1c84143824b11a2272446e826904ca014c1a383551f523f2c9718ff88a3f060c204840706763c54164851f1ff61fbc95e88410e0e05cc2b8c80d08ce1a5c97b86508a3f08040b58fb707ca0fa47f282091f59137e0b58fb7005e00ac7d68f9f02e6083495e8fe507ca3fea100c183080a3f042018fed0812101c1f78315067605ac7db823b1e2a147c1df92bd0dca1bcc7fd870109be093c1248021006600bc01582871fe23eb47cf8ff724d6080428d859f0d75137e377816b1f6e08ec46889c911ba137c7fb8721050e15c41328053068e3ea47e580bb05f1137e46b89a1136605ac7db87010fca1bac37282c909bd147e0c184051f82100c7f68409080e0fbc18a833b02d63edc11d800f003a05a40bb8173076a3eb4017851f1ff64c6c99f8641030e22d44d088d7049e091c37e933104fe3fdc10787dd26830ca40ad83a2a67f05ac7db880d1082115c7fb8287198a33ac25b84e11fc94c6e0b58fb704761b8c37b8707049e3fdc4688721050e272446e931a8a3f05ac7db802f04761c0412788d111aa235c4e489b71342237444d88b5030e19043218ff10a3e1b8c3848ff70e420a1c98dd31b04ca0d1c7e5451f82d63edc11d8f150a3e14742c3926b1fee1c84143857104ca000c95280d301de3e7a0c1c315067605ac7db823b07760ee437286f30fde003c0b481731ff63eb4380802f07d2093c46988d7139626844cb88b5030e060c3208643036e3fc4230845d0a3a20ac13f82c9055e14dc7fb8fc10e421d1a18ac16b1f6e0cec18a8fcb06063f94246c30511850c5617d8f1525660c547f2877b091a1aea18ac16b1f6e0c3c18a8f9ea67b0c3c1818f9f1f960c5605a877b062909ae1a3846d05ca0b8c36c800304d54c6e0b58fb704760be400c80bb07823ea41f7805304d10c5618a82f690f71f9437586e502d63edc38084df8fba1da441587fa88c713cc321850686773f5c0b58fb706760a047e0827f080a0a5c7fb872b04f6018c03280151e2a0ef437287f10cf22114231869f0ed90cee7eb833b267a11a4202816b1f6e21ec98d827504fa0adc3988ff71ff21bf43de933f1f9612242478fe51fda0c241a184dea67f05ac7db823b05fa0ce43ba82e511d626dc46a824b005e48bc7d6531b880a00541de487b88d2101437586ef0fde09f413b8ffb0026017c15b8fa91fee21ec7e582f50912123c17d8fe51fda0d043e384de90f705ac7db870104760cdc17e80ad05c623ac4db88d510f609241258fe507d24c6a99ec33b080a4cf437583b1876209f299ec40507754cee37486ef04fa00541e053279ff23fb4918c7752461137e43d84df11a64c4c1c543f987f2153e009801904fa1bac1e043f987f209f400a805f0782) (ReplayFast.packedGroup 6 0xfd495286d104ca3f94272891508a1099608592a500423f7c1fa84af02d63edc11d888b08f223444e488dd04d609947e587231ff21fc63bf82f283e707cc7f6810b00423f7c0b58fb704761ff4141829b12063f047fb8fcb113e3ea41a680ad0fe23f9426e888b08da2ecc171843511d2272c98447f180423f7c0b58fb705063f0414d8ff70e564ac43ee87050ed61a7442b884b0fe210641dd47fd9fda12bc0108fdf09ca33aa0f9c4af1fda1ff47f2888b03e6245c7e5927f1207042c0108fdf02d6240c7db4917911600847ef84dd021605ac7db823b1e2a11b4664828305363f047fb872b113e3ea41a680ad05c623a44e5892b122e0fbc26749179992351413d8437002a01940318d6307821a843f8867883e71ff47f2888b00423f7c7f684dd036e12bc085827f08f2234446989c91396239c48b844f03e60fbc1fa8fcb1f8211b49188d211ff20d3499b527f88f2234c4e5891703e5240e14182f31f821ba493f488b82d64cf47db47fd9fda042c0108fdf02d63edc3fe827f05363fdc3ee823107451ff60108fdf12063f0427281b7095e4a2c48c89a111ae0084257888b0d421ff41598cea8ffb05ac7db823b1fee214437e87fd0499222e25792b11fee222c70a52b18fba1c1439582b30ed14a2e0108fdf09ca114c48ac83125dd240e0db84af021600847ef816b1f6e0a0c1fa92a512061b4611d8915123227244d088dd11ae099413186d10002093293fc2f1002609e2481c4e5089d0d660b58fb704760e7c1ce814f05663ea44d68fc083e706dc2578fed021600847ef82f105e6004c0068019003602ec377877f07823ea47fc83ef03560d6422781f31a4212fc61b488b8042240a257c0211fbe05ac7db83dd07be4bfa085c32702150eb6209872b056609da085c10b062e3f2a085c10b004205ac17d8fc11fbe3edc1418fe507ae11e494888d5136e24940108fdf02d63edc1eb82fb095d042e0108fdf02d63edc7f283d705f608ec1d6810b05363fdc395889f092a3ea47f680ad069a49fa085c0211fbe05ac7db83d7021606dc17d847911a2234c4e489cb11ce245c44582eb82d63edc11d928b04ee005402f86eb0e620f047d48ff908d202b43ba835105d5241e3ba8351015a0b9a1d6cfe504fe0eb2445c0211fbe05ac7db83d707de104c22784dd1fd91026483827c8217222c7e0810b113e3fdc02f8409062e3f2c17d80211fbe05ac7db83271fca0f5c9458393120e09f41f784131fda1374924490780be4a2c20480211fbe05ac7db83d708f223444e488e70dd609bc3988ff90eea48c47f692b10032241a958c16b1f6e08ec1e0846905d2029c483528b881200847ef816b1f6e0f5c23c88d11392239c13c82750e62104c993489f8e560acc98c440980423f7c0b58fb704fe0a6c96e82788217222c7e083171f963ea4085834d06a23fb47fc84130e62125413e827f002a0eb47f2848307710eb617d80211fbe05ac7db83d708f223544db892509d612ba085c3171f9602b44458fc108120bec0108fdf02d63edc11d83271fca0f5c94583ad082611e446889c911ce227c17382e30eea11a47fc87d30e621ed413e85ad0096042c4d8c21109b511e60b58fb7047611e21d6c2fb02d63edc11d8fed08da0b8c47389c9075a26c2945c0211fbe05ac7db83271fca0f5c4458fc1062e3f2c17d823b04fe0a6c7fb872b092a3fb493fc4dd08da4b82445c3171f960bec0108fdf02d63edc141927f11163ea4056834900a621ec1ee83df07ae3eb47fd8fe50fde4ce243dc053069208ec94582670da21b64124887b13594a2e11d88dd11be27244e588d111d2092436989aca4ff05ac7db828305f608ec7f683f5064e3f941eb826b1392234423cc479048e1ff47fd488b829e088c08e823911161b3c3d79296924f2684493524984761bf441a824908a2234c4e58916881310244d8c3291f3d26b6056834905cd22ce1a587232659192e94884a8892b104c13b44178ee605ac7db823b05d211b420b8fec88131dcc18b8fcb05f600847ef816b1f6e08ec01580ab064e1ddc7f28ff907ae102446889c911ce0ba4173923108d20d2c7f68fc1082f104c99d440985f600847ef816b1f6e08ec12782470dfa0a0c7fb84171f81101e11184da8677104c1e092490dd60a3e009827c840302ec17a41838e1a2162010c8b3004210147e084031fda060c1d98409080e0fbc19d8495051e3f2c10082fb10fe3e7c26fc0b525c908060b5928b1fca11a42b8816b1f6e3eb4017928b04763c54100428f82d63edc7d6802f25163f9411d8f15060609ac4e488d10403093c14787011fee08047fd449591663f9401084051f82100c7f683ef067605ac7db823b092a0bec18b83291f963e7c1a3826b13920eb224ac8b31fca060c0b58fb71e2a137c7f884951f960c0c78a833b030622cc26f8ff1092a3f2c01084051f82100c7f68fe507de05ac7db823b04d6272446889ad13620a3c3808ff71ff60b2432549ad82d626b47db4495808a12543fc926910b126c64598fe502d63edc11d8f15049e092c14783e504fe3fdc7fd864b90824c5226fc8b31fca00842028fc108063fb40c183b307de0cec0b58fb7047613ec381803309be3f2c181864b11a22724135c8dd11ce09aa325cfe502d63edc11d824f04960a3c1f2827f1fee3fec42087dd0e0a192a26fc183092a)))) (q (q (ReplayFast.packedGroup 6 0x1cd4399867886b3209c43043418df220bc3a1433b8dd20cd602c827885d700849788fda85cb1c143b4410b8e0a1e72010c0211fbe05ac7db810b1fae0a4c17582cf066a1dc417284af19b50cd619a83591f510cd61758fc105ca12bc20c83ad11a2272446e80211fbe05ac7db810b1fae0a4c11d833d10f6014c7e582670e463fe492980b51f3e13bc1a042eb85ca12bc20c83ad11ae26844d988d11392239c0858fd700423f7c0b58fb704760bac7f6841307f24cec2a7833b05f23ea47e580ad120e0b9c7fc86d30dba1cc413e801507821fbc9908ffa85d70b942578419075a234c4e588ff00423f7c0b58fb702163f5c14984e3066a0fbc1fc838905d63e7c0938fa90677017c1d882d904e90bae26f833b1f96042c7eb82e5066a0fbc1fc84af08320eb446889c911ce00840b58fb7047611b417582e305b202b41d88fa88833042c45b8fd686830b9425780211fbe05ac7db810b1fae0a4c1a044098ef602d418f82f6866b10240858fd706763f2c19a80211fbe138c0b58fb705fa0a4c17284af075a234c4e588ff071223444e48929099e134423682111fca11e402f841888f3048c0858fd7022e10667d481271185102617284b90832153a19dc0211fbe042c7eb84e305ca12bc0b58fb705260cec1ac8fa9081202d47cf83418616049c1d68341071110261728fbe86b30b9493b4341a626234a19dc2e502163f5c1a1834125e50b960108fdf02d63edc0858fd708d20cec7f684e305ca3f2c2448fe507ae0c2436a835887631cac99942e580423f7c0858fd706763fb4271846902d63edc149823b05fa0cd417284b51fca0d6446888d31392272c47389290aba23fc1718fc10712029c056873102463ea402f827d022e0fbc10884d285cb0cec7f6810b1fae0cd40b58fb705fa00847ef84e308d20a4c11d8ff90eea0b9447489cb11fe4caa1d6c0211fbe05ac7db810b1fae0a4c368435980423f7c0b58fb702163f5c14983d708f10cee234848f090600847ef816b1f6e3f941eb810b1fae3f2c17e84e905261b5423c41f3906a1d0a085c0211fbe05ac7db81f302160f5c25784831fc9042e0b58fb708123e7c01587fd03e6008411d810b08d2120c43f824711aa26dc492864b1fc9042e1ac8fe511161ff423c88d11392234c4e5899711ba0cec7e583ad1ff212343eb816b1f6e0ec47e0887b1f52042c968448d87620d647f2888b0ffa0084948810b02d60b5466543b186b23f9444587fd08f223444e488d31396265c46e833b1f960eb47fc81f308260ec21d6c1f311ce1ff40108fdf02d63edc11d87751166241c7e08fa908260eb402f827d1fee1c6437e88350f721d0a19dc7fd03e6042c0b58fb704760bc4179801901761bbc3bf83c106763ea47fc83ef1f820d5c029826286b305ac7db84091f3e00ac3fe80211fbe08ec1ac817306320efc7fd87e50e02093446b89a12645105e05f86ba86b33eb40b58fb708123e7c01587fd021600847ef823b04d6215c7e58ffb060a20c412388d111a6235446b89c9139626dc4d088e7132e226c4d9816b1f6e10247cf810b03e609ac7e5830510be1c0401587fd00421fec40086dd0db6190c7f8870f082e0e7c1ce835902460b5406884132676161c3ce44178f6e1f743a18ff688131234204888b09bd1026085848d082e3f2c20484df84163f9220bc0b505e110263fe848d095e11e446889c903e6105c0a284df1ff21dd44598fc10826017c20444df828a042c3e9839e89231c9416a44178ffa1234257847911a2272447381f3021605ac7db823b1f5202b443d8fc10826105c4838ff90e621f4c13e87b5002a01941e085cb0dca16843ce43b18e620ec2246c1f3091e3f2c0b58fb709063f94181846900423f7c1eb87fd08f223444e488e70922042c11d8f150a3e123417180a7015a137c7d447fd83e600847ef816b1f6e0a0c14d8fc1075a3fda246cf1503e6124428f848f1f96120c085848d002602c47d4835106923fe47e084e58e62104c13e448d89be3ea41a892bb0919137e0a2894501e112361a88ff90fa60fd60c1879c83e707cc1fa887f1f3e05ac7db820b1fca0c0c7e581f307ea21fc7cf810b09bd11463958276885f1a7433c43f582160fd422880211fbe05ac7db848d1a6e34cc2178cc488a30fd47f6810b00423f7c0b58fb709ca332c14184191f810fd60f984691fda042c0108fdf02d63edc11d8f1504fe0fd47e584511f824a942ae89c911a21b441ee83df07ae3eb47fd8fe5265e122c12587031fe201143fc92688da305ac7db823b08f2091c9978fe488a309fc1598450891b0f741ef8fad04a63fea228c16b1f6e3fdc37e83f51f9607cc085845108331064430445188d23fb40108fdf02d63edc11d845104fa1cc47fc8775069e0b946918d1f11d610a44db88d5049111467f680211fbe017c0318fa9069a348c68f84dd09863f9461b848b04510fd60f98fed021600847ef816b1f6e12247f283d709ba34da132c7310efe4b1413e41f39fda07cc1fa8fe5095e09fc445847911a2272447380211fbe13740b5826505aa3fdc0858fb704d63f2c23692311a423fe41a687311f52017c13e83ef24910fd61fa84af03e63fb41328ff70042042c7ef827f02d63edc69a84e52492131c68e43f582d63edc085848d04d71dec179426584fe12bc08580211fbe05ac7db82b31f82) (q (ReplayFast.packedGroup 6 0x35b29d3c6190ad1332e290895e87d735c41f58cce921b067420046538c72202c66544e3904a138a1f5d3a71ad6029469b8639089a1a2451c93af10ba218c40788270972351c0ce93b1093a12d46ab923d074e24344e78209121226ec45c8653038a1fd41f5829d106d4ec642c880b27494ebe31c8a392756194c9d6c20910b14eae405880511a94e9e9d380a4a75309848bc536583024d929d3c6bd2737113469b81810fee1b449cd81991a8e4dc461f53a58f064c829d1cccf1ae1035e06b801ea74314a433c539f8bca35a29cec3e107d245222aac5550cf14e6e21a819d0da14e660ce8d468da7148c2c885470da625529cbc847272b1ce43e653938d8e066410a539190de2f029c7d29d03894e364e0894ca7171f3c42453898dea134440c8846919b1e34968487f919a21fc278538786da28863628a20a70b4dc46245383925e13c2510c10714414e062ea8d82a6ff207c22c884ea6fb30cc6b5537b820e348a9bcc7af26ef21744319375904e136a9b9c74100ee13f42a5537189b20d629b7c0c50b294db63d7811125c3217433992e0a6d74cfc4a4536981ca007a9b3c6370c8d14463278cd90a221e729b2c7f70da14d8e3bb93209443288427853618a4615229afd33f11454d0e2e986c72626183c30d935f1aca35a46b3894901fe148c2ba89cf26854d7e989860f1aca33546b4535d81fe35a29adc69518654d6640f845910954d5e40d884aa6ab13f42a25353947e237291ac6c7120648d29a8cd6709fa35aa440c00912fe22029a7c7050de94d360cc81c0998f18e4663534b8f22359a9a4c6870d96175c6b493478a5249fa4b6d275117d24ee4c5896c915b24ec4565345a53a229a9a1c95b0b654cfe4e7895aa67b0e0c1c08b0e838f02940518fcf00e601dc5db41bd838e196c0de533990962124337881d10321c1435d87790de94cde40d88dd24af211c3f984de9ff74a744994c338c7230ca66cc6391ff511b631c846c99ab1d0434580770a4617842a44ccf90d235ba4d3c9a9134d333633586771095332e288864e99932bb44254c339012194a5cfc38306da34ba576c78d0f064a424afc0690add245e305925691f326a447c40a599aa029466c8ccb122e33241178235046630cc5768b9f03321dc446288cb139e26a445c895f083201d46668699199d245e0c78916a66715e435d53318ae61aea076c0ed041d4cbe0cc86d0a65b170408e4cd59996029466c886d19a94b0631c92c0a657243c48ec9cd12394c9e31b84fd0c894c8e4e7890c92e3273c4b88662a643208441286f4a63721643bb870d0f394c5633b886099af12d424b4cc78d2e194a48bccc7014a3364665886b10da335c66a8235046608bc5768b9f1866130c9898ccd00ea245c92853138c424c3e34c86ce927324ec49c53099352257a97fc0750389333e36380a519b221ac6678cd6a5f715e42e4523d902210b491e52f7830206fa979c63d0d754bc6395876aa5df02cc00f52e18c26173a96ec61b0d9d1d563aa92d18f061bd2964c65f037d4b1603a81bea5771a142fb86ca919f24ec467491193822442952c985253b270445e5291903a206437a4cd1896a2162667c6cf0ba6189c30d860f0c422bb46678cd1199a15d407f85230b6502960528ccaa51715e493fc7af0b9122ce36181e50d9626044e78199099622ca45bc8b7118949a634486c303ca336c10a47f38c7a1fca924c35123b148c631c86529ff7142c3274ff981d2330e30385790b55288649b84cf042d230e31c864e814b029440d88c31442330c423884b10c2217439287770e0a1bd431e87f3080608c422e49899316262278ac7cf10b9334e3bb87cf021533160b983b89987230c3508b9f0d2a334c33d8859096a3324662843d0302330c61981990ee2336e92681c0998708b4052494b83321dc2052caed1036252c4e7895b19b6330c42e881b11861e7c3d78cd10d8a040478a88470ebe33342f080a49e2b1b1434d869d19aa33342fb80a58a4616da051c0a30016029266dccd71036230c4378cd50d36217442387250eee1c143da925b0ed5252e40d8aed1296230c497898119b6212c213929d118625142784cdb8d421a5434d869d173e334c66a8ccd0d861af42fb848889bf1d5426f49b38e4a1c1497d494b86e6330a4a2c49d10b1245e07e8cc29187245c5cf823311863352495c739084e213a494c0750a8d245e4618cd50d3606dc665881b0fea2884404880711ba334c662886110ba1b3c3bb879d0972180c2688cd10e4a1b14427885f08ba136461949158c6e241e0c0864891bb206c401880711b9240e25c88e990362182461c8c31995239e3bb84d091bb217446ac7ab0f5a1bd2461c81b144221743bb84d10f5a21bc66b48b7939e2602459c8c50429217e21e885e8da31a0c31b86d09117262443fc98b126d217e31b8683033206040e088b91176273c4e688c512d2085435386488ffb1a743af884e831f13541ac418b831e062c00f47e58a5215ba3b8c6c7097e079410a46dd8a961b564b486d3939a252a368c6490382192e4b489cd117515764b489cd118d138e392885c89bf206c3a686f50f562172269c0ff0279134640188070de9133e4c588cc895f23144e7892e891b1a5442544898d121b2a125c033049511e6349865088db142c328441988961a3c0e243f980fa23744e4888c875b) (ReplayFast.packedGroup 6 0x359c27f83f7173e35921fbd33f254e18dc5da81990d8e20ac09181c704fe28dc51a85370c4a183434e87650ada35bc6b485210aea26b44b885b1009a040c4e593670c92070428085030fce0fda27fcd6b176a13ec4e74071976a1af44628985253a260c3a58981267e4a9c31b868903321b1c4158a37146a1864303861f1aca35a46b7806d00e2148c4d68971020627349b38649038213fc3f383f70b621abc481821487ef1e8c3d086df102e25cc1fb888103c64e4a082c105186633627dbc5ab031a15f400f4f0f8af235a266ccbb5046a35b4344822d187e06646b58cd58d7a23144c2929d279206fa082c2351ada08b461f81051867202429cd3ad26b504165da86891ad61af4462898113064a9c99f874b020a359429c8d67173f13f44e7d3c926cd14e65da81051aca06644e6936709f614e47fc8d6926f626b24e6d3c9176904160348bb50332048c0e3827f146e28d429b869d0eca4f042b7856b1ad2148427d89ad26ce040c08289cb804a05fc03e8879111d272629485669383172c6b449bf80b619e24dcc70d0e1e211c3398566835f06bc00f49b78b1e16c499f8952935b1b149e145118c7214424d4d36d26f1268e05b9278910b1a3444246478cfe191a459c6891165217e363885e87db10a41f649a187ce4e724cfc60b268d26761bc933c93271b0c95d499186f22e7a125c7030495263e11e89ac93170a247dc43ab86e649c2120c241075525fe1489288842f1b1c10b4263847a098a1d7c241075d099e11e826685cf08fc17342e3847e0b8a174c23f05d1141627985048a0f13cc283424984760922127c23b049d16ce36285b28c9318dc32446458c6e191210dc6c70435084e363821284331b1c10c45b98d8a16e22dbc6c50b6d16c636285b08b6b1b142da424d84760932123c23b048d22ae4c588aa801326dc0044891936e224243cc9cb10f124fe4e5893e9247272c49148d39396234a4abc9a912ad23ce4d488f2915326a4454487d938221f24bdc9c1137d256e4e6895a815f27340574955939a2552478c9cd11e11ace4e786b29237273c48d48f5939e23d2496c92d134525e6496899c928f24b44a3496592fe2592450c97f1141224e4bf8892902f268440b49199342246245ac9a1116925d64e4897490eb272443a49779392267a40bc9b9102d1b7e4c886de92eb263c36f497393261b7a359c9790d65256e4bd86b28cc725d4331489592ee198a43ec9730cc502be44a80ae801321f4004494f8e4209a611e8268929b068c10ac6c70429231634486cb8d861b2a45ec69319b12146350937e88f318e423c45098062142239ec7152529145e27a85168a3b13d428e41798c7e05e232ac6390ca9194631c86508b0b13e42c2451989ea146228dc4f50a3514d627b85348c9f05ac7db402180423f6a1f5c8210fe50a8634c9254838f02945da83eb038e35c41508235160a4c4c6b280790d1e11341178489187e22fc9a189a90d9e253c333869119aa35ac6b4928b1ace191e2f6937285432ed40e38d71014a35bc39e8235160a0e8c03983850c8e1a64367822f187e066442841c7976a029434d82350d9e2c1411785d300e630fc36381c726264b743078d651ace35a434685230aea03fc2d9895b139e252445188b90a9204f41508488838f2ed405293c5014a1a6c11a8b051ade0e145da807307461b3c1178c3f033221440518f0f1aca1cfc7ec868d0ba612240e388bd117e21044e089a9114e253c09e854b01fe13ec6b4864f0c064d42428c6c70ba649543048d671ad215d407f813d1146273c462895b043216d43aac4b90f3e218a323c0a30ede3f62244c22f27a207121f5d3b507d62ed40528647278a35b49e98bb5014a2c140398a3910a235942fb8489103e207440c8d47033a4edc35e8d6b10121d52244c8511aca1a243618c33276e122432f89851382253445e8549037a1ce44278695279235aa619ca390d7a35ac4b4c69518652146344869d0ebe213c428881f1a8e06740e288bb139a34dc4b48906a7a72ed40528b0500e635bc1d183850bf634dc40d8441038e472c7e7869d0aca213a323cd6d014a191c9e2c4411a6d191e51c93c51ade4f4c6b280790c8e35ac34a8c331012207440c87558eaa2122323d3d31aca4f2432353d394721a743af8625109e2144339881d1032159c38992d0a78b206c9e293d31aca01e42fa93b70d7a35ac34a880910954f4e34e884b1a6e1fd4404937d1ad61af436853d1833230fa9ccd39903814f3e0c78d5710c2079425c9392a76b0fac9da8d6ca79b14ac33c53cb908e1fd421386d12793060469b53c782f607049e2c199045a30fa9e1c2130d5e16ca9e0c5290c1a15ba9dfc983139a25a431b86450fea211a9dec01503294eee6a3819d276f1a2436181c5254a12229dac427176a4ed49db4c338c722024619864f108e064c38493b98f22146a9dacbb5084e1a546b58d3708ba06049da46478d7a18dc34481bd117627344b4864709fa4d2a9dbcd3708ba4df49dac18f11d24dc46ab84b9187e49a60cc9268a6fb05ec0c0937ca7671a749d8c75f108d241e34487f5101235ac31b86bd120d0fae23383eaa73700d404d43eb9ada0fac334939b176a02946b28d710e8211349d1885d0f5e35a42ee87cf0fa2483a9d7c16301454e6e6b88d6d0d2635ac35e80a527362ed21f5cbb507d6))) (q (ReplayFast.packedGroup 6 0x1e841178c3f033235bc0048b0505421b3c6b28669273201d42fc88610972086446588a9027a0ddc69146638cc649d42a453a3911212229cec03701394e6607e8d22a68f152c36ac6d50c894d0e43e8fb7919225744d6495f88ae351a3d0c009160a2ed46b682390d1207a43d08d6500ea17dc4af93471ace1afc4c98985271a4a749bd8d6b1f6e4d0c9448d7126fe351c9e08055013a00dc01d820f10ae19529bdc009160a1afc4c98985253a4e344c1874b0bee2ed403a868909fa2e7c2a585470c8a35c432f883303894d1e3c8895e973f071c3b08cca92bf35b40048b050f4235942fb8bb500ea1a246b7895f1ace1afc4c98983130a1d2c9c6929d173e35ac7c093438d2a4d6c404817b118606fc27d93398cbe151a944c03501e2004c04e495f9ade35b44af8f8190d235c24afc95f1e1f30cc6b5495f9ade35b40048b050f4235942fb8bb500ea08e40f486890d7a264c4c2938d10d235c44af86651f021ce42a485231e1e1aea7c0cd6d0f4235940048b050bee35bc4348d7119974e6469b495f8f4235940048b051ada1af44c9898d115a26149c68bb500ea17dc9a1823903d21a2451c937b12be332c39c85490a42148c9368d689997002458287a1176a359403a8d6d0bee1af49d1495f81e6015409c809d018a00dc107885726711e860048239176a35b43448b05038e1e849448763268e359c2f886bf0d9626044c2933f253a4f0c6b586390d2634dc4af8ccb2776209c33c4ccb976a35c469b84450d121b0c6a38461033a20449ce8f81199625c29e1cd6d268e359c35f8bb50d12002458285f10d96260c3a587a11ae24f244e553c18362136411453bb8a524db46b481011a454d1e3c892898f424a224afc67512be4d1a9dad2650b8a16123d0c0091ada2c140e387650f4234dc6198d6b273217c49a55399976a1a2435e81030d9621244c1874b120d1e8634e81c70eca2ed46b6868900122c146b785fb0f42359c35f86cb1302260c99f895527324e8e9bd92bb9036213a3d0cd6d00122c142fd81c70eca2ed43448a390f4235ac35e81030d96260c3a592baa73b067421581c4a733002458281c700d204142b784fb0a4214a46b485750b2204942d9536d8a4214a49b6537f833a10e40e24fb7976a3edc69b537b838e2ed4213845727753ede010864f115e0f440de47a18d2a142c3d0846d0126022c1038fb6a6f3148c2d9537382d60b629b6c61f1ad14d2601d8518a68f065c0d881c50856351a9a1cb051a460e7c1d58fd6a5771a7440d884d0fea4f2432441af836606ba004c2350011273e34d86ce801300246b693471ace17a46b285d3038e025c9a187630bae35a41cc92bb1ae22ed4344856b09f64f043498d6b1ace1afc361936d139e4d242e287e2939f260c3a589cea6db059c02093518e1e4ca29a3c79126874a2495dcd6d0012071c9a18d6f0ec21e446b385e90bae359495d8d68a68717d42f18d651ad24cf604b869d0eca4f0295dc0970d3a4f0294ac4fd26ce163c945c95712d549e691e8d56a4e321742dd86ba9f7320242d188c299af030c00f4cd58e722132667c7130a3522be01083c50c9d1f9e3d285b68c3f15d42d9453b8d5e16ca0d6c1ad02f105f693287b4820734dc5da86890d7a060436592a50fcd01c695a824680db1c2428d40518d221b3a004cbb500e235c4347822d046a30fc6b6819900a201b44c2929d001214ec0e24009976a01c46b8853b176a01c46b882351ada0144036822d187e002469b406d918a1afc4348d670c3e35ba004c1990d1e048c51b8a351302260c4c292a7267e255494e81c1004a05f44348d6f0c4a184c30f8d651ad2359c03685230aea1afc4d681030012226c0668594912321d44574051976a01c46b880510a762ed41168c3f033208d46b680711ae2333c9db4051976a01c46b880510a77111469b405199ae335411a8d6d176a01c46b8927124f21fd47c08bb5045a30fc0cc86c7046a01c46b8868f0246071c13f8a39130226144bd929d0382009494487b70732472c1c88901112201444078fb880a320dc4b880510a7601f2944d3a31ad949c65da822d187e066411a8d6d00e235c43479271253a261493ccccf118949c69088d37278e070432a83e91162453266bcbb5045a30fc0cc82351ada01c46b8868f084e49c40e28cd7038149c65da819911724a749538985118a1a9c23082151fb712e41ac4cd799aa08d46b680711ae205ec2308ccf24f21fd45da80691fb6109c1168c3f046a35b40388d710d1e071c51c86cb130a25ec9c688691ade335c93886510cd23ee2938cd6509f649c439c88370cba151293cc2351ada01c46b892310cd249e4667c6bf1ace1e446675279976a08b461f82351ada01c46b8868f0d96260495393cea4e30e643c892d305a5335e5da84050816348c4598d5703de335a92ac7af10b93f6e11a8d6d00e235c451c86932462118441388691ade3ee69d5885c99b315d42d84cd5976a08d46b680711ae21a3c6b586bd0d96260c3a58817139719244b9c7f71a6d205e4e68d6a8fcf071c5da842708ae4e623d1c673109d1e8628581048dbf06fc281c64b26cd1406474884b043e199427fc59b0d7504163b2856a80e32ed41168235187e35b40cc8689020a058c6198d6b00e233521fbc809118501c65da86891ad61af44628981130626143a5929d00e2) (q (ReplayFast.packedGroup 6 0x3322323c4fd0012191c03b8d710a9648d439c88511a8d4e66389851c99b3148c66c537b8d421d8422d884ea6e7043c00f52d18e1e14724d6c52313594b2629e87390a824dca908c8b70d9535a64d387cc9a6f206c42e49c18eb61bd2483c7f519a102de350845b03bd024638b9328811327346b68d6b120e28e400480910112497c04c80a5012a2c1403486bd0cfa08ac0e781d9187e4b446b887911ace17c43658981131a4a9c99f88ad259202dc3058d690aea03fc2d981390cbe0314109820f03ca12d46ab40b7816e083c69b87f70886215c90840b7960a03140788139016e02c44e052d194721d7c42487fd1006201c40e92d0a6db4c244c3534ba69619229aed36726971d2c4c186caa687197c2d94ccb8bae3362483c0090d3e35ac35e867d147208ac1188c3f160a1e446b385f10d96260c3a5890702f607443248d370fea1fdc6648d70920f17c433e86bd0d96260499f898312aa4a9c483860b1ad215d407f85b30cbe084c0f081e51aae12d49b7820e920f17c433e86bd0d96260499f92c91306002434f8569199613ec4838d70938303fc4e04ccb80121a7c35e867d0ebe332c2b786cb0a524e7a964c52926ba4db293cc4fb0ad9332e004869f0ebe15bc2b5867309f64efa5cfc4c903ca25324e6cd6d1ade35ac7c08d6d1ade273458285fb0cfa1af43658981254e00241158c3f27322e7a5dac6af04252e7e47484b9042e08640f281a31aae063c6a34aed8a5218ba51bc705146b1ddc3ce49cd846200224e5c761109125ce4b98d708dbb13f436086dd26cd25a6101885892bf1fe466549518fea192243cc0410a3506fe0cc80ff037e1b7e94e8fb688f702c407841c78a4603fc7db938d0a9102be2a585490c864b22004cbb508f635943468009160a01d405786df0ba6071c6b888791ada183c1178d69187e34dc29180ff033211144a4d38f1f6d21e623d8d65015e0024582887913261afc9a54879838e35c400486c9047207a443c8d6b176a11ec6b2868d160a01d405786df0ba628e44c2938d253a4dfc6a393c1044634dc22281bd038a05ec32f854709f6194432a86692756219243ccbb508f635943468009160a01d405786df0ba621e46b6861b0c1e08bc6b38d69187e13f429180ff0332151c9c68fb690f311ec6b280af26f64d2a0e3c47b015e28e40e38d6b15da25a20e3c0af0dbe174c5cf8d6d0c36071c3608d668a7313ec0bd86508913197c0e241c7815e071c3b08637176a11ec6b2868d0dbe174c0048b050d9a183c117895f1ad230fc40786c50a4603fc0cc934288f702bc36f85d300122ed4310860b0c2e35b411c8d691ace1a240f485750d7e1b2c4c0898526464cfc94e847b1ae212246b58d37088a14e40bd81c10cbe06742d98d4701e64f0229cc693147248c49d5937110c6351c25c84d7033a49e2244c47b1ae202bc36f86211ada2ed434485d30c2e359c35f86cb13061d2c4e689ca88f702bc36f86210a7235b2081c82709b2219a057c103045e02bc6b58639176a25446b8868f1292359c36f81030d9a35bc2e98009160a30fc0cc93c51aae34dc0f2844508f635a43048d6500ea122445c92a72732084a292c82710b911ee0cc868f0aea03fc10988c9119625ec94e9309038216d42d9817b0cba48c43fa87b9106d02be081822f1292359c3608bb512a235c434786df020635bc2e98009160a4f3c61f86df12924f243378009278a355c0f28bb503321b1c4078d670d8218dc4a88d710d1e35bc2e98b05038e09fc51b8a350aea03fc10988c71192232c4ad929d122221f498485250a4e16d43cf87a5104e218c6a384b908724dfc20083ff038201bc133816f08f6237c43c80c7015d4f26081822f1292359c3608bb512a235c434786df020635bc2e98009160a30fc0cc93c9279f35a43048d6500ea13f439d8973268d4f266b3937d8aea3c3e07f93c292a3040c117895099971d943ad851a92bf071c5da8ccb109e06744af49519e1e30fc4a48d6702061b049be8d6509fa206c4a853c583de12d49e24951976a002458280750d0630fc0cc86df0d9a174c66587390a964d1c4a887f51112212c2138488a6fb25246b386c1176a066436f81030d9a071c3b2881b1995252636f81031ade174c0048b05176a18543018d651ad201d4346852326fa35c439d854912924a9c99f93c9045e30fa9bec103045e1b7c08186151aca180c6b48523176a1a340048b0500ea1b342e98c3f033203fc7db929d037e4df469b53cb80aa02729e4c199135b03fc4d653c789ae2182938c1ef24e14f0e430885d09721e7c10c85b51f734c244654ccb976a4f2c427481783021b42081cd6f0dbe00246b6823903d24f0c31886330af2332c6b888870dbe040c7dc8d6a82072ed434486df0ba61af408186cb13061d2c40b884b0cde1aea9e2c8590d761c343bc879ca78735b46b785391f01332e4348d6c8a731b7c2e981c70eca332c42481030a7235aa665c6df0ba620246658d6a9a47169c07849078e9625cc3224817920e34da3d0c7a30ad91b7e3d08d2300a235ac9e18d670d824c4c6b284fd00122ed45828075139e35c4347822f187e066440b86dea7871e4469153a38c9606f2691cd6f176a1e844e78d710d1e00245828d231ace17cc02886cf1ad61a643608d6500ea1cec27e93470a9620c49d18950a77702cc0784d23976a) (ReplayFast.packedGroup 6 0x53de3ee83a28acb159404f54f5992613f464654f38e6209daa78cdcd01fe2c5aa77c72b29cd09d602c8274a9db1cac13c54eb824a013403d54e9862a53523f5c7010fd61feaa72d4e511b1539e13c80170de9539644e80cca9c7013ca6854e18e6209e2a6fc04f04d153762d3942ca9b7056431754d98eea0b9aa1ec6fd0f7a1c6ca1e8248a9af1ef438d8744a9ab014c1ab94d0a9a7256c4c154d18e46099aa67c0b1023134462f285fb1a2153364c093df8cfa4f7aa65c97911c953262eb8af4a98f02b419b92eba5d60e22a62c7312631530e0158246a9831a8442743fd87b20f748ad43fb87fa19841fd54bf8d3a1a8405054bd805a141495f80cea9771dec18b8200a9731c6ca5c54b3815652caa5cc6fd287a52d2a5bc7770e621f442e087b4a96b00ac91654b38eea0ce41c692eba5d60b9aa58c0530e4214ce19e838d0a66099a87cd4b121f20f8c89f54b1879a0f2c86754af8a4617742d954ad8f4a178c2da54ab8cee21744308731083609f2a54d4a9220a45341e891eca947528c76885dd1dd152a6a5490ff07ba4512a54c3c5078e4352a52c5ef2949529e2ec85df1d9d52962f185f51d95528e2eb85e91dad0fde34a83f68abf157c384803b0a394d0e2ed93429ad719fc6b554a18e0a1c3442348b78cae197c36588b70429527e077820ea93b1dec388831b0f39526e0aa81630b5552660c88650a24314dc3b34fbb8a7a3b427d7cfbb052e0a2c1518fae9f77448414e82871f7544868908fb2a0b344f41879058a92f525c8ab906f0616475aa4bd49720ae0c248155497861e0c3489d54958ce619a43068566a927524c8aa830520d9524e1838303205152468d79043061e44a2a47c28704915236143828b2269522e3e782e4a913087405c8116a90f005c990548583f61aeaa41c7c50e894d2e33e934aa90320d482f547f915a26329fcc67d27f151f630186cea8f700fc12a54799a860e9c6b154778eee1c44a34d46904b951d617e8301227e501482d54739b560b7470154718f1a2352890c29122310d961b29120a47b0af412a490f83ca48f4264890ea8df21a4701546da8da51bc8a383e1219951be1ef83dd220151b68f890f907d244fa80fd46d203e0bf4825546d860a0c04898546ba076462c1859122a8d30044990490f921e247423e54678ace0b342b454658b6a518e35286caa8c3202c38788c2a8bf2734430545d8d5221f2a2dc0430ca9516602180470ca1515e37686f10f69515637187b4a8a707bc10754519a8e2162a27c861289b218c3d59320a81350244c1544991964c2446486c72891512e347873b00ea07144b6854aa89303fc291887d0d5216caa23c68f038151162c0801ea887389c236c69308d9510601e80410ca150fe058811aa87b1d14a1dc97911b550e6298810f0b9550de377880ca03b025c80e5405807e501206bc0e101ad07c60448504835b07c40d6543587761fbc42c54338992068c91e81e51226133c10d54318e8a01f4a17c893133550b62e0862ea85715d42da541da47a50745cf5429a6422182a13d2770661198e36285230cc550960348568a47b068c91e54238dde1e72a10c1eb0b0a1aeaa0fc1eb077150762678912a837041c9f3d3e70435506608390a29ad71b0427e8d6aa47b132491e41bf8a4606fa8ccd059060a466244dd2b5113540763b186250ad5406e80d9419203a463c1879038a8330bf41858309207d408e3c9878d04b940761818305209d406e80d9135203a0c1c890501ba046406c1869126a0470c0417f9022a0930bf41859048a82f1bac40653bd80164ef2a0acdad1c0a0b746a05413801a00640ca532f8d7a4cba66dc19919b64e4aa08c04526514a563608575252906fe03a81bea81f068c0ce8b9c8ac31b0432445518ac2154433c47278e521c9c33c540d8d7a192236ec5eb0db9502e38a880ca81325542ca528b8d82165494586488c0318042d554078f221e4c07854058e220cbc12e5403833a48f2a00c19d03814ffe27e9366a7fb126c9fdc31f25c94bae97588fe8a271864074816688f3144c0c98478a7f322dc9ef53f78bae4fd62ba810727854fce34e875f0acd4fc6006809ca7df19fc94a53ed86ee04f29f5c5c10c614fa63ef86cea7cf3ee42db53e58f22360a9f1c05927354f866bd87af1ae94f7e35e86caa7bb48445cf53db86ee03f409e53d98cee08a29ebc7250e0e1bd29eac4cd27a703f410c53d183ca4f3e26582168ea71d4c3ae86f4a6c71c34430936310c54f2638693c18eee1bd29dfc00d01be4b0a955c87525552ed607f8bb50b694e963b2884ea73f1abc2ca534381fe04e291ac0ff0425251e4a38bbd0d1236424a3c6830cfa2efa044c94711b50026004823301113e063d987b10de935c6387851a9acf2174430879f0972359c2db4d6f8a6a19e26b6c0ff26f135ae322928b0b2d16463608591251619126b3c963119e085a6b2d3430425355e9538216960b1c4c28b4a3993021b2a044c00901122c1434b8a39032248c46a3d3ab1993273442e4b05801202240c88b04987f14a42e44b05811235bc6b6935b1f01021e04381a9016d27363c693a492e715d4359464780821462044cd6b011235946b689cd0f22359c27e86bd0cfa17a436589830e9619143fa8985271a26049538009147208ac1188cd1187e2c146ab81e50c8e02944b986a108b6))))) (q (q (q (ReplayFast.packedGroup 6 0x35b62f685751ad9580e668870d0f3a4f143bb96018cde2172affd413041d57f637087b4abf71a6429486090ad157e62f6813eabef04ec4acc8ad12b157d622284391be957ce451813ca883228c09d4ccf8d22510466755f181fa22a49f645958be6032c2ca55efa55204eaaf6c7af0c1e57ae94b86ceabd3256c46355e7812e4a021fcc97f009e0fe2af2d5e506ea0df469655e59bde0d9c6cb55e399ca0d9c05255d9abb2007aaf0c6b9041d577e917849a9a8f351c66855dd9102238aaedc4a51ed157660d7826d010a043c2988066abaf1764083821b1f7255c2aeac859100a4902ae9d2530b2e07b435d55d1812e15baae7d30912d5573626284bf1b85572e90383e322a143e687c914923d20f4488155c98dce1bb43b347278e4e1d9aae3c2cf07620b62ae2c0b12b87015408b4077974a01dc56655c18ab61564adfc2d90123011c04855bd8a32145c969803b0e120b62addc7d110b956e6387851685cb138c17255b7a68a04f2adac04304b556ce386952cab630ffc1d2849aab5f4a9ca8055ad8162045aad5c173077d333e3489231199e51122cbc0c105f1164e2c986a50b2d491e16c82cf0e56491a036c55900d91c5e38b9232ab5316f435d55a780860652ad2c52d011615b2ad1c05501351c4e3898041265156860cc9234ab3f1c343878654a6e704349b9559d8cbe16e2acdd24d2a01566638a825aab034b04ac05597a54e4f52acac52910ed564e2659500ab2313ec80e558f83021fdc2b047858f0a1bd29cfd39f272556363d78cc8a7a706649e9558b8bae3aea576c56d15da15aaac4c0ff1acd561e2dd862eab0b1c3ca0849c98a522722ac1c5cd0ba214a43195581a5a61952abfc5e916cd557634b955caafb0794721557b81fa085aabcc4a32aef0b7424045118d261442a11c6e5284555d621f844b17ad55ce1ba837d175955c63d2942aaadf002c0068116aadb1a6430487e4aad715d407f82132ad33ee42d955678cde21829b2c6c126c906360c68193003d559625f81992a02493420c46b38d662692ab1c4f70c7619e2a10c0190c7e5082071c6390165036606c80e3003d5586a4c8697199e5572aa2c66f0c7a0efc21054938a5a019a04ac0952a8a524aaafc70926511b562f985ef0bb22dda041c6370d82256a040c6d50a8900060408001010555760c89230a86f1b8ca1b555b904e20841de53ff8d824ffaa1ec297287952c614594b0921f0e9c48746dd8cfe1b724dcc7051371553e347954eaa5b1deca9654a3a94a528aa53c5e3294d4d2e35e934aa91f1bf4a4743fd87c20ff29eac1a327a94dfe347937e8c9b1c4c32653e385624f8aa45c725291552ae03194aaa47b00e491e55598d364d5a125c23b0495555e18b826aaaab060434486bd0c92259c9539392a6bb19f435e935ca88b1a4432846538d26194a2e7c5cf0b9a14c4a2248778c7221daaa9c5dd0a4616c2aa8c639276b1aec05ec0bd276926de2ba89b6aa9f204421c8836a7db01d49f654af8aea52baaa6c63b09ee1a8440d8678aa97025c31455498ba218a2aa3c6890d062ab2aa2c6ed0dce1db47d78768aa6f1a44461513b89ea13dc37686e70d32188c2b38569012e1da27e1c81b1f85447ea369107078a435a7e1d45710b93ebe312953693173ebc89d898b223e0a547e1549389ea13dc34f856ca923524ca48483b8c7613dc421883b0cf1550e24986baa4731a7c27a84f70ec648e2aa0c63b09ee54964139524aa7f474c85a8337235954f62e993830f222a6e54d85d70bd22a4254dca9b0bba2a3aa4cc697293154ee27c863b2a7307a435d54098d7e175c2ba940927bd54de27a84f7012a1a7c2b455358c264fce27c84f724fd45ce00880170142189404d513b9f5e3f6489d828522e54e0e27a84f727e5241e483886f0dea54849c155338d4218ec27b881f2a4b06ac33c53838dea2a34a4d9382a7f34fe410a549b8c76206c27b86a10cf2069c0d588e909f21aec0f784daa707296c27a83f7150e27e40c086bd0cfa34dc27c84f7270629a40ce842b03824a744c293df0ba617d42fd85ef15022774541869d293615a29c1c9f90f6e13d40c7937114e2284411c8a4d28ae22cc7fc85ef1505241e37a952109ea2ad45318a89103623a41fb8aad2706280c21e8906a70712e427c863b09ee1a8433c82210356286c535842904621aec4f381e103de0e1c4a68a7b254e127c9c1490789722a2450195252a6629ec26b8a1b120e217aa99c6830302070494e893311724a9c24f877109e2286c1c3822d13cd54960cc819d2a4a286aa98c4f507ed54be27c863b2a5554b618b879caa5707bc35d5529836a19e2a93c1ab034e136aa92c4d914d5548e24183beaa4321ac4348a88aa3f2a0c27e8a86aa3b112ca2349c9821a16042e546b18c162722326c64d0a3911fe4048cd088fb11fc358847c93831d444e0551baa3634a407e8b08aa37041c07f8afeaa33002c00980f08fff010438787feaa2f002c0068120aa2b03fc6f155138e560a9c3858259001609e29fdc0b527f554463f986f48a67014c299497f847a25fa9f1c15727c5543e02c809aaa1b1c2c01f8258aa17019c00f5509859e0292a83c14f023954162058450aa070c54131550183ca4e4aa7fc70b058a00e412c497792ee2652a7ec8d9112601eaa7dc07d29f3224c46c46e98dd21e72a59c3012965) (q (ReplayFast.packedGroup 6 0x7bc25a8cd12c321aec402857d0af61e6c91782f509351b46434886d1ca210e40cc86bd29523344b0c87f502f61b42a54c86d10d23944739941d1c254f76aa9961508f214e49b2c86d29521e44724941d1cd5260e3c88a83139914e623c886d10d2161c9b286390a722a2c7288e13283a39cc0f784b519a24f1435d88051016039c3c49619264248bc42e849b1f02583a29cd3652c2a11e4118886d0d0e26a44c196110d0e21b423c936513520844b0d8825104219a43c695f50a71260e35f8e0d1bfa37d42eb93dc8a731afc3c1968f0aea175c3658983130a255494e858f0a724d329b2c479046221b443495531d82301c728819908724d92aa9c82b2aa607bc25a8cd10f26554431e87ef2cc9554e23c882b0422586c33788212aa207fc35d84f91399393673783a71c99554642c878d101911e61188479031e209c436886910c2217425c879f2b2218e4aa88c071ce6374c75981e52a02231c465891d2612384c222926902f611b4754957903fe1aec2b985792aa63aeaabcca8b0f3e21643cb879b100a00247c095791d761ab4aa95551ab2208c423c882710ba063c436868729521e445ff844513522a0c6e58e6b1d5a4eac0f2810710b2592c3e987d103fe082c034955102cd5646118882710c212e40c7886d10d256447608c071ce6079470987f72aa956feaf085aaab2308c423c886d2b221e445ff559190da11e40c7882710c212e4a5484450f225642ad7c52303ca506aac8ce6b1d5e060493454a98f22382a329c181265d11e60c78827046221b4434959108f2194c7608c071a0e06642269365a6ca384a329c2311056119c11888610972194c31289a910ba21b443494a9041612dcb278443257200243f895af0bae418c8d28305229956be75b968d180152a62c3885d0f5626a4a10823110da21a43c987d30fe2593c00488590462110c95c92bd21f2081c80d465390da21a4b2795af2d0d11e6ac8882710c221740c7823110da21a434386530cd6065c206841528c2110cb4484792cfe20141f54479a8c211e412d82312c9e1eac31295bf041248c4a5488050bae5a4ab44c6bf04625a247548c071a0e17a403c93b6ad1318e411887ab2b7e08240ff968b0d7556fe31c87ab2ba608c4b2796890f264ae43e885d7001243e41039490ab23209c43084b910ba063c2c3823110da21a4343964f2b22109c206840b0ca656bcb4395bf1d82301cb46c19926c956fe04b83990f9e407404882d28ca721743cf82310c7256fcb44820903fe1aec932968b0d26194c96093a1100a5a4c75d568990b21ddc38688052d2659faadfc6bf0bae1b2c4c0933f2d22332c2908876ab23161c118886d10d2564410481ff2d2a56bcb43968d012e0e643b195bf203956be35f86870bd25a2436587f71302300cad78e6ead2b18e435d926509f25a2c32992c1100a2354b3f568b8d7e161cb458ea9180e39cc6e985e911655a2e27c89a90f1a1614006851b27561952ac8c79f0d7e21b4434868710b21ddc3fa870d2d162014b3f96930aea175c36589872612255cb4895910b1d59feb3f8c06ad2726a43d6968ead2350ac66c81071b915a3e54286f4ad17161c43688692d125a1cb45968d9d825a0c603568b812e0e643e7901d05b2011c99456898d7e1a1c2f486cb1302260c953874b2c52300ca808e6ead0f2ff4b42cea52d070664b40c44526c9593e35f8bd51c2637f46d089a92c9e22cab3fc6bf151639cc6e98f812b1622cab37c5f52cdd59f67fb9163050a4622b3dc5e31d454bbe33881a925dd562e2f7958aacf31e349d5967787d62352b3ace51173e39cab39c5f50bde3a82b38c791151559be2ee8eba99d71e7c2924ba3aa6a5632221cceb1746110c5ea4ceb888a1134675566d89c64a02b35c43308962f9a613c4fd184d1936022864cacd309b403356678fee217aab9d573179a0d9c5e04db1898636c2b32c5830935598e49688e4acc3010c12a4449887e11242258ba0acbf068c2618218acbb0c24a1e565b8512538ab2cc0c52811524e1369492acaf102c4305655831e39c29b0d43903ed25b629185d50a8d070e0e1896d26c1594e4b188cf042559362ef8523020e5932936c60724d959462eb81072855593e2eb8e0cac9b132c3d293e68fcf148c3f3564b8332493c109564980aa007a1adc8c71196247447c847d06b60e9412f8420ac8f009c1265645a5a216aa18ad48f062a253a323c5a50c8d590e954813cabdf57bc10b564186e604f26d8c4c51b6158fe381824eac7b02cc2c2563b80be045aae7c4fd2b9e33662ea8cd8a4e749cc55e837515a1142e2859498a73b4ef49ce56398cda1aeab1bc44b19b558d61ba83731669355e6ab892eac6758cc2f385f9181558ce56385df159558c62df8678ac5f0e1c58a4bd1886610fc2258bd0ac5b175c30f562b8986390aae7d5cf2c4958a627e9624ac4f39442168e12ac4b1a0436086449bc737bc3d78de2ac4720a49e6560581fe15d4b02562185f64eeab0fc2ef19a15876258820e90cf209c26a8866ac37136c430561983de12d4107561781fa03fc5e453ad8d224eb49185615aa5e351ab09c60f00a158465f6941d17c9583e0608584abef041c6b353558bd64d522cac5f3019657dc2ca536fa6de0cc2b02c2191f725812b06c7810b09582e1b9813aac1303e443a560786ee2f1ab02c5db0b65) (ReplayFast.packedGroup 6 0xc6c96555f182465a3c75385f91d89441e881910707ca433a9bdc81b26f51e063c082f49a23016415882789207079425f82168a17048c06f82110a1657c448185e50bf65b143c896f11c5e26c422c88510eca04746f283a11a220dcc07e843b214126c64d888e8adcf10a427856c58f223aea481d5f10a16240cb6296e727be21bcb7487911df15b9eb7396c512062604953857b10de1e446f256f789b623a2b62d6e7120657c428596f713024f7cb6256f7a54e15ec6e656e781be240c736886f0f223a42481c0ff0a16206c481853b13025194368879f10b9240e481850aad8b5ba475b54658432085c32d9464976b4cfc9538bb4abe31b241088983824608e2368c8cb0da24c2432b85b690cb03fc953933f0a7612e4432879f1305142e09184790a1617943c896c48a1711e428587912ddd142eb7b81e52be211e407f96f90a76085c4c0967b27be5b9c43796fb0a161e4478356fb8f223b8ab7cc4790972132425f83591ca55bdeaf880df08f239d474985e501fe5bdc29d898127be3a642858e81132659ec3538216adef13146e355f1abe211e45038c250f2e1e443c38bcf18624c843d296e2abe3048c3648211036e08e29b2c0fd26c955c6af888caa81b1764ab840bd8d7202f24dcc69d13714ffe33e940ca67719fc9ff45978f02165a2a7c413091e153c99d82f8815f1a34057544b8bf2512a94ac5df2529140640d8500a8931784a2449ad8bc226b29a3c67f268d1b4e2ea86d2adeb206c92a56f18bf617dc76b56df8b4615b2b3dc6850bee03fcb6f560981ea58223d1c6670f45037e23c81ef2cf608c425a96f10f2254bc0c787970f0e4c8442e96150f6a138c39780df2de72d744378b86abb72cc458f8b0b06ea576ab78c1ef096a59ec23c87912a5e063c3cb8787264221743cf96e32c2a1ed4b7784e30e5e037e35094c103a2072cb0c867901be5b049fe56ef9d7a21bc78056ed81fe03f46f356eb898613146dc54cd8bca5b74a6656e983224d6ab73cec30a163aaab29c0ff2ca616d258ac4c3098a2c52b72c4c506e603f41b056e390c212e407f85e52aa6196c32b93c30d5e4f9ab70c2b307415b7e29193f6adbb179429d549f83de12c4a4f567b8d9208440f7818f096a334411c879b01d25864b3d825309355b6e3a7852b0acd5b660839552adaf10ac32956d583024d2ab69c7050e4a1bd2b68c761109d5b3e36b8330ad9b207442756cb803a00440ca56c993820b6257ccaf900ea342ab63c74f109d108e2418422ad8b3c042fd8b7aad87402c09890a6ad8318fc31e83bcad7f1ec43d984d0ad7b063c6fc56bb93820b5ab5cce5d020e36dab5bc81b26ae211c3b0845cad47041cb5156b5a6da16ca9e7d3cf27bd5ace2f181070f4a1b4410c567b8b0618e4a0992e4acdf59ecb378ea8acf717d4b3d56b18c0e059a21ac073086a0712b57c017003613dc08b85ca8a774cfc95380ff0432085c32f853aad5b066410c56ab86e62cfab54c17b2d4157d6afa8bd5085a2f92b53c17b2c31582e07e960aad4b1a7caa049c98c1a27229cfd2a712aa4e7ab51c4c504315a86073961cad3f132c71f569d8afa030ab4dcd7b0bba3632b4cc7971f014bd631d92f4ad2f0dec09d5695839e0b5ab47d68f16a217ec75456938e5e1ed2b48cf8706063d72b47c5f70bea2d6ab46c5790b9958760f7961caa3b0664a8e56398af258e42e8568b870e0dec6a956898ec6159ab43c77b27f60bd4a099618acff169c2d085c8aceb49643b35611a31a0c1c8264997927e265a5dac0ff13072ed432f85b68eab03f49f6457b83ca15ea23cc68710d221b423c898316b658440f78cd1031e1c3472887551d661afc2f886cb13024a9cb27d3d51ba51d560c78e5103462a2c3c3932110ba1e7c3aa8ebb2c2b15e43d992f2ac23260c436886908f22d6c3438e7303ca584475986bf0be21b2c4c092a72cea209c43084b92af6374ab08c98308f221a44368e7316b6079454587970f361e1c004932110ba21843cf84b91ba603f41d5960f85ba52a2acbc6bb2b2318e431e880caaf31afc45954638fee58a29fbc8cb254e4c244c094630b654f3eacb8980a6cb132c9e749839056260c6a3c1ef096a33440c7952f0f221e4cac68d470f065084aa881690c7a59924c1c86d26ca260c538958d1cd9260e9b293f710da1a1c0f289830d7e17c43658981254e2e7cabc885d10c21ebc25c957b1b9955e64138a69139952a610b835f11f2232a4c1c7911306495475653658d0e4fdc2f280ff2aa6209c43693652951554e42e88610f3e12e436882170d4e1abc365936d0b6952a65388211139a586a9b2d3f701fe179434381e527ba4d94413885d10c21e7c25c86d1042d4f762f286bf0d962604953933f27b94fde23c886d2952063ca978791162e2ce44e6958d16a6068c9fb8b54a95311e443694a916862d5459487af283a21744138b38a95311e4436868716860794594941d1672209c58b885d0996041c3cf82170da2175c3c88b52a5e74bcc37a47558bca03fc3aa86d11302084ca32c6a70d951d5607f92a7267e08643aa8bb4a7bb15d46b2c0ff1ac94f3e1b482dd06bd49fe99f89811189267e2b993c28da3232c953930913025192302c5790c0a49fa2bdc0fd279d14e62bc899e88f311e4118886d10d214e49ee8c071d66394407486d11d8218e4709941d1ce6))) (q (ReplayFast.packedGroup 6 0x5c2638a95b4ade31becb7843af83ea135c24c4007800e000c1f983af0db609a2b7bc7230eea0d2cb9a498f86520c8c81446d984e6241495686d9131d5b76164876aad7f46c48c1834921714476b5f911d052259f2b5fc243053a59f2a65c26729961d0ab55d0c51f5215048605693a37215047e551618a824582b23c4d711d158ae2f493dea8bb232c98488c90d8e148c083945d0b71572eb6086baaa0f0dbcb8454f7a566506e3bd841705ed4d1e26184bf1c894bbe63184fd18d136de31e83be9b672d7476483771ba936c66f98373170d31c6b558db698a70dec4f44c5196a60e1475945358a6a314c63884bd18a1314e25d84c118a534b625f962a9a5707a4508925e937f06a44df4535897e36c202dc05b0a69349638096469a3f36ec62a84c91b65347633c92652d2530de0d292ee975b0894ad44aff9a5a2bfc1198bac95ff34b457f822f268e34c468e8009186e347c26196f708fe33446958d218fea217a57fc22f186e066411a8aff0012347421e818f1a4212fc3b8849f11924a9c94e892f25fe13c46928387262634ba9f3c68d28014d1e415934727ce351c69053e7a68e00249898d25046a08bc57f8c3726db01d4ab25347801221ac697524f831e1fc442e4b0b9a5234946968d270ed3336434286bf161510be3b58769103e10ba89fc0730d06493ca8051078e4a1ddc48349a1a20e2684ae54c0d87ca44fa5c0c3cf23e12dfe5bf83c907be45025bfd14907a647a25bec2bf25a92dd62f68b6d89fa4d1a5b1c5230bc203fc9f34b578446541a5a4c0250df215043218507132e1d1a0e5c1dd039619e244ac1d511292cc60f78582963f0aeca7b4895806e0b1c0a595a28cc7148c3478663112a20d444492fe959b148ca0d411f823e2d5a4f2c9cd0fa6217208fcacd023e2df44f2886d10de2e045bf881b10ba495446e87910f3e2dd49d98b6d0bae2d8c3428cd916174db43654ae7823e2df44378b7f031e4dc4413885d24aa1e445a48ae7163e1e7c5ba8b6d020e175c3688902959b047c5be86bf16162db208fcb311702273c2e9869b045e2b9c08f84bf04662b34a8088cb134e06645858b6d03ca279440d974b1a6e2dfc3cf8b1f06ea575c9cb96bf16e92cc61178ae7023e12fc1198acd2a0223244358b3116fd047e08f8b489677183c4e7411f845e2b9c0c78b3b0346047c5bf89e510d62e044e78d371036174c58f8cd116161c344018b6d1f024fd45ba4b15a6c6216208fc22f15ce063caf68b3b16ea2c7c58a8107023e2e04354d74b139d047e9898b632bda2dd4291822f15ce068c363868b10225b7460686af0d52047a606d31316c657b45ba85230b6616e42ea879f181a2db2b6ec6c712ba258c43e88cf2db95d360328278ae97206cadd5749898213c42579732ae8f18f47c0574591ba3342aedc19d087207020b8c1c902e20652585c7910f362c2c58f95db16920b7460687f116ae0d9cba28b8116fe0e7c4378b7d139e180c1178b75023a2b9c0839092abb75d145c08b57096a07bc3c8818f19a22dfc1cf95db0a3e200c2c195df041d243e251890e981b27943c387972e5d2cc64888b57105606dc5988d471692303411c9371163e2cec25e9402ae8b2d5c435879116fd5d0608394a8981b08bc1198ae716ae3034ba08b491a8e33444f288dcae8750141695741a6262d8c56681990ee2232c98497411702273c2e9861b0c1e2db45ba85230aea16cc0838b1eae8306643b892a7125e12fc22584f10f262c2c1b38b1e981b2d5c3c98b0b094a2cc24a6c42910fe253257cc7051091200637f880080ef01dc57c807900e62d8a03bc07718195cfe384851c92870bec3ce48018c86118c4a18800a9ef0c8412b54e9a9d209328fbc32729ed451e009800d013d44068a391f72e7e0f941e59100a28f5d048a3915b07aa45028a3c3cd07ce451aba0d0cd21a20f3c86b573fa3ee43ec1e9910ca3ef0fa41f183d123ed5cf6009800d01355cee38083e9005e0932a7cc02929f201f2b9cc6fd04995c561f99714ae6f0a0c126573584ce000c173540188625002b99c10703460862b98c7af2e5f4c8442e52ff8d1a4bfab96c6bf0be22312b95c055287d5ca60f48228a88303fc5da9440aad34e8c99d48b7820e131410b88b72ad15c9e9da885c95db5c845768632ae4b14ac2b657238036004407857218d3a1a6c319457f8afe17421c1c38307020e146e9438396460e0c58b571fa6e20ee41de84d710422182b8ec0150032046aa7cd4f904955c6e985825b0e1615b2a3fd47f02755c6616c82d100b209f2af1d5e306da0de4696571789ae07d443088630cee4a7c114571584e605b4a6f86db075d5c4e1308ceeae2302ec178570f8fde0eeab86c1e50346132410d493f809a008c092807c91bf1bec4bf8505127e237ab17c2c727b3076404d4db7ac5e36da903d3b527b1196e32d865f0a9147c6903914723ee0f5c8f85207ae1a456c1e29206ae1b0f0c1e59150ae17174c9fc570984c20d82b83c6a110955c1601c97038e16096ab80c0a901a15bfe029833d04cd5bf602c82ab0141433e86783d522a15bee1d68d6e91232f4491b4185912206126b2d33f254e35924b9c6c50d7e25ca9f6c5f927d95be62f8921127a95b76355821a823f047c10d51758bca5b74368898128c945b61f183e5079643648ba825322d95bc62a08504ad8b) (q (ReplayFast.packedGroup 6 0x222c9ef49098cb200246cc886b1b2e2424485c22b08c124266a384da8cb3116c22b9771084e242c4af89cf13de2ec40048d3712761aa44038803101255cc7c086591776591c5c48909093a5d224afc9ef00122efc4378bc10f2234dc40d88dd17721e7c3d796b727661afc5dd8695176e35cc5de852309fa26da485c4272ee2115c699845b07da273c00484b91036242c49d87f5101256ec4af49ab896a136a4afcd9310be08bc625493b903634dc34d96b7108e1ddca5087250f3a51f43da490b9a6e1e7c40d89cf0ba61a6c00484b9084e0dd44858859272e12744d5893909e1242e3db8d37139e201c4048659096a24263bb879d0b365a1c0f795cb0935196611784da87db34cc00484b912be21bc1ba8d511a4e067469b879f1a96362c32c87f51012251c6c8885f1892135c6af849f074e0fb4484890b2646246c99f893b247e0fec23e86490cba0d2435285b88cb300241ba8d271aa212e46688d5f093e196449984f08cb3067494e89110cb1352e69b8d2714821ecc3d884d11a964a744888cd11aa206740048d5f0cb348fc32c81c09a9734dc3d98a410f62134400484b9126633446af8969893e13c24afcd4b001234dc40d87b30f5e1ec46cb8d53148613446a68d9326b625a44af4d4d8d12290c35e8181280222ec94e874b130a4d9c36584fb0ba635346c2857910b216ac921863d040a4cca6a6c5e92e5a35ec99e8b0e9a97352c6c58d4d1b1a34dc40d819d0ec25dec3c893b3108e35fc9f086950bd236240c084fd26b9352e69b879f10364a945188d5311ba1e44b5b93b31a961a546a48d4f270306046fc52a5903634dc004819d2702365c34497731b0a5de43c387b50e4a211c34e86951af6364c2ee92a4aef31fd440497791b255dce6cb86890bae5dcc6bd87650d3a211c3fa88092daa364a9c0c19d2ef61e449c0577b8fea5ddc9a997798d7a205a9a9c80926a55dde52088dca703206c00496b727665ddc6b9cd730bba4e026b9cd790bae35cabbbc6950cf65ddc6bc92a51aed5dde34a867b033a5dcc6c18d81254b06049ef92a528015dce66c895d267e4a744c081c11a4e34ee35f86ca9a6700245178d33033a34dc40d879f2ee634fc4378d4111ba1e443d793b31a7634f469c86bf0bae49fe93f8cd8aee734dc40d8a2f139e1a6c3548d412ee634f43d887b328fa1344423942313815dcebb99775846a2c02bb9c5d302025dcc69d86151a724bfc9a293ecaee704042ba93c3045e30e2bb8d7710d922bfabb8d77116160022693c17b03024d6c6c84b0b945a2bfc4378d2f1a6e1e4440d88dd0f3e1ebc69393b31a52175c585577195fe34c4bb7c86d00115db66a88c49283a357abb5c04d0a8201f4a1787489f77162c7dd576989060eea243c4870a3d5d9e3bb87d30f3901b62d2806caecb25e43a4480187de0ef2018c0311001118e0188462aec70bec458571582de5c520e6c04f0e420a44134405780ae073404d52f185664bc2692c2c91082119a36dc7010a820a7469288d711b64c7c4bc87fb0db61d1a085c7dd02155d8639094caaebf1f4c69b575d8f6e0d02badc03b1ae15d663398846aea7162c0998b5eaea31d1ca17807eae9f0bec96656b985f64b2ab45c9970e9155f629b809caaf70dec2785577837a3fee7fd84f0a8b71284abb53a5897e4cde0f29758a4af558428c47a18d3a1e82908c69d103e115c9d24df99bf24cea8ffc04728b5196e2fc93db01fa228c45392a7271a196c10c4e6790364d5c69b8803109e1ddc4e04e63897e10cc43f8b9e9cc3148c2f085b69cbb1a8499b4e519036495a721c63926b60fdc02287f91ae137e64b3933f19b134b630185aa98fb1d94b9a4c71967e4aa4b054be98af617c49084b3f898a55ea536cc711036399c7288a6d04663972536ca6d18fa08bc6388e51103639747334a6d9ca231c440d8e6714da397258ac4f1095e252a536cc71103629b46fc84611cc22cfc25a8b14967f39445f48e63167e31c440d8e670896390c696894b093e4a9c8ff892f096e5a2c2784e6198e237e433482110cde29b425c957d1cc2518499084db266307bc9864e63a66208d4731533198e2206cba84e5d90da398a72ac07525fe13bc09e4c719ca24cc4731974f1cba31f41158e512662398c5f48e5d18fa37e421e96b91cc25d4c721849f10c212e472a84f1045a31c272acbe91bf2060435e8e51087a1a244988933126e1d2c94e898927fe4d9c0de93df0fea13ec03485d30a7e395434e810508ba212aba9ce5d2c8e31f2b5cce5d18fa07a44afd35b07ee011440486950c72212c423895f08b939769988e631ca2397473096b917d2218425c8df9087a5d4423f935b1c8605ec9345751ae9e3942b5cd6e92ea539769988e632ea2399cbad8cd11006201c3fa8df91ca229b4430885d09721e7c7c096b910be39748ba8be904622cfabadc2112c355d6621e97578302336aabece5104662fa421e957ca66339446fc823317d208bc63e843d10c212e49988e612afb217c0c086830fea336c668957ca66308bc63e886110ba08cc5f4819914da18e434893ad00a2518440285d31f02136c72e96b903de4cc49e1477d8efa161289fc199088e44fa455c8ab126d5d5634e884eaea711e4733575190da3942ba7c86d1ccd039635c86190a1e03942d5574b8af2496429485ab028215a2b9ac69d0add) (ReplayFast.packedGroup 6 0x21ac6cb8525148251c2623c963119e240a4a3cbb11abe31240f28a41103623a469b84b9188e201c4018aff1f02362c08389472eee365c621d5d70bb2197c6b34947988e31244048d911a7e2ec46af8d8318862efc4a393a50011348601496f098871e446cb8d37188e201c401881b00b6310a623c81b1762016c2469707128e2efc4ce800897632ec45df80091482016c6688b0b0e1a365c4358d99103634dc4018c43a20e53025d8c0091762365c4358d9911d2591c25c8c4908fe33446c88d211a7d2ec65208b0bae8a351a510c017003a06d4ab1499180ea148c08085e1027a4d7c2db498b886222f67fd92fe90771334b99462792962e7c5d8461ba2de428c1a4918e84af13f4369405b9442186c05288e91a6e016c22c800904ae08cc95c94f3073a264441d886f1a7e35443138afe907700244c88d411a5e354c313c261223245b48b784b51275154e403880309a2241c52142579a6e206c35084590f9e211c12b952f11b9095e47484db2a76237202dca211a6e016c3e7861b144234dc313805b108223a4004825709c633448b9845d04d64dc4201840d0c3602944c88a211082211440d87050eee1dac51a88bd128e4ae43da93a1133a3dd479f8f651ea221bc1e9941484af1f3c41d405b8c3628843138d3711d2206c052842704ae49fc0c79371081a0024585805b13161edc92a8553108e19ec34a8c43177e2eec5c48d732db1310e4ce8d731a525b646208c471872310c03c8d5c9317016c510927f00124dc40c782570c36189c47484b9084e20ec4c58d3f1a4e35e46af8c490d1a4b860f28cda9317186c052842710de35ec6258d8500f2066435f85e9276d016e30d80a5144249fc004862711d22c2c1b6840326e2063c69b82570972206c213879125c2127402d884707d619ec34a883b133a21bc4c58a432d31267669f8d5f18924e946c8498b90de5a6c437888b1b2520ee9c88bbe80b7186c510825722e602944748d371bf24ae44c5879124fe10344038843100620ec4ce8f810e5e016a970c61b144245cc05288e91a6e37e495c879124fe103442c8777108620ec4ce872f09a149fe30d845c9aff1afc93f4d29988a34a46bf95791ab535ce6b993e10bd235fa8b9cd370fa60e722a9cd370f5a1eac403880310761bd212bc61b144234dc474881b0d3a211c2a98df904ae0e743d587ad270613426fcc40b29e5095e30d80a51442206c34e8847100e095c4c580690aa6189c6fc9173177e47fc5e051739442202430d862722e63644952d1ff1b2545ce510861b0c4e45cc69f8d4123ff21bc00451738c4e1fd447484b922e6002422e885f270945ce0c0842727464ffa6fcc81b0d3a211c9c188dc8aa7206c34e8847100e095c4018d37014a154c3d587ad0fb2539c4c5917311b9154e40d869d108e201c12b855311d128de01b81948aa71a74052845d08160e744c58553133b206c2068009132237e2313cd3711d2206c052869b139e002431393130542188c51b83a3133a2104403825708ba1034205898b0aa637e633c8f731e7e0a1c7a64627939e34dc40d862710821f542718a370f2e1daa313c9cf275e23a434d8d371036211c403825708ba102c313839d1315189e31387d90146262a51bc69b108e1f3c34d8a37108d22ae45584f09abb0604ab44d578a56353cb0c81d90e2615b26a7c1d505de15b20c9c69507ee20249ad88470e124ecc0c993b89a9b202442c4d3581e603f40838b0d1b161ebc970427784ee53cc412885c9443288430d845e96eb1b045ba4a218c36119c69a800910d621b430d8427046634fc6cb8827031e4dc492a8d5f10c22bfcaf18c491b16127c25c81e5144134f66ab84f09a6b186c0528427001234d45e182331a863664413818f10de21746b1937110c2366c3d7849f189a12e46c781e5270e34c269ac61b036e119a5dac0ff176a57ca699c073159b0794b254255938647fc12a461b959a186c1ac4acd959a08cc30d88e908c12b9e34193a4959b186c00488e9159a366443588611b2e29044e64acd8c362184474800910de21b46cd89099492273232cc0752b6e4bfa30dc9090cb2186c11984608c37242400486592ee21154201840d081e34cc435861b17824c4c92a84d509b22edc5dd8bb31712148c0f28107046a359c2f08aba8c37186c3488ff52ac612e426a84d910ba2b34b3c8c4a959b01442df85210ba6066456686152626188c6c28d8d2c0a2c3a566c79f2cf235846bd95af1b19186e00484b90c36364c26a84d910ba4c4c92a8d5d188e1e7c6bb8d8903ca06645b1823515cd186e00484b91a9a174c56681812cce136442e8c4b0f3e1ebc989861b188a31046fc8c42959b12e46a084d509b2217498992551a6a30e43cf8d391a7a07940cc8acc9a9b002425c86cf0d3235346a08d3909aa136442e92551a6a30e43cf8d3d03ca06645b197749a9b12e40c0966709b221746208c4b0f3e1ebc6228df90f22310a699c0091a862f0c6998d950d06135426c8d63274a3132699c0511a663fd26a5d35f027934ce29085d309aa136442e8d63189a16fc0f295f71b1d242600486590972242422a840309aa4dc4292895f1492350c6cc8bc31ac631344378689274a366cb3c8d9492bf21ac4368d971a7e2efc5208c492cf2599c6c849098cb20024230890910da21bc6cd8d47127708ac26d488b89e2)))) (q (q (ReplayFast.packedGroup 6 0x242627e892891cf1a6cb6841c780ea1a2c0cc81c7106a189a355d44910fa1aac91a48cf8d5621f23abc43d1ab91d5621e818126991b7e34692c48cc725c44b396288c4f03fc2f0852303321b7c97f4361833203f41b0821a8c3f1ddcafe8a348a4f516497e40af8d1a01d40e3405b801202bc11a805a886b1ddc3da405b815e08bc05782330aa6016c5e18b11189a198c6c780ff086a35f4346861f119e189c6cd44358aa6198c6c780ff015e08cc5e18199148a291c15093131b0e366c2ba85db070e4f0c337880f104e4f146aa93471ac610c4b2f853b2c0a079446488b90cae149caf795d72ca6244421a80c9018e10041ff94d107525772331c0af0aa657b46cd861f24b635f230fc3870aa602bc1198bc30d9217e430f8d631296232c454875515fd187e2a980af04662f0c0cc86c9031e3554218865901fa2bfa02dc0af04661b24435805b0c3e1a2c3318bc1161e312c2258075033255940e28d611172063c9538a6d27aa2bfa331c86b00b6187c05782332bda28f45848bbb188a2c2c03a95651ab5187e057861f262657b46ba461f815e35ec92d8d8c80b721ac057805b0cc6187c3ab8d7b05422c3c4358d850aea02bc1198bc10332176c9e1866f104e4f145368d61286635023abc0af0466154c9898a3b176e351c3478d391ab24e94a198d771a924eb49d585248c3f16b407f861e8cc7312c9898c4080b716b405786c900b6187c0808afe8c3f546c56b405b8a461a2c43580af0466154c02d8b0f15762b5c6a38b0116064e944a5811f11961a44984861e80b71a2c43588cf00b629b462588110eae597a02dc8cf0bc21a2c36280af0466016c3138a09171230ec585844b00ea20440ce961b187a30e43318821074e0eec7bb46278bc2148c05782330c4e232c9848d6d0b661abc6b38669101e4b74a2481991771189eb2f862714622c2c6a248cf8bc2148c05782330d92063c2928aff0f3e16dc4b188cf115a590403a8b8912062eca30fc0af0d9e4b742e9861f160d1d5e0d194488aa702bc4e7805b0d36206c4278d370faa23a425c955910121fd40048233045e154c6258bc11b26217c6a04553815e08cc47484b900b6556440487f50012154c3ab8a3f145e217c4f74757815e1a6c02d881b109e34dc27188e72ab1154e057869b045e08d411989cf00b6206c4278d370faa5564401870700121b245c48a0915ae30e47c08387087a2bfc1cf811d188a0404850450d84460472280d3252df5020633f84fd0baa148c040448d80ea2dd21f6c5f127f10eae668849b0fde55421b0d2a927d902be00483ed10de14341b08c4b045a02ba1b0c50d07da21bc2468d2f10da366c47484b91a6e206c521867d00b60d843fa8807100635047c0885f1b1a2f04b6c94c10bae1c949218d8486c30fb4246850d10da21bc6cd88e9103619f402d970717820d840c78d61274a35021b0c21119a2136a057c3ed10de1434587886d1b3634dc3cf88e91036123435e867d00b634bc1cf83ab06c236343d987b10aa6212c42497070d3a1ce45e08d7b132617dc03a8985271a4a742a580af09fa479c6c2850104710d8658784b91036016c2f281012dc64f7c6258981131a136447a933f115a29b41b085b7027a541c12f852300d202946bd876505ad14361f6886d091a24243cf87af12be363c698850d1622179408093df13024cfca15875692bf242402d938b07da123433e89090f5e237440d8a2d2a7654f451e96d9141114364368a49161621b469887af1b1e19f4286882726e23134b6c85d70eaf1e446c3450d8a1a08b4b0d450d90da35546988d63097a1ebc6c78a490f3e19a4339880f10b651341168c4d0cfa07945cf81a328ba4fe46be85d30bae1d5c2b3850d1b0d24261f6886d1a6e242442e4947845a136a46ac1e50346175c9fc448d87da12344af88d5128d267635f96f891ab0fb4004886d1a862924402886f1b36202c46a85251aaa10a4698945128be016c25a970f09b651e4135919b1a520d4411190a892bf12341f6895f10b20024436886f1492366c4e6879128be1e0c42e92551b0e34c4b3c8d8f0d7e120c2eb8d632aba50845e1971f116631324afc48d07da251ebb78d94891b0fb402d881b1a6e1e7c4a3848d2e0e4d5c5de869d1aee47fc6c9879124aa36046b98d7f1b11251e9a9880925490fb64af8d991a6e251c9b88d5100122ec46af8a4100b634fc24f8429074e07a44ce83ed1ef2499442b8d3710920facb6943ed80b62ec44a39371001235444af8d991a7e10a440d8aff1a6e23a41dd970f0dca1bacb83884926ae2efc34e87cf07da1daa4ced43523d1257e4a3895f04562efa4afc94726e235445d88d5f1a7e002424f8aff102210cc25d819d247e4c8c49784f106e608b458649479aa6208443084b912be1fbc69a879f1a7e251c6cc8d27177e11143478c4903322ec46af81e5001221ac4ce8d970ee2336c3d78791119605ec6c58d8326124b0466c8d789aa734d44a38d991482002443594711b2d257e0048d351a4e251c6cc8c491762357c25f895e9a6b34fc4a38d9917621494bb64d27928e366469f8bb11a4e5db2694c85d23de20841dd4d27928e3664004886b1b2e4f9441389471b3200244358d9724aa362c6248aff1a6a14943cf8bb11abe15d4693863d1a52311c2dc4d298a42148ca92869f1af1349e4a38d990012) (q (ReplayFast.packedGroup 6 0x296204ad53b0129084e04d8568812b28440f2809513ba069c54681710de21bcc37686e704262a24483868715164f742db4213834e2a341098a25012a27740b880ff161a1a3c2268d32812b2dd40d38a8d0d92084c0b88b31151a08dc50880951502148c34387911506289c4c092a7267e2e7c6658ceb14d1025611b8a11012a27e43c88a830d7e175c4594237944a2a343768017046e2a0404a862513f211343c89371150629a413d8465149a175c9d442378dce1bb429b876d144a2a343a0801726e229a413d8a4d04c210dc22f917a8427069c546817109ea084c4ee8b0f13f208dc54486871712407454085dd0f222a0c35f8a390f222a0c27a901d1502148c1cc8469267e332ca57879f0a4a1bc400d86ed002e293417c827d06ae0d141a891689713069c546821313ba2c3c4fc8237166354845454b0f842627740b88b0f16622dd611a8a88966313d4545901d15021774b388a830d7e54ec50888b391662932587c21313ba1bc437986ed0dce08d4483497ba88a4c1ca9b450b83ca5932109c1a7151a05c42858a8b161e08cc4fc84f90c761aec0f085e70022005c69580ff0332071c1098a811192232c150897b26122a0c0ff8575285621649e187b90fea209caa78a68961f142c54581a72a422a32586c23313f1297627a84f71619142e2858a5d15112c3634c86212d11185e0f2861694bb05c400884f90c76005c98987910d762a0454181e10a4617841198d2b13f2185e0cc956a8a1705c428592391502148c2f284f90c7654ec35d8a1103c203fcb3d8d672e1a209c534450b94ba05c42f284f509ee27e4462850b130201a403a933f15021d8c2b6856b0cd2185c541857510ba29343cf81010b69297635f85b78f222a0a285c9f902e217940d38a8d118a26044c2929d26fe29a4413817110ca4dc450844c98de21bcc37686e70b6d069e28581a7151213240d381711a6e1e7c40d96e314b92c26b6c8a5096070794ad04a93955e29dc5494a5b8a4617749fb49f1960651b41e483d3219d132628581a70de21bcc37686e713ba27c40d38b09150213244fc817109ea2a0c1fb8d37150e296c3cf93809613069c28586f10de61bb43738a770b6d2aae4c08a26954f1bc437986ed0dce2a9648389e8943347c450c8c0d16fd28668f883db16fd187610186ba8993286430e850b034e05c44ee84c914bb54ec50844c99512179427a81e5034613249fc9499150d286635081a70c7613dca928a688c3b142c0d3861d02e127d627a83f71431187637886f30dda1b9c30e8a890bba13d41fb8a870d7a1bc437986ed0dce241cb388a832a3e15d44fa89530b1d27d699f8aa919b127c648396708c3b2a047d785b7920e2a2a285c233034e142c1178a108a17069c0b8850b139e174c4fc85b7046a27722dbc1990aea079455496528a1707940d381710b6e03fc5418a8513f22a2c0cc85e7246a232c98488a90542142a2dbca830d3618744ee450b9502148c03a85b70f8204f20d3c1710a16069c55284bf03ca27c45538a5d13ea273c40f89e30ba6065c11a89d301fe2c1c55589fc960f15d49e14aab854227ec5b18aa98f3e34da553c1a713e208cc1f7869b1036288230ec61d0d9d297611989f1834e27c42858a5d1405069e4f8850b034e27fc5014aa593e2286c285823313d927c6a9d89f114bb13dc31d86a12a4a206c234961a93e3142ca9d89ed02e213d452e83f7140219f440d96d913e129760b885e32a7a28120d3c1a72a99142ea9d850a941b13d41fb8aae93ff206c4ff8b008aa718849c1450b8aa6252c953898103ca12fc0cc817109ea1bc437986ed0dce283448383f72a8e297451384f507ee142c5508aa51539142e27a83f709f2142c553879101d22abcb8585aa954f13d41fb89e9023e2a96a9e93f8944f175c69d4a0d939e174c11a85531296232c45488c9253a05c427a83f7141a047c69b8a9115264c4ca2b4a0d8d064e944e785d30d3608d40f284bf033206dc0b8881b1a6e28843cf89d92ca644fca2b8575144d154e0db84f5002213e431d801d11d20fdc40d8a190d7628340ca843d093e06042a9869b160228840ff840d2205154e506843d09ea0fdc50c88e909721bc437986ed0dce241c50d8a1d0f2654f4445855306ce282a52eca5d0d06298e9d28a629523066407f8e54944f239c5138a858d364b7253bc6252705297627a83f71559285e26c88e893ff088447449e3903e2c020b8cb0713fe2a1427a8171154e1a244368aab2a5e54ec47483f714ee285c52e84b9266e2a920b8cb0713fe2a140b88aab10d62aa4a97953b046a4c4c53b8a1713c64db45484171960e007400b869b1036558c584822f14ee06d440d869b2ac62c1c4ff8a8509ea004427c863b11d20fdc35d8a5d02e2103455281ff087a127c0c091029613063c9e38a20960f2c1c542886d29362aaa583c233154d2c0ea36911f078e0f448a84b018d36558a57fc2c52e092b5e0d8956294931bcc37386f10dda241a523c857139508063bd8200948b51fc3654a43896e2cc251fc199147b111440b40af833202ba51dc66f03fe4c32518d067106a41f23c2c78f0f0928be37c854108c528b616095989413566442349efa09a408417e903c92db148c27e857512da4dac2d949938bea17746f2495f9f6a0a2488d4929aae24f523abc0750ead239e40f845711cd) (ReplayFast.packedGroup 6 0x45c3d785d093ff0254b7a89fe94170254af689ff812a29ac4ff8a510c0613d427c85ab09ee49bc31d80170286522435d49ff94d6295c04a84f525ea0784538881b1a6e273c34d89ff07ee23a4580879f0ba618443048a0b14a612e40cb8a4f0d8219fc10a84fd118e232c3a589a70c8a1fd44eb939694e329c452c4a73a5ea13d40fd944494e3295c4358a4c94df01d47f94a6b9492295a4ebc9d7151629341bb89dc93af275c52b837313d1275e1ba838713ad29a605881470b82017c08d4a678fb250b2531c5351a3d237e01488de83e300cc0f84a5d804653aa525c68f2bb50206360808082e31a340b84a41904e493a3f5c3d30fd528e60b0962e946703fc8ba49db8c7e276a516c01b277d28a620197688dff0504ae244638dfe118a512c0392df9288e15b9504889313e4224498d8366263205ec6b50179288601c8a2c81830304b06478181821e0250dd3f301292846a9a8094941f0dcc1b4800894071ec4b0a41c38d1a070a4f3c77f2ba516561bf859493c7176cab549e18cfe4a524efd5c12b79276e338954493b31b049f74449ad5e0252221c449088526360459492930f0b440ec82d292e3207439594c09293228c45492a7130e5192459d0dd060a4042273c4e725b51da60dc807e83e31c0c0f8824a8cc70164a70417782ee4af22a9d14f105e4542226c5d716f108de80a90190792404a109c107098a085a0dfc6810c6e1b14291866282e317840df4095aa5e08dc109809502e229c42a98a7b10d629f498982350899154e04a8a7110da084a226c23314e6276c2f081c713ed08dea9d8236870320440ce8970846f0254459421387020254459952f042602545384213842608dc04a8171089a278ca9981972a5e27dc3b48a7d150a154c4738a7514e6292c51185230baa1a34083844700f225223b4d53313ee1da411a89da8ed3207c07f85e7070e2194451813d00e601d4511921114e511361098381046e1a6c40d823314410e061178213812a084ca978a7a842708dc2268213131a2764b23809502e21b2437886f30dda1b9c3b48a7314ee0e023b4c5d715521da24ecc0952c8e29d24c6c2371f8608dc22682131a6e29dc54d81710f3e263450a87691425263653b898d151e1a1454d817110362c224c6ca77153605c4a9887b7131a4cfc4c08a2727be1a14549498d8f3e29dc66c9651149d18963428cd9267e2aaa109c44d046e54ec31280170036046410986c9012a05c427a84f713b218ac34e875f0ada01a445984f507ee54bc2f28a7514f24f7c4c688ad2686032c3c98a3293b313d41fb85e5270622cc07f90c12a5e29d453c84fd14e522cea978a0e8c4b1b2404a86f10de61bb437389072a5e29f22dbc69d0ad9084e4f0821313d205c404a89db0bae13d41fb811f0022006c66887f5280e5a9c9a5444daa5e025437986e70d921bc437687910703241c53e4237812a54bc53f42138de21bcc37686e70d92241a0d3d1af232a0c2489440958b6e084c2268237012a05c445981a70246189410883812d4a27621c0c0ff09ea13dc34c823310d628144139565033201a42b485d30c2a2c1c55041a78b6e084c2268237012a069c1c048b38426113404a862510d629b4a0e8a648c4b16dc1098625143a08bc5594625812a21ac226438190d627a489d8ab284270254226886d0702113411b80951166084c50189df09ea1894413822d143655940348f150ad5277e11b88b304260e049b889d9846e27643498aad012a280c226868f14c6286a4ecc82715ae08e2459c3812d4a08da1c0c44d046e02540b885b7116608cc91c8faf14d628a44f383810456286c73184a10f262902459c21314d6280cb3588b313ce189423484f509ee54ec50d961b2aca19a4a1248b3897654ec3c98a1b1482079407f84a106f634f2109c23509ea004427b80170d32297431082128b6f113443680948b671a7ca92444d834e02542db8171046e2ad422685b315622ad435e867d0d3e292455b8faf13d617943658981254e5504a9d8a6f173e287a2dbc1a70b6e08cc50345b7812a069c11b931302e22adc150822f1546287c25f81e50332575c52c45b38b662ad42db8a070de21bcc37686e7262644ec55b8a6713d6127c21e8387045e287c3b6c4bf0e83079407f8d3c8b6716cc2dbc4f5293116ce364844d940e1a2423287911546289ca9d8981143e4a9c4a54237889a069c11b809508cb292455b886d1565113611b8095034e113454c886b152d113604a8237046a08bc11981a702e21134503886b14091136226894b1192232c94e88a908ca27ac43589e888cb1784548444d943e21ac50e4237812a069c0b8801109f218ec00d8017046e113411a8233013a08bc3c8879301e2016c35d81e10b6e119422585b30baa1d044ea807506f6032c7cc87df1f3d1d062ea844b0d1a13e431d86bb03c2148c27a84bf0c2e58dc0bd9445023e5d5c4ec45b793a627b44fe85e106f612fc07f80cb2bdd16ce4f08627142911962918aa313d6287c2ea861688bf1e4c02d444d846e113411a89de889b08dc04a81710f2208bc3c98a8f1426016c21bc5db04f712fc0f280ff01960decaf74261897a516a11bd53b012a069c0b8823702e202544368a9514361e442918a9f0aea1754130810714a9098650d8171188e16ca11bcab5143e2a640f285dd0f222a8c2ba86bf116e))) (q (ReplayFast.packedGroup 6 0xcf47a883250fae0e7c091815f15692b5e7868f5b15ae2c1c7a883250fae0e7a583c363059e2c1c111932c960f3c347ad866d0cca3d742b4853f026e2bca56bc123028e2ad603e853f1eb9146655a8f5115ae098c029851895af0cf479282230dfd2ad6192815705960e6a554cf5f0e42253ca6f80531e1a146653c8f2482db001c78d8a9501aa3d6c01988d712322344139828309d6113c1038f3503723c340aa8a791e4a014ca74894f04c63d847af833d1ea21f5c16583a0800f0a0cab38a9511a209cc0b688d901aa3d6c01985190476001c24e8a9b818a1adc31c863f041e00dc120c1cf0329001e7ab84f304123cd452a825f084e19bc33884211ea60fcc003816f04822204234805314bb101c7924a558c7a18fca914519952a03547ad803311b2224c44e95670506097c2138f0d009e2aac450807d1e6a0824786853f1eba2aac0628033048618e47ab830f0a320594030811f1e4a13f4b8045198662542206ac8db12f22364449889d2ace0a0c31c8a9b1e3600ac52e8a551eae0c3c5548f0d009e2aac03e85370a32161c06a4aa98c72157c7af8721156a3d74554853729052aa635a863915512ad631c855b0b46146252aca9b1e3618e452a8ab51e1a156c2d19348956b559c0278aab11422ab61048f34955704945554a5daace0a0c01d80451e1a3cd402781b911422974555c1311e4a01847a84a5595363c6c01582831eba295401d80451e1a3cd40278133114129567ae8f1b11b625e446c88930d6a18e452a8f5f0e42520c29b8aa9ac8a146252ac6390abe5cfc7868537009e295254fc2071e692a6e31c87fe952b2a5414186390e061c047ad8f630ffe3c6ca61830f10ae3d5a54ad737152700bc0158a919e6a081c78d4a89878a5b047a94a79806a18ec31f80b12c9112a627584a8943318b45b08f5c83e70e6c1cf82cb1ebe1bf439087b705065ce446d897903e52286142802707ba06e4a7e97368213535447188a1021125262238cf28dbb4aa49ed467b8bee17ec76844498c721aea0edc0170036045a043c3fd090627c2030c0610446053c996808683a719fc9934061829e088c25c80f303b6018411c8051139e1b3c34c81d319322d746048ec31d56066410c88c9253a1b7c0c08e1483a7088c0a7806104721b3c34c867b0cca01440ed956f16ae0d8c25c80f32bda57ac2e286bb03c207f4b2281d3042e231c3a5844917fa300c5ff946317a9112610b88cb1152066436e8449023e2ca42229756889301d422446dd9d423a94b408e088893592c09e84451b4238249f68a1883a72e4456f8c93191a325c6308c8f00ea1cec0c086dc80c3076c0308223029e55bc5ab836301e608cc04385c50f5e171c42d839f074211240e98a791342252432c8b591d8a3844af8873b1f2654940e58e4f085a483a4a4c233134212e47638c991baa2d74b4789490276031454486392ac2549406f84da95131a14761964524ae3ad427e899d1f1e549472941d384660774350869703a62a247638c991baa2d74761968f27be260495393d127aa39d426a8e529513268432c8b591d8a3844af8873b222a483c1ec84b72439196623c8869192d021e111814f010e296432c885c93433a9c75584791919076e111814f010e076c9ba8659aab626820edc1db10b9112634f80990fc9076e0ed84d516ae17140f786bb2d8226820edc223029e196411c8b570f5e0e843d985c70892136c22a81db029e0e841cf8b570b8a018419182d500be522435d863d2481076e0ed8d1113b6549253dca7b0be617bc5b24a7b96be17ec7674659829e2d5c3d783a1073e171411180612ade03cc0288233139e1b3c93e86650cf61a64ae1963b0d7607840fe81ef2c8a196419182d494ef10f421f8c308cb30d8c25c842714f62a2453b8a191c3e31b432c8b3495132a445448edb2eae328a548cb9b17f2127c69e4a899512047c74b8cb900ea2b32544d75715d21d5c6564a7b90d629ec5448edd194a5d5c6094a899512127c69e8b9d195e2bac547c75719752a265358bfb1d321d5c7454a7b94ee381c637928d159929e622d92ba94eb21ac6524a718a7e5d4a4d0c1ef096a52ec24d465983321962030c7dd00c10ff64d08a7107fa43441ef910c915722acb2040b7816e2dfc8f84a199c52387c2f68b34810f005400c811680c3053c1cf84b70446021c52c806103f6135450c849b04a6334250cc14f062e0e7a05bcb811431021e0a78223265a11245ab85c500c207ec35d87052e8d018603086b7029e0e7c194820e80c3018453a814f07420b2c1118239010e02dc08b8a792a4d29d6111814f00c208e41d082c9059629d4931952700ba045c53cc0b12c3129d653a814f073e527c0f78061276a053c1cf82232ade08e4ae483a105920b2cb0e8c37252e077a53ad2a104462962030c0610d361a64950929694e326841fe83d707b6435a030c223029e55bc538811700ba01845ab867926ea07bc53a4a7797c22f544358be294eb1aec2de86ce94e3004c00d80b1258529ae5a68b4310de21ac5a589cf169d296629284da94af1dd41a594e325da0b9a52ac13300f9198e158866294a7294c1b983871bdd294e5908375170527be4f78a5322660c048924a5386160c148c64a51864e0e7a526d0b7235e460443d915494173e0469b49ff93fe29645058a5510da2932527c01b002e) (q (ReplayFast.packedGroup 6 0x9242b28f5f0dfa3d441498027052a12a446d897911b2224c06b8f250006033478d813102a22bca066c7c70e8a1c8438d8f4b14d23d82001c2491e1a159431c866d0cca15b43ff80271ea20a5425488d91126227405382fb1e3604c403e8003019915967a88027052a12a446c889311a209cc0038f550aca035c79285ff1ec211ac7a582b70e564c622ffc295004e12a446c889301ae3c941498897014e0bec0038f550faa17042ff8f4b009e01f409181311e36081c79a8647143207c62c385a503e23d6a323c0071eaa15647ad846302da3d8a2ffc2b7298917f6a628f608acb14dc2b244e7804e0a5425488d311fe234413980a705f6001c7aa846b09ce3d2c5118f588acb3d44149851907623d8228cc027052a12a44688273000e3d542358f4b056e1cac38287db0ed511ae19f965a85271994367419b826e0a5401386fd0f92150c06b87450e9217f403e80010bfe1c6c38f871d0d1e15d40cd887d12ba16e2124cf0d000e3d54124829304fe0b241578f5f1e96013c01384a911b2224c053866f0cca1b3c1948f1b09ba11ac03e44dd8c7214dc2a08f5b0b4656e2149c293074112a605382fb000e3d5491687010dfa3d8c0b68f5e894f0ca478d446b955621821d8c72507610a4e3328292864b18e419243898c7618fc02c801f0d6e1ad49f1809b0296030a126c63903ab18fc069c1d5146d029e1c48f57014e1c0406980071eaa18f4337885d10c228a47a983d315261f4c1ce827f059209347af88d7105e4c7c3f543f18a82237a1c4c0a70fea2512149c1650d9d092633293e8814f001c7aa8f6310ae3d5c3868a9301a618f431c866502da20347af882b00b60c3c78d87ff1eb6092405386cf0fbe0e7a053c0d31526001c7aa8f6302da3d7c31c870d0c7a203441588571eae016c1878f1b0ffe3d6c124866d0cca029c01a82c707461f7ca038567228d029e7ad8f5f0dfa19b43328f0d0ada0a742a080a7049a387470488db10de5d92053cf570d6e129425180a7093239a2124c12302be05140ab8f5d1e4a3c343e2829d2ed505b631e86390e0e210440640d39ea2016c18580d31e3503563218f3481a7082c7ab830900b5029e0038f550c7e0f2c1f28f531ec6100c0b4406dadfe2972003c243000e3d2c06a806d1eae0fc47a884e906120a4c053872b01a6235c469891911fe05b41c482491e4a0d14227cf61076318f431d8705278109263958f571ea213a41d8931907de0ae42278f0d03723cd41038331001105b67a882491e4a017c7ab84e902d9098e3e08f608493048c093812b025e3c6c7868f5d006a016415c856482db1cac13c827d05720fbc786844f026206e454840d387e23d44149806d1eae0c2406a8a93048d029e54980071e96098c786805907e23d4414980d500da3d5c1848f5f0dfa092446c889d0c7618e431f816d0076034c2ad93510ffe007c7ae85871e36029c09a80d082db098c78683f11ea201b47ab83091ebe090c7ad816d08a70cc402d416d800e3d2c02c83f11ea20a4c06a806d1eae0c2437e824911ae246401a8155040e3cd42298537013a06dc0b6445387e23d4414980d500da3d5c18486fd0492236444b80071e9618f431d965d08c63d847b187312791098e7af83f11ea20a4c0368f570612109c121863900d20b640528263064a0cc21f8c0d5000e3d2c31e863b07e23d8439886631e1a1ddc37a87050e1a1c3c7af8f631eb620cc36d441f8fa610d21f8c79f2c010f067ac84dd084e19bc3388f53083e11ac1f88e3e864b14dc2a085431eb6191c7ae4263804e0354149824711b2224c0038f4b287a035c7b094c51e49035e026812b00f9034e01d863925a101b606a80071e96109c31d86390c7e19bc33282091e6a00bc0368f0d00b2035c7a8829304c63d7cb9c88d9113a215c7b1884d106638dc3218f5b041600ec78d801f0616029c069858726a1098e31c82b90abe33b47ad864303e7215c7b1416d906a13bc22940d780da3c3406a80071e960ac40b080d71ebe0a6c42b8f5f084e19bc3328f63109a20cc67940d7856247da036c2091e6a03540038f4b084e18f431d86390ce2199403482990372077c5d08bdd10ae3d8cb9d864311b23d6c44980d70e560acc3848f5100da1bd478d8131061600045d785370f1656f2036c63900825cfc03685371eba04dc00040d79ec6109c33786651ebe21344198be281ab0f5c1ee8aad1ead001e213825f2ace001c1eb83c51512276c7ab84831ea5001eab382830c722a5446c8893000e1c0c38086fd1eb63d8c7af87ff0abe3c6c786802b009e2aac03e807b0a6e06e43268f34800f559c0038061152a05b41f98f532ace18f41f7863f0782120c7ab846911ae249c0f94007800e3c6c06b8155152a559c0b683f31ea618f41f7863f0782120c7ab846911ae249c06a81f39ea213a418484a681ab035c54a80d51eb600ccab3816d07e63d4c31e83ef0c7e0f042418f5708d2235c493832503e5035e1418a9501aa3d6c0198f2529d23d84029956702da0fcc7a9863d07de18fc1e084831eae11a40038f1b11ae249c12f866d0ce23c3403380d704c604b40958f5d1ea21f641cf832585f612a2131c8a1153d035e31d863f01ad05b60038f1b152a03547ad803311b2224c46882732ace0a0c12f8427048605b47ab8aa90a323c3402794df04c61c8c7b08ad71e4a) (ReplayFast.packedGroup 6 0x3cd4b848f62800b000c79e832300063cf400389c3000a3c340018f3d000e4c1c79a802504fe0a9c15d82bf1e963d547af804f0e4200bc7ad85410ed22234139826907de0fcc9808f52805f000c4588f3c800f00140018f3d0cde19947b18007005e09fc15382bb057e3d2c7aa8f5f109a1be441987171ebe1c84786804f0cda19947ad856d005215043a38995133609cc449826900fe10ac710402f8006598479e400780063cf435b80071eaa0aec0178f5f0e16543458f820e805f3cd40018f3d000e3d5415d92b71eb6190c0028f0d0cda199439c85410ada00bc026947b1e35013631c8d770d6a03140268ecd0b5605943ef83a2809b032c118811e805f19b433280050e7215b47868f5b0a821ad431c807702b6059478d8f5d0b56162c7664007800a3c3479a802500063cf431c86710cca109c0dc81df000e09fc15382bf1e963d7c02787210df220cc5a48f5b135e14dcba84007800a3c340dc80031e7a18e495b8f5b0c862e9414682a51e96544c7af400580063cf491e800306463cf2001c6390c7e001c7aa8003000a034c79a400581b200bc0268f5f0dfa000c0038f5503b200141638161014614dc0538f4b050e1c8425488db12f21d143db83a0814f000c0b080071eaa076416380a3009a1adc33686710cca0e2401d85670742188413a8239081608a2002c0071eaa000c0ec80d91e4a00147b1802f009a3d7c05382431ea2033414b803502aa12a4468827301d63d2c15a950e81d71c84b7f40d9800a3d8c00180a7048603ac06c8a79019903660038f550006076412180a701b201540268665058e5cf4051811b0d620e82075c0071eaa000c0028f6300aa00bc31c803b273214dc51c804d1ebe1bf400180071eaa3d4414b84a911b603ac4bc8f4b29ae0ad42fe40d982960504066c8570661001600180050292033206bc03b26a1033600280a705f600bc0268f5f0dfa0fa412788d9112e000c06680d71eb6118c29e81631eb9035e00180a70d6e1ad431d863f007603ac7a5805901b2335a066c00502c2000a002c0a705f600bc0268f5f0dfa0fa412788db12f223441398003000e3d540028f5b01ae3d2c07582c7019903ae0268f5f000600ec46d89790c723d44387851d0a6e156c06887c91eb903360268f5f0e420a1c0668f252dfe3d44bae83a0819b000c01d8007019a3d5206bc0030076001c7aa82b500b24f62068c6fd050e1c843a24005814e0bec017804d1ebe1bf41f4824f11b2225c46b88b511a209cc00180071eaa18f431f864308c614dc06b827f056a3d2c0c3800502de253c4008f52809b000c05382fb000e3d5431c82cd0abe3d6c0198703009a034479a816d1ec6190c1f4824f11b2225c44184630a6e035e05181b7031103460018639000e07547aa40cd83b2568a026c003009a18e42af8f5b0486001c7aa80a70006093479a8f1b024600cc17d816302c205247ae83311e4a162c42b80a91ec6034495f8508809b0554001c00301d6035c7ae8f0d03363c94096804d004e07c429b80cd29f612a2066c0030cca19b406b81f10ad21c2405380cd1ea2001c7aa82c91e1a18f431c82851e961caca77827900161e2c99441f1814e03347a8839701ae3d74786819b1e4a04b4026800305f607c47ad853f29f20a147a5870525e107c60038f55000603347a882c90ede21047b1870103363c9478680270c721c24b9f92f12dba01147a587251e6a0a147b083e929d1066e0668f51029e000c075c0cd1ea2001c7aa82c90fba0e8206bc003019a3d443f080071eaa0b241d080cd02ca3d42001cf0d1ebe000c2a184dd1eb9000e7af8f0d004e0a7425488db12f21bf406b8f5d0006066c7b040d781ae3c340668f51014e04cc25340039ebe035c0918f0d004e0a7425488d9112603347a880a7000e3d5431d863f0cda19c43ec80031e4a24fc78d80eb01ba0e84157950a800703347a887d91ebe035c09180030cda19942e0942d2dbe18c206bcf0d004e0a7425488db12f22364449889d0dfa03347a88003014e0bec0038f5501ae3d740f88f6104c601f4026804f1e4a3d2c15794c484c71f647868537064a3c6c131858701a202a4792815327d5098e29b824982ca18ca0f8c0071eaa3c3401380cd1ea21bf414e84a911b2224c46d897901ae3d7426e819b8e361ee43a240d78a8601f4026804f1e4a3d2c1579319298a1c647b087bb0e8903367868027014e0bec0038f55052a12a446888db11a609cc4bc88ff019a3d7409b80d71ec21f0c235838d1e960d0c7ac8a231ebe1bf42a194d681af3c340668f5d026e009c14a84a911a623fc46d897911b2259444980a705f63c2c31a83b11ebe1f242a1819b0e9221b41c840cd9e1a033426e80d707623d7a06bcf0d019a13747af85370a323d82066cf0d004e0a5425488d911260d8c06b8f2503e23c6c098807d009e3d2c06694b71ec21f0414941f19e1a0a5401384a911b2224c06b8f250006051c1248f5f03e2098c14987d528590a4e7af8f0d09ce3d82131c7b7285a098a0f8c0a705f607c2124c295004e12a446c889301ae3c9446d897911a209cc37e94d71ec229a47a5804f0e4225fc03e83770e89000e7868027048609247a882950952236446d889312f20a4c2b28f5f0dfa137406b80031e4a0b4c0668a6929ae3d82066cf51014e0bec78d94b71ec21ef4a5c40039e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e46ee85251d0a1e7c0f285011dde57b49898ee51d9a2d8c11a811e8a03252c953892f06ea389421e8968883b0304aa1441b8836107428045a5a65611f2198d4450b4a0142052d01b0662029236bc0390dad22868d083492159227644c8443087a10ec5d5489988862f8c4a48e14911f223c44c8309061641ca44cd05923b5223e8ad913d061a40ba446c7eb23b60bf48da47bba1960f9c89e478bacee5cba0d3c1a70f760c0c3c547bb8f764552441c3e9238921f680f946a909b1e343c883f7252201149d98d708e2f0ee438b40eb867a25040754833809e1c84a1846f99fa20c0c7e242298df220bc1144801a10e44d419b91268fd70c0c18483e321b90d168d98345212d00a6014976a8fc31bb413e471d89f21c723ecd19720ae0c1c8eb47d7a3a6414c1839192871f26641c747d5906a46823e4cce32812337a3e1c301061a46c23dec46b22d51eee0d382ff22711e2e8d782fd23a9172627b84f90b9202523b7c6672eb1074e36081d28ed733e467d8cf70c4a33d23b4c7692292468417e91c68ed31da48c6830922491da618182ff22651d7640288588e3b13dc38e80948e8b0cf48b5471faa2e4b2a1dac823003e0ed43f9471790ae1c5a38ec6130b951c5e3f988cc8e131a5c29346e9a522212a36dc03929fe4bf442445279162149a358c30121d643dc1e490ec8c8f191c87091a907aa466a323c64721d20f1c8cf464787c20f2486f45278a4e230a31ad02f060244ba2ffc3c91e8117f60c0855e8acb1c5496c42f3a5660bcc1789437017e11222afc4fd0bd24d722a3c363026e04acb61453590365d5228ec2db06bd146628c8afd0bde2bd228cc5fb0be2343a253c8dd094d142617a878105e607e435d44e98eba48ea273c53514c6139c26384cd18fd139eb4f8c7289bb46a441791a6895319bc90344a78d3a206c9d844898d1a4e3494e84890a8d033e4478899019d118e37e829d2459113e37086e888573b7c27e8f0287f3200c3f943cf8f36035a1e0c02307f10ef641c9510853f0a7c6e88def10d637c21cbc72510b60e5c981832c872f1c2493586790ece1a5428e95b92ade08943fc438d8eee1c941924389881a19e21a1c679065b01744be432b93fe0c962688858853f0a7c6e9886d1be50a7e434886f1ba90a4e34e8568851b0e9c536414b82963ef2134c4f7012a284452740cd885603320f9c66b03e63332131c00f013d093e38881d4849b58d458983871b5909064bb87a68453014c390833d299507ce383884e8297052c8c141f186920d448c241d58662406c02d419b90de29b20c3c47d123624ba0b6cfd10522475a0a5c29d2235036631f8db681ab1a849ac40cd874e47a2053c31b00b501de31e863b00ed01fe31e863b0ef61c4437a40778ef64d3a036c28b01d5013631e863b27ad00be31c866d0cca4d44adc803b0add0096398827c800f18f431d93c8800b1dd400287bd0e3623bc49687a6800b0ce4a6c4003800a000c3888f3c800b000c79e8007000a00e4988400580063cf400380251eaa0014161804c800b000c79e8007065a3d7c0018f3d000e19b433288b10ada215c9668f631e6a3c340018f3d004a3d544588f5b0a8200147a882a30c72190c5178d0b1aee24f415482731d4a3d2c1b3897e804b000c79e8007004a0cb445840259e1a00947af8007084e082479a81b90cca19c40ef866d1eb615b42a08bd707c207ca012cf0d00063cf400382091e6a009478d802f055a001c0018f3d009b0cb496a402f9e96013c01180051ea204c414f8427000e06e403d888d005e3d4c1e39714805f18f431f866f0ce20efc21183bc804b000c79e870b000e00fc195825c800f3d5c0028f5100063cf435b863d0c7218fc003849909360ef41f7841308063d2c7aa84e9004a3c6c017817b00fa010c0ca8f0d0dae08c4098806d05ae08cc08f83db009a2d647ad934b0a7e01da03ec6390c7e00e4120402f8d6e00941074007804a001c31e863f077e3d5c0018f3d0c7201f4021819503a20f047aa40078c7a18fc1df80031e7a1adc00383ef004a029c7aa840b1e9600bc021820e805f3c6c0028f5100063cf436b807f05823d7c7868131004600ba053cf1b1ea63d5c0018f3d0cde19c421383c3084201b4786803905561b5a003c007004a3c6a03fc2c32e05009600194051e79001e0038a9b1e19001e062863d0c7e0efc7a98f57000a000c79e80251e96001c03682a900fe010cb67966080ff031403ec6b7041d01b60028f51026203147ab80031e7a1adc7aa84e9041e18e431f8043032a08c4594400780063cf41e1800705523d52012c023000a3d440988f570c7a18fc1df8f5300063cf431c802507e63d5403683cd079e001c79a8f630086065422d940a80db00147a8828900d2000c79e86390cda199403f806d012226bc2d1856e80db3d7c39080051ea20a240278f5b0a8201f4446827300d901fe0018f3d0c721c2c02682c302da56d47ad8ced01aa3d8a012c0051ea20a240018f3d005e3d7c0538ce9004a01fa053c0031e7a0f0c003807f85863d5203bc0051ea204c4011802f1ebe0a24027807d111a09cc134846b0e32113a026c0031e7a18f431d8639012226bc458930b0f161d4a017c0051ea20a2402780031e7a18e44a788e3112601f429b8541135e3d6a012c0051ea213a41e18df4800f000c79e83cd079e) (q (ReplayFast.packedGroup 6 0x34e6838833f206134d605d963a9a6702ec1964559812215640284d319f3604d40b54d2f9a563e6c0938fa29a5704ac0989006937f04c47f4409f813e028c35089be932f039c96c42a385460a248c148fd844608e21c5cfc71fd23ef4199838b120223f447089052ded0d160dc908286730d1419c833721750a5614a8fb50546455a14ac297052a3f9a4afc95f052a0a047de45058a6e18b2068c703006614144cb80d09a532174693c73304f9347e077805a9a2314dc28d4d0b826e04ac85b41178246045a67dc1fd0d7533e63bb83170a11033e09394b08047008c05480cf127d118e01394e508c528be2ac92d281135cec0448a2e99ef1f4451a4b5f96be19ee2f8867a889b11345b84cf3815204a46794cf58db223441254b5f96be17bcabf4cf38a7a162c37d94bc96bf2dc42fa8b5e90f31c3c43c4b1f86da0e0a54ecb1f153933b656f8c5506ee325a56bd575250d25f64be843115ad33ae341875499d310ac7794ce385f603c266fc0352b45335e17d83a299ab529c76a85eb1dcd332e2f58b6e97272e542f68b92998b2af40838aca9953498455c4c5198a253c407e810716a9314656f8c9102023152613cc19184e303a626cc9124b63232625c1810d061582624c77b0b2e105e20b82f8960f3a745838df0988f2e545cc84fd172531167558eb509fa3b0a621cc5119fd31060f295e8987b165c35d4c3ba9ea323a606c0750d1a4e3494e8c0c9873417c8a48305234130de303857926c24cca61ace0b09fa382260bd15920e20c148d94c0da6721b7a5f4cad906ea2ba25eed2b5291d2f5e39e849a81b715e4303943901b52f0e6d583751c712f06345945c977f03f407f8de2977b21ac65e4bbb86e625e23d3cfd1024a428a133c775009e1c8c1a582672cc61e9a5dcd48120dd15f60e89694890300342be42e190aa0b842404bb785ba5d022a8c5510ecd1d4e3c492410ea65c925d9c37319cd2ec64358ae8975f21ac5a64bab90d62e6a5d2c86b17f12e864358e048afb15f4b224b89a8fa369a109c213020e2ab655688ca97031afc5f44a67946e36ca2e7c5c90b9d054e0a98a6688c7009c23143f990320fe20f9c67703e528b60098a2c96ff1eb43d587af012a1bd25bacd370f561eb4b7a809509a12d8e34f8d5683af075c6a74b578e0a441a1c0c68f0701185e2ed8616969301a488e4b318c1a5d2a057c5e1015d2c7e21f844b1719258e1c38962962307e42be92f2955b4c245564b0f916225ea586d6ed18be040465b40db81b6059a4bcc0fd1a791a163428978955b15d455649e593ca1f7c50d44b38966016a584c39300b51c5e27b84f90e2d2c1e16e8d98929b130c4a64af5897e2bce9c9843d10fd2b5e21e8df6956b120c6624613812a184c2e44aad8baa4de2555c38706e637aa426c3f709ea4d6c404878310992aa62e58094953f1864b6d496d8cfe17544b64a9d98de10f45ce4395872a016a000c749285e000254dc45713950eb61d68420952b15fc3164a9388ae30d2548d2ef18c92a2630192fa875b19e41d6974c94d315d460d4a63884e34f252ec18f1cc9296e1cf8a4105ba424a527c2dd06ce5d02477c861097223ba45bc5750bae22da48bc7af122d25de4bb8862946f28dc6d849db93b639142608dc6947328e41b9837b1a6128e65928367162128de1ba83871649288e08385230bbe359a3f3c5df0fcd2866387856a942332fc4378cc093b712f425d8db8863b0c7413549c390ba1e249904999a14649248c7475f89ae218a26fd08121ba0d2486c41a588b20254350881b0ebe210426f8e510c7a0ee400a81a51add25f65ef842917cd25e60838a5b042509a627c826892ef1ebc04a496995423e0248cc6eb12310c9e193805a92cb5334717496386e631724aecf810239253e0c78a6c92935c4c6fb4945820252b249ec5dd182124a634e884692331bbc3da48ff8aea041c6b3865f278523be0838c4291c71fd466a48df8bb617b476948dd8c5a1b3a46dd5830c5d125e35c849691a71e6c02d45498bf21a3403a80ff0a9202ba456c0ff0a4617846b345498f7217e42918e6112ba258c9c688ad0a921f1c09e48c38e4a213a41dc83b1b9d1f9e08387e6907721bc6f547178ba2025206dc0db26d11406b8b83ae8953140475741c78bc2071a0fac1f509ae4f1c25488628a0314046548717045e3bb238bc83b0a0232a454e886d10de3bc4777881b1a6e23749b896f50f561eb442c94210e2d20ee2808ca92c8e08bc7788d471dda21a477745018a023bb446f85011dda20ec4368ef09077230c60b8a9d0d42234c47496f511ba397477293570806377441d8e5891a714047768a9d1a6e5bd4253879f1dca3b346ee81070bba1b42461c5011dda2a744368ef1094e3b342808eed10da3bc40cc8d372dea1e7c7728ddd020e177436896a28a0308d408f88c31cb208cc2808c169187236c60b88d31de2230c4358eee91a7236c60b84310986238c77788ef11a63bb2477cc172bda3b943138ecd0c42273a471c8db182e130c1f7821110de0e1c77689cf11d234dc2e9879f1bba136c07e93d5125207bc66884b511963b343bb88f924b60d7ca1082db02d2126a46dc2331dda21b477888db11bf21bc77748db8986234e69b96f50f3e28cc77248c39bba230c4368eec9187131411a811f01fa494403a93131d9914060cc8359031e) (ReplayFast.packedGroup 6 0x475c8e387750f72090453691db07e64c048e0446b90ba209441087110f12270c232c90708ca2a2a078c32f016203c42d385c924850e2e837906d290217c47844341a3b21ee48eb4267800a2bfc0714005800a048c1a081f104ce114430980e3280a26641aa805b071611944e14005868207c413384510546184c07194051b6e34844df81311b023f1c0028fe684cf45bc8c791d91fa2475c0b687b904cd11463e087c724410e2e15187bd08d50a8e0b682a28683038c0f8861306820e2c140842f0586138c941815108a10e2e13f82e4868335d40718d97058609fc30981f10e222174271882106820e2c3e08907230a46cc8389205137e1dcc19980ab060213bc975438b9b6e34840988fc71fba0c04277838a88a3217433986690b9215a44e188b0868345bc8c791d912be3f441a0872329c61dd43df890711ca47543c3892d08a218ba6bad60101c6184c388832f1aea39442d385c89ca30cbcb00871110ba346c6ba49bf937e41c26cbc61305c90a8e1518fbc800b02ac18080048f7b0e441c5890111c21ef48c291b324420ccc4bf47bda9661ef2532ca651fa2413c09991d49a4341c4818903f04ce3e6a1a0ce5122dd09068b791d923ae1c8c12083408c27038c38887830f2651a442e435592be0d54180861288d7413c23590308afb4b0c2be88fc9a371e1c9904613a2d60cfc8d940e381c607c40ea861302860a02309c61301c734dc07149879b2e2c8a071cd212c0207c40ea82810162218c42e867301c61e1c3cb851f2cfe521c112811881c714940f88d1b01c60b444c3846081c7348442e882510c607c41408d1b2502038c04c88fc81c734840f881d505025804071862f0b7a33ea071c85d104a4a0441086730cd217242b4924101c539468c791d904ce3f42690c79103e234840ea4e259c4a1efe3df87cb23b138968ea87c1243d378e7c38d749b73169c0c18db89bbb200c42c4db98f3a1de446d4db796b62e1c4368b829b2702cc67d87790b421612071c7ff0b52010407180f09aeb1e740fe930c9a733d147b482fd00052be63868af89a63455c83783052361346e68d8d311a6e10ba698c1f11a360a5c69b82e49a5f0154140c2831331027e14b834f1ed245bc89a809f0501346e0f88d1b014a34bc309c61319912bc6578805a9a5f1e44690c7830f261e34b91972e95e3283c1b38af09a3707c414b87db0b9233224afd16f231e0d2c8ec4297852e45bca4691d6869f34c44af916e83e307c44f2834f1331270e3cc89c29a33083c0f4823883e307c44f289999a6e0a7a217c42f133221ac4378d189333345c4368d1a8f53210442c44518b5a1ea219cc70b00c6114214ec33913310a5614a91351fa20a748eb4d0ba26a3f448e98d0b29f100a67e890a3238e474c8eb88350051342e8e9854123ad211668588451fa12ece6ba933485170a2c6c940638e5653b40328062941352fc5044971904e09da4a0c85112e209f23d3cd2f0f4d11ae69c89411f3611ac83848459766475241ec5412d1634823a2c745068e40fc09991ae8e8b484c099906886930d2481f461b8db223422aac3572ec10a2e145906d024a42da145c133025a401a144d0b7069246ba036c33d25f201b2141c7450c35027e41e884500ae155404f416d82da0a2c1448fe685030a0c14091c69a63257c69891349b67241c5154db18d2a1a744d74a2f808e28bc04892d30d262822683c161029534168188fbd02664602217cd071a0a21a4684406380c610ba6ccc73129e6366413c4d9b92e2213c34e80a29b33004c0c792529b2f2c944348b2094f717e453d4d95841e28b435b924a9b1f3f1c1a38fe0869b363c1a64d819f8e36047f44d939fca3e6c0948fa29b23363c90c834d8a863f8a152c34d0549363e29e853f1fcd228645091769b1b401c84690b90522421a1a9c0031e5a0d247a7434d869a42341a39096869b0d4c1a6916a9b1736248a083c721a136261e283dd21f50a96859917d069246aa14dd12722360d2484342998532455c7da82a522910a666c4829905363f9a220c443113a11046044d89a4060a747ee4d87a0e240fc1a8900686ab41c4818834b207d0d3e030834e85231c8437e8743287652d20a5c14b06aa0a1c1488fb49b0b4a444274d839f8e3fa41a88fa29b030d2c7de4355a2ae3f9c1429182869f0d541a79185068e46ca1aad1ab242a0d2c8be434f86aa0d3c8b5462b8ba216dc3154d7fa06204a484641f183e246148b58351211907c66bf81f1069642ea6bfd1b306ae425a6bec18f05f135eea4697609a630a147e847a78f4e413a5d9c12d21450286009800d0141105e060841d082d29966a98d30932f283453e8a8b14ca28145738a1c8e2b1c544cb4297852e0a041459156852f446c14b918286df2ecc58f838306de2d6a5d9cafd1766341a6bcc0e700b534ee01c97051a7535de8d78333230135d60c792e29ae747cc8aa83d1221135be00c82ed0fd1358eaa189e69ac3486485a94b122fd357e2f492169abb18f46ac4d5b948209926acd63d19f5355e08e93c725c51d163a29097066642323a2c3370e8935567d183371f8d354e09b813120d9342e6858fe5025e3e8a6a8c2d10e625c626a7c207199d352688d908722ae08a48ad4d458d0216426a1c54123a506be0d7842095132a24333947c98a7314c5454d3f8cde33ea69dd5991091))) (q (ReplayFast.packedGroup 6 0x143bb805d00fe075436d80eb0f3200b404a87b526421c9443087cb05a6025c43b8f87082d03ae002877700fe1b6c0ea805b0fe20a049e2402d800a1ecc03f81d50eee1b6c01682d100ba0a7c17d85330c7a20843ae886101d617146b140eb824609fc0b380972eb60b341a080eb0f9635841db886d19d101fe02e802d053e00143bb871100fe02543da93210e4a1cbc43087cb021e1efc3cd831b107221dc04b856b0ade1a4c0484877a9463b7c77985d51df920e66bb91d4821f059c141808d2d8901fe388805d005a0a7c00287b300fe1714087879b08a1043e002802d053e01743d9807f0b8a043408787110eee28d412885330c7a1bcc00f812183d61aea03fc7bd02ce0a0c046949d063601fc61b87f080bb00143bb88390f6a1c9402e86db2a960b4a02ec0050eee20e43da872d10c21bac016829f111e0a0c02e861f0b362164a0592cb08920894a8b405d800a1ddc41c87b5005a0a7c3968861111e0a0c39786eb0f3618a405e88592816112443b822501720174090488f8eee0c6c17a92e710b120e6016829f000a1ecc30385c10c1a0a0c940949d1a4114ce3cc84652481124e3798464876f3bdc7838aa91dc500b6091827f000a1ddc41588e9005a0edc0ea84930f6a1c9416987cb010a025c36d853325c602ec26b81208db707543cd805b05021422299c719089e5d6c17d8341111e3634299918320623eec8c04493876e075401688e9000a1ddc3d9933d078204342e292e3253e20e4249879b0f320fe42248a0b2b72186a1e0c7bd06490ede01688e9000a1ddc3cf83b70f6a1c943e583c10db61e6c3dfd2cb0446545a36dc7770f6a1cbc39288e9089e1b6c04282c1257619949da927d044a048236dc25118fa0b5c969822308b6115c1fb84db28420654b5043c182ce023404b92cb2d8a1e6c1418ddf1bca37bc3128dd8876f00b400287770f660f040888cc3076b13d41924111821a0444087933d0f661c44474881b0eee28d496982510c36134450587f326e60ed41db84da8c371bcc4838aa1141a2a5c55984fd1abd0f063de816709a20b141608848805b23a40028777005a07541e087b50e4a0b4c04b86290f36166c6b1828100b50f0601681d5000a1ecc2dd816307810ef63cc877709a20ef46b787f2878323a468682d2805b23a440d812304fe00143bb8929012a1ed437587190e4a1cbc66a85870f36168c42c805b260e4b2c36d800b001a003c01c8457108605a4972802d0242089c33c8f6900060c0478f402d85061efc01683c10602186a66ac7110c52025c66a8534925300143bb87b30c0e1704a4e89289aeb36dc6ba88692de535d65ac886b1709354e3bb83249a9327fc5054289851246026a1c7770e4a26cc3da85c705250b4616882cf0e4a579a1a0c341209d34be2d08cfa8db71b6cb5d4d2385060a8c4c340eb85064fec0754d2182c60b4a517c69d145e2884b924d0d80ee358a494c28306550cf640d892881c71f2c14193fb01c6223c6c6833d230640c4679918099ab02543bb8a35137e18a4421880901221d4a30dd16b235a0fc47e3417582ea0ee21c8d183217246c430d83908dd313443744c53a80a0b42228c8b10b5628d2075c7cb01d61142016d1d7217202a401690b88e8b1d146c74349a0623c7c8038cf9069117f63e5895f1a2e33c46878ba90bfa343257fcd0f1a2a3434adc8aa989fa223a504d21d1fca150490b495f8eee1a744dc97350e5e09021e0c3c11a863f423e5c95f0f961f148eb47f38fe649024dfc0950c524a44494495fa3aa1f1c90e492da94a3352120c241108e200c6d984d09203005c19248e59f8e0c147da47bfa06241bc7cd83f120d5184e14b871104790e468ab824b243103ae1a083911ac2240495a824b2236455c07590868547184c15187be88d711ac827423d852e03c40b7c03904b500b68c1921923ea442c11e80532dfe13cc016816f2bb91146827903108a241ba44dd1b1060241ba1e0c0f122de413c8eb83c11fa1223e835917f22a60a4490c40e381c6413a40cd40502cd1ef627b84f915511c8ea7b81f725e5184e39190068aab1e0413582812a5508a638b89c2800b5804002822906360962114c0050ef61ef411480bb25ca217469b8821104a270c3cc846484531ef42aa8005103209fc38b877b10ba270c41088252642016c92187050e1a184c114949690331ef42aa8d3705ca0a5c2174229845220bc44747c18e0a5cba3dec7bd00091efe851812923a91ef6664879300364b923b9d4bb0e2e1bde3bd972e8aab00143bd83172c024b7c43142598ef61422114d49704b21bdc386888f04521dcc8b791d92146014c2aa477386163522309c4090ef6184a391d04f025e41b2309c79d0b7b1c34668458b80264fc2235c29722de44d414891d68453413c8188229200d1146075900687e754ac1aac5bd01810d0689a80e32146474c015824b11365c02151c135024e42da140cf451ed20c2c78f426784ce0a048ea8d531fc90a0609981351fa1099e8278d531f3509662288340848320646d9929083e300e4504416d865e02c469140059a6e0012078c16d054645ba071d1d30b164752002c0e3000a00e407881490e2e270c96540f184ce038c00280390c2607c438882811a5e218c42e852510422094078846b00b609641aa827f058209042288c530af909068b7918f23b2) (q (ReplayFast.packedGroup 6 0x1c94474802f0eee18bc2dd832b1ac60a0a017c02b005e024a045d29f049e28d2017c08b029200bc002802b00ee022c04787cb01e208c442c85fd10123452047c0bd11d226cc66983b10132023c6b196ce81331ddc39283b51a85022e002802b005e1ddc0b3808b0e221e6457c89b903aa076405082f4811700bc002802b00ee059c3de838d0f9620ac51a82fb0116026418d82971a1e339c4f380e308fe0f3a017c02b005e024e1728613085d00be01580050eee206c03b802f0b8205343da86290dc21c9429a869d067a03c451797251012029499492e3278e545a03bc7770f364ae436d402f800a4c6c002802b005e23a440d877705f61e6404580770f6a18a44df8535145e105c11e80a480ef0014015802f05f6022c3cc85bb00ee024c04cc16f03a9024e4748d63000901de3cc8005005600bc3bb80f100ed022e7a78f2d1ed23c7c7c487c7019d01de47487b30b7609043328d63064a0044b67402f8eee1c944d9860d012a0c92016c63d1ac62182015c02d00560ca41cf802d02b600ae0168005005652ec017839f0f36054c03b8055000a0e7c3cd80612912218433793b480ef01dc045402f805a053c015c02f005a09fc002802b073e0bec18b83230f361e640498099058e043c14f8d7511425afc144829b106a35fc3e2829107163bda087c7bd10364aec424853529821a544018f81273a2d848849155149a04161ee92008133024c016802b073e1e643cd8323062e00bc00282d5051635d422d8d1910b20bbc4018843020a23a440d879f047207ec110809906a60a2433c86bb0b862d8204ccb1b1642352458c86251639024e016802b073e1e6c18b802f000a18cc31785bb01260b1c04c8535053e0d4c05fd4851a31024e002802d00560e7c3cd862f0b7e16ec3d98323062e00bc16a807f053e0a941a9885b039654e411c407f8f3618cc576833d09ea200c920402b805a058403f87bd005a0e4c01780050eee00ac93d87f10f02003405f844901261e5c5889645110e1cbc2b74093805a0e4c01580050fe216f4bb3402b81260a7c03f87bd005a0e4c02d8123005e09fc00282a506a65afc144885b0f8a043c3878a350b3a1fe442c8349043e54ac0f684db03ba0aec14d88e50dfa00ac0ac41dd85aa011c95781ae82b30c142a1883322d5043e3e2856b069a3aa4771886d1dbd024e03f802d072600bc002805d10b220240498cf924f61e04332866d001a15bcb224093800a00b41c9807f00ba21643cb8ddd11d200bc116809305aa115c26d961901d707bcaef409388a24c1caf0407f82ca00b202ec1832ecd00be016800505961c9420f802f2976170402e807f01170a7c6ba8d0500c21d1203fc02d005e01de03088e880bb00b40a7802f805a0014392841f05961c14017839f0f3601dc18b805c80ef00143bb828b0f7a022a02ec7250c6616ec3b2829f06a60a9442d8551044208e4a959526805f1c943bb839319a6496430383c1250100b6002802d00ba00bc39287b30f964fec03b82832e860504b954077853e37bc6f28c5308b649145e68dad10b22c8c3fa88090bca5b546f5402f80ba00b4a02802f0f36016c9fd8d390a3e01fc169807703d21bfa03fc02f005a1e6c02d80050eee50149fd8d39016601743da885900ee171c0a1807f25020a7c6ba8a0f22de463c1a391d110b60cb49d0869f11f901fe40d88e9107e0d0a017c005005a501402e93fb005e0b4c03b86ff03d229e49da4077800a1ddc03b402f800a1ddc3da802d27f600bca02805d00fe024c940829f01d61bfc0f493b51e9e3da4199800281d7171416780eb1a7e2182075c5c70162216c19688fd2b2a07743ff946681271d943d482cf006a1bfc11593ca80ff00b49fd80050eee017403bc7bd050601da017c02d280a00bc0aa82d280ef0c9414f402f800a00bc016405d805a00142d3940500ba1c943d994db05a5017601685a7000a1ddc02e942d0c664fec141829f13fe206cb90876529424e2202ec005005a169ca02815905a600be0738cd2805b09fc0028777005a017403f81d50db601dc39287b30e5a113c3e58d5710c20bec1518d7516e22c8c41580e3005e105a03bc07f03aa001402e802d01264b8c94f80bb01d6591c03b95c305a503ae00287771aea14cc1338821278e570a03bc077000a1ddc3da85c51ac623a2049c0050eee017401687bd0546022e1928d7480ff017401680050eee1c4403f80950f6a4c8439288610f96024c3cd8859260e14346ca808a81275274286808b85460a0c591407f8e220174002807f0f3615e4228407f800a1ecc388805d005a1ddca4e8a3504a201fc6ba8d230a66099c3798821058a01542be886080ff00143d9805d0eee0f042e385c5011601fc29a82c12e6901fe02e80050eee1c4451a82511ae201fa045c0050eee00b402e8711078223a43b283b1072e01fe30d832480bb00b4002877700ba075436d862f285a18cc3d985bb00fe35d43d38093011621643868007146a312435d85330de607da03fc8e90eca0cf40038d6280bb00b400287770e22017451a859b0b4601fc04a87b50c624c843928861111e03ac14f8d750506283c08e8f69044a1aea075c5350d3a0b04b92407f800a21643bb87b30b82001c2848283053e27fc6ee8a0a80bb00b400287770f360c6c317942d0c661ecc141829f13fe1d94268833c805b) (ReplayFast.packedGroup 6 0x5b3a00dc60d0781000600d815b00360e4c02d8399000a0ac415782b3054e09fc091805d0e2e266401780a5000218642b5870f1a362172052c7970ee500062c38d831872305c69888350f7220f405285a30b3a52442e692850a863b5c42480010b5e19341a240a5a16a0d448d6402f80360e6402e89990726016c00282b1055e0acc153827f014a360c61c8c171a62361c41a87b9005e14dc3a4899b112624fc054d097060a421a017c00500360e641c9805d014a113c017870f0a36002c292827c814b113c3bd955705ea063c147402f80360e4c1cc844f00ba266402d800505620abc15982a71b0630e460b8d31106a1ee4017928502ca5242017c71700561e8c3bc857f005e21dca48405d80360e4c02d8399000a0ac415782b3054e1ddc39887b51ab630e4698883500ba181c92c85792922172c3d1928500f723947cd405d80360e4c02e401b80f6006c050c71d1991027e014829d1136027c050883509de0e3c37d87490e86150438d8fe8813f027c83540a1a40a417ca5991a0813f486ca5991ac80f7006c00287d100f60aa415a816727f6027c02d8d390e3a1cc43bb8791119a1d743ff901d064a356467d823110b2170c35184610fda104433c409f80361f44002807b056a039c0b340858f223574466407b80361f443e78005010a354416c809f00b6356c0aa807a813f063c00287310e3a1e1431e80e718920752042c00500361f440424099a1720cdc8d840858556206203dd01b0556059a00dc01b0e2e001469b806590ba270c2928733053e09f414e801325c9006e00287310eee1ed400d82b500ca4fec6ad81670f3216ec03d808d0a664c84016407b8e62206c4748457077a005c0124065800a006c15a82a9056e1ddc39887b504fe021414f808d00ca21840c1932080cb00143bb8731011a52ac091885b0816009400a804b00ca036c1fa880103aa0014398877705f614cc31e875d0cf21ffca9f8d0b0066092c6aa88d929f2224c29b807b036e1a8a042c7310eee115c480802480371ddc00287310f6a006c046808527f6356c3cc8533264218f44308d63189216ec0c7816700b20092046c6e7092502163bb808d0f320214a14408d80361ddc00287310f6a02340ea931b24b221640aa9246811b1ddc38882ab280a5ac43ce408590b6006c3bb80050e621ed4a5585330eba039c31e81d50556059c30685bf0cf208c4351401b800a1cc43bb88e915f202146ad854f00ae005c00d8d7d04f9021657c8777000a1cc43da933d010a1bcc27a87bd13fe241c303953f12d2283427e8a96810b1ddc002806d8e620c9202bd29109a21fca017c7a10f465522015c4d110910016002802b0f5e00bc0368057287e02c4005940680db001401587cf0fa6023414b802f27f6015c3d787d10f6e0a0c0428aef19ca33842f291d5216e48748aa81a7230203ec37e806d10da35ea042c00500561f4c01793fb011a015c3e782d3006a0214049c05b1a721e449dd408da80a00be002802b0fa600bc046408f8bb617c475c402f80561c4401780390f260972017c057005600143e88a1b0f5e1f3c3e9877704ce03c404782d303aa00bc6ab929f0f1e4c82017c0050056015c57787af15ee2bec3e887cf0fa600bc3f8850115e2506456a402f8f6e0bec3ca94c9005d023e002802b0fa2015c50d87af0e22513c286800500561eb43e88a1b0fa6099c02b87770f2601dc789828280ef2c8458b886d064a2c9202bc07702aa00ac00287d300ae02360ea80850aaa016a02bc07700ae1b5a03bc07702860014015807727f603143e987cf01e2015c3e88a1b0f5e0a0c6728ce10f2251443e44077800a00ac3e980570fa2286c3d7816700ee07543c9929e80ef1c44a2782232a2e096a02bc0050056015c0aa87cf0fa65d0a02bc00500561f3c3e9805700ee052416940858f2600aa03bc00500561ebc02b87d114361c44a2787930f7d015e01580050fa2286c3d687af0fa61ddc0b38085011a015c0ea878d0f221e4c46680c10c7a1c8a02bc00500561f4c3e88167011a408a017d1d5216e4874a589180805700ac017931d00ae0b94217829702960ca40ab83a280af00ac017931d000a4d0402b808f052e01dca6e87cb06de2bf468b916f226a47548eb85f10bee034428c85a923a5023e02b802b005e4d04474881b000a1ddc39289b30d3a1ed404780b1065a0ec49d0408fa7f64c7403b8283069e0e0c01a809e80af00ac0179341263a00143bb8057052e01dc0a387cb145649141924077a7f60a0c6738ce510de337202bc02b005e001402b80770282350c045cd4d0ffd01de00287250e0a00bc3bb80570f7a377437a40578e0a169c0738a34805f00ac01783a1005600bc03b805705ca341c217407786460e7202bc02f029e01dc02b802f024605840028777005e00ac1ce83c10f661e6c191831705f620ac0a5895f10b220245828aff072224b483690b71fca4554054846280ef015c3de838d0009015e0b2802f8056024c017802b000a23a403b808f017a50b4045881b10560bec02b87cb06de11ac04c805503e1026613380f115f9015e40d87770e4a26cc1d887b50d3a171c9d08397052634cc11381d52ade015c69d408f830600140158077005e023c04c82a30f9608f457e4099805600143bb862f2e421ecc11e8240811f00143bb87250782001401580770762)))) (q (q (ReplayFast.packedGroup 6 0x2bd20a8c49d0962063c02d8a6d06f6130cb73414d8332130c4c541498292328a0a5cc8d1d563a8c7528e0903321fdc51e844503021a9c9a6924d2b41052670f8edb15ce39fa0a1c181087a55da08dcffb0ea904461bb87a51321043e0e188850cc220da086c431033a12ec45e40fb820222aa078c6a50c91039e34192f681c7207c47140dba8761d1a068c2c1144a1082067c5e709a502fe70584451d69028e75e84451c19026604c8ac4814317cc2fc8ea0811b0234603409fabea48da04ccb29088a2d72049cc99088a3182046cec9088a384a045cb5d023e1fdc59440859022243203fc40f071101de347958e80db1b0412b40659c5638846b68e3080c704bc09a8f9480bb04cc8014057898a494201dcb5d1d5617b475a402b8056410c096900080570494099909a805317bc5a9401b82ca18c2002c7052ece1c94b3a841e8003000400d8005104e01844304005800a000402f805c8037001400d8001298a015a00dc005000200a4155805f003600ac0ea80630dfd00ae01592768037006c0a68201176617244e14029800a000402f8029007656b4031d37100bb4cd4694403b8002050c014402b9a6a2ecc3af4029800200a40ea9277000a080402f8799031e2ecc3f086f68053501401480050002017c015803b199214943f0403ba66a1ebc9b8811c805700140008029055a00ac0a887e2805700a43c98001000a4cd43d793710e3d00a60158029000a000402f8d7514ca52dc01d402b800a000402f802b007721742928d26805700a4002871100021ddc39894b70f6a4cd42e2808d0dea043431e845104a20484aec402980521d84002800100560aa422b93350fc6017c3c9805b040234e40ea80b1028e56b408d81e92b5100be6c88a08805700a45ba89ca80530014015802900560524000402b805600140008457266a34da015c8e9000200bcae3802b000a104c69b84d90eee0fe40ed96c8805f0014000805f055a250401588fd11d100ae000802b2b8e063c93b814303a900ae00282ad1036213c6d880050002501469b87770e6252dc3da8cc30221006e0a082ab03a90006002801b00020ac433180568003001400d800100da0cd2000c02b014200ac3c9801b000a0aac0008d5b03aa00d4049402b80560014017871700c900be00d8005056a0aac15c802b00b200043988d51104e52ac430818f26e235d414f84e500764fec017805d00b6283c3b490a3231e20d407e82dd1915017601a8777011a14cc31e80b3003e497c103817880770aac6ba81d5054601fc135402b800a006c02c800100ba0cd419d827529da1bb439887350056214436b840b080a028c9cd973d01361a740ea82f900764b943cd84970ace1e4c46d405d800a006c00080299a6e016415c82b51282212415587770e62354426892110022027200dc01b13ca00a400d87830f261e443c68001000a0174b91951904f21cc4b97405d8052017400d402980362794000801b0f261e4401497231992000400d87910f2600a4a8c9723000a1cc43e788cd280a09f416c88232cad00a600d89e5003602843d3800104fe006c3c9805b0f061edc00287310f9e1f446ad87bd203601dc15488b1005e15ac014953f06ce4b245a8401b8002018c00d8329073d006e03193fb0036000400280850eee1cc43da8d75108a50142dd808b00b634e467d408b8a6618f467d4085a7f6006c0008717053a02144c34063803600040028063073e35d4a55828b045201fe3cd862f0c6614a43c487310b7614cc31e88210cf21a7c05f4063803600043d38d74805f02648eb401b8002001400d87910f2600bc031951904f201b6398805680c7006c4f2802f00360176002805d04f21cc4050405d8f26002c009902325ca0752017c01b0f061e4c3c88001000a00bcb9183250e6234da017c01b13ca006c3b08793000a00bc3de87e30e620174154845704ca0752017c01b0ec21e4c02d80051a9a1e443db80010fa2033c39a802f0552018a017c7a704fe016c4ef862b0f02027a00dc005003623a402b82770eee1cc43da8df9082609e457c83f9002e282a00dc01b0f7a001469b877700d9006e017801b0002169c0458aec805f00140178d370eee1cc41e0402f805e0004002807f073e0abc3cd87990f122bb4b9084f51b0901fe00080050f4e34dc3bb87310f6a01fc6ee8d5b03aa1c445528a0a805f0004002872b2dc20ab43b28d3703aa1ddc1d880d10781006e00080050e561d9401787bd1aa6006a068c6330f360962049c793012500ae57c802b2522366a067c7170f060c92052c44d1705028638b8cc8810b21144e18db8805f169c319401b8eca1c5c00282b30e0a1cac00083250f0e1de43c486332b06378c71288768003006c00087d3005e057c3de8cc880030004017934100370214050801a810b006c38e802f000a1ddc39887af0109006e000800500ae0004017931d000a1ddc39887b5066a09e400b801b052a10bc3bb8731005637e4474401b8eee1cc4a45801b1365018e2aa81d480bb1e0c015402f805e0004002805792e22172017c001000a1cc401787d30fa20cd40b3402f800a0004017805729e6209c6fc886080af00141ce83230e6209e400b877729e6209c33187992482218431e849500c6015c14c842e805f00140008777005e1cc43da83352d6100be6cc81d50e2228d439882790016) (q (ReplayFast.packedGroup 6 0x5c454e822901ce237c64f8c8501f6043463c40e78eae3294b408077033a25bc63a893901ce0d62114cc6f18d2319c6318a910d1e1b0403a86d282e3048c25482770452054c0c08e7702e23a0a114c2291c5509de6538c831936043463b852518b21e7c4c84241896e002434c93130482099640d8d37294228d212bc6831229090634c86cf0ba6082c104925b262612dc02d837b024612d4004822f093a052c0658265048221ac13b815304ae060474c42779c6209ec703424180b6032c1bd81230482054c12b81811d2d090670284bf0481099625b805b093a002411784b506f64c4c0a580cb04160824091826504ce095c0c0827590d632ea133c86b18dd099665c8c6d0302095e1cf9010829712a40a5825704ca054c4358e8a84cb21ac715425790d632ba127cca319721d5c63642419c5e06e46a0423d858e213a07dc0752bda32c421e818f190a08f462d84bd01f506fe41681be847b1d5c1b98c5a8453385c6328b2d17b2071c71141bb83762ca2113c6e1282d08960f288ee813302649ea4201897e2c520a4c4fd0d8205220fbc70f09d107c63f8886283bb04042ed843926fe22e445f9323267e22a4042942b067e04f20e5c3771b9d070e5708ae7168906ee5ea8c611c120564706406d8cfe01b20dcc0ff0a76228c06596968307032c09d89590b25050e346814282f31224464415980ea148c07f861712da39ba0a8cb4715c62b9c596414b9c5232b45738e888293148c4db41438d82060427e85030ea9046e989822f1d82384cb418c968223197c97f410f981a229c078c0752bf1039e25c84f0801308cc0044099895e5b9a049c5230d161b1c0d188110d563eda004c235054200240498ac516a202644e78a850c0608bc5ad8b5515be066425a80f1168502660048093158a12d45a18b290132052408f818101cd03c62858b1681cf0a845a8868d045e2b7c97084cb162d024e00482a1093a024c4e78a850c0608bc0738ac715a22b2c55c84b5096e2b0c55f8abb03ca0df44a68ac1103e288c55e40e7812608241178a850012127425a84b726b6016c08f868301460df447484b901ce0664078843d023503c625a89cf0c060a845958b2f164e142c58940e791d21a6c104935b023e12dc25a822f139e180c54282a115b6060408e84db14820e7c56c8f370836137a049c00901262b4c435879115a1024e004822f096a052408f80930292047c25a886b0f22028e5a68b3515ce2ba2049cb4f15d62b9c59b40098542024c0518bfd0012273c2e98603045e30045c880ff0a46206c25a8bed03ca359a004c2a10126028c5fe8c0901ce1edc39d80f11722054460080ff096a12dcb368bed17aa0024a198be5178e047452082dd213903c6150809301462ff460480e70e761edc9b88bc706ee12dcb36809f08c20e7c8e640e78146024c3c88c068147024c15080a30f6e0e1c25a84b70286016cb1980f1045e23a469b84b90f3e043c0888bf303ca039c5e441119a6e1e7c47484b910361a6c1c3849d10ca24bc4d284f1084e4e5495d410f91d208bc25b805b028612d45c7811d09b632a452d8b8a81e3028c1508093028612d41c3849d045e21ac6098bfb184a2e740f284bf01fe22b469e88271121028e04982a1096a050c05184b700b60dec0a184b501261274117879118462e6c5fc8be101fe079425f8a771a79039e933960e815f302c5f78ad70e81028e542822f103630446118bf9173607944564093815e03c411784b5096e00241bf81430292052c03a85f9012623a469b84b90f3e04445da819901cd024e2fc80750d1a024c2a48e6d0146314456640938d1a3264648809318c2324c39d87f70302043a0a5c2a1191a39a47048ea31d4a066458180ff0bce1a0c0c088c71196052c3a589a70d36206c69b93c30f3e1a944a8939681cf38347368eb72b36039a088cc91022231520a1c57928fa19940ff86ba81e302bc24e8387045e05644e7869b0ba6180c10480f100ea23a49ad84b9028606642a488bd084e10f495d87390cb6369a0a1c8e9097201d41c3849d02f2319c0a18cb082f323a425c8d370f3e206c34d8387093a0444627843d09e224d44d38857272d03c634d8209139e180c2e983870542127440d84b51a6e23a49ad879f097203c40bc8e791c322b9c7694179833223a425c8d370f3e206c1c380ff10ca2ed49e1892f12ce269435786a509e24e5c57981b903761fd43248e1a81e332746318c9f087a1a0c0c084f1125e24c44998935267e1d2c94e89a703824e5c32f87f501e216c20acc22f015e05644358151096a05240bc85491df63a4c5738e3082f332dc0888c5e82b308bc05782a110d6329425a8e811c4205245738edc8293014434881ff041211242cc8650815f0a84117879102923aa464b81511d76189c0e380af084e3b2439c869b2575054615086030af251f4028866704160536937956f2c8905263c8822f054205344e7869b1036180c1048159033205240aa8e2f087a4bfc45c929d254e24cc4a581511d2105264e785d31036387c76b8865125e05449ad814882b30a840ac8ca282ab189c49580ae829b1e4411782a1093a12d425b805b06f605540ac8199029a29b41ac84b9117a10f42258e3c82b312dc02d837b096a1274644810d14da149462e87f10f3e0b744c88003196a07fc99941559c3e328c73f815383ca) (ReplayFast.packedGroup 6 0x273c50e85d301fa131416642ab8a7a3fba04dc69b293602540088017013602743048765055503be5248aa706a62acc1c485f10bee2a840778a96871329245068a4915662a2c9ef8981254e54bc53e894b2a762872077c09509ea13e4077860086a7526c1a980092a7608e21a9c05b0de21b9c3ce83530b4e273c264952f14920e1453e43538de21b9c3ce953129360d4cb658d18870b1284000438389da00021c0c36706b712dc02d4353812a13d427c8d2c86a344c489e83d521950d3e37886f30dda1b9c232434d8b4e1b3a1a4ce6f1cd213f4735434783de59921a2caab023d0d0e3ae93c08683179c2f08ea8867f1264201849a86770cec093812f20c50cee858813520090ce65a4967d0b3e193a176c3dd227907e60fc82ed09350cde0c081e524d20f6caaa433589c60b5a196cc21020e2f2a0b6c16d16be2d946658b8286571d4416b41f1a1f207c41ec83c321990c9640e88c2863703f4a8a42d9a38e20d48eb42d191f214720b6c67b02d90b3e0ed895c859b590cb56416d82da3b7c2f68ef2858b1b749ea42b98fea0a5a15bd501053a086215ac6c718825402156c7512d990aae27b84f50acd0a9632586de84f71a7413d42a3903a1a74b63429d9b862d2c07e8c86853703f45c242638bd63b820efc52b0a5e18b2049c0ff0125005618c92bd03be00541314299941638ba14bd62b24ba074a149cc8910d2322a148c38506ee3372147c10121550a2e04a8a1b175a1c5a0a9c6a116ea206cb7a935702a6211a144c5310cf2216c2e8413d86ee040409e40298bf600a213ec5e51d7509ee40e93cc84f309e42f1893c84f3308c2fa8c0a823709e42f7811a84f3306c2f18c1482071fc408142778d92000201dc5f1007509d63608b6c84cf176c0dc4265855a0ce2127c27f0881008e0928022848319fc9aa4077894201da0a4c5d50291021621c808484532f44afa409f9122027a109c92d10ed05b60918a7a828f051c0b641218c7e04820f8c3d71b11070e2ac92d2837f06ccb3441bb8d3a2a7a0d2d52f161505060a08cde82e316a443c4159801221620a9c74d0349054635f88b682971a6ca504143a09218d208dc5d71845043e3d789170446218a07dc8570f1a1e0c3c540e78cee549c43040bf9482136c0f840af83460fb2051c5e51d59022e59f80fd06b501de25f8379088e2c52032d33302f900ee35f80cb1489002603b8065096e016c25a8009011600ec34d8264807708bc119803b17fe2f545c88c09180e300c3fb80a3046a2b12051c233019617cc6b58bfd24b602fc600403b845e00ec05180af033208d4594811f2d022d72057c23515bd028e11a8b52807708bc09180a3019602bc07380fb1c2a3b0c755803b1d92060427e837f021d03ee0cc80cb01f60dfc08d84452d0a4bfc9a280f0823717cc7048e0f186a35ac418944a81f73b04b408e1281cf1a6492d86cf0ba6039c75e80bf1d91039e34c86cf0ba6496c0cc811b017e3834b408eb6817f0dfc06580ff0aea04ec2ca88a30d4e3592057c0cb18c2325c64c8c930be61a3c0c087f7251635ac2ba8c4c8147382c6478eb5095202fc735868f03020794a0e8cdb1fb63922045c065096e016c25a8009045e08cc11a95ed26261aa40458bff17aa2b146048bfd1802300c06586810bda13f40a1408b81462d445a98b5515be047c0458b5d033206fc04040a3814606ec06580af01ce3af40ac8eaa81cf066422296852d02189c75b40af814632446468c99192630ec2ed868d0285028e6478eb51d42071c756406580ca01de42b93ac80cb12dc004806500ee028c07d8233046a2b444358ad2814708cc11a95ed2626047c56389d3157e2b2456586a915a61fdcae7879f199101de03284b70012028c07d84b700b612d4004822f046601dc0a580cb015e039c0f281510be621ac6388bce82a330442f68c711799052e60e886b183501de25b805b06f612d4004822f0466127434c925b0d9e01dc2e980af01ce12fc0dc8c2510d6308a073cba517f502be5d58b9c8147019425b805b096a00241178233093a57b498986a906f601dc06580a301ce02bc2f6814b183e09ec5fa414b8bda032c33f84fd029612fc0f281b918e22f220a5cbfb17e6050e3fb8590815f2fbc25f80ae81cf2f6c21b8bd281472e745cb8b991726311c5c687f71a8901de60e8bd9172a30545f8843f0ed9019625b800900ca028c07d849d001212d425b805b00ee039c117814b02a208d40a1811e82a308bc11a8b3506fa054a0a5c22f00ee08d40a58ae881cf08bc254823502a101de25a8009045e08d4af6811f02a21aa403b80e70287050c0e140e7965e2cac59381e504262c4a03bc63715d62b945708adb0fee01dc36285232b9e259c1c0879f0a4a2b72051c065096e016c25a8009045e127411a86992626047c36780a306fa054c40d80e682a7047c051814b10d62cdc0a98b4e829721ac5754065896e016c25a8009093a090403280fb8d36206c4e780e79a6e528467b406586f608bc11980650296032c073819902e203ec1148e9710d63a620b8c4bf1296232c95388a9125e03c456b84f081f72e8470340e7953a093c13380e704e901961bd95ed02e2032c07d819900ca10f40a982291cf6189c74642298eae5a047404065845212fc4a588cb254e4c244978065089613c2114ce071c02071c6ff40fbabda))) (q (ReplayFast.packedGroup 6 0x1d2c49996e7093e129474d805b19a21e6c3fa85611de513d635d930d0b0913a600184e905fe0bf47a244e99ed20c0c79f44e589ca0f3486e83072021132698984c889cb139482582ff2075139618683072315134e269830d05fe3e5a26fd057060e465a269cf99060e3f12268c7a709a20c1c82a8f99025a400a268c02b1f891326150879c8793199c33a867307590e361c69123225e0f248924391860a0e421a1c77f07810046008834289630044aea44af802250a207dc01101f5129e00887c0893300443744497802233220d7c011035d12560088752892700444e1448d80224a42242c011094d11ae008944e88cb00445054463802223320c9c011032511460089450889b0044733444780224dca222c0112e61110e0088a02888300449794437802259e220dc01128bd1046008958c831b00440c6440f80222702205c011139910160088f8087eb00449d5418b8022062a1f6c01109a10f76008932087b7004496143cf8022497a1e2c01124850f0e00892408783004437a401f8022007a1dec2ff1f610ede3dd9134876b19d433593a6874759bc7538eb90bbe3b121cbc443113a34221c9c3931e863e141e98f7887270e4c2ff8f4887270f141ef8f7e8407191c101838e87230e4483383d320b50e461e283df20b9080e1f083d504050e3e3588236871b0e348d483c5233d0e361ef83d323350e26398841e86a71e04242941a869f4324180900c853344b4187904685173d1c35d4203a8ea46fa052c28b040602942ed85e51de50296052828b8daa0a2c2f185e716dd0a2e36a8b6b0bf63b9a101cefd089a17c477441f1802209ec26841438286466489e4179a6b63534101817883b706ec1c08382837710f424f82008373127c000411183e2362a077ce1301de31b408881b881df03bc1178e38822303bc71c8111046a2cd2088c0ef1c7208cc4e7822f17c2384c2e98c6d022212e40dd8e1f0d1a01d40ed826983325ab416688c909de4e3a0ddc0ef1c7208bc636823317c206644e785d31036496c1508e2f26fa38a20dcc01101de38e41198be10332044425c8e3d03762cd413480751c3e1a6492d82a10d9e38bc71485d301fe06e42ba805b2786216c4e1426981de38e41198be1097249440edc0fd1b5906ee07782351c71044600880ef1c724d8c0ac40ef802236b4709886d1c7a23a469b84b901de08ac0f49647142e2f84536843102f238d408887b30f62134442c849d096e0c7402d941506ce000c278888b00ca24dc2e98e290f3a26244dc962b1c3d0446709886d1c7a03bc0f481791c6a34dc717891902221b84a2a41798c7235344048e43261a12dc28841118022384c4368e3d01de285c1158be114da1a2469b86bd022205eca0088bb253a1d2c4c2936727be289c3bb84fb0bca177471486f5166a06ec70f411181de08b435e8e1301de08ac5f0886d1c7a285c53684310d1223a425c8dad0d922cd412681010bca291444580c5093a3462077c0111c2621b471e88e9097234dc63680ef09b604445f080d52dd2201c4018e3504623e044b28b348223004463680ef1c0a0794709886d1c7a23a425c8d371b5a1b2434495930332232494e81110002353442c84eb09421ddc71a870d09a2200c0e2805b27f23e04392872f00d21e6c2e99735294504460088c6d1c2603bc7028dad2b26232c47c88c7123a07944368e3d11d2136c69b879f0972206c24e84b700b6505403b836708fa33c4a54835d074a115c083825f07f210840f9829881df384c077817917c103be0888e3501de2cd466896bd0fea10c40ed96a9265d076e06f886d1c7a33444038a351a6d05e60778231166903be0bc80ef1c6905e6709811190da11fc71e40ef9c2603bc0088e132d7a130c66894cd1006201c14c40ef90da38f204dc30f225502564358e30803b0254a224011803a29cc008409583f6112200ec01d069e1bcc31d86e716fe25dc1458268802f12e41ac84e6802354ec134801d0022005c550834f2a5e29f427a80951ff227a400e8ab7054208cc1178a97140a2a2c9b68a1c802f1bb437986e70de2241c04a84f7046a005c937822f03b5005e00e8aa310d62a0a008c01d012a1bc437986ed0dce026c483925b0ece08d411980ef0dda1bcc37386f1120e025492d82330022005c11a809d2a5e002400e84f510d62a644f58a7f140e2ac42f584fd00ea54ec7f18a1f09d605e44a540ef8022005c04e801d09ea2a345438a8113f2277439d84fd14dd026e04d809515662abc92d8a9709fa1b9c376801d0ece2adc34084f50022005c11a823313d2027450285ed00ea3fcc41788352c4a25ac4b7927511120444484409b803a1b241a7401d8136526c00e952f2a76265a00ec6ed0de6007437386f1120d007600e80950c22273a00ec01d01375bd404a401da9361bc437986ed0dce0074502809b045e241a04dc01d29360d4c04d879b13f9026ea4d801d140a0254524925b2936007427a83f714020d4c25b89fb09fa526c4fc952f13ee27b44e984f513fe076c4f980fd093e42d200ed49b012a13d427c801d09ee005c077869b013657ec1c4881b160208bc4e7947d032e06d42e989d703b617443cf815911d21fd425c840d25ea4aec0f087390f9a2694953821513aa284c50a848d13e90e2e07e82cc871327a427a809501de026cafd8a9700ea2a2c4ff89d7045e) (q (ReplayFast.packedGroup 6 0x36bc0f281508837586c40d8e371c0e38c471588d51bf5064e0c9886f2c8e03bc9b88d372dea1e443d580fb28420ee20c9c22b03264dc404f4193893a08ac0c9886d045a2cdc43780ef17c638dc25a835b26e2381c4ed837b1bf604344458e210be2179471585391c61064e116886d03262cdc0c9886d1b5e170c20d85008b8718e40f48a430b2e112220dc20b06e621b4115819317c6127425a835b26e2106c70382dd1bf6027c2308223212a043481e8129020238848d2860b1c61064e40d81930a010eb62ca84c5097e12d46cf404da942180200ac82703564dec35084591a6e4aec3d580d50ffa013400a83ac8b2b00246358c6110de21b40778c6f1a6e12143c896f50f3e318c632862518cd160e4368c6e8a5f35e45774247804e091a28cc5472d86049482a450190de03ba25ec00912fa3842081c10300222e6c04c835b045e0002081c011173608bc04c850100222e6c11680111736301c5fc8bcd097a0b742ca81e901322b441cf8103029603cc0808c230a32463c001820b266640e40658c1a8a3314bc2be867b2b05052e0a585c51e4e160a0a5d191080e424a081c4d90206464204cc099093a00445cd8c0709422fe408dc5c7075d026660380111736234c0fa851917f100466038bcd029629b42e18c311022046c0dc800902b21c343fa80ef085250745fc85e91846496c11a8c1115a249cc9ea8099118e1294330874b0926306c3d981d3002230a22f4c1ef0012056438684c30346041cb5188c91196244447c83ff074a126c16d877b07ba08d442e92730f3e0d7a2e1c11b03720564386814b14da068c0778d37103608d44e7880315a249cc2e98405179a585c04c8c230cc229a49e1411b829608444368c311a6e23a40bc881b185219f426d8bcd19a21c3440184051846041caa980df0235052e0778c07104e08440c78bf903ca12fc24f8681186234dc0bc8c29179a052c0dc868500020d6c0ff8367017e0b74445842b1a7a000c0cb81070d76308c2bc85c3183619e42f4869d18211a16603818f17f2127c3408c31029606e45e68d3703ca109c21d8ba9242230443428c230f661ec41f6935710b219941ad81ff15f24ccc4a1414b979a34dc603818f17f212fc0f2882702b208d40a5869b10062b449398777078203f453183248d03301c0c78bf9093e12fc0f28479087e06e411a8ad124e625e45e6467ba66658e41118f6a8cef05ec2cf4663894a128c7394661894a234a264ceb3052e3aa217dc2fb2c050d4e17d84c8868f0bec1a941f985f60d1a02dc1f900b5095617d8254896312c402d4651a84e016a23dc2fb08f5040e17d8102817f0bec05f400585f60012326c2fb2a31096617d82588c970bec669464985f62c1a31dc2fb0e1118d617d8b0e892b125402d44938926016a315c2fb1471113e17d844e8c3f0bec4bd456585f61592293c2fb0a4d0bce17d82f28c370beca7b461385f6283a306c2fb25a9181e17d861e82170bec085460185f628d22ffc2fb2ecd17f64c7805a8bab4dbc02d45d185f62df22e4c2fb25b1171e17d97168b8b0becb8845bf85f6578a2d8c2fb0f01167eb50805a8b33587402d459585f655ca2c8c2fb2bc9160e17d858284d70bec135457f85f6508a2bec2fb0fe1156617d94768aab0bec972455185f64c1a2a7c2fb251114d617d93c48a670bec919453185f62712297c2fb2565147617d93008a371e2402d432f865e016a191c32300b50946128805a84bb0bec12e43218642016a194c32900b50c7e18f805a862f0c5c02d40dd81ba016a1cdc2fb07350e7617d839c85e30bec178439f85f60e7a17bc2fb05ed0bd617d82f48a231e6402d44b7901205621e1c3c300b5111e387880b2a6d0c6e22385ce837312dc02d879b063632f40dc81f51d350c6e2888ec506363a6c28cc49f01dd142631e86ef1ab106e6077850903723b12288c0010a1312dc1ad450390ae035227bc4a52dcd02662608098896f3b1425b84a501dd12de28080ef09ee12dc65e44f985f609ac8c744f785f63b140778e9b2bca37bc25e84f71e1210fc27c84a10a0630b40f28525046234f45df8b828a0706ec07744b7896e3b1227cc4f71e123b146f78a6d0a063a6c16e890f096e32f227bcec509ee32f427c88e90636136a27ccec5094a37bc27b8cbd098a140427c44f7942e13da281cec5094a140227cc81f1d8a0becaf28def094a3a6c16e84f9037630b40d58459011608c45c1408b83ca022a27bca6d09ee08ac6164501896a000227bcec5036e13dc0bc8f0289f3285c65e442b897e21fc3b8431b83de12d466880010e1a03bc252842b00b61d743cd84b1031e20942498a6d09f2112420281a3170615cc77e831b014a4f0a215cf03096a00042708cd10fea217c6168231096a0004252805b0f121e6c2708f0319a21fd442f8c2d0e1a0e0c0f78b831bde03f4215818f101a124c53687ef0f3e4f5424d82d1119510ae6f78b831de63c0c668870d0fea0fb4246842b14da4f54463874b03a63b7c151874f16c510ae3508ef30356116442882ad05461ca41d095b908563db227cc63903de12d466880011016129402d93312d421e6c2588493095e094c3d98417093512de74d849f045630b421e822d14a637bc25e84f1125e246c00084b700b60b7423e83a726e229b227bcc2d03021a0c6f784c1045a500452988bb253a) (ReplayFast.packedGroup 6 0x1cc63584b51c061dc4465881b10ba23e43cf93651b5503de0578009010a08c45ef40db81b603bc0578009010a2f7c03984b502a5036e0578009010a2f7c039806b18d6384424e80db096a08c44748e03166612e40f28d3d01fa36aa042c0af001201ac6358e11010a06dc25e849d096a0d6c701820106ce36aa042c085015e00240358c6b1c2236ac2628073103e12745e184b51c06252c10081e506b634dc46388cb084e51cc3cf891d11f211f41ae94a9074a097c08383f9084238b40f98404810b021403980af001201ac6358e11093a12d41ad8e0300ee08046778427148d02160398009015e38441ad837919de115c04240db801202bc708837d06b5021603980af001238441be8a4701dd01ce05780091c2238ec08780af001238ec0398bdf1b56052c05780091c22112c0358c6b093a0e04100407380e624bc95380af001236ac057800900d631ac25a82311c0615ec5994073815e00240398df7035601ac6358e11093a021421380db096a0d6c1188e0316660dec4138dab28e6022a06dc0af001201ac6358e11098a36aa042c06b001202bc708849d06b608c41d6957b166501ce05780091c7601ac6358e11093a130c219807317be0214278835b04620dec5994085815e0024708806b18d6068c0424073815e0024708806b18d6068c0398085925e4a9c06d4073815e002471d806b18d6384426180f7010a097c219849d09e212d41ad8e0306f2252c67788c9253a01ca07bc0af001238440358c6b0346244c26780db8ee2052a039c0af001238ec9bf806907de06dc230807306c601ac16b8759135611aa039c0af001238440358c6b093a398c0a5406b801202bc708849d04562f7c1168b3300d601cc7168113022a36ac1b993711bee12f40ce84c109e224bc4999323253a4bfc70e80db1c7611844088a4b083202141ff817b00d2097c4a483a5035a007c07b860b0ec615ac02382d481ef002405780f71c21043e43580ee821b215c54d4073815e0024708807301ef03bc0de80db80d6088c4744073896a4dc42d6806b045a5c741dc80fa80df215c423406b815e08ac0359371097901ae057800900d605f46fb406b86b60024057822d16661274708822b17be12d4701837b021a38741f7806b00de043c2428dab28e638b42308101212a3cac1a3406fa62a5ca2035c0af001208ac077817d1bee12f40358069029602bc0048e1104562f7c0ce822d16660e1c24e806e80d702bc0048e1104562f7c077817d1bee067425e822d16660e1c24e806b096a380c037c4bb09e224cc94e819280d702bc0048e1104562f7c1168b3300e633bc03a8e1d00de082c10480ef070e127425a8e0302fa37dc25d819d09e2036c035893304424a74a2394011c761a0c07b8e330276510a035c009015e05f40358df682fb06c426c972880d702bc0048e1104562f7c1168b3300e633bc03a8e1d00de082c0778387093a0fbc25d84f1125e23d406d822100d606f407bc0af001208ac5ef822d166601cc67780751c3a03bc34e8765038a03da035c0af0012384425d822b17be08b459980751c3a01ac037820901de0e1c5308a5f024a04ec713925908da38b4719817f1b561e941af82dd05be4aaa09dc0cb06b503de05780091c2208ac5ef822d166601cc67780751c3a1d94415849d01de0e1c25d84f1126a22a409d80f702fa41920e2c0af0012174c2f387e51c5905f605780091c2208ac5ef822d166601cc67780751c3a1d9434e882b00de03bc1c381e901ee3c8482b827b05760abc8159037038a53a483d817d10364e820e2c70110ae41f207bc49d015e0024708822d16660e1c25d84f1126223c4497891b264603dc37e831306b503de05780091c2212ec0e2822b17be08b4599807300d601d40378a6114be12743a3899501ee10041fd8813075225d443a8dab03ce0b820e2c8150e42100207bc721132a266c139897f255a03dc23e83a91101036e0e2846110561d9410b812520ea414415d82af204a036c8194217a14a42fc15d82af2112423c06dc6fd2e721c8406d41c5a15e049483041bd90d638ea0c9c009015e08ac5ef81bd038a4dfc0bd86831c764d6c719414b896a380a057c4b5015e064c2ca814b1bfa0d6c1158e1510d203bc9b8822908c2368416e822d165209ac6d0861313ca46320c9c0af1bfa052c70a81e5042221a40778da1002e4ddc3cf87af1c1a041c10b86d10f22175c705414b815e14e45ea8193029607940a980ef02f2383c28786bd0cfa23a425c93f90d96068c4c08df5254e035410b8da1100e200c08384651c19143e05785e30a1e383229cc0af1b42052c0cc86890326079405784cb083603bcb598e0d0a1e4fe40bc8e0e8a1f02bc2e985f50bde17ec7048e0b16521a742bc8b3113920484a1c850f003d106e40d8d3724aa1e44242879f1c1a382c3128e0882971654116835b0b2a02bc1158bd503d22ca40c988e91a6e285c25c857d1b420b741b480030d76106c077839f0bf646540a585bb0202383220dcd370f3e206c92a84851c1a264470441939bfa02be28084b50326165443680af109a1e44205925502a102be43681930b2a12d41d6841b13525bd492a8b371c6e381c339882703ca18146fd80af1c55106e3c88193096a0eb41ad859510da106c413852510c21eaca10815116ea03ec32587e9109105467038e311c56))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba0c9c1032c0e2b120bfc5eb1d4d05f606c839282a70b4c22e414b8916507a09dc8270849045608a915f07aa450a08ac3e907a247e2089d0fd21a60f4c888410f821e45948a283d521a9043e08791fd07a2445a087c3d307d243fa086c10d16b217cc0dc410d8be217bc5ad40f781ee09f45ad40f781ee3ae42f38b5881ef17ec2f18b5481b706e4ac58eb28117325464885e3192d01de00483a3002201dc0dc8ca30bba32d203bc009011601dc2ef8ca0811717d42f18c9c810b0c9c2ff885c80ef002465980111d7101ce89590e707a24672012c0851421005642b835b096a01ac004807300ee022c230801503d209ac012960110ba4c3441083dd07761c441c682dd1331022e1158014810b21b45de4077896a004400480770456021203bc07306b612d40358461011607a4012960110ba4c3441083dd07761c4406a402583d20094b6083bb0dd601da012c77707d6036c98b96b90e2208b4005803907820e7c012833481b701ac06ac20913e1022e0088009010b0a4c643407780ca15fa039d371002b0044004801510de21ac65f4015802200240dc886d198100460358009002a12fc0f2807300ee209c437835b10ba1e7c042925500220a7c16e8367295206ec07e8103046235d2008c077104e217404287b30f624954039886f002a01ac004817907da03540088ae703b637aa042c077104e218442e808501162dd43d687cf01b6118a045c08500ee209c42e879f00e621bc00a84bf00d605e40458de5107628cc5738b230462040a045c077104e21743cf835b00e621bc00a81e5097e01ac16e8367295206ec07e8107020608c45bc408580ee209c42e879f06b601cc436801503ca12fc0048085053e293cb77408580ee209c42e879f06b601cc4368015097e021404582310c55022e1ad808b1bce28cc1188b248117079416e94a9046203f40838b7a810b01dc413885d0f3e0d6c039886d002a079425f806b010a06ec5e78bb7184902161ad807310da00541b38de7179e1a244a592a71302289c3c88de080ef01cc042819b0422005423480f680e70d6c004810d03720df403b8115011601cc00a81e5097e11a41088bcb05ba05e469b80bf0f3e044c610832d021d044e69b835b05ba002424e87b10f660fb4089891f08fa0e941fc83c50782192c57c870f067a115c6078c27174e1cfc8dd41139a6e1ecc3d883ed0f3e0b740358009093a23cc47c831126ca0d7c1228acf01e62e9c22b93571092199c936864a821b01dc1ad8073022a022c00a8009021a5bd45e582dd03ca12fc234821118420cb4089810f86be23dc47d891d099e0984356810e82271e7c9bb410d80120de40868ba680ef0d6c08a8073002a01ac00481bb15ce01dc089837d1a2604340dc40db81b60faa08ac08b00e60054042806b00122f9c0dd8ae71cbe044e004835b109a1642045c01508d2084404584db11d201ca045c50300e70d6c035808b087e00540f284bf08d20214004849d022604ec039811503b60d9c5dd8211167a2b3c41380bf24aa2ddc08e81072126425422a839a80e7022c00480728277044c00a806b011612fc0428009093a08c409d894b15ce076c43588c70372247423e83a51bd236d421b852482770054035808b08d210fc0f284bf001212745e583671a7a0cb44d480728227022c0048073002a0b740458113022b1edc00a846900d610fc0f284bf0422002424e8b2106f634f45df93768227005416e846900d6022c21f80850422002424e8209046236d45e5882726ee0804573956510c20d8c2df8de900d20fd421b87912b02192c20982d2821f041c10d835f0cbe23ec4b085b881170d6c0048df1002a022c00481e5097e01ac24e81db06ce30bc69e82310535022e277800900d610f461780851cca37c441381ab084e005425f8469093a0d6c324808b04622e12057c4230841005625a8085021e0054057886d1c8902be0428015021e02bc0a9819a802b043c057811304620354428870711d212e469b879f10de00545a6880308ca28cc7484113821e044c413821110da21bc5a78e9f10ba49543cf801714663a4a089c231015d043e00480af010a390408785031d39043e004806b087e01cc04280091c82209c1ad80af04622d2c1bd8211093a495429295cd053a3a3c3cf84f11a7a24bc35792a7267e567410c40af80d6002425a810f17ee10f40cc8211093a0d6cae68dc306ce13c44978933254e4a7415b96a319d63a3c74a89a902f202bc0dc410f90de21b425a806b093a043c5fc8e9f087a0d6c474817909723a5c6e28ceb06ce3fea087c4b504224ddc00b879f0f5e044c2428791021e04ec08a8bf317de18945f8413b9b7e37043128dbc822b0664035843b096a12741b684f115e624bc49981e1254e4a7472196a319d63a32089c86d096a01ac24e8bfb1b8e3a4c0cc843d06b60d9c43f96a2821f4ddc3d7879f001223a45ba84850f22136c54d876a81b7100c424408586b612d404283ef1361021604283ef042212d407b4085896a1274042886d00d610a40d1886f1be63a7c1b3842a810b02141f7821111d212d406d80f78816586a06dc06b0852068c004849d0372164421580af90d63a72042c3ef042226aa039c86b037101ae00480af00d6036c2138073010a2f7c63580f7034637dc40f88572e0d03de1ad8009015e03dc5998e1100d6) (q (ReplayFast.packedGroup 6 0x3da213ac275060e0cea184c30905010db625180be846f586410786b70c35080e1018647071e08dc18091c5078e473a11bc203046e419a1aec7d706020c348d64237840608dc1e3905c86a31f5c17f90408537411414d906e86133c741848f18868f154c418883522cd0d0e18490268533305c14c8307060640b2193c27d06120c9a19ad101017d0c9e1de8fb281bf0cd41cf80031aea206c0bc811f1652037c9e3822b16862b1425181810002082486e40df91d212e469b879f16b20cd456f82390d42037c5a184db03ca1164a54832718a1037e06f8534866b0d9c1b58b5a84eb09d482f432d865a177c2fa8e2c865b38742f18e1880cf19c4336863f00cd02a60548334813734c404d830706590cee892903d061e468219ad0011ffe0c0c803432d860640aa178c5b12a86186a16cc2d920fa20c483242d9905e28c215bc7df03a909de15b8277061a0c1c26f883523190ade16c8bb906021f548d8427784ee413417f903c84ef09dc41a829b85fe415a13bc835208909d681e83032041026e04d9044803300640078ce284c31f4424b41c7936a15520dbd6c52e9e0034b0c82f0834f4c5c0ea415580ea0a6a08dc2750fea056205fc0bf034e046c20d8e10823702fc3c88e0b034e1a6c08d8123045e2cec4e7823318c231449898e0d0ba62f543638e090332148c34681551f6e278c40788ce834f046c05f8e15034e38441308e0d036e3184119931317aa071c7044261817e069caf68e10836f02fc0d3822f1c21069e05f81a71bea3854343806d0236063c3c893711bfa382c5c08c60834f02fc70a86870d9201b408d812300d61e44705899d18c208ac6a381a6823706dc05f82611c221e4408d8e0a84c308d40dbc0bf165106b605d855482a338c42258bda827f0d9c25082dd09f102fe09f80bf00d6000422f81a50942380a05fc235045e08cc98995ed0f220544035815908be0694228878308162174aa8961b2b721fbc00b80bf0c962794add806d023a1e7c31e86cf06ce3564335826103aa1f5c107931701a22a440f084d1035a0adc9c98b37165e2cac41681991781054603580ce827f01ac364813f02a208ac0d281a78f22117c135878d0816217420889e516fe14241308d188237046c09fc22d02a1046e035800100da01ac22f81a5174609ac42c8dfd1c1a279420595bb05ba175c0d391950e2a0c34821406d80da2c4c08d82351b55046e6d0806b10de21b40778daf019f2dd442c406d819e36ac6d0850100da117a071c8a3273e2292067c0cf045e313a067c06d019e117c07740cf84662f140cc8da1019e36942f9886b1b5e038c6d3857501fe206c9e140e3819e36946d0886b1b5e08cc5e2806b24b6368c34680e31b3e252c463874b096e36a436084fd25ae1912071c06d04662f1492d8da300ea1a340678da51b4221ac6d7869b0be60e1c08d8599199e03146d4813f0d8213f445288a709121d2c9c68427086219142a580e31b39046e1198bc524b6368c0678da51b4221ac6d7819902f61b7c45d874b267612dc6d440cf9b4208bc62781230f220934077823305422f146d1819910d601d46d780cf0d362e22036cda1023606dc0628233178a09dc3c893131b4a353c6d195ed1b5201d40368da684ef03bc4358daf0d3634dc40d89cf0eee169ca508942823736ac6d083351b4201ac08d8350836f048c03582771b4a0cec6d583432e5a36840db8689130a4a7468c817b28020cb46ce433b867636841bd822f189e09dc6d280cb024601ac827839f2bda369c08e80ff200d0cee6d0822f189e09dc6d2833b024601ac2508d9f03de4a6cb0c8cd1093612e413082530e1a0ecc133839f0736239c40696131b4d09de13b8d9f0676048c035879103de083c1cf826084ef09dc6d587910676048c0358da1073e128411781d52d7200e41a342779b42128413b4347aade1e9a13bc06b04ed0cee03583471b420cec1a8c3851b3d0cee1a38dab02360cea1a3c23300d609ac0f793fb041e16c4a9586392826155208dc06b02350d0e1a18bc4865b3684364806b0002128419643439b4208ac19a433b9b420cd6437815101dd0cb60c78d9e82a301ac0d28791082221645ba858310da05420f3c5750bae131408381e70432519432f96b4864f34dc9ab83250f620fb218ac4eb000104f62f3813c83070dfc0c140938bc2024a189d61719890c46019963e80b712cc02d4147807e051a170c7ef0781060e2f98182800b1f4c002402d904200b216fc107155a5ab215bcabf17b2099c5ed429d8d9e19944e780510f2254ac060800903de0eaa14dc5ed05990a4e5868b7b15d6041c59242879b760404736427d8df23eca130d74f2035019e033801e82d70a1c18a412f8676413485081292395018e02e816b00c604ba0d5c051277904be0978fa080bb06ac02e40d581aa226212fd0e30602405a031c0630a8e05aa127c4c91d8108a67b986ba80c7151c031421b8e4a0d0a10bce751ce211e463f41f38b761df206ac24f072d02de21380d5016d033e06788a3254e4cfc4d641e7a54e26044659309144e195cb1641db888a50820e2c11f16a213f45a941bd87ba21720d6c56b23c6415c8f08a711fb104be09781291f3106ae096851880bb5b0c09b805c83371f3c253411389b6139c089411586a2045487583d321ed04561e8888282270454089406f8cca) (ReplayFast.packedGroup 6 0xa7a043c57f00120a7c043818f041a0b6616e83bd1cea21a4738420d87aa01ac8d4838d07d256ac870408787aa01ac0438ab5041a0e441c6415f889e15fc00a885707aa218c43087770f6a192c2ff8669104e1c3ca309495068e057c26e830502b60b620afc3d500d600247638ec91d6a3b0c755967309fa4834905837923460fa40af922f060a40521a3c347188a452a1fdc9e507390b063fc9350854f00d405882a682df0b040b743d587aa0d6a1efd55b0fd221821eac85719a209aa1e8c77f095d06560ca80d3008a16da156c4570559012602483ce8183183c3c880c100121f7c11b81b529090ab615683ec878f1f7c02840af91d2215c05789468783458432743bd9ce60b746e940af815e0e741ad40af903e115c584884b1092333433287510eb60acc057822d03fe4c3452c806512850ece24f80ee875b0744a6042ab85563fb49118541244d0aae1558feb0a864892155c53f05550eae402880b07810bc631c82f085370a6c3e187d88753426484f864320fd0e5e840830d1ff90cb619680ee871f0fa487742ed85da0f841ef90ca85db0bb487b438580725ae21c0c457258d0d36105811486830d041a6408f811e3ac217cc23105f105fe2f7817e843719d4339866d0a52347442e41b190ba086c2cb802c8277136409d417d82fa01aa0bac41502e904ee0d8813a86f348341e991ea810f01ac04383bb13e103be05f80ee86df47248e685411f9d0d761ae90ff07c645121aec3cd079643521a8c2c30c190d361f488b286830c2c17e83e9201d04560a1811510fa0f4c1ea834e863b0604008416bac3205ac19443138d42116c1564309a86e250a17fcc4908a509d61a08ebb0bf23a8a0e0cb2901bf2ce406f8b5d038209d4008823d034a117c5a184a3074e2c5c26382dd0b4a500a0e0cb39046600440e08b5b034a102c117961a81ef218c430877707b9037e59c804b16b230cc08f867d05fe2d6c1848b4311d22c5c26d80f710b20d6c18e80de81ef0bfc0258b591a6e1fd44038803080a03dcb6a822b00210c2647484b900962d6469b84d719a22b7c58b88071006068cb59840516a90bfe69b879f00962d643c896f5090a2d4c5aa862516a10be613a8b5c85a71ddc1f641c1902210e40ce800902b21fd40e0817b045e2b7c16989bb1172254caa7937f0e721f1439d806916a2496c34c82a116a60be4a298b43283a2ca217cc0c503fa072c2c9866d24f10b4e9539323173e2d0c0f79619162e4fec26695b0838305643fa8439033a1a3c0e088b911124cfc4e3954f0f721f1439d8b5124b60a845aa822f16a615d462885b481bf0b7406f4275845608cc56f847916b108f64158d7484530d741a8421f807e11ea10bc4a3094a085a0e5d30d0a3e35620e3cead01fe323a0d3cea10bb63a8a0c9c4e10001061e13a8c3882d7056c1cf40e38e1a0562025c4b7043e273c34d822f009608d40ac86a9103623a469b839f1006234c1e183a109c60c9439783290c5a038c22b856d09b65614b0c4111822243e209cc31302723ce41f18f4082730f341e58f3281c70b2c11e404b846a0564354881b0d360024a5081a70d9e174c10f81c7018a0cbc1a6862d096e23a469b880307861c4c25c850d1346138c398832503be15b4034803503b233ec31f822f01ba007c02595a508ba0fbc201816b06de08a467681931886072c62886c101c6061c09c8b2882d705ac7b44229963e0dd41c3852e82d71adc1148f4d1eca3cfc1e5816a843f1a6c40d94a102b2200c23241c7838e00240d3821f08a6234c3bd841711d1087e10f869b1036213ca508d3709c61ddc24c421f8012353434d86cf02b2069c11a86a9043d0a060088199033a2b7210fca211082234c69b880307860244316872f0ad9071e0d3869b1036528411a86a90c7a58043678405038e0de4469862c838f580434d8159000e0c94398877707621adc31c863f034e002422981c705a6034c10741c78d6e18e4004823308ba063caff82f8834f1a6c40d94a102b21aa400488e91a6e273c4018601078a0d34192872f034e09640e381b586120a04186830f1e7d069e0d381d508ae116cb5c800b001e0bfc27f8679043e06d21b3c575020e17649e143458442136a189cf7b1e8a0f4479d41879e5a3ca41e58f2280232b140088ad3030e21b4567418780122b141a2801115a62af40c381a513ca04fc561418790d6040a008cac5068a34dc55f84a50022216406780011006201c1cf9273045e119416790a306262ae2008cac5068a2afc25288e9097212d40088ac315724dc455e8ac105ba0d9c27b83a7030d0d16562845f02060d144378ace868b2b1411781591572234c28d851115920f74435886115a6273c40185d3157a119456583130aea23bc9e181e503462b0c26a8ac0854f015400f40c38c7218fcad3401b8c7a19b4337832325d21744153834501865014388866f001218e403e89af0d6a18f40429601080a006c2d543458fa61cdc23140c3a59e1adca02820e80cf1adc35a80c300cd072e08f834503963b0212ed763064101f612e807d0c72234c04843798c7201f42d18090867719b433286192ba10976bb1807d84ba00e4b5c807c84bb1994336856d0cde0ec442e407da80a1adc03e835b041d01f631e866d0cca010c03e856d2e361c2c12e849485ff000c19d8f1f05fe3c7219dc3070602))) (q (ReplayFast.packedGroup 6 0x1e1c42c883f07da09bc0b082d4822b08c4089c791253104160048105229a0f648aa410580120f8c082410f99fa33fc68181491a0103ee0f780d1a61a06f2060c0090fbe117c98987910d22353c29380c103a901de004845f2626069424b87d300ee2d4458c813f168901de00495ed021e05640d2878d0f06117c9898233002208bc3c887d30fa21eb41fa857d01161b3cadc8077023a0b84334866b03aa586c07d80bf262e034401784a518a20e5a087c7cf092d04267dc96a281f70eac08f8181017d03861198102816f010423d40af88d24af2029c05306ae0422052c103087a03ba04bc009046a0002045c0090aa2081c0da825903a9021e0398942810b44e41e591c280ef1e449bb87af0f5a142423140738012000c3c387790a361ddc3bd87830dc605740fe8019110e4c3422487ff00e60214043807711b5021e004815d09d2335c33682a70ada1d94ac88858810b00240ae86e30c6601de42c804b2b2101ce3368777028e01f454a40038ef2000c032c1fd1181000e3c387790a361ddc3c186e3000630fc2e4806480d700241ae8d7280cb00243bd81fd00ca02940ad84e9261901963bc877b05164c34004969080075014004878700021de43bd8065000633ea032c6e30dde1e0c3bb851b0ef20484032806b1a9e01ca035c06b01c205b2039c04b101a0562035c213063605b2032c30303fa0a2a024c0091d8e0124604868910b21fd438680012b2238540358c99033201941ee807310c23b0c25c83372dae39d40c78e5280cb019428d40739d920f741d5886110ba1ecc25c8dd52d665bba035c0091c2a2164386959118123b1c3618ec9000207a49b8930d0d76394c230809f07ba15cc42e93c713ce39d4b8784a3074e234c1168f7723363ad4014847508ee1afca6988c4809301241158c988093002442c870d0002564470a804910ba124c1ee806589464cc473a404980123b2476388590e1a1e7c3bb83dd10c212e417c85fb14665bbc3d98dd5075603f476193df279e260472992a7031e4f4473a401580120002007ca2d00130d6c024800910c6156443040098116215c1ad80492d72003c032809707d64c5c15483512ec65d3c32a80390e22501404283d500d6002425a8015027608b4115840708c20cf469b84650c6218040318a6b0b0e047c0398087015e0b745908b19132601da057d0e50752403c67990e6802b0d6c25a808b10ae0124b5c800f00ca025c1f5931705520d44bb1974f0caa00e4388808507aa00244d58381104e149422a840d002a0b64300840500060f14a8b872f0cf21a8c2898238812f556c1ef848310c10196024835b2e9e022c42b96b9001e1c44a02808507aa01ac101955b10c221742418a550c020efc37581ff00c9022e042804906b65ae4388931700721e0c07d846b033614c405782d6810f01241ad97632e9e501404283d504be43c2042c08700920c8425a931707320aec2e8825d07aa01acba796b90e22215c0078849002a0b64323955b077e217404286eb1ff2107a043c049064227941cf40779f5a444c88a83f121b501ce18e811e809301241ad406f8c4a3ada024c07304c20024037801500e601dc104808707aa12d405b808b10c2217404b8455081a0b64001810f0c02181c38796310b7617043518887131a158c1028048821f0f540378009002a12d404b82d90006215c043820900e602dc045886108060fac206845510ba01dc03585a7078a04543978a510cf218643514097810e01bc0398015096a02dc0a1808b801220844138825078a118404582310c65022e51d81f707b901ce42b820900de021c03580731042209c23084b5077608ac0894073896a21740438861015e022c004806f002a215c03b8209084e0f5403580b705b2050c22a937108060fac08784050e0a01cc3e2810303723b247608c97012e194a0a1c86112761182057c79101f6100c24180ae811712d40458143127621820a1c06f002a021c22a818f016d022e004806f002a217443088570412021c1ea806b08c2063c9b88403086a0b6408784e300e6022c3e281b908f23b2203bc20900de021c0358857198e48c432a84612b3e19a434993710a4a218420183eb086e101430080770b46043a05bc06f07aa01ac004842f048a0a7c1ce82d906c9025e1ea806b105e44ac1e9919c80df082404388e9096a050c0a2806f08060eec52a814b0dd6025a037c14506b6215c05b881b07aa01ac1fc8115078a081428f84e300dd051604388e906b612d40a18857016e0f54035857f14520d320a1cd370eee23a4b7a879101f650843f440b7aebe021c1ad88e9073a115c1cf84b5128d02be1dd83b90dca1bbc0ed409780ca34da043c35b07aa021c105806b13de082442b814305da0d041f0834e810f279442b806b010e12d404b88611042209c1dd80b6812f215c25a817d015e00541fd83d500d60e7c16c838d02ea4c140b082d52cda025c41088270775025e42e8777012e0b5400284e30c9649ac0a28cc30f6902be25a80af073d021e42b83fb010e21241cf8d3709c60ec43bb864b0f6a103c99983f9091602ba043c39f002a215c1ea806b010e1e5c3c383dd10c221740af8305000646a41c683e909064384106861d0af22462182c06b05b2120c1c984870721057e00a83d50609021e00a885707aa057c0438305a24a12d416cc00905b2) (q (ReplayFast.packedGroup 6 0x5a48e14079837221ac18a833d002a01e47708d370eee387413083ed093e1ecc73e83592842063c0f795b302c501e6adc81b910d60c5405382610e1a01e412483251a6e200c18c87770c021014194862906ae3e0c882858529090c9677a84fd1e090c661308d370d420c9416942498492482a03cc2612b661c340dc886b002a0c6403c835b1dea27642b9835dab2238eca95849f1d390d6e22d823107410c6613080151e0a34dc16987771c661ecca10849f1d2a063c0f7816382d2048203cc2610fea064c00a80791832389c24f885f1d0e07d465540798cfe09843fa81b910d60c540e989e112de222418c9569269a058c03c93711526009218cc261185e308469b87b305a5058e33f9569269a4f9c03a8c7b045a2cf2053c33d062a09841ac81b910d6029cadc83190c660d6c87690f102c63eac2a090f5108259b21adc2610116124c3d985bb000e521218cc261067a00547b890f303f6022c18c8493187a470c3d9919508de0b4c74e43598c523dc48e590f303a207ec103835709e9029e0c782610e1a0bec24980a70fde094c202862921e5029e17d851b0926098438680f703de005409080a706b21ecc16984411c7616ec04243598c523dc420b435780260034a09826e83af1adc624417784c206340bb806a82731ae40c640d98c7e01f406c813903ae065219ccd370f621ecc146c3ed04c105e603085ca81b735a44b54029802a109c13087f50e1a00a4087851b09260f744308153105605e440188711d8210144e880db124612ac234828d09b6325c22c865302050a3628d82610e1a124c4018405284211a495e83dd10c21364146835082a70984386810f0a360f74430815309b2242a0a9c1531d910ab6130870d0a360f7443084d702a711e464b410f85f6198a014c2610e1a005443480290946180417d8d371ce900a643480290092030e130870d0a360f7443084930f3e05e4401884110860b4c20287310e5e508406f8459055a103433c86b7047235e40c680c301a60654b3986290672043a06fc51b04c21c342498803080a50841698731108205e41ee886109b605a40f7805b02420a2ca4e95b30b320744069815280530984386851b07ba218443484d709b208b406f8337005201240bc8e4d06a1037e31b8337092621a4130870d0fea0054116804901be00a440183511c7e392420283cd08e211cc72593ff12e6259a06fc33704c21c3424988690fea005411680df005201244018351080a0f341d38e6d27fe36ec4b593091cd615d44a24351845a0984386851b07ba2184249880310860b4c202872f0c5e3df41108678869f0a5c1f3855e869b07bc0c6808b19a100be1bf9440801300240174347801256fa15bc009056d064e004819281db0024076429b80120a6a09cc00902710bfe00482fe84fb002413e432780120c9a0dac009036908a60048228846f002411b433580120cd218ac009062909de0048276819f0024067413f801204fa1a0c00910890cfe00484e8867b00241c141f9801207e219bc00928690cb6004833e86430024258431d8012194218dc0091bb90a560048294860b002445042ed80121e9a16ec0091a310b660048d2a85ab00243ae40cd80120332141c00905050aee0048450855300242ea42a780120eba14cc0092921075600481d4851700249fe427980124a4a137c00907b509b60048f1e84c3002442c425f801241aa12ec009216909160048fe2841f00248e9420d80124862105c009242d082600490b6840b00248a9420380123ed20ffc00921dd07de0048f6883b7002490941bf801244220cdc0091e210636004820e830f0024796417d801248720bac00923ad05b600491da82c3002489a415f801247520aec0092301056e004906c82a300247cd414f801245520a5c0091fc9051e004904e828b00247e84143801242e209dc009200d0486004849a822b00248d7411380123f1a088c0091f4503ae01f96b881cb128c00a40a981de51bc703409f801233440f78bd68137002490e91bd0606458a03dc5a700cf168403240538542040c0468ebb1d52189c1178c96800b00241db888d0fd60e3a000c00911a600040ea84e91a5d0006000822d0225000608988d302b61e4400082310012001400488e909b63774075816a800b027c230818680031e444698113073a0014164845702b605949b882350012234ca48809b06b213540048001042e01ea011c009000221a473884a31c210016089805302761e44469839d02b605840a78797000a002c13681b3131a0b540338726800b00240898165046a234c0ad9491030e053c09d81150f22008c0f581fb03de0f3c07281212d1a001404d807b07fa4af4088407b8f8a03ba011c0090226056c0a7807b00a6059411a822d11a652440c38161027604543c8839d04fe048c4138587041e02a435a859d0af2048429b83b50ad63474958802282430cb41d1843d087e09e461740a9824216ac022801e80f707b4b4e4053801204ec08a879111a60e7413f81130246199c116823501d2061c0b08165029e06fc03d81fb2d3a014a03dc00901d208d410783db2b7e039428a86a280a70024a4886650b0e07ec0c693330ff21a8c29b856b25620014011c8670532008c10b80ef00da1e940a88e0c80470024054807b004616bc81f9031015a014a09dc0090f22234c1ce8113089a) (ReplayFast.packedGroup 6 0x96007800705ca234c00a8001280a17441618025067a0c54b084025800e234c000974f280a5864011c00f000e234cba78015031a07a40248217004603ba007c00711a60c6c00388e9103634dc61982610f0e0b4c01281ef031e003c000851d02410096398826b00025d3cbb193172d720e142b2831301da0b741a381e902ca136c22b832a801f009417a840f001e0e74045402585ea4fec00783ad06ad001e03780290d3a001c40d804d1a6d001e0148007004a06e418a806f002a01e44748d37186609843bb87f510060fb45ab82a30a56020424f80d91d2a3a1c0f886c1032e039c40b8bf68103098469b877707da0ce440d8e271c5a01b470185d90102089463540819c5a08b4599862f0442088c0808f3104f501e6014806f08fe334440183c30e9e0a8c5b1852b0a36591c19c9421032a167c11c4029800e00940dc886b032601bc00a8ef504c21fd43868029197e020428d807907ba18f416a87ef1e0a0d7471d86b9093e217c74e8c2f02421a7c18f821b0cf207240c64081800e00940dc886b002a0bec2508e9c80f3124c28d840507ba37c477f85d911de15d408381e527863a740d18a5c8053001c01281b910d600540fa8e9d093e38ea012c007002a21bc4368025005207d41d98e9e80530094b238c331a6e206c474806f0d3a001c43782612942200c30080ef078608843a782a30a56036413d402580de0094003831503260054130886f01de127c2528807100611943fa8c3307861d3c1518029197232b46448cb50bae2d8cb6a81028053200c43780ef094a201c1e182a30e9e34dc3bb849f08ca1fd43cf8c33005228cc03c81e70bae20ec6e28b230cee4d2a03cc52b0e9e201c401846518663a245b8942116c606542cf40298fea3be4748865316c60262012c00710da21bc18a80151dee009413087f50e1a00a424980ef093e3a7c0c78a6d053e079c780840505aa3c1c33e8653133a02641188b8680530bec2508e9e800f001c01482610e1a0054ac8807910d23acc0778153021e0ab42498e7301024dc40f4822d14da589c19b86bb021a0e9cac391ec8103001c32c8079809200a6130870d000e01bc69b8c330672200c3008777078650843a782a30a5600a470780ef1c163834061822b045a0654b2c82dc800f01e464a8081000e029c7588eb904c21c3407d81b90bb215d43bb83dd05f203fc9e1865f0346359c72781e52ca903ee130870d0eee0f742ba81b90bb2325460281992786041c6e840a781023b1c0dc9601014d001e03c80811d8e0984386806f000e218c06fd60101f62962003c529192a09843fa870d1d621ddc3d983ab07ba001c1708ebf10c23844360816303de136c2d980de82c7218429482610fea1aec2c081630d3e16cc9d084db03520a2c0c5961882c7325406fca3f180901e60408ec704c21c34758937103d201e47278e7101be03443bb87b3045a001c170810d1c221aec115842d074e16ec23091ec81a3580406840df9d6206e475c85d904c21c346e880791ce24dc472781e901023b1c7089591066e0e9c35d80a7045a02f46ba862f051d0206130870d1d6206e40378015105623a469b8c330672200c16988730eee180475c8e1116ae0a8c29589d12842176449184ab08d20efc06c81f1081a037c72783a706a101e63af84d707a20a9a037c06f00f2012413087f50102058c03c8869049d058e03c8081002a05a443480ef021e0c84249879f0f66058a0b4c07900de01220b1cea91d66189475d4081837201e40378ec71d4e1cec758817f04c259b438680811d7e18e416a80a70f3e1ddc20283dd075618a475c8dd110c21cc466c841723124cfc8de89a506661f32053c2610e1a03ec01184928103098438687f51d4e1cec3458eb102fe190436084fd0102074c6b595b924563e4475c896b0e960314319927512ae269c4de81230a8a163c32e85730aee20dc35d952b084e029c249816503ae09da053cf9124561e7c30085c113ce1f348618dd123760dc4a63406f80f234dc619879f00de3ac475f8ea70672052475c406f80f2029cb398c3304c21fd40b1806f0952382c01483192daa2ffa0b1c2610fea01e4053967318663a94704802906325b545fe406f867234dc3cf8c3300f201bc15c8260814f34dc3cf8c3300f23b047548eb30672052475d4079802a01e405381630672084a0b1c86f1a6e1e7c619881b067203bc24f81631d12377c2548ee903ea19f4b6c8cac82c7127c0b18ed71cfe37640f381f51945058e312834f1df1029e03c886d10de005477b8ee304c21fd438682971e0e0b5407784a509261e7c20286252ddd01e600a81b910d6029c03c863918660b5471d8261094a127c40584930a363a7420284af2842063c0f7841d02c5029e0dc82130672098c77a4079837221ac00a807902f6029c0b482610fea1c340bb8ef51e0a35ac062818d0d720d720bbc2610e1a206c69b88030c0205ac2028329064618a40c6817703c207a46d58e271c5a23fc635416980f2029c0bd95b9037221ac19e82610fea05a477a8f05064a074c6b591df12ce031431992a72c3208c41168e9d185e252c012416984c21c3418a833d11d2206c69b88030eee10141f686290e5e3dc48e588431ab219e4b0c840d0689029e0bd81b910d60cf400a8ee11a6e1ddc70e826107da127c1e687b31cfa18a4a10818f02d6)))) (q (q (ReplayFast.packedGroup 6 0x3b406140cd80f208bc03b8bb101520564386822f01be01e403b886b164613b43bb80cd06c60564386822f04660044ac8824d18922b9c08f880507560b3c3988282819b01dc5d740a982b21c343fa822f097208cc008807700f2037c3cf80cd16b62b7c58b819901ce2d0c0868b5524b61014054802f100a2d4c39d811f0bd6036c0e9410d83ca01dc5ad850b2bae00bc1508b5281cf063c0e040cd846600441178077019a2ba40cc8b2310b6039c076c69924b60a843678b7916e2174c9fa40e780ee0334591822f15d208cc0088079018603b45a640c3805e1e7c1198011045e01dc574819902b21c34347818f14da20440738b79080a02a44028b710186047a073d45d2d450336435807881474c3c017407996ba043403b8233002201e40518b4f019a13645758a6703762cda066c0a70219028e0c78079821a08cc008807701462d745a0843100f203340f78a67045e234c053815916e6144428d849307ba03742cc8253024254b4073925b080a00bc31e85eb24e211848e540e79aae0a4c793841c81bb124c28d851102b2029c46981ef046603749fd83290516012494787b31ece039a066cb4f16820434119801116ba056459b84612e1e033203cc10d046600445ae843100ee028c1be8079169e1284100822f15d501e608682330022067403b80a316ba07bc1178aeb02b21c3417d82a1164a0344221802f00f22dea086c10f021a117c5c3410f802a04345c38b5d094206945a7410d970a21bc5ae410993ca54b2083cb5300ea2ffa073c5852a55030eb4080ee8147012c5c340a1a62600ba04fc27d064e080c17e811280bf007c02f85ce80fb18e403e89ae812b0adc14c408f812a03ba040c56b005d01e608487e6805f00bc050808f00f202040178c8108be4ddc62b87d3027d023e0478079020e328a03cc08f010201e473f802f01ce08cc0818dd9046a2d9c1b980ec80f300bc05182352bda01e43c8808100ee03fc04f8e77046615d42ed8bef0332030a04fc02f00ee57b403c80ff1206232c47c84bf0f22125c22f879f04ce4d946eb4081805e028c11a808100f2043c086822f01520bea040c02f021e023c1198103021a08bc651804b1dc62d9c07f814d1da20204b5688c9253a54740bd961906624fec04f80008103043c047802f045e0204651414d811e00bc0408266821f012c6a3410d805e028c086810703de023c017823508be328c5b3804b0332376477184c501f6112c464818f253a2444536951d102205ec1ff9619074a0374145410d811e039c119845f0205041e01780a1845e028a047c107011e08bc017810d005e02840258a74819b127c066410d90de023a050c02f10de00bc050808f009621ac11a8b68814300bc0508107011e08cc025886b1825028601780a1014503ee26293d2814300bc1c3804b021a03ec050410d805e21ac0f7804b005e0e1c0918211021a1edc72b84c302b21c346ed80d101fa4f543cf8777119623e41af82db0242012412987ef0f6658640b582cf1e4e072a086c02f01464dc40c78235009600bc53a804b04661edc01780fb1826299c050410790de00ba07dc86b005d03b60dd80ee81cf028c01740d9887a205a050ce810376388201dc66d0d6a3e340bc8f70805f00bc003841100f200bc04780a104562ff4344822d16a21e4422f8dc91d420da4080803a814300bc00380cf134100be1178c8d04662ff40178ea1014201e411a8b51034e06642ba80ff01874f0c334840b11b90286017822f191a57b4754823502b22d4438680a11b92030c73481ef05f6063c068851b1c8e1ecc2208049058a16ec05e93fb2a5a0172061c23317fa00bc750822f191a08d45a88dc901fa57b47548377014205643fa81e50996564caf788c701961d2c28d84930f660eac7528c4b1c1100be017822f0153180c2bc823528fa01440328667029900be1178c8d04662ff411a8b510f223aa40cc807904ea03fc0258eab0d1e234c1bf87970f0e0f74430885d10ca4f0c25c879f134a1abc10a802f0f9a232c41a88f919b605ecb0c8e6926ca3722017c0c5005e347a053c1590e1a03da051c08f10da001c00a802508be12840678e80811f023c0128e7c8133117c003408f9d4e005424f8e1c810312fc261894f1cfd01e603c80811db101e603c8ed50466302c751808f193a06644358ed70f220aec7658e192d023b4a047c079045e3b5203cce191d4601e473c86c9093e0052040c08100963b52040c6c9004501e6364802480df19b41e4404d82be051429f820e80930b84090402da84254a2014c08f0be2028a012c1a5000d008e0678006801f066497f4007800e003c469879704c21e1c1ee886110ba00940148001005a18ec12a83ab070a1594398804905ae11840c784d90045012600388d30052000413085652ec615441cf8165068d00b6007800700520004130873d005a234c0fc80070052000402481e9280a008e007800711a6005410b8023094202a2011c0070052008c0004049805a001c4698261005200042a887f909fe147c1a3402d800e003c014800104c218e431e940a8053009400387970f0e0f7442e886111a616c46b182f127f60bd401481b5073a0e7c19d8165090100a6007800711a61e1c3cb83dd10ba218413085b1005a0bc4a054025800e1e5c3c383dd10c2234c27183c50c7a00942d895430361) (q (ReplayFast.packedGroup 6 0x11e0008320800b02449698693000a000401a846100fa0c844149623081a2182002c0050386001a002c26101220004190804700a60014177930b05ae09c4197826e80e70294046406380c6059c008405380020c8a00cc105003243541eb81be803304148824015a29a45e48d2887b21610016bad855b01ae000e02880068003001c0618005002a00043bd82f7001a004c119809d01320d4a000c001000600640ea403f94da040c21884391d9100560008003069900069fd8005002a0e1400040358466001a00cc385000900560618005006a338c0018015067e02ca00ac005006a030c671803f000e08cc989858a800b001c002801504c21c3400c40058006001406c403f8e22021a002c0eb036e001c01f804b000900fe00396b9008e187c388801500a5001600180eb000e001426980150f0e0a840178073007e08a42a0966d053501ce00382a100a226bc04f401980f6021a00ac0730f1a1e4400280bf094612940039313003200540608050802b000cadc8015069a0d2200cc04b2bda4c4c06180191a9e081c284880d19a20efc19a4073800a001c05f84a509461e342999763280a1e4400193130c6a08dc1a683490451019eb49853d0a863f22032d1bd237614fc7e6401b8ad600bc00d8065012e3f5a032c53d0a863f5200dc56b003600ba01fc70f0b46250a00ac03f002a0d0c829403f84be0814185820e8037478c7ec853f23c1000e00380030036022c01f8095046a0e7a01fc01b0006022c00380c307360e7c15f82bd26261e4401792d30fbe033a00dc5b1000e012c0018261046e1c340fd95968007000c2d380030b4201940034003800604242de84088007022c070801b13ca055c07480730216036c0018711007d006e003801b01c2019a00dc0070466038400d809b261e153a04dc07302160384045803f02e24c4c05d403f800a026c2b5802f2d260c0c1e0401b803600fcb1040e1800e1f7c2d380e3010d033e00280cf004a0c1cb4940cf82fa41e418391bc8117030c0458791073d022e00385d3139e022c01780c3002217842f68233045e033caf6829d182a3ab46538eeb26da3a0a067c39f018708d400340bb9286042c50c40998e1a0982045c0070ba64c3a012d0771f3e41e42b5802480d7182401740298d1a0a949b34015861a0c3c89b4007800e033c00381a5002a001c04c836d000e1e0c130870d0176004415d8791013200544f284110816022c05f80ed05e6089c6dd8029050e56ec170836900d6139410f90a68177001c04c8015045a085c05f40b992aa0aa205bc1ef024102d62b5802f2d56150c29e8fa681630aac040409fae9e0d1a04bd1df0a82478a044c123073d01360968133027500f60a5804d0411001601e8097073e0012029c13504c10136096812502b500f60868005817200142d4870f010e043c0b840318ada00ba002c097000a00243828011017200c400a8233139e1b3c0fe86650d324c340179281128602ec026872515120dec029403180220d0405c801501621e44af6822f0c9a0462002c01101720384083809f0186083c01780b70172041c0ba8161028a0a542d3807312861c340b6800519c600f404481fe800b02e42d3807312861c340b6810702ea02d4103882f03fe001401841078b4e1c143ed808681c3501405c40b78c420052026c01101760d0405c815f009a05142fb80b700ea1e440818233037102ee1bf85f902bd02e604b8011023e0bb40708113020e166c05c877b017604fa05cc01105da03840898107023e166c00a860303aa1aec05c821d0232002cb5c41078022038408982ed023e041c0ea877b01760d5409fd52b05ed044e0fb813104d9041e3888011020e044c00a976302b2187c09ac04b0611044e070811f0fb60a6c00a8621005e4b4c06185410262097a083c011035a0bb2070c2ed023e05140cd81510602044c3bd80bb05ee0fcc2cd952a813f002408380e10b4e066c039853512861024388809e820f0dec091800901c2005412287912bda1884117864d005e533c0888d4f038e30ec27e80ff1d6d03861bf8107002a04d409f82a1005e01d4070413f824619341198103045e01d4a678137a4b600ba09ac107002a04ac1bf837b0012061c12e81430d9a150401782a12ada15b47598ebb0a4208cc1178103192e185c29a8e72820f04ac1bd812300121e4432680152bda1884119822f005e353ca678075020e097427e8c02818705140618174823f047c09a815f0266051a09ac1370262056a08fc145029604d40a8410fa6260052086c015262604343c883c72b7104363ee87df001103b600a8007017e129422f40e79fa6414409290a481cb49dc0ea40df89b64dd40d740db810e35e2061c541041d000e38785a91af2000c4a140098ad6002401740798ae20c42012c541005d0046061801100f2012c01240d983aa06d412c40cd8d820362008c82b00220094061c0c300460042061c02300f2030c11e87b708be039407740c38186008c03c40c3968620ac008886d1695004600880a68047012c01140a98a5200ba03bc699005d00461198011045e030c56f819900ee2d6c05481590e1a12e406f8b1706d6234c3e380e7168604345aa925b080a59b431e88050fde3124adc81c5041a46ec23791fa818702a40ac870d045e08cc03b8079019a07bc0c780d10502216c5f4886b1646) (ReplayFast.packedGroup 6 0x1bc1b7803081bb00041978057045e039c43140d98e0a1ddc392828d01b1027e035809e805b00b404bc09704c100b6018876f007e200c01640a3800e012c051822f010e04d2051c0a3009608cc07484c307de05440008159010e02443cf8109013a037408e805727aa03f412988cb05a20402084c04b046604cc0dd812281d310c421981328147028c0a68035028e012c04381328147001c02580a28117022c074406780ce03a2076c10901d1036e07680e880fb03a403e80da8113022407440d981b203a2066c0cd01d102de05b80e8813f01f404f40bf817e03a20bac07d038d044608880e8821f043c0744171858a03a209ec13d01d105b60c180e882d715240744105820a03a20b4c07d1ab1059e12080e882cb0d8407441638cb603a20b0c07d2841056ea0680e882af01f49da40bd80fa02f20a9c07d05dd05461c380e8829b21bc074414780fa30620a2c07d1d59050e03e8e0a827f01f4254413b80fa323a09ac07d195d04ce03e8c1c826301f475a412f8bd603a2096c5f301d102ae05580e882571f3407441298e7603a2093c07d17fd048e03e8e2a82430dd4074411f86ee03a208ec07d1bc1046603e8dca814701f40438e5b020601f4074838726e232bc0dd8e2a8143001c07485f90ba6028a04bc803012e00b2049c07d0a46024c26181a32c0a3072026c01b0262009201ec03d009a0282052c077014901be234806e81171edc04540678f6e019a084c7b70211036e3db80da81131edc04440d98f6e4482066c7b701b102de3db80cc801f02dc00740df88d2037a072c46901c9037606e800e80930124007411388d20bfa088c7b70869043e3db8918802f11a400b410d865a003a085c469063904163db82648203048400740e788d22962059c46926e902b6234859681571edc3da409d83de003a04dc48f001d025623484da811b040407e8c9080df01bc26d408b8e4a10d203fca57015a02ac805407ba122049481a4057ac32003a001c07d001a000c00680070e1e015c367405b8d221a5c4c1400d801a001c03d870f00b618e43ff80e680b70034003807b020a022c03584350e5a21843bb8095045e023404d809d000a364c20b80b303aa136c06c807f00b5041638780bb037903be077898281cf18e4a0880ea8167587c2cc400d800e001438785a300823444059800d008a16640618fbf056e036c040c0470f660242020c04101cd001603e800480cf012c08240658102019c0324109857e0362083cfdf024a42c2082c4e32241040e0c7800e813f01dc054809e81f700dc07040ed870e0ddc6e640cd85960362050c1510252044202dc395086a0e242484057816601da011c0b708de003e003804b0046021c003800f045e322a007c00f0422016a007c0571b8e008c076937100ae322c0cc807d1d16209c00380a1001e056429287f506ce3a4c3d980471d32033470340a1a6e2015c6458023098a03b403e8e8b2bda028416f8e9280af03a443580239cea015c003807d1cd6008c73780ed045e31fc0cc96811bf9008e003822f18fe209c061807d10ba011c16a84471cd636ec202872f01fa39b42ba802280af001c1178056810f021c07d40ed806a03b207dc86b001d03be0c8818c81db03a40038bed009621ac5fd40eb8d6e0632074c087001d039e68f8d10813f00bcaaf809e801f001c117800e81c702a42e540e1824655f206dc1230a09036609183a081af048c08e40119af20042067c6110021030e11a801081835aac0404085810a057a05ac739016902fe1c382908177000428d40b38a6e145a017c56f005d02962b3802e813f15a4017409d8ab600ba04dc54d005d025e3a7802e812b155c01740738a5a00ba01fc52b005d00b600083c2801f003c009c0c30021003e01a802d000e029c25c8013020600fc03988cb261202443cf80010a22234c7598dd3001e03f42028ebb0bb650aa039d2a32d5900fe01a88b9254e00b40098103007e593c536403f904e21840c784b92a0239ca016c03f005a016e003805789b6029a01fc007002608cc081802d0a4a08d43cf8011007e012c00088d31d123a7c6e280fd00ae03ec03a88cb005e4c2434c925b0d9e3a442e9942a807f001c00082350022149428d851102b2012c46980130466040c4a588c9253a003c20282cf002203bcac8849f0376356416c9565146d003e0258103123201cc92d800e805b0004003851b0a220564469823303de08d4008804b031e02441ee803f08c25644a959727005a02dc02d93fb062e07cc097402d800214443f782530129003e007802e804701447fa85d3032e4f0a009c0070026008c65c4013992e012c66082330206112c04880a710b6000428888d30026322431c8051046a0c8416a80ef03be1cc4167849f1fea317426d89e7081a0c12011c2330206008c0c080ee8047325c0098c890466040c00082350022258c0258cc108961a3c05384b902b21fd44698cad0ac225bc49c83b309e1004e0118cc101de001c0098cb9031e29b4000823311a6040c656819d2d01004e0c7800103de18e42888449000e08cc46980a7046a1a44048805106420b54998885b080a07cc0ef8013005902564d1961881230004249408d805e188c008408b8c4200ba043c00108bd01f600088d280f718540174005812230cc002405381ce014c09581312011014e7ce81271f49))) (q (ReplayFast.packedGroup 6 0x2c00e812d02a21b1c015807b00fe00bc8608f2f201602d400b858d0b1204ac0f284770d6500be00e812d024a1b644688058804f0074096800100120c5c194820b029e082401e8115004e057467a827f0199009e15880cc803712b44928921256a2414188802e8013002c00e812d00c203cc0a886c7001212fc0f2890324463e2c0ed95ef118e16342c4895b08ee0c5c8db4009803a002c09680610022006c105814f03b6130c01380090296227c0ae8285009e540c1254027801600740968061004e09e200dc01d001604b40308011003612b44928921256a2414017831109c2488a017c01d025a17f400e812d018e0b8c18b912880370074005812d09c2006a013c89503b20b1c0a08056803701848ae83d707ca0f8c9049229221e22540e88d250161004600e800b025a0544262803b005e0044020801b004e0334044806104fe457491181db0496235c49384ad07ae482416482c70161009e00e800b098a04b40a8815f23ba477c89c8001004e03140ea80398136021403c402780160074096800102a24154638960b063e1a9c35780b91149006e00584c5004e000400d402780c203b401c80b080370074005812d02a2006c197905480370074005812d02a2477c279804101fa131406380c91e2e465411f801b11962cfc10c81e30342220447682e90eea009c8f2401b803a002c09681511e2e465445489a72c8201a400d8739020a04ac1a591708083002c00e80fd098a04b40a881e50af631c446580c5019622a44d3964100d2010400d810b0e72041478b812b22e20d2c8ca4041803a002c09680cd00c202c416482788023002c00e802f02a204b4262803b01fa1b1c10490a721823cbc066808904fe0104845824b11a2235c13988b5002e07942bd801118e2231c0fd858d0b121aec4ad80ad08ee426a00bc00b003a04b48458151214e02241048103002e0f941e583e3218e42ac1299084808300740058151025a429c0768039018100be00e800b01fa13ec0b68005025a00bc0f28c71018a010408580610e1e03da020c01d001603f4096802f0af6232c454964103ca31c406284fb02da00140a884c50076084410490a72116127c066827f048e234446b8273116a010400881fb008a0b040ac80ee8023002c00e8211098a03f409690bd012a0fbc104849f0af6232c454964111f223249c681e518e2032406281510272421407185cd0b9600443cf852103125b940e681668083002c00e80fd09f605b4002812d211615ec46588a92c82082424f8151214e033413f824711ae22d4463874b03ca31c406480c5098a1fd40a98139210a038c00881d3031100be00e80fd09f605b4002812d005e0824845801707ca0f8c86381532109005e00e800b02a204b485380cd2116082400b84ad016e0ac449290c517ba4242017c01d001604b426281510076009caf58006804f02740ab40178016007409681510412429c8458fa9095a0334013892504fe01c2005c0070096002a008c1550039002e005809d00e600bc0038233026e04a400081590122030c04c80bb0f660364024844127f60c5c02e81388017007404f800b018a04bc037800702b21fd46b58001013201040088035040e511460180531b9d002e00e8073013e04a4097803500de005c00380c300160d8c053809109720292005c0eb0002002c0894017803a01bc108809f0132001c03380bb00e604a40978035005e030c02e8363002e06f4052c79f02562694953857b2a022f1a02ec01d03f604bc0488081080a18f40ab86bb277a16ec07d805d1fed027e017808d826e001a039c07300de00bc0038103046604dc6ea8c0900a6030a039c01d005e001c09b812f046630240378e53018601d40b88dd480df001c0178081005e01bc1178c9880df04dc061807300ea01bc1178c9280e708cc1178b9080df0074094812f023500c600e857503323c3a017c001000e08cc11780c3013202ec0de80ab0f3e022c412872f014e12e4018806f1802027c0348075005d01be00e812d046615d403780ff278606640d18be480df00741198c9918e62e4462a81dd023e2644037402f80ee00ba018c01d000e08bc04c80bb037a029c25c80ab0e5e2094045810f0f3e056406180010466040c03986cf001a01f40188069013e028c62a808d027a4d7c0ad40a3803a15d409681e52ca6197cac4409f803a04b46488c011b9a036c1c54073800e1a44406406f80ee01ae034802f805e00340184059a052092c83b401d800e030c00e8047845e001a00ec00700b200d4093813b0096029c00e813109721b3c0238076803b016401a81270276012c053813109720074035804780ea04a40b18118803b0164053809110b605643fa84b9006a049c00e813f027602840cc8175028a14ec9e189670d4a095c0a1401d80b200d4093813b0142066400080070d221b3c0238081104a003400e8175133e051202cc0070146030a029c1e509960592026c0a900d6029201cc2bd0199002e000832f00ae08bc00b80c3014206340f68139000a51140758323048603740ac80390016016402980d70b82027c32780d90099016600580591442029c06f804b0e79014e02980630166025436681b3051219e403e807280730004197818d03d607b40618057045e08cc1918005022e0f3c1288039017e014c03180af0d9a012ca45846701aa) (q (ReplayFast.packedGroup 5 0x14c01b800700960014b7680811bd90026003800b0096004c00280c3002205ac03a80091bcd0066003800b0026066400c801f004600bc0628967254e009c061805702f600a2008c003013a024404c80bb0b761ecc220400b808e00d40058005000e012c5ce400b800e08cc002815900961fd404c80bb01220f74008800b01861e7c0518c2501022f3c615857b0aba00ba005c0110466001402581590fea030c0818bcf17d64f5400588c7184a1d2c040802f185500461198005009602443cf80bb01320f7410880c3026e0284612801b01fe4f0c051940f02062faa004c00901fa0044166400b8126002a01cc08f001500de134800a806706ec005401d82920072017c1d3003900ae00587570039009e4a5800a804b5bac00540239ad60072010d42b0039007e27e801c803715d400e40198d82007200bc1510015005625f800a802704bc00e4011898a002a004c1210015000e04680350026000c0238983003a002c4e780090d9e021c02d8a8f18dd002600589cf010e2e72001c00300250016043800a8007002c00e8003025a0544363800106460cbc78b800502be3dbc8ef9055232a13cc06380c90b1a162411f800921e604e402b84bf03ca11dc008895b056a03cc07c88c701c61dc427e819f0309004600586c703ca240c23b95e88013000c00881fb0012002c00e804300020c8c0a8812d065e41540638f17232a3dc438886bb0b0202f48f2877505ce23ac470801502e6007c02f825b00da45c413f805529c60baa00ac00b003a04b40a8919502be008c8e14009801600740968001064605440af8711065e018c0b784eb2395000e004800100050026005801d002204b40a886c70012057c8ef9139000213cc381823b006600548ca81d5018a081c87983e30622234446b88d9120a22d44938897095a12fc0f284772bde03d4b0482e7033e15dc3b888c71196020c454850701e2062200ac01d001604b40a8815f002a13848ee401580160074096800102a244e40af8039001600740a8812d00020c7c82a85890b1a1dec89c803304761c0c2798f6f02be1b1c0f2849f01ca0c4485388d111ae582498f819f0ee2231c4ad847310a621548e18975010e1c643fd91e70e1a0b82004c001002200241948317004e033400a82b10041005600e800b002204b40008009062e033413f80270652084401582c7002e127c2758014802f007406682c7016e09fc0008317025a005c00c84ad003624848dc86d9230d006600e812d0032073c01b8983009a06ac0704021803a04b415982af018201940128107024a22bc7f8802108de006a015c01d025a00ac1758fa91f96193c43d8fc08057) (ReplayFast.packedGroup 3 0x47000e002c00480050096000400680030102033c65d802b18dd003600380010012001402580910f3e32dc00e8cbb00a201f40614001800e00040048005009602443cf813700ee030c65b808b161a044400780170142352c0104009800e002c0008005001204dc03b80c30142005c008809d0132003408180d12dda022c0128111059a003e01f806a801b001c00081370176058404c809d00ee1b3c00683f7005a025c246884f01a6015c18f8169001e0434b604011800e002c06180170066002c00380bb0132012c00480c3014204dc01c83dd0061002600381590fea006400480c300160054346801300ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42239 : (runProg 6 (evenMask 217) (s42239,get4 s42239 0) p42239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h81 h87 h90 h96 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2972 u62 62),Z6888,(R u1 Z3 1)⟩,⟨(R u78 Z702 78),Z4100,Z7735,(R u78 Z702 78)⟩,⟨Z1385,(R Z5014 u96 96),Z1385,Z1385⟩,⟨Z2076,(R Z5601 u90 90),Z2076,Z2076⟩⟩,⟨⟨Z166,Z3325,Z7041,Z166⟩,⟨Z990,(R Z4556 u96 96),Z990,Z990⟩,⟨Z1490,Z5259,Z1490,Z1490⟩,⟨(R u43 Z2245 43),Z5722,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z310,Z3547,Z7246,Z310⟩,⟨Z1098,(R Z4800 u90 90),Z1098,Z1098⟩,⟨Z1748,(R Z5375 u96 96),Z1748,Z1748⟩,⟨(R u49 Z2531 49),Z5847,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3758,Z7533,Z475⟩,⟨Z1218,Z4891,Z1218,Z1218⟩,⟨(R u109 Z1931 109),Z5482,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z6545,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u107 Z3037 107) 127),Z6936,Z35⟩,⟨(R u80 Z756 80),Z4256,Z7788,(R u80 Z756 80)⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨Z2092,(R Z5622 u90 90),Z2092,Z2092⟩⟩,⟨⟨Z191,Z3388,Z7108,Z191⟩,⟨Z1007,Z4636,Z1007,Z1007⟩,⟨Z1521,Z5280,Z1521,Z1521⟩,⟨(R u107 Z2278 107),(R Z5753 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R Z352 u87 87),Z3598,Z7411,(R Z352 u87 87)⟩,⟨Z1132,(R Z4821 u87 87),Z1132,Z1132⟩,⟨Z1784,(R Z5420 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z6082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3823,Z7588,(R u43 Z530 43)⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z4939 u90 90),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u118 Z1979 118),(R (R (R Z5511 u87 87) u90 90) u96 96),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2790,Z6736,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3093,Z6964,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1427,Z5213,Z1427,Z1427⟩,⟨Z2155,Z5658,Z2155,Z2155⟩⟩,⟨⟨(R u65 Z239 65),Z3437,Z7152,(R u65 Z239 65)⟩,⟨Z1029,Z4739,Z1029,Z1029⟩,⟨Z1577,Z5307,Z1577,Z1577⟩,⟨(R u45 Z2334 45),(R Z5775 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z380,Z3635,Z7435,Z380⟩,⟨Z1156,Z4846,Z1156,Z1156⟩,⟨Z1853,(R Z5439 u90 90),Z1853,Z1853⟩,⟨Z2648,Z6306,Z2648,Z2648⟩⟩,⟨⟨(R Z588 u16 16),Z3861,Z7634,(R Z588 u16 16)⟩,⟨(R Z1306 u81 81),Z4962,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2032,(R Z5535 u87 87),Z2032,Z2032⟩,⟨(R u64 Z2849 64),Z6800,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z6993,(R u65 Z127 65)⟩,⟨Z941,(R Z4451 u90 90),Z941,Z941⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R Z5237 u90 90) u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u43 Z2224 43),Z5694,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u78 Z284 78),Z3501,Z7217,(R u78 Z284 78)⟩,⟨Z1057,Z4775,Z1057,Z1057⟩,⟨(R u64 Z1629 64),(R Z5333 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2506 113),Z5808,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3686,Z7468,(R u80 Z396 80)⟩,⟨Z1173,Z4869,Z1173,Z1173⟩,⟨Z1880,Z5460,Z1880,Z1880⟩,⟨Z2672,Z6438,Z2672,Z2672⟩⟩,⟨⟨Z618,Z4020,Z7668,Z618⟩,⟨Z1323,(R Z4987 u90 90),Z1323,Z1323⟩,⟨Z2056,(R Z5563 u87 87),Z2056,Z2056⟩,⟨Z2885,Z6848,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2984 126),Z6893,(R u1 Z18 1)⟩,⟨(R u80 (R u78 Z709 78) 80),Z4196,Z7742,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1390,(R Z5018 u96 96),Z1390,Z1390⟩,⟨Z2080,(R (R Z5608 u90 90) u96 96),Z2080,Z2080⟩⟩,⟨⟨Z176,Z3339,Z7074,Z176⟩,⟨Z995,(R Z4572 u96 96),Z995,Z995⟩,⟨Z1497,Z5264,Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z5728,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z323,Z3563,Z7259,Z323⟩,⟨Z1106,Z4806,Z1106,Z1106⟩,⟨Z1756,(R Z5379 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z5863,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3762,Z7552,(R Z485 u14 14)⟩,⟨Z1222,Z4922,Z1222,Z1222⟩,⟨Z1950,Z5488,Z1950,Z1950⟩,⟨(R u126 (R u118 Z2769 118) 126),Z6582,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3045 107),Z6940,(R u1 Z39 1)⟩,⟨(R Z776 u111 111),Z4296,Z7806,(R Z776 u111 111)⟩,⟨Z1414,Z5043,Z1414,Z1414⟩,⟨Z2096,(R Z5628 u90 90),Z2096,Z2096⟩⟩,⟨⟨(R u1 Z195 1),Z3395,Z7118,(R u1 Z195 1)⟩,⟨Z1017,Z4660,Z1017,Z1017⟩,⟨(R Z1541 u62 62),Z5286,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2306 45),(R Z5757 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z357,Z3606,Z7417,Z357⟩,⟨(R u118 Z1137 118),(R (R Z4828 u90 90) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u107 Z1815 107),(R Z5424 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z6126,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3830,Z7595,(R u107 Z547 107)⟩,⟨Z1266,Z4948,Z1266,Z1266⟩,⟨(R u118 Z1988 118),(R (R Z5515 u87 87) u90 90),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R Z2813 u63 63),Z6742,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩⟩,⟨⟨⟨Z87,(R Z3100 u128 128),Z6969,Z87⟩,⟨Z905,Z4360,Z905,Z905⟩,⟨Z1431,Z5217,Z1431,Z1431⟩,⟨Z2178,(R Z5664 u96 96),Z2178,Z2178⟩⟩,⟨⟨Z260,Z3463,Z7189,Z260⟩,⟨Z1033,Z4743,Z1033,Z1033⟩,⟨Z1584,Z5316,Z1584,Z1584⟩,⟨Z2435,(R Z5783 u96 96),Z2435,Z2435⟩⟩,⟨⟨(R u80 Z384 80),Z3652,Z7444,(R u80 Z384 80)⟩,⟨Z1160,Z4853,Z1160,Z1160⟩,⟨Z1862,Z5445,Z1862,Z1862⟩,⟨Z2653,Z6342,Z2653,Z2653⟩⟩,⟨⟨(R u80 Z592 80),Z3866,Z7645,(R u80 Z592 80)⟩,⟨Z1311,(R Z4972 u87 87),Z1311,Z1311⟩,⟨(R Z2043 u111 111),(R (R Z5542 u87 87) u96 96),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2859,Z6811,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3281 64),Z7001,Z141⟩,⟨Z960,(R Z4476 u96 96),Z960,Z960⟩,⟨Z1466,(R Z5241 u90 90),Z1466,Z1466⟩,⟨(R u107 Z2229 107),(R Z5708 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3519,Z7225,(R u78 Z288 78)⟩,⟨Z1067,Z4780,Z1067,Z1067⟩,⟨Z1636,(R Z5340 u90 90),Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z5819,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3708,Z7489,Z406⟩,⟨Z1204,Z4873,Z1204,Z1204⟩,⟨Z1885,(R Z5466 u96 96),Z1885,Z1885⟩,⟨Z2676,Z6458,Z2676,Z2676⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4036,Z7688,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1327,Z4998,Z1327,Z1327⟩,⟨Z2060,(R Z5572 u87 87),Z2060,Z2060⟩,⟨(R u49 Z2898 49),Z6853,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3009 43),Z6905,(R u65 Z23 65)⟩,⟨Z724,(R Z4216 u96 96),Z7757,Z724⟩,⟨Z1394,Z5025,Z1394,Z1394⟩,⟨Z2084,(R (R Z5612 u90 90) u96 96),Z2084,Z2084⟩⟩,⟨⟨Z182,Z3353,Z7089,Z182⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨Z1504,(R Z5270 u96 96),Z1504,Z1504⟩,⟨(R u107 Z2269 107),Z5734,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z335,Z3575,Z7270,Z335⟩,⟨(R Z1117 u54 54),Z4810,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1771,Z5399,Z1771,Z1771⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5994,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u78 Z498 78),Z3771,Z7570,(R u78 Z498 78)⟩,⟨Z1227,(R Z4927 u96 96),Z1227,Z1227⟩,⟨Z1965,Z5494,Z1965,Z1965⟩,⟨(R u126 (R u118 Z2774 118) 126),Z6634,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3065 64),Z6950,(R u1 Z44 1)⟩,⟨(R u80 (R u78 Z814 78) 80),Z4324,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1419,Z5051,Z1419,Z1419⟩,⟨Z2100,(R Z5635 u90 90),Z2100,Z2100⟩⟩,⟨⟨(R u65 Z221 65),Z3413,Z7131,(R u65 Z221 65)⟩,⟨Z1021,Z4684,Z1021,Z1021⟩,⟨(R u78 Z1553 78),Z5292,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2311 45),(R Z5763 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z365,Z3615,Z7423,Z365⟩,⟨Z1142,(R Z4832 u90 90),Z1142,Z1142⟩,⟨(R u107 Z1828 107),(R Z5428 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3845,Z7600,(R u107 Z557 107)⟩,⟨Z1279,Z4954,Z1279,Z1279⟩,⟨Z2017,(R Z5521 u87 87),Z2017,Z2017⟩,⟨(R u127 Z2827 127),Z6780,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3104 u128 128),Z6974,(R u1 Z92 1)⟩,⟨Z921,(R Z4392 u87 87),Z921,Z921⟩,⟨Z1435,(R Z5223 u87 87),Z1435,Z1435⟩,⟨(R Z2203 u110 110),(R Z5668 u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z270,Z3488,Z7193,Z270⟩,⟨Z1037,Z4747,Z1037,Z1037⟩,⟨(R Z1597 u63 63),Z5320,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u49 Z2490 49),Z5792,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3660,Z7451,(R u80 Z388 80)⟩,⟨Z1164,(R Z4859 u96 96),Z1164,Z1164⟩,⟨Z1869,Z5449,Z1869,Z1869⟩,⟨Z2663,Z6402,Z2663,Z2663⟩⟩,⟨⟨(R u80 Z603 80),Z3888,Z7652,(R u80 Z603 80)⟩,⟨Z1315,(R Z4979 u90 90),Z1315,Z1315⟩,⟨(R Z2048 u111 111),(R (R Z5546 u87 87) u96 96),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u118 Z2869 118),Z6820,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩⟩,⟨⟨⟨Z156,(R u64 (R (R Z3286 u62 62) u63 63) 64),Z7006,Z156⟩,⟨Z972,(R Z4516 u96 96),Z972,Z972⟩,⟨Z1472,Z5247,Z1472,Z1472⟩,⟨(R u107 Z2234 107),(R Z5712 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z296,Z3528,Z7231,Z296⟩,⟨(R (R Z1089 u81 81) u87 87),(R Z4789 u96 96),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1646 u16 16),(R Z5348 u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2516 113),Z5825,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z7506,(R u65 Z434 65)⟩,⟨Z1208,Z4879,Z1208,Z1208⟩,⟨Z1889,(R Z5470 u96 96),Z1889,Z1889⟩,⟨Z2680,Z6470,Z2680,Z2680⟩⟩,⟨⟨(R u109 Z657 109),(R Z4068 u87 87),Z7695,(R u109 Z657 109)⟩,⟨Z1361,Z5004,Z1361,Z1361⟩,⟨Z2064,(R Z5578 u87 87),Z2064,Z2064⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3028 107),Z6915,(R u65 Z28 65)⟩,⟨(R Z749 u16 16),Z4232,Z7777,(R Z749 u16 16)⟩,⟨Z1401,Z5031,Z1401,Z1401⟩,⟨Z2088,(R Z5618 u90 90),Z2088,Z2088⟩⟩,⟨⟨Z187,Z3373,Z7100,Z187⟩,⟨Z1003,Z4612,Z1003,Z1003⟩,⟨(R Z1516 u125 125),(R Z5274 u96 96),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u107 Z2273 107),Z5740,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z348,Z3585,Z7399,Z348⟩,⟨Z1126,(R Z4817 u87 87),Z1126,Z1126⟩,⟨Z1779,Z5409,Z1779,Z1779⟩,⟨Z2575,Z6042,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z519 43),Z3795,Z7576,(R u43 Z519 43)⟩,⟨Z1246,Z4931,Z1246,Z1246⟩,⟨Z1970,Z5500,Z1970,Z1970⟩,⟨(R u126 (R u118 Z2778 118) 126),Z6719,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3080,Z6959,(R u65 Z64 65)⟩,⟨(R (R u80 Z828 80) u96 96),(R Z4332 u96 96),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1423,(R Z5209 u90 90),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5643 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3432,Z7140,(R u65 Z231 65)⟩,⟨Z1025,Z4734,Z1025,Z1025⟩,⟨Z1572,Z5299,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z5769 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3619,Z7428,(R Z375 u16 16)⟩,⟨Z1152,(R Z4839 u96 96),Z1152,Z1152⟩,⟨Z1841,(R Z5434 u90 90),Z1841,Z1841⟩,⟨Z2628,Z6190,Z2628,Z2628⟩⟩,⟨⟨Z579,Z3855,Z7612,Z579⟩,⟨(R (R Z1301 u81 81) u90 90),Z4958,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2022,(R Z5529 u87 87),Z2022,Z2022⟩,⟨(R u64 Z2845 64),Z6788,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z6980,(R u65 Z117 65)⟩,⟨(R Z932 u81 81),(R Z4412 u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1449,(R Z5227 u87 87),Z1449,Z1449⟩,⟨(R u43 Z2213 43),Z5681,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z276,Z3495,Z7203,Z276⟩,⟨Z1041,(R Z4770 u87 87),Z1041,Z1041⟩,⟨(R u127 Z1617 127),Z5324,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2495 49),Z5799,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z392,Z3679,Z7458,Z392⟩,⟨Z1168,(R Z4863 u96 96),Z1168,Z1168⟩,⟨Z1875,Z5455,Z1875,Z1875⟩,⟨Z2667,Z6418,Z2667,Z2667⟩⟩,⟨⟨(R u80 Z608 80),(R Z4000 u90 90),Z7657,(R u80 Z608 80)⟩,⟨Z1319,(R Z4983 u90 90),Z1319,Z1319⟩,⟨Z2052,(R Z5555 u87 87),Z2052,Z2052⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z161,Z3319,Z7022,Z161⟩,⟨(R (R Z985 u81 81) u87 87),Z4532,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1477,Z5252,Z1477,Z1477⟩,⟨(R (R u107 Z2241 107) u111 111),Z5718,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z305,Z3540,Z7238,Z305⟩,⟨(R (R Z1094 u81 81) u87 87),Z4793,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5366,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z5839,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3733,Z7525,Z455⟩,⟨Z1212,Z4885,Z1212,Z1212⟩,⟨(R u109 Z1918 109),Z5476,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6494,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4084 u96 96),Z7710,(R u109 Z664 109)⟩,⟨Z1371,Z5008,Z1371,Z1371⟩,⟨Z2068,(R Z5594 u90 90),Z2068,Z2068⟩,⟨(R Z2967 u62 62),Z6871,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 Z2973 126),Z6889,(R u1 Z8 1)⟩,⟨(R u78 Z703 78),Z4104,Z7736,(R u78 Z703 78)⟩,⟨Z1387,(R Z5015 u96 96),Z1387,Z1387⟩,⟨Z2077,(R Z5603 u90 90),Z2077,Z2077⟩⟩,⟨⟨Z167,Z3326,Z7044,Z167⟩,⟨Z991,(R Z4560 u96 96),Z991,Z991⟩,⟨Z1493,Z5260,Z1493,Z1493⟩,⟨(R u43 Z2246 43),Z5725,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z315,Z3553,Z7248,Z315⟩,⟨Z1100,Z4802,Z1100,Z1100⟩,⟨Z1749,(R Z5376 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z5853,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3759,Z7534,(R Z480 u14 14)⟩,⟨Z1219,Z4894,Z1219,Z1219⟩,⟨(R u109 Z1936 109),Z5483,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z6546,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3041 107),Z6937,(R u1 Z36 1)⟩,⟨(R u80 Z758 80),Z4272,Z7797,(R u80 Z758 80)⟩,⟨Z1411,Z5038,Z1411,Z1411⟩,⟨Z2093,(R Z5625 u90 90),Z2093,Z2093⟩⟩,⟨⟨Z192,Z3392,Z7109,Z192⟩,⟨Z1008,Z4640,Z1008,Z1008⟩,⟨Z1524,Z5281,Z1524,Z1524⟩,⟨Z2294,(R Z5754 u96 96),Z2294,Z2294⟩⟩,⟨⟨Z353,Z3599,Z7412,Z353⟩,⟨(R u118 Z1134 118),(R Z4822 u87 87),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u43 Z1789 43),(R (R Z5421 u87 87) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z6110,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3825,Z7590,(R u43 Z531 43)⟩,⟨(R Z1253 u96 96),(R Z4942 u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u118 Z1981 118),(R (R Z5512 u87 87) u90 90),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2793,Z6739,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3094,Z6965,(R u65 Z69 65)⟩,⟨Z883,Z4356,Z883,Z883⟩,⟨Z1428,Z5214,Z1428,Z1428⟩,⟨Z2175,Z5659,Z2175,Z2175⟩⟩,⟨⟨Z244,Z3439,Z7153,Z244⟩,⟨Z1030,Z4740,Z1030,Z1030⟩,⟨Z1578,(R Z5313 u87 87),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5776 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u80 Z381 80),Z3637,Z7436,(R u80 Z381 80)⟩,⟨Z1157,(R Z4849 u96 96),Z1157,Z1157⟩,⟨Z1856,(R Z5440 u90 90),Z1856,Z1856⟩,⟨Z2650,Z6310,Z2650,Z2650⟩⟩,⟨⟨Z589,Z3862,Z7637,Z589⟩,⟨Z1308,Z4963,Z1308,Z1308⟩,⟨Z2034,(R Z5537 u87 87),Z2034,Z2034⟩,⟨Z2850,Z6801,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z6995,(R u65 Z128 65)⟩,⟨Z957,(R Z4452 u90 90),Z957,Z957⟩,⟨(R Z1463 u90 90),(R Z5238 u90 90),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2225 43),Z5698,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z285,Z3505,Z7220,Z285⟩,⟨Z1063,Z4776,Z1063,Z1063⟩,⟨Z1630,(R Z5334 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z5811,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3688,Z7474,(R u80 Z397 80)⟩,⟨Z1201,Z4870,Z1201,Z1201⟩,⟨Z1881,Z5461,Z1881,Z1881⟩,⟨Z2673,Z6442,Z2673,Z2673⟩⟩,⟨⟨(R u45 Z631 45),Z4024,Z7673,(R u45 Z631 45)⟩,⟨Z1324,(R Z4988 u90 90),Z1324,Z1324⟩,⟨Z2057,(R Z5567 u87 87),Z2057,Z2057⟩,⟨(R Z2891 u128 128),Z6849,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2989 126),Z6895,(R u65 Z19 65)⟩,⟨(R u80 (R u78 Z711 78) 80),(R Z4200 u87 87),Z7748,(R u80 (R u78 Z711 78) 80)⟩,⟨Z1391,Z5022,Z1391,Z1391⟩,⟨Z2081,(R (R Z5609 u90 90) u96 96),Z2081,Z2081⟩⟩,⟨⟨Z177,Z3341,Z7076,Z177⟩,⟨Z996,(R Z4576 u96 96),Z996,Z996⟩,⟨Z1498,Z5265,Z1498,Z1498⟩,⟨(R u43 Z2250 43),Z5729,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z326,Z3569,Z7260,Z326⟩,⟨Z1107,Z4807,Z1107,Z1107⟩,⟨Z1768,Z5384,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z5903,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3763,Z7567,(R u78 Z486 78)⟩,⟨Z1223,(R Z4923 u87 87),Z1223,Z1223⟩,⟨Z1956,Z5489,Z1956,Z1956⟩,⟨(R u118 Z2770 118),Z6605,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3052,Z6941,(R u1 Z41 1)⟩,⟨(R u80 (R u78 Z804 78) 80),Z4300,Z7818,(R u80 (R u78 Z804 78) 80)⟩,⟨Z1416,Z5044,Z1416,Z1416⟩,⟨Z2097,(R Z5629 u90 90),Z2097,Z2097⟩⟩,⟨⟨(R u1 Z200 1),Z3397,Z7122,(R u1 Z200 1)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨(R (R Z1543 u14 14) u62 62),Z5287,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2308 45),(R Z5758 u96 96),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z359,Z3608,Z7418,Z359⟩,⟨Z1138,(R Z4829 u90 90),Z1138,Z1138⟩,⟨(R u107 Z1818 107),(R Z5425 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6130,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3832,Z7597,(R u107 Z548 107)⟩,⟨Z1275,Z4949,Z1275,Z1275⟩,⟨(R Z1991 u110 110),(R (R Z5516 u87 87) u90 90),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u127 Z2815 127),Z6752,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨Z88,(R Z3101 u128 128),Z6971,Z88⟩,⟨Z906,(R Z4380 u87 87),Z906,Z906⟩,⟨Z1432,Z5218,Z1432,Z1432⟩,⟨Z2197,(R Z5665 u96 96),Z2197,Z2197⟩⟩,⟨⟨Z263,Z3464,Z7190,Z263⟩,⟨Z1034,Z4744,Z1034,Z1034⟩,⟨Z1586,(R Z5317 u96 96),Z1586,Z1586⟩,⟨(R Z2457 u16 16),Z5789,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z385,Z3653,Z7446,Z385⟩,⟨Z1161,Z4854,Z1161,Z1161⟩,⟨Z1863,Z5446,Z1863,Z1863⟩,⟨Z2654,Z6350,Z2654,Z2654⟩⟩,⟨⟨(R u80 Z597 80),Z3868,Z7646,(R u80 Z597 80)⟩,⟨Z1312,(R Z4974 u87 87),Z1312,Z1312⟩,⟨(R Z2044 u111 111),(R (R Z5543 u87 87) u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2860 64),Z6812,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z146,(R u64 Z3282 64),Z7002,Z146⟩,⟨Z962,Z4496,Z962,Z962⟩,⟨Z1467,(R Z5242 u90 90),Z1467,Z1467⟩,⟨(R u107 Z2230 107),(R Z5709 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3521,Z7227,(R u78 Z290 78)⟩,⟨Z1068,Z4781,Z1068,Z1068⟩,⟨(R u64 Z1638 64),(R (R Z5342 u90 90) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2512 113),Z5820,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3712,Z7492,(R u1 Z408 1)⟩,⟨Z1205,Z4876,Z1205,Z1205⟩,⟨Z1886,(R Z5467 u96 96),Z1886,Z1886⟩,⟨Z2677,Z6462,Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4040,Z7690,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1329,Z4999,Z1329,Z1329⟩,⟨Z2061,(R Z5573 u87 87),Z2061,Z2061⟩,⟨(R u49 Z2902 49),Z6856,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3015 43),Z6906,(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z4220,Z7770,(R Z746 u16 16)⟩,⟨Z1397,Z5026,Z1397,Z1397⟩,⟨Z2085,(R (R Z5613 u90 90) u96 96),Z2085,Z2085⟩⟩,⟨⟨Z183,Z3357,Z7095,Z183⟩,⟨Z1000,Z4600,Z1000,Z1000⟩,⟨Z1506,(R Z5271 u96 96),Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z5735,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z341,Z3578,Z7272,Z341⟩,⟨(R Z1121 u54 54),(R (R Z4813 u87 87) u90 90),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1772,Z5403,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6005,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3773,Z7571,(R u78 Z503 78)⟩,⟨Z1239,Z4928,Z1239,Z1239⟩,⟨(R Z1966 u54 54),Z5495,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 (R u118 Z2775 118) 126),Z6654,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3067,Z6951,(R u1 Z45 1)⟩,⟨(R u80 (R u78 Z816 78) 80),Z4328,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1420,Z5193,Z1420,Z1420⟩,⟨Z2101,(R Z5638 u90 90),Z2101,Z2101⟩⟩,⟨⟨(R u65 Z225 65),Z3415,Z7137,(R u65 Z225 65)⟩,⟨Z1022,Z4696,Z1022,Z1022⟩,⟨(R u126 Z1554 126),Z5293,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2312 45),(R Z5764 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z366,Z3616,Z7424,Z366⟩,⟨Z1149,(R Z4833 u90 90),Z1149,Z1149⟩,⟨(R u107 Z1830 107),(R Z5431 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z6174,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3847,Z7602,(R u107 Z558 107)⟩,⟨Z1293,Z4955,Z1293,Z1293⟩,⟨Z2018,(R (R Z5522 u87 87) u96 96),Z2018,Z2018⟩,⟨(R u127 Z2830 127),Z6781,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3124 45),Z6975,(R u1 Z100 1)⟩,⟨Z922,(R Z4400 u87 87),Z922,Z922⟩,⟨Z1439,(R Z5224 u87 87),Z1439,Z1439⟩,⟨(R Z2204 u110 110),(R Z5669 u96 96),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R Z272 u14 14),Z3489,Z7194,(R Z272 u14 14)⟩,⟨Z1038,Z4748,Z1038,Z1038⟩,⟨(R Z1598 u63 63),Z5321,(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u49 Z2491 49),Z5796,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z389,Z3671,Z7454,Z389⟩,⟨Z1165,(R Z4860 u96 96),Z1165,Z1165⟩,⟨Z1870,Z5450,Z1870,Z1870⟩,⟨Z2664,Z6406,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z604 80),Z3976,Z7653,(R u80 Z604 80)⟩,⟨Z1316,(R Z4980 u90 90),Z1316,Z1316⟩,⟨Z2049,(R (R Z5547 u87 87) u96 96),Z2049,Z2049⟩,⟨(R u118 Z2870 118),Z6821,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩⟩,⟨⟨⟨Z158,(R u64 (R (R Z3287 u62 62) u63 63) 64),Z7007,Z158⟩,⟨Z982,Z4520,Z982,Z982⟩,⟨Z1473,(R Z5248 u96 96),Z1473,Z1473⟩,⟨(R u107 Z2238 107),(R Z5713 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z300,Z3531,Z7232,Z300⟩,⟨(R (R Z1090 u81 81) u87 87),Z4790,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5349 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z5828,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7507,(R u65 Z440 65)⟩,⟨Z1209,Z4880,Z1209,Z1209⟩,⟨Z1890,Z5473,Z1890,Z1890⟩,⟨Z2681,Z6474,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z659 109),(R Z4072 u90 90),Z7699,(R u109 Z659 109)⟩,⟨Z1362,Z5005,Z1362,Z1362⟩,⟨Z2065,(R Z5581 u87 87),Z2065,Z2065⟩,⟨(R Z2942 u125 125),Z6864,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 (R u107 Z3031 107) 127),Z6933,(R u65 Z30 65)⟩,⟨Z750,Z4236,Z7779,Z750⟩,⟨Z1403,Z5032,Z1403,Z1403⟩,⟨Z2089,(R Z5619 u90 90),Z2089,Z2089⟩⟩,⟨⟨Z188,Z3375,Z7101,Z188⟩,⟨Z1004,Z4624,Z1004,Z1004⟩,⟨(R Z1517 u125 125),Z5277,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u107 Z2274 107),Z5743,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R Z349 u87 87),Z3589,Z7402,(R Z349 u87 87)⟩,⟨(R u118 Z1128 118),(R Z4818 u87 87),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1780,Z5412,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z6050,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3799,Z7578,(R u43 Z521 43)⟩,⟨(R (R Z1248 u87 87) u96 96),Z4933,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u118 Z1972 118),Z5503,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u126 (R u118 Z2780 118) 126),Z6722,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3082,Z6960,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4336,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1424,Z5210,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5644 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3433,Z7142,(R u65 Z232 65)⟩,⟨Z1026,Z4736,Z1026,Z1026⟩,⟨Z1573,Z5300,Z1573,Z1573⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z5770 u96 96),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z377 u16 16),Z3620,Z7429,(R Z377 u16 16)⟩,⟨Z1153,Z4843,Z1153,Z1153⟩,⟨Z1847,(R Z5435 u90 90),Z1847,Z1847⟩,⟨Z2645,Z6198,Z2645,Z2645⟩⟩,⟨⟨Z585,Z3858,Z7613,Z585⟩,⟨(R (R Z1302 u81 81) u90 90),Z4959,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2025,(R (R Z5532 u87 87) u96 96),Z2025,Z2025⟩,⟨Z2846,Z6794,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3255 127),Z6982,(R u65 Z118 65)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R Z4432 u90 90) u96 96),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1459,(R Z5229 u87 87),Z1459,Z1459⟩,⟨(R u43 Z2214 43),Z5684,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z277,Z3496,Z7209,Z277⟩,⟨Z1042,(R Z4771 u90 90),Z1042,Z1042⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5327 u87 87) u90 90),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2496 49),Z5803,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u80 Z393 80),Z3680,Z7459,(R u80 Z393 80)⟩,⟨Z1169,(R Z4864 u96 96),Z1169,Z1169⟩,⟨Z1876,Z5457,Z1876,Z1876⟩,⟨Z2669,Z6422,Z2669,Z2669⟩⟩,⟨⟨(R u80 Z609 80),Z4008,Z7658,(R u80 Z609 80)⟩,⟨Z1320,(R Z4984 u90 90),Z1320,Z1320⟩,⟨Z2053,(R Z5556 u87 87),Z2053,Z2053⟩,⟨(R u118 Z2878 118),Z6833,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨Z162,Z3320,Z7028,Z162⟩,⟨(R Z986 u81 81),Z4536,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1484,Z5253,Z1484,Z1484⟩,⟨Z2242,Z5719,Z2242,Z2242⟩⟩,⟨⟨Z307,Z3542,Z7239,Z307⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨Z1731,Z5368,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z5840,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3735,Z7526,Z459⟩,⟨Z1215,Z4886,Z1215,Z1215⟩,⟨(R u109 Z1924 109),Z5477,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6498,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4088,Z7713,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1381,Z5009,Z1381,Z1381⟩,⟨Z2069,(R Z5595 u90 90),Z2069,Z2069⟩,⟨(R Z2968 u62 62),Z6872,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z2978 126),Z6891,(R u1 Z9 1)⟩,⟨(R u78 Z705 78),Z4108,Z7738,(R u78 Z705 78)⟩,⟨Z1388,(R Z5016 u96 96),Z1388,Z1388⟩,⟨Z2078,(R Z5604 u90 90),Z2078,Z2078⟩⟩,⟨⟨Z173,Z3335,Z7047,Z173⟩,⟨Z992,(R Z4564 u96 96),Z992,Z992⟩,⟨Z1494,Z5262,Z1494,Z1494⟩,⟨(R u43 Z2247 43),Z5726,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z318,Z3555,Z7251,Z318⟩,⟨Z1101,(R Z4803 u96 96),Z1101,Z1101⟩,⟨Z1754,(R Z5377 u96 96),Z1754,Z1754⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5854,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z481 u14 14),Z3760,Z7536,(R Z481 u14 14)⟩,⟨Z1220,Z4895,Z1220,Z1220⟩,⟨Z1939,Z5484,Z1939,Z1939⟩,⟨(R u118 Z2764 118),Z6562,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u107 Z3042 107) 127),Z6938,(R u1 Z37 1)⟩,⟨Z764,(R Z4276 u96 96),Z7798,Z764⟩,⟨Z1412,Z5039,Z1412,Z1412⟩,⟨Z2094,(R Z5626 u90 90),Z2094,Z2094⟩⟩,⟨⟨Z193,Z3393,Z7110,Z193⟩,⟨Z1009,Z4652,Z1009,Z1009⟩,⟨Z1530,Z5282,Z1530,Z1530⟩,⟨(R u45 Z2299 45),(R Z5755 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z354,Z3601,Z7413,Z354⟩,⟨Z1135,(R Z4823 u87 87),Z1135,Z1135⟩,⟨(R u43 Z1801 43),(R Z5422 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),Z6118,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3826,Z7591,(R u107 Z542 107)⟩,⟨Z1254,Z4946,Z1254,Z1254⟩,⟨Z1982,(R (R Z5513 u87 87) u90 90),Z1982,Z1982⟩,⟨Z2797,Z6740,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3098,Z6966,(R u65 Z70 65)⟩,⟨Z894,Z4357,Z894,Z894⟩,⟨Z1429,Z5215,Z1429,Z1429⟩,⟨Z2176,Z5660,Z2176,Z2176⟩⟩,⟨⟨Z247,Z3460,Z7158,Z247⟩,⟨Z1031,(R Z4741 u96 96),Z1031,Z1031⟩,⟨Z1580,(R Z5314 u90 90),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5779 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z382,Z3639,Z7438,Z382⟩,⟨Z1158,Z4850,Z1158,Z1158⟩,⟨Z1858,Z5443,Z1858,Z1858⟩,⟨Z2651,Z6314,Z2651,Z2651⟩⟩,⟨⟨(R Z590 u16 16),Z3863,Z7641,(R Z590 u16 16)⟩,⟨Z1309,(R (R Z4966 u87 87) u90 90),Z1309,Z1309⟩,⟨Z2038,(R Z5538 u87 87),Z2038,Z2038⟩,⟨(R u64 Z2857 64),Z6806,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z6996,(R u65 Z130 65)⟩,⟨Z958,(R Z4456 u90 90),Z958,Z958⟩,⟨(R Z1464 u96 96),(R Z5239 u90 90),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u107 Z2226 107),Z5699,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z286,Z3506,Z7221,Z286⟩,⟨Z1064,Z4777,Z1064,Z1064⟩,⟨(R u64 Z1632 64),(R Z5335 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2508 113),Z5817,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3694,Z7477,(R u80 Z399 80)⟩,⟨Z1202,Z4871,Z1202,Z1202⟩,⟨Z1882,(R Z5464 u96 96),Z1882,Z1882⟩,⟨Z2674,Z6450,Z2674,Z2674⟩⟩,⟨⟨(R u45 Z634 45),Z4028,Z7675,(R u45 Z634 45)⟩,⟨Z1325,(R Z4992 u96 96),Z1325,Z1325⟩,⟨Z2058,(R Z5568 u87 87),Z2058,Z2058⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2996 u90 90),Z6902,(R u65 Z20 65)⟩,⟨(R u78 Z714 78),(R Z4204 u90 90),Z7752,(R u78 Z714 78)⟩,⟨Z1392,Z5023,Z1392,Z1392⟩,⟨Z2082,(R (R Z5610 u90 90) u96 96),Z2082,Z2082⟩⟩,⟨⟨Z179,Z3351,Z7086,Z179⟩,⟨Z997,(R Z4580 u96 96),Z997,Z997⟩,⟨Z1500,(R Z5268 u96 96),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z5732,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z330,Z3572,Z7263,Z330⟩,⟨Z1109,Z4808,Z1109,Z1109⟩,⟨Z1769,Z5386,Z1769,Z1769⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5978,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u78 Z492 78),Z3764,Z7568,(R u78 Z492 78)⟩,⟨Z1224,(R Z4924 u90 90),Z1224,Z1224⟩,⟨Z1961,Z5490,Z1961,Z1961⟩,⟨(R u126 (R u118 Z2771 118) 126),Z6606,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3057 64),Z6943,(R u1 Z42 1)⟩,⟨(R u80 (R u78 Z805 78) 80),(R Z4316 u87 87),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1417,Z5047,Z1417,Z1417⟩,⟨Z2098,(R Z5633 u90 90),Z2098,Z2098⟩⟩,⟨⟨(R u1 Z206 1),Z3399,Z7128,(R u1 Z206 1)⟩,⟨Z1019,Z4676,Z1019,Z1019⟩,⟨(R (R Z1544 u14 14) u62 62),Z5288,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2309 45),(R Z5761 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z360,Z3613,Z7420,Z360⟩,⟨(R u118 Z1139 118),(R Z4830 u90 90),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u107 Z1819 107),(R Z5426 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),Z6134,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3842,Z7598,(R u107 Z551 107)⟩,⟨Z1276,(R Z4952 u87 87),Z1276,Z1276⟩,⟨Z1996,(R (R Z5517 u87 87) u90 90),Z1996,Z1996⟩,⟨(R u127 Z2818 127),Z6758,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3102,Z6972,(R u1 Z89 1)⟩,⟨Z907,(R (R Z4384 u87 87) u96 96),Z907,Z907⟩,⟨Z1433,Z5219,Z1433,Z1433⟩,⟨Z2201,(R Z5666 u96 96),Z2201,Z2201⟩⟩,⟨⟨(R Z268 u14 14),Z3465,Z7191,(R Z268 u14 14)⟩,⟨Z1035,Z4745,Z1035,Z1035⟩,⟨Z1589,Z5318,Z1589,Z1589⟩,⟨(R u80 Z2479 80),Z5790,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z386,Z3654,Z7447,Z386⟩,⟨Z1162,Z4855,Z1162,Z1162⟩,⟨Z1864,Z5447,Z1864,Z1864⟩,⟨Z2659,Z6354,Z2659,Z2659⟩⟩,⟨⟨Z599,Z3875,Z7647,Z599⟩,⟨Z1313,(R Z4975 u87 87),Z1313,Z1313⟩,⟨(R Z2046 u111 111),(R (R Z5544 u87 87) u96 96),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2863 u54 54),Z6813,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩⟩,⟨⟨⟨Z150,(R u64 Z3283 64),Z7003,Z150⟩,⟨Z970,Z4500,Z970,Z970⟩,⟨Z1468,(R Z5243 u90 90),Z1468,Z1468⟩,⟨(R u107 Z2232 107),(R Z5710 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u78 Z291 78),Z3524,Z7228,(R u78 Z291 78)⟩,⟨Z1076,Z4784,Z1076,Z1076⟩,⟨(R u64 Z1640 64),(R Z5346 u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2513 113),Z5823,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3713,Z7501,(R u1 Z411 1)⟩,⟨Z1206,Z4877,Z1206,Z1206⟩,⟨Z1887,(R Z5468 u96 96),Z1887,Z1887⟩,⟨Z2678,Z6466,Z2678,Z2678⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4056,Z7691,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1330,(R Z5002 u96 96),Z1330,Z1330⟩,⟨Z2062,(R Z5574 u87 87),Z2062,Z2062⟩,⟨(R u113 Z2921 113),Z6857,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3019 43),Z6907,(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4224,Z7773,(R Z747 u16 16)⟩,⟨Z1398,Z5029,Z1398,Z1398⟩,⟨Z2086,(R (R Z5614 u90 90) u96 96),Z2086,Z2086⟩⟩,⟨⟨Z185,Z3363,Z7097,Z185⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1509,(R Z5272 u96 96),Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z5738,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z344,Z3581,Z7278,Z344⟩,⟨Z1124,(R Z4814 u87 87),Z1124,Z1124⟩,⟨Z1775,Z5404,Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6006,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3793,Z7572,(R Z509 u90 90)⟩,⟨Z1240,Z4929,Z1240,Z1240⟩,⟨(R Z1967 u54 54),Z5496,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 Z2776 118),Z6713,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3070 64),Z6953,(R u65 Z62 65)⟩,⟨(R u80 (R u78 Z818 78) 80),(R Z4329 u96 96),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨Z2102,(R Z5639 u90 90),Z2102,Z2102⟩⟩,⟨⟨(R u65 Z226 65),Z3417,Z7138,(R u65 Z226 65)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5294,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u109 Z2322 109),(R Z5765 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z369,Z3617,Z7425,Z369⟩,⟨Z1150,(R Z4834 u90 90),Z1150,Z1150⟩,⟨Z1833,(R Z5432 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3848,Z7603,Z559⟩,⟨Z1296,(R Z4956 u96 96),Z1296,Z1296⟩,⟨Z2020,(R Z5527 u87 87),Z2020,Z2020⟩,⟨(R Z2836 u87 87),Z6784,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z3125 45),Z6976,(R u65 Z115 65)⟩,⟨(R (R Z930 u81 81) u90 90),(R Z4404 u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1447,(R (R Z5225 u87 87) u96 96),Z1447,Z1447⟩,⟨(R Z2206 u110 110),Z5676,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R Z273 u14 14),Z3491,Z7196,(R Z273 u14 14)⟩,⟨Z1039,Z4768,Z1039,Z1039⟩,⟨(R u127 Z1611 127),Z5322,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2492 49),Z5797,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3672,Z7455,(R u80 Z390 80)⟩,⟨Z1166,(R Z4861 u96 96),Z1166,Z1166⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨Z2665,Z6410,Z2665,Z2665⟩⟩,⟨⟨Z605,Z3984,Z7654,Z605⟩,⟨Z1317,(R (R Z4981 u90 90) u96 96),Z1317,Z1317⟩,⟨Z2050,(R (R Z5548 u87 87) u96 96),Z2050,Z2050⟩,⟨Z2872,Z6822,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z159,Z3317,Z7011,Z159⟩,⟨(R (R Z983 u81 81) u87 87),Z4524,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1474,Z5249,Z1474,Z1474⟩,⟨(R u107 Z2239 107),(R Z5714 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z302,Z3536,Z7233,Z302⟩,⟨(R (R Z1091 u81 81) u87 87),Z4791,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5364,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5829,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,Z7510,(R u65 Z446 65)⟩,⟨Z1210,Z4883,Z1210,Z1210⟩,⟨(R u45 Z1892 45),Z5474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6486,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z660 109),Z4076,Z7700,(R u109 Z660 109)⟩,⟨Z1365,Z5006,Z1365,Z1365⟩,⟨Z2066,(R (R Z5588 u90 90) u96 96),Z2066,Z2066⟩,⟨Z2946,Z6866,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u107 Z3033 107),Z6934,(R u65 Z32 65)⟩,⟨(R u80 Z752 80),Z4240,Z7782,(R u80 Z752 80)⟩,⟨Z1404,Z5033,Z1404,Z1404⟩,⟨Z2090,(R Z5620 u90 90),Z2090,Z2090⟩⟩,⟨⟨Z189,Z3378,Z7102,Z189⟩,⟨Z1005,Z4628,Z1005,Z1005⟩,⟨Z1519,Z5278,Z1519,Z1519⟩,⟨(R u107 Z2276 107),Z5744,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R Z350 u87 87),Z3591,Z7405,(R Z350 u87 87)⟩,⟨(R u118 Z1130 118),(R Z4819 u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1781,(R (R Z5418 u87 87) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2577 49),Z6054,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3800,Z7583,(R u43 Z522 43)⟩,⟨(R (R Z1249 u87 87) u96 96),Z4934,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u118 Z1975 118),(R (R Z5509 u87 87) u90 90),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2783 118),Z6723,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3087,Z6961,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4344,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5647 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,Z7146,(R u65 Z233 65)⟩,⟨Z1027,(R Z4737 u87 87),Z1027,Z1027⟩,⟨Z1574,Z5303,Z1574,Z1574⟩,⟨(R u45 Z2330 45),(R Z5771 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3632,Z7432,(R Z378 u16 16)⟩,⟨Z1154,Z4844,Z1154,Z1154⟩,⟨Z1849,(R Z5436 u90 90),Z1849,Z1849⟩,⟨Z2646,Z6298,Z2646,Z2646⟩⟩,⟨⟨(R Z586 u16 16),Z3859,Z7618,(R Z586 u16 16)⟩,⟨(R (R Z1304 u81 81) u90 90),Z4960,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2026,(R Z5533 u87 87),Z2026,Z2026⟩,⟨Z2847,Z6797,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6990,(R u65 Z125 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z4444 u90 90),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5231 u87 87),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2222 43),Z5689,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u78 Z281 78),Z3498,Z7215,(R u78 Z281 78)⟩,⟨Z1044,Z4772,Z1044,Z1044⟩,⟨Z1626,(R (R Z5330 u87 87) u96 96),Z1626,Z1626⟩,⟨(R u49 Z2499 49),Z5804,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u80 Z394 80),Z3683,Z7462,(R u80 Z394 80)⟩,⟨Z1170,(R Z4865 u96 96),Z1170,Z1170⟩,⟨Z1877,Z5458,Z1877,Z1877⟩,⟨Z2670,Z6426,Z2670,Z2670⟩⟩,⟨⟨(R u80 Z610 80),(R Z4012 u96 96),Z7661,(R u80 Z610 80)⟩,⟨Z1321,(R Z4985 u90 90),Z1321,Z1321⟩,⟨Z2054,(R Z5560 u87 87),Z2054,Z2054⟩,⟨(R u118 Z2879 118),Z6839,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩⟩,⟨⟨⟨Z164,Z3321,Z7029,Z164⟩,⟨(R (R Z988 u81 81) u87 87),Z4540,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1487,Z5254,Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z5720,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z308,Z3545,Z7240,Z308⟩,⟨Z1096,Z4795,Z1096,Z1096⟩,⟨Z1742,(R Z5373 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z5843,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z462,Z3741,Z7531,Z462⟩,⟨Z1216,Z4889,Z1216,Z1216⟩,⟨(R u109 Z1925 109),Z5478,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z6510,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4092,Z7721,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1382,(R Z5012 u96 96),Z1382,Z1382⟩,⟨Z2074,(R (R Z5598 u90 90) u96 96),Z2074,Z2074⟩,⟨Z2970,Z6884,Z2970,Z2970⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z2983 126),Z6892,(R u1 Z12 1)⟩,⟨(R u80 (R u78 Z708 78) 80),Z4112,Z7739,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1389,(R Z5017 u96 96),Z1389,Z1389⟩,⟨Z2079,(R Z5605 u90 90),Z2079,Z2079⟩⟩,⟨⟨Z175,Z3337,Z7073,Z175⟩,⟨Z993,(R Z4568 u96 96),Z993,Z993⟩,⟨Z1495,Z5263,Z1495,Z1495⟩,⟨(R u43 Z2248 43),Z5727,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z320,Z3557,Z7255,Z320⟩,⟨Z1103,Z4805,Z1103,Z1103⟩,⟨Z1755,(R Z5378 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z5857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3761,Z7546,(R Z484 u14 14)⟩,⟨Z1221,Z4898,Z1221,Z1221⟩,⟨Z1943,Z5485,Z1943,Z1943⟩,⟨(R u126 (R u118 Z2768 118) 126),Z6578,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u107 Z3044 107) 127),Z6939,(R u1 Z38 1)⟩,⟨Z767,Z4284,Z7803,Z767⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨Z2095,(R Z5627 u90 90),Z2095,Z2095⟩⟩,⟨⟨Z194,Z3394,Z7112,Z194⟩,⟨Z1016,Z4656,Z1016,Z1016⟩,⟨(R Z1540 u14 14),Z5285,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2301 45),(R Z5756 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z356,Z3602,Z7414,Z356⟩,⟨(R u118 Z1136 118),(R Z4827 u90 90),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u43 Z1802 43),(R Z5423 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),Z6122,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3829,Z7592,(R u107 Z545 107)⟩,⟨Z1255,Z4947,Z1255,Z1255⟩,⟨(R u118 Z1985 118),(R (R Z5514 u87 87) u90 90),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R Z2809 u63 63),Z6741,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3099 u128 128),Z6968,(R u65 Z71 65)⟩,⟨Z904,Z4359,Z904,Z904⟩,⟨Z1430,Z5216,Z1430,Z1430⟩,⟨Z2177,(R Z5663 u96 96),Z2177,Z2177⟩⟩,⟨⟨Z251,Z3462,Z7161,Z251⟩,⟨Z1032,Z4742,Z1032,Z1032⟩,⟨Z1583,Z5315,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5780 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z383,Z3641,Z7442,Z383⟩,⟨Z1159,Z4851,Z1159,Z1159⟩,⟨Z1859,(R Z5444 u96 96),Z1859,Z1859⟩,⟨Z2652,Z6326,Z2652,Z2652⟩⟩,⟨⟨(R Z591 u16 16),Z3864,Z7643,(R Z591 u16 16)⟩,⟨Z1310,(R (R Z4969 u87 87) u96 96),Z1310,Z1310⟩,⟨Z2041,(R Z5539 u87 87),Z2041,Z2041⟩,⟨(R u64 Z2858 64),Z6809,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z139,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6999,Z139⟩,⟨Z959,(R Z4460 u90 90),Z959,Z959⟩,⟨(R (R Z1465 u90 90) u96 96),(R Z5240 u90 90),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u107 Z2228 107),Z5702,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3517,Z7222,(R u78 Z287 78)⟩,⟨Z1065,Z4778,Z1065,Z1065⟩,⟨(R u64 Z1634 64),(R Z5336 u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2509 113),Z5818,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z402,Z3707,Z7481,Z402⟩,⟨Z1203,Z4872,Z1203,Z1203⟩,⟨Z1884,(R Z5465 u96 96),Z1884,Z1884⟩,⟨Z2675,Z6454,Z2675,Z2675⟩⟩,⟨⟨(R u45 Z638 45),Z4032,Z7676,(R u45 Z638 45)⟩,⟨Z1326,Z4997,Z1326,Z1326⟩,⟨Z2059,(R Z5569 u87 87),Z2059,Z2059⟩,⟨(R u49 Z2895 49),Z6851,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2999,Z6904,(R u65 Z21 65)⟩,⟨(R (R u78 Z722 78) u110 110),Z4212,Z7754,(R (R u78 Z722 78) u110 110)⟩,⟨Z1393,Z5024,Z1393,Z1393⟩,⟨Z2083,(R (R Z5611 u90 90) u96 96),Z2083,Z2083⟩⟩,⟨⟨Z180,Z3352,Z7087,Z180⟩,⟨Z998,Z4592,Z998,Z998⟩,⟨Z1503,(R Z5269 u96 96),Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z5733,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z333,Z3574,Z7266,Z333⟩,⟨Z1112,Z4809,Z1112,Z1112⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5982,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u78 Z496 78),Z3765,Z7569,(R u78 Z496 78)⟩,⟨Z1226,Z4926,Z1226,Z1226⟩,⟨(R Z1964 u54 54),Z5491,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2773 118),Z6630,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3063 64),Z6944,(R u1 Z43 1)⟩,⟨(R u80 (R u78 Z807 78) 80),(R Z4320 u90 90),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1418,Z5048,Z1418,Z1418⟩,⟨Z2099,(R Z5634 u90 90),Z2099,Z2099⟩⟩,⟨⟨Z218,Z3412,Z7129,Z218⟩,⟨Z1020,Z4680,Z1020,Z1020⟩,⟨(R (R Z1545 u14 14) u62 62),Z5289,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2310 45),(R Z5762 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z363,Z3614,Z7421,Z363⟩,⟨(R u118 Z1140 118),(R Z4831 u90 90),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u107 Z1827 107),(R Z5427 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6145,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3843,Z7599,(R u107 Z554 107)⟩,⟨Z1278,(R Z4953 u90 90),Z1278,Z1278⟩,⟨Z2006,(R (R Z5518 u87 87) u90 90),Z2006,Z2006⟩,⟨(R u127 Z2821 127),Z6779,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3103 u128 128),Z6973,(R u1 Z91 1)⟩,⟨Z908,(R Z4388 u87 87),Z908,Z908⟩,⟨Z1434,(R (R Z5222 u87 87) u90 90),Z1434,Z1434⟩,⟨(R Z2202 u110 110),(R Z5667 u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨(R Z269 u14 14),Z3467,Z7192,(R Z269 u14 14)⟩,⟨Z1036,Z4746,Z1036,Z1036⟩,⟨(R Z1594 u63 63),Z5319,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z5791,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u80 Z387 80),Z3656,Z7448,(R u80 Z387 80)⟩,⟨Z1163,Z4856,Z1163,Z1163⟩,⟨Z1866,Z5448,Z1866,Z1866⟩,⟨Z2662,Z6366,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z602 80),Z3881,Z7650,(R u80 Z602 80)⟩,⟨Z1314,(R Z4976 u87 87),Z1314,Z1314⟩,⟨(R Z2047 u111 111),(R (R Z5545 u87 87) u96 96),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u118 Z2867 118),Z6819,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨Z152,(R u64 Z3284 64),Z7004,Z152⟩,⟨Z971,Z4504,Z971,Z971⟩,⟨Z1471,(R Z5244 u90 90),Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R Z5711 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u78 Z293 78),Z3525,Z7229,(R u78 Z293 78)⟩,⟨Z1077,(R Z4785 u87 87),Z1077,Z1077⟩,⟨(R u64 Z1643 64),(R Z5347 u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2515 113),Z5824,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3715,Z7503,(R u1 Z414 1)⟩,⟨Z1207,Z4878,Z1207,Z1207⟩,⟨Z1888,(R Z5469 u96 96),Z1888,Z1888⟩,⟨Z2679,Z6469,Z2679,Z2679⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4064,Z7694,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2063,(R Z5577 u87 87),Z2063,Z2063⟩,⟨(R u113 Z2928 113),Z6858,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3021 u63 63),Z6910,(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4228,Z7776,(R Z748 u16 16)⟩,⟨Z1400,Z5030,Z1400,Z1400⟩,⟨Z2087,(R Z5617 u90 90),Z2087,Z2087⟩⟩,⟨⟨Z186,Z3372,Z7098,Z186⟩,⟨Z1002,Z4608,Z1002,Z1002⟩,⟨(R Z1515 u125 125),(R Z5273 u96 96),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u107 Z2272 107),Z5739,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z347 u87 87),Z3582,Z7281,(R Z347 u87 87)⟩,⟨(R u118 Z1125 118),(R (R Z4816 u87 87) u96 96),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1778,Z5408,Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z6007,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3794,Z7573,Z512⟩,⟨Z1243,Z4930,Z1243,Z1243⟩,⟨(R Z1969 u54 54),Z5499,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u126 (R u118 Z2777 118) 126),Z6718,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3076,Z6954,(R u65 Z63 65)⟩,⟨(R u80 Z821 80),(R Z4331 u96 96),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1422,(R Z5208 u87 87),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5640 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3418,Z7139,(R u65 Z227 65)⟩,⟨Z1024,Z4712,Z1024,Z1024⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5295,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u109 Z2324 109),(R Z5768 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z372,Z3618,Z7427,Z372⟩,⟨Z1151,(R Z4835 u90 90),Z1151,Z1151⟩,⟨Z1837,(R (R Z5433 u90 90) u96 96),Z1837,Z1837⟩,⟨Z2626,Z6186,Z2626,Z2626⟩⟩,⟨⟨Z565,Z3854,Z7606,Z565⟩,⟨Z1299,Z4957,Z1299,Z1299⟩,⟨Z2021,(R Z5528 u87 87),Z2021,Z2021⟩,⟨Z2840,Z6787,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u118 Z3202 118) 126),Z6977,(R u65 Z116 65)⟩,⟨(R (R Z931 u81 81) u90 90),(R Z4408 u87 87),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1448,(R Z5226 u87 87),Z1448,Z1448⟩,⟨(R u43 Z2212 43),Z5677,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u78 Z275 78),Z3493,Z7200,(R u78 Z275 78)⟩,⟨Z1040,Z4769,Z1040,Z1040⟩,⟨(R u127 Z1614 127),Z5323,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2494 49),Z5798,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z391,Z3675,Z7456,Z391⟩,⟨Z1167,(R Z4862 u96 96),Z1167,Z1167⟩,⟨Z1874,(R Z5454 u96 96),Z1874,Z1874⟩,⟨Z2666,Z6414,Z2666,Z2666⟩⟩,⟨⟨Z607,(R Z3996 u87 87),Z7655,Z607⟩,⟨Z1318,(R Z4982 u90 90),Z1318,Z1318⟩,⟨Z2051,(R Z5551 u87 87),Z2051,Z2051⟩,⟨Z2873,Z6823,Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z160,Z3318,Z7016,Z160⟩,⟨(R (R Z984 u81 81) u87 87),Z4528,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1475,Z5250,Z1475,Z1475⟩,⟨(R u107 Z2240 107),Z5717,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z303,Z3538,Z7236,Z303⟩,⟨(R Z1093 u81 81),Z4792,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5365,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z5832,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z449 65),Z3724,Z7522,(R u65 Z449 65)⟩,⟨Z1211,Z4884,Z1211,Z1211⟩,⟨(R u45 Z1898 45),Z5475,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6493,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u109 Z663 109),Z4080,Z7703,(R u109 Z663 109)⟩,⟨Z1367,Z5007,Z1367,Z1367⟩,⟨Z2067,(R Z5593 u90 90),Z2067,Z2067⟩,⟨Z2962,Z6869,Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3035 107),Z6935,(R (R u65 Z34 65) u81 81)⟩,⟨(R u80 Z753 80),Z4244,Z7784,(R u80 Z753 80)⟩,⟨Z1409,Z5036,Z1409,Z1409⟩,⟨Z2091,(R Z5621 u90 90),Z2091,Z2091⟩⟩,⟨⟨Z190,Z3382,Z7105,Z190⟩,⟨Z1006,Z4632,Z1006,Z1006⟩,⟨Z1520,Z5279,Z1520,Z1520⟩,⟨(R u107 Z2277 107),Z5747,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z351 u87 87),Z3594,Z7406,(R Z351 u87 87)⟩,⟨(R u118 Z1131 118),(R Z4820 u87 87),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1782,(R Z5419 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z6066,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3818,Z7586,(R u43 Z525 43)⟩,⟨(R (R Z1251 u87 87) u96 96),Z4937,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z1976,(R (R Z5510 u87 87) u90 90),Z1976,Z1976⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3092,Z6962,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4348,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1426,(R Z5212 u96 96),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5653 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3436,Z7147,(R u65 Z237 65)⟩,⟨Z1028,(R Z4738 u90 90),Z1028,Z1028⟩,⟨Z1575,Z5304,Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z5774 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3633,Z7434,(R Z379 u16 16)⟩,⟨Z1155,Z4845,Z1155,Z1155⟩,⟨Z1850,(R Z5438 u90 90),Z1850,Z1850⟩,⟨Z2647,Z6302,Z2647,Z2647⟩⟩,⟨⟨(R Z587 u16 16),Z3860,Z7633,(R Z587 u16 16)⟩,⟨(R (R Z1305 u81 81) u90 90),Z4961,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2028,(R Z5534 u87 87),Z2028,Z2028⟩,⟨(R u64 Z2848 64),Z6799,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6992,(R u65 Z126 65)⟩,⟨Z936,(R Z4449 u90 90),Z936,Z936⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5232 u87 87),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u43 Z2223 43),Z5693,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u78 Z282 78),Z3500,Z7216,(R u78 Z282 78)⟩,⟨Z1056,(R Z4774 u96 96),Z1056,Z1056⟩,⟨Z1627,(R Z5332 u87 87),Z1627,Z1627⟩,⟨(R u49 Z2505 49),Z5807,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z395,Z3684,Z7466,Z395⟩,⟨Z1172,Z4868,Z1172,Z1172⟩,⟨Z1879,Z5459,Z1879,Z1879⟩,⟨Z2671,Z6430,Z2671,Z2671⟩⟩,⟨⟨Z615,Z4016,Z7667,Z615⟩,⟨Z1322,(R Z4986 u90 90),Z1322,Z1322⟩,⟨Z2055,(R Z5562 u87 87),Z2055,Z2055⟩,⟨(R u118 Z2882 118),Z6842,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩⟩,⟨⟨⟨Z165,Z3322,Z7040,Z165⟩,⟨Z989,Z4544,Z989,Z989⟩,⟨Z1488,(R Z5258 u96 96),Z1488,Z1488⟩,⟨(R u43 Z2244 43),Z5721,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z309,Z3546,Z7242,Z309⟩,⟨Z1097,(R Z4799 u87 87),Z1097,Z1097⟩,⟨Z1745,(R Z5374 u96 96),Z1745,Z1745⟩,⟨(R u49 Z2530 49),Z5844,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z463,Z3756,Z7532,Z463⟩,⟨Z1217,Z4890,Z1217,Z1217⟩,⟨(R u109 Z1930 109),Z5481,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z6526,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4096,Z7733,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1383,(R Z5013 u96 96),Z1383,Z1383⟩,⟨Z2075,(R Z5599 u90 90),Z2075,Z2075⟩,⟨(R Z2971 u62 62),Z6886,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42239 ok42239)
