import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29802 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210291) (lf 16795500060732) (lf 3589)) (node (lf 31590276779) (lf 6133923054114856) (lf 31590276779) (lf 31590276779)) (node (lf 8177645701662856) (lf 58818680) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31871060140) (lf 16236883769358) (lf 31871060140) (lf 31871060140))) (node (node (lf 26887656070) (lf 14594746656812) (lf 26887656070) (lf 26887656070)) (node (lf 12869165) (lf 6556273498151980) (lf 12869165) (lf 12869165)) (node (lf 108227) (lf 28362962980) (lf 108227) (lf 108227)) (node (lf 6705727163172169780) (lf 12254094320676) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 41758343) (lf 34142519422) (lf 41758343) (lf 41758343)) (node (lf 33200369331) (lf 23386417198) (lf 33200369331) (lf 33200369331)) (node (lf 114331) (lf 16386429344872) (lf 114331) (lf 114331)) (node (lf 17557085609182) (lf 6486041923969066) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 6415535501558918) (lf 30110465070) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34410426544) (lf 17483234322484) (lf 34410426544) (lf 34410426544)) (node (lf 62247653) (lf 12662653612040) (lf 62247653) (lf 62247653)) (node (lf 210235) (lf 8317829114798128) (lf 210235) (lf 210235)))) (node (node (node (lf 75399) (lf 217469) (lf 16248963387454) (lf 75399)) (node (lf 14645746213) (lf 11979769011240) (lf 14645746213) (lf 14645746213)) (node (lf 31863445189) (lf 15421670467660) (lf 31863445189) (lf 31863445189)) (node (lf 17486886587598) (lf 8596276678510612) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 88709) (lf 26218131502) (lf 88709) (lf 88709)) (node (lf 15449483827) (lf 23116933164) (lf 15449483827) (lf 15449483827)) (node (lf 8599858840176788) (lf 15348110221354) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973367) (lf 16239836559396) (lf 66973367) (lf 66973367))) (node (node (lf 49102491) (lf 30120429140) (lf 49102491) (lf 49102491)) (node (lf 14969385) (lf 13767281774638) (lf 14969385) (lf 14969385)) (node (lf 113365) (lf 6484113215203336) (lf 113365) (lf 113365)) (node (lf 203659) (lf 8175441552633898) (lf 203659) (lf 203659))) (node (node (lf 7663276581) (lf 25817594934) (lf 7663276581) (lf 7663276581)) (node (lf 30791799493) (lf 7472855227863094) (lf 30791799493) (lf 30791799493)) (node (lf 27037223) (lf 13487288908808) (lf 27037223) (lf 27037223)) (node (lf 209221) (lf 13492926052402) (lf 209221) (lf 209221)))) (node (node (node (lf 39129733) (lf 27431615564) (lf 9023445002147920) (lf 39129733)) (node (lf 14911036971) (lf 15417634483240) (lf 14911036971) (lf 14911036971)) (node (lf 32132931275) (lf 58783864) (lf 32132931275) (lf 32132931275)) (node (lf 28627537) (lf 16787446986772) (lf 28627537) (lf 28627537))) (node (node (lf 14179603649670) (lf 42790964) (lf 14179603649670) (lf 14179603649670)) (node (lf 15718443571) (lf 15418172404780) (lf 15718443571) (lf 15718443571)) (node (lf 108183) (lf 15352406777904) (lf 108183) (lf 108183)) (node (lf 66975475) (lf 8390120394250276) (lf 66975475) (lf 66975475))) (node (node (lf 87715) (lf 11979778972712) (lf 87715) (lf 87715)) (node (lf 16524801579) (lf 30112508980) (lf 16524801579) (lf 16524801579)) (node (lf 58981) (lf 9018487536109576) (lf 58981) (lf 58981)) (node (lf 198949) (lf 9021515756511274) (lf 198949) (lf 198949))) (node (node (lf 31319216807) (lf 25005979706) (lf 31319216807) (lf 31319216807)) (node (lf 102985) (lf 24460193846) (lf 102985) (lf 102985)) (node (lf 27562537) (lf 8601222870259720) (lf 27562537) (lf 27562537)) (node (lf 212309) (lf 16242520913976) (lf 212309) (lf 212309)))) (node (node (node (lf 52236935) (lf 14044989790248) (lf 52236935) (lf 52236935)) (node (lf 23802500751) (lf 8950596987555880) (lf 23802500751) (lf 23802500751)) (node (lf 41551) (lf 15352396292104) (lf 41551) (lf 41551)) (node (lf 64875251) (lf 11704339026980) (lf 64875251) (lf 64875251))) (node (node (lf 39660179) (lf 26222883898) (lf 39660179) (lf 39660179)) (node (lf 15717386773) (lf 14179329154092) (lf 15717386773) (lf 15717386773)) (node (lf 59093705) (lf 31733897276) (lf 59093705) (lf 59093705)) (node (lf 6849877879488034876) (lf 8175441015762982) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 15691169481860) (lf 13767022252076) (lf 15691169481860) (lf 15691169481860)) (node (lf 16793237037) (lf 14595394670644) (lf 16793237037) (lf 16793237037)) (node (lf 120515) (lf 8315212405953544) (lf 120515) (lf 120515)) (node (lf 197939) (lf 23638603824) (lf 197939) (lf 197939))) (node (node (lf 8174891678910600) (lf 27421896780) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28104298121) (lf 30113593402) (lf 28104298121) (lf 28104298121)) (node (lf 62248651) (lf 8174475721856014) (lf 62248651) (lf 62248651)) (node (lf 202083) (lf 9023991536740408) (lf 202083) (lf 202083))))) (node (node (node (node (lf 9735) (lf 211321) (lf 16798721298492) (lf 9735)) (node (lf 8245948021818506) (lf 13217269045288) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 53843595) (lf 34141699192) (lf 53843595) (lf 53843595)) (node (lf 31869474988) (lf 7331837491841038) (lf 31869474988) (lf 31869474988))) (node (node (lf 11286027) (lf 26217607212) (lf 11286027) (lf 11286027)) (node (lf 25133) (lf 7471067179277356) (lf 25133) (lf 25133)) (node (lf 15725791765) (lf 15972892200996) (lf 15725791765) (lf 15725791765)) (node (lf 32946899156) (lf 12666411184164) (lf 32946899156) (lf 32946899156))) (node (node (lf 29205) (lf 14595952257100) (lf 29205) (lf 29205)) (node (lf 33199842983) (lf 15417636056110) (lf 33199842983) (lf 33199842983)) (node (lf 128715) (lf 17623919951980) (lf 128715) (lf 128715)) (node (lf 33881721) (lf 7330466860392490) (lf 33881721) (lf 33881721))) (node (node (lf 8104935922943110) (lf 24469072948) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410426544) (lf 32567348) (lf 34410426544) (lf 34410426544)) (node (lf 64346853) (lf 8316174478635016) (lf 64346853) (lf 64346853)) (node (lf 203069) (lf 8319478382252080) (lf 203069) (lf 203069)))) (node (node (node (lf 83595) (lf 213375) (lf 16386939738174) (lf 83595)) (node (lf 45438629) (lf 12804386482216) (lf 45438629) (lf 45438629)) (node (lf 54893253) (lf 27412983884) (lf 54893253) (lf 54893253)) (node (lf 17486885526702) (lf 12114507882516) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 73231) (lf 25007256628) (lf 73231) (lf 73231)) (node (lf 5516420955041973266) (lf 7049404466883628) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45591) (lf 29975148586) (lf 45591) (lf 45591)) (node (lf 16271069753) (lf 15964957604900) (lf 16271069753) (lf 16271069753))) (node (node (lf 113301) (lf 17483252431956) (lf 113301) (lf 113301)) (node (lf 10985778093516840) (lf 14179598638126) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 115423) (lf 5851894024521736) (lf 115423) (lf 115423)) (node (lf 220075) (lf 13491852310570) (lf 220075) (lf 220075))) (node (node (lf 14107824677) (lf 14592998156342) (lf 14107824677) (lf 14107824677)) (node (lf 8036632798268098) (lf 7473130105772086) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 16373517941768) (lf 61197991) (lf 61197991)) (node (lf 216393) (lf 17616110385202) (lf 216393) (lf 216393)))) (node (node (node (lf 84613) (lf 58820254) (lf 8601235755161704) (lf 84613)) (node (lf 8468585999) (lf 7471891276133416) (lf 8468585999) (lf 8468585999)) (node (lf 32132404935) (lf 15346490689544) (lf 32132404935) (lf 32132404935)) (node (lf 28615217) (lf 9023986704902164) (lf 28615217) (lf 28615217))) (node (node (lf 12852745) (lf 34134096948) (lf 12852745) (lf 12852745)) (node (lf 7126927893) (lf 13769710276652) (lf 7126927893) (lf 7126927893)) (node (lf 102039) (lf 16247773255728) (lf 102039) (lf 102039)) (node (lf 65918651) (lf 9023988852385828) (lf 65918651) (lf 65918651))) (node (node (lf 13569905189) (lf 13766485381160) (lf 13569905189) (lf 13569905189)) (node (lf 5660817894048293914) (lf 25818592308) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 58987) (lf 11425702497288) (lf 58987) (lf 58987)) (node (lf 207141) (lf 9023165023965226) (lf 207141) (lf 207141))) (node (node (lf 24876765861) (lf 27699264590) (lf 24876765861) (lf 24876765861)) (node (lf 14114132549) (lf 25818626106) (lf 14114132549) (lf 14114132549)) (node (lf 31333140680) (lf 5992632319232014) (lf 31333140680) (lf 31333140680)) (node (lf 221525) (lf 16242520915000) (lf 221525) (lf 221525)))) (node (node (node (lf 43855495) (lf 26216558632) (lf 43855495) (lf 43855495)) (node (lf 32124526223) (lf 14178793331752) (lf 32124526223) (lf 32124526223)) (node (lf 41545) (lf 14521858541582) (lf 41545) (lf 41545)) (node (lf 65922739) (lf 8385584908751908) (lf 65922739) (lf 65922739))) (node (node (lf 7400970914441363) (lf 25007288378) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 14591646017580) (lf 93751) (lf 93751)) (node (lf 63069) (lf 34415116348) (lf 63069) (lf 63069)) (node (lf 6886012574028586078) (lf 14315952306214) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 5299825684777029154) (lf 30109940780) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 21732013667372) (lf 14183613110324) (lf 21732013667372) (lf 21732013667372)) (node (lf 100003) (lf 12112897269768) (lf 100003) (lf 100003)) (node (lf 211253) (lf 16241447172144) (lf 211253) (lf 211253))) (node (node (lf 87595) (lf 27690334286) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 17479744682042) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 7330463102296078) (lf 62772907) (lf 62772907)) (node (lf 207209) (lf 31972686908) (lf 207209) (lf 207209))))) (node (node (node (node (lf 34323) (lf 217465) (lf 17623895038012) (lf 34323)) (node (lf 8200149547) (lf 11842331105320) (lf 8200149547) (lf 8200149547)) (node (lf 14649955909) (lf 14045648296008) (lf 14649955909) (lf 14649955909)) (node (lf 29138479) (lf 9021511998414862) (lf 29138479) (lf 29138479))) (node (node (lf 87691) (lf 17480964701228) (lf 87691) (lf 87691)) (node (lf 25950510761) (lf 8948810818018348) (lf 25950510761) (lf 25950510761)) (node (lf 6128982939130169364) (lf 17622159654948) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31780467) (lf 8316178236731428) (lf 31780467) (lf 31780467))) (node (node (lf 9857679020795912) (lf 27431598156) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 16929735396502) (lf 15418172929070) (lf 16929735396502) (lf 16929735396502)) (node (lf 113245) (lf 5991119685426184) (lf 113245) (lf 113245)) (node (lf 67501248) (lf 8597104265027626) (lf 67501248) (lf 67501248))) (node (node (lf 5513169417) (lf 27421874228) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 7260786921075766) (lf 104131) (lf 104131)) (node (lf 64342693) (lf 18269894664) (lf 64342693) (lf 64342693)) (node (lf 203071) (lf 8601228238968880) (lf 203071) (lf 203071)))) (node (node (node (lf 6836920372497540) (lf 221567) (lf 8319481066606660) (lf 6836920372497540)) (node (lf 31856089765) (lf 14178781259816) (lf 31856089765) (lf 31856089765)) (node (lf 58038981) (lf 17482429034574) (lf 58038981) (lf 58038981)) (node (lf 29153841) (lf 12251946837012) (lf 29153841) (lf 29153841))) (node (node (lf 27824823947) (lf 26894700596) (lf 27824823947) (lf 27824823947)) (node (lf 12806297306258) (lf 15417635531820) (lf 12806297306258) (lf 12806297306258)) (node (lf 6165082517612825622) (lf 15971283161130) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770117427256) (lf 9020690317477924) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 29838093454) (lf 34150123134) (lf 29838093454) (lf 29838093454)) (node (lf 50426550) (lf 17484857539630) (lf 50426550) (lf 50426550)) (node (lf 34553051857) (lf 6485212726839304) (lf 34553051857) (lf 34553051857)) (node (lf 216337) (lf 16378081343530) (lf 216337) (lf 216337))) (node (node (lf 14105727497) (lf 17479216200758) (lf 14105727497) (lf 14105727497)) (node (lf 8036632797480068) (lf 8951011183467574) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60657319) (lf 8317823746088968) (lf 60657319) (lf 60657319)) (node (lf 215373) (lf 8598479728314418) (lf 215373) (lf 215373)))) (node (node (node (lf 51726981) (lf 22562230307) (lf 9023997979191400) (lf 51726981)) (node (lf 8468059663) (lf 8949634914874408) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252632206) (lf 14524541333512) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 33858097) (lf 11429460593700) (lf 33858097) (lf 33858097))) (node (node (lf 21258767) (lf 14594749278262) (lf 21258767) (lf 21258767)) (node (lf 8202250773) (lf 30115190828) (lf 8202250773) (lf 8202250773)) (node (lf 23374409) (lf 16791473536562) (lf 23374409) (lf 23374409)) (node (lf 17346914877) (lf 8315216432485414) (lf 17346914877) (lf 17346914877))) (node (node (lf 5263726380768838660) (lf 30108892200) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25145463962) (lf 27430787124) (lf 25145463962) (lf 25145463962)) (node (lf 124645) (lf 8314937528044552) (lf 124645) (lf 124645)) (node (lf 202023) (lf 6486180168229936) (lf 202023) (lf 202023))) (node (node (lf 31321313957) (lf 50412668) (lf 31321313957) (lf 31321313957)) (node (lf 5912387943877872708) (lf 14043770296378) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333126312) (lf 8174063404992526) (lf 31333126312) (lf 31333126312)) (node (lf 210267) (lf 9021517635559480) (lf 210267) (lf 210267)))) (node (node (node (lf 21001) (lf 13423696960556) (lf 21001) (lf 21001)) (node (lf 32123997839) (lf 30108872744) (lf 32123997839) (lf 32123997839)) (node (lf 30253882057) (lf 16246153730062) (lf 30253882057) (lf 30253882057)) (node (lf 16271074869) (lf 6908253586874404) (lf 16271074869) (lf 16271074869))) (node (node (lf 9716666117399556) (lf 26894762056) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 7664848407) (lf 17484857015340) (lf 7664848407) (lf 7664848407)) (node (lf 6237280849675981850) (lf 31730751550) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34560931575) (lf 17614499772454) (lf 34560931575) (lf 34560931575))) (node (node (lf 24607806119) (lf 23395330094) (lf 24607806119) (lf 24607806119)) (node (lf 17062196791) (lf 27412961332) (lf 17062196791) (lf 17062196791)) (node (lf 30724709) (lf 8315624722817032) (lf 30724709) (lf 30724709)) (node (lf 210231) (lf 15966568217648) (lf 210231) (lf 210231))) (node (node (lf 5372023466279846922) (lf 28495640660) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29180138121) (lf 27430809676) (lf 29180138121) (lf 29180138121)) (node (lf 32823885) (lf 9019312975142926) (lf 32823885) (lf 32823885)) (node (lf 209261) (lf 15969252575292) (lf 209261) (lf 209261))))) (node (node (node (node (lf 75397) (lf 201607) (lf 14319978842174) (lf 75397)) (node (lf 14645746219) (lf 6556272961281064) (lf 14645746219) (lf 14645746219)) (node (lf 11688643994620996) (lf 26876112968) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 34288293551) (lf 6274108103346196) (lf 34288293551) (lf 34288293551))) (node (node (lf 44906123) (lf 14044991363118) (lf 44906123) (lf 44906123)) (node (lf 25816292520) (lf 13766999697452) (lf 25816292520) (lf 25816292520)) (node (lf 32939281045) (lf 14527770435622) (lf 32939281045) (lf 32939281045)) (node (lf 33353271) (lf 22027991076) (lf 33353271) (lf 33353271))) (node (node (lf 79499) (lf 30118872654) (lf 79499) (lf 79499)) (node (lf 16255315509) (lf 30115191854) (lf 16255315509) (lf 16255315509)) (node (lf 59095765) (lf 7328125834763272) (lf 59095765) (lf 59095765)) (node (lf 67485888) (lf 12667216490538) (lf 67485888) (lf 67485888))) (node (node (lf 14105727527) (lf 41480244) (lf 14105727527) (lf 14105727527)) (node (lf 5840189336398889988) (lf 8949636793922614) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 16236078462984) (lf 29151847) (lf 29151847)) (node (lf 198981) (lf 12668290232370) (lf 198981) (lf 198981)))) (node (node (node (lf 9710085) (lf 50415262) (lf 8319482677219408) (lf 9710085)) (node (lf 89647) (lf 22581110824) (lf 89647) (lf 89647)) (node (lf 14919441935) (lf 17484867501140) (lf 14919441935) (lf 14919441935)) (node (lf 33873489) (lf 8597651068055572) (lf 33873489) (lf 33873489))) (node (node (lf 27829018247) (lf 27700010036) (lf 27829018247) (lf 27829018247)) (node (lf 8527424342803602) (lf 7049679344792620) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 126681) (lf 17620550615082) (lf 126681) (lf 126681)) (node (lf 128635) (lf 9021514951204900) (lf 128635) (lf 128635))) (node (node (lf 22051) (lf 34142485624) (lf 22051) (lf 22051)) (node (lf 8471737907) (lf 13768341875764) (lf 8471737907) (lf 8471737907)) (node (lf 17622443342040) (lf 8174062599686152) (lf 17622443342040) (lf 17622443342040)) (node (lf 213273) (lf 7331841249937450) (lf 213273) (lf 213273))) (node (node (lf 22726658697) (lf 14181218163770) (lf 22726658697) (lf 22726658697)) (node (lf 60658375) (lf 8951423500331062) (lf 60658375) (lf 60658375)) (node (lf 27577929) (lf 8319473013542920) (lf 27577929) (lf 27577929)) (node (lf 215375) (lf 24712345656) (lf 215375) (lf 215375)))) (node (node (node (lf 18632199) (lf 12804414010408) (lf 9023998784497774) (lf 18632199)) (node (lf 14914706983) (lf 25813907496) (lf 14914706983) (lf 14914706983)) (node (lf 21274189) (lf 29966235656) (lf 21274189) (lf 21274189)) (node (lf 12956659544530992) (lf 8314941286140964) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 41521) (lf 26220228662) (lf 41521) (lf 41521)) (node (lf 15718443541) (lf 8950597524426796) (lf 15718443541) (lf 15718443541)) (node (lf 45641) (lf 16383603694648) (lf 45641) (lf 45641)) (node (lf 6849983639570143324) (lf 8315628749348902) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 11842341913732) (lf 11980315843628) (lf 11842341913732) (lf 11842341913732)) (node (lf 17205014647962) (lf 50393140) (lf 17205014647962) (lf 17205014647962)) (node (lf 124647) (lf 11700580930568) (lf 124647) (lf 124647)) (node (lf 199979) (lf 7331017421516848) (lf 199979) (lf 199979))) (node (node (lf 31319216777) (lf 26885027912) (lf 31319216777) (lf 31319216777)) (node (lf 28104298181) (lf 14593525065786) (lf 28104298181) (lf 28104298181)) (node (lf 28628523) (lf 6204150870201358) (lf 28628523) (lf 28628523)) (node (lf 218459) (lf 9023166903013432) (lf 218459) (lf 218459)))) (node (node (node (lf 27022135941) (lf 14044990838828) (lf 27022135941) (lf 27022135941)) (node (lf 16378903745678) (lf 17477328760872) (lf 16378903745678) (lf 16378903745678)) (node (lf 30119663816) (lf 14522669618212) (lf 30119663816) (lf 30119663816)) (node (lf 16271059509) (lf 8385997225615396) (lf 16271059509) (lf 16271059509))) (node (node (lf 77335) (lf 28505374804) (lf 77335) (lf 77335)) (node (lf 5588619561984091158) (lf 12530312833070) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 128733) (lf 15971293122640) (lf 128733) (lf 128733)) (node (lf 9024756340350174) (lf 8317827772620838) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 24607805063) (lf 13767290687534) (lf 24607805063) (lf 24607805063)) (node (lf 11197297449266222) (lf 17482429013044) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 28625445) (lf 12250336224264) (lf 28625445) (lf 28625445)) (node (lf 220471) (lf 7331842055243824) (lf 220471) (lf 220471))) (node (node (lf 31587130027) (lf 34150104190) (lf 31587130027) (lf 31587130027)) (node (lf 7614145052117128) (lf 30120443988) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6561611424266754092) (lf 19075201038) (lf 6561611424266754092) (lf 6561611424266754092)) (node (lf 215409) (lf 17618526308412) (lf 215409) (lf 215409)))))) (node (node (node (node (node (lf 5637) (lf 205173) (lf 17620136927292) (lf 5637)) (node (lf 6556273527833738) (lf 11842312230952) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 20748875) (lf 58818684) (lf 20748875) (lf 20748875)) (node (lf 16317982808236) (lf 16374323247118) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 26887656068) (lf 30109943340) (lf 26887656068) (lf 26887656068)) (node (lf 12869161) (lf 7048854711065644) (lf 12869161) (lf 12869161)) (node (lf 124627) (lf 29973575716) (lf 124627) (lf 124627)) (node (lf 32946899156) (lf 12254094844964) (lf 32946899156) (lf 32946899156))) (node (node (lf 48053911) (lf 14595423774792) (lf 48053911) (lf 48053911)) (node (lf 24878337687) (lf 17478134032430) (lf 24878337687) (lf 24878337687)) (node (lf 108235) (lf 16386966215788) (lf 108235) (lf 108235)) (node (lf 131713) (lf 12117460672554) (lf 131713) (lf 131713))) (node (node (lf 8104935923207842) (lf 23395364910) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 67207864) (lf 58781748) (lf 67207864) (lf 67207864)) (node (lf 64344805) (lf 6908799584595976) (lf 64344805) (lf 64344805)) (node (lf 212283) (lf 8388197859500080) (lf 212283) (lf 212283)))) (node (node (node (lf 83591) (lf 219517) (lf 16386402865214) (lf 83591)) (node (lf 23801976485) (lf 11979770059816) (lf 23801976485) (lf 23801976485)) (node (lf 53843653) (lf 14595940984908) (lf 53843653) (lf 53843653)) (node (lf 17486886587566) (lf 9018489146722324) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 105093) (lf 23396677678) (lf 105093) (lf 105093)) (node (lf 5514450355327091730) (lf 23117981740) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8600133718083732) (lf 14523744937002) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64868023) (lf 16377276037156) (lf 64868023) (lf 64868023))) (node (node (lf 49100435) (lf 30120445524) (lf 49100435) (lf 49100435)) (node (lf 16255314473) (lf 14042158635054) (lf 16255314473) (lf 16255314473)) (node (lf 113357) (lf 10188751906824) (lf 113357) (lf 113357)) (node (lf 207763) (lf 8316179042037802) (lf 207763) (lf 207763))) (node (node (lf 6587435529) (lf 13768364429366) (lf 6587435529) (lf 6587435529)) (node (lf 28641168005) (lf 15420054081590) (lf 28641168005) (lf 28641168005)) (node (lf 62771943) (lf 14311925775368) (lf 62771943) (lf 62771943)) (node (lf 211273) (lf 15966836652082) (lf 211273) (lf 211273)))) (node (node (node (lf 43324037) (lf 28505357396) (lf 9023582441102416) (lf 43324037)) (node (lf 8468586023) (lf 12529524829224) (lf 8468586023) (lf 8468586023)) (node (lf 28105873039) (lf 34150087800) (lf 28105873039) (lf 28105873039)) (node (lf 28627505) (lf 17612083853332) (lf 28627505) (lf 28627505))) (node (node (lf 14179607584394) (lf 51179572) (lf 14179607584394) (lf 14179607584394)) (node (lf 8201201189) (lf 12804939609132) (lf 8201201189) (lf 8201201189)) (node (lf 114375) (lf 15971284734000) (lf 114375) (lf 114375)) (node (lf 66975467) (lf 8601226628356132) (lf 66975467) (lf 66975467))) (node (node (lf 91811) (lf 22590023720) (lf 91811) (lf 91811)) (node (lf 8471209515) (lf 24459111476) (lf 8471209515) (lf 8471209515)) (node (lf 54887) (lf 5992768952880136) (lf 54887) (lf 54887)) (node (lf 199973) (lf 8319477576945706) (lf 199973) (lf 199973))) (node (node (lf 24874667657) (lf 17479753071674) (lf 24874667657) (lf 24874667657)) (node (lf 14112034373) (lf 17479207809078) (lf 14112034373) (lf 14112034373)) (node (lf 16267907625) (lf 9023435338471432) (lf 16267907625) (lf 16267907625)) (node (lf 214357) (lf 16379960391736) (lf 214357) (lf 214357)))) (node (node (node (lf 39657095) (lf 14594745608232) (lf 39657095) (lf 39657095)) (node (lf 32124526251) (lf 15420587284520) (lf 32124526251) (lf 32124526251)) (node (lf 21273161) (lf 15972884860936) (lf 21273161) (lf 21273161)) (node (lf 65923827) (lf 7330053738222628) (lf 65923827) (lf 65923827))) (node (node (lf 47000211) (lf 14182433463354) (lf 47000211) (lf 47000211)) (node (lf 5552520258781471780) (lf 14179330202668) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 48733) (lf 31999188028) (lf 48733) (lf 48733)) (node (lf 6849983638762731580) (lf 8316178505166886) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 85543) (lf 14041900161068) (lf 85543) (lf 85543)) (node (lf 16793233965) (lf 26875039796) (lf 16793233965) (lf 16793233965)) (node (lf 120483) (lf 8385581150655496) (lf 120483) (lf 120483)) (node (lf 199987) (lf 13492657616944) (lf 199987) (lf 199987))) (node (node (lf 8175441434724488) (lf 27421898828) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31325523593) (lf 17484860685370) (lf 31325523593) (lf 31325523593)) (node (lf 62248619) (lf 8315213211259918) (lf 62248619) (lf 62248619)) (node (lf 207203) (lf 27938290748) (lf 207203) (lf 207203))))) (node (node (node (node (lf 34311) (lf 213369) (lf 17623358165052) (lf 34311)) (node (lf 8245948290253962) (lf 7259822969346088) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 54367883) (lf 34141699196) (lf 54367883) (lf 54367883)) (node (lf 122479) (lf 8177087061991438) (lf 122479) (lf 122479))) (node (node (lf 19682827) (lf 23128242220) (lf 19682827) (lf 19682827)) (node (lf 25129) (lf 15416561785900) (lf 25129) (lf 25129)) (node (lf 6128983214411523140) (lf 16246159497252) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32946899156) (lf 12666411708452) (lf 32946899156) (lf 32946899156))) (node (node (lf 45589) (lf 14595960645708) (lf 45589) (lf 45589)) (node (lf 12668992310422) (lf 12530331184174) (lf 12668992310422) (lf 12668992310422)) (node (lf 104091) (lf 16799551514734) (lf 104091) (lf 104091)) (node (lf 33880697) (lf 8174891796815914) (lf 33880697) (lf 33880697))) (node (node (lf 86569) (lf 25005945908) (lf 86569) (lf 86569)) (node (lf 35395) (lf 34124394548) (lf 35395) (lf 35395)) (node (lf 62245573) (lf 8386543223336968) (lf 62245573) (lf 62245573)) (node (lf 205117) (lf 8389847126954032) (lf 205117) (lf 205117)))) (node (node (node (lf 99979) (lf 215423) (lf 8317831799152708) (lf 99979)) (node (lf 31855040165) (lf 25813870632) (lf 31855040165) (lf 31855040165)) (node (lf 58041037) (lf 17482160599116) (lf 58041037) (lf 58041037)) (node (lf 29153897) (lf 7330463907602452) (lf 29153897) (lf 29153897))) (node (node (lf 12328459) (lf 50415156) (lf 12328459) (lf 12328459)) (node (lf 25146779283) (lf 7190141956287532) (lf 25146779283) (lf 25146779283)) (node (lf 60999) (lf 28364536874) (lf 60999) (lf 60999)) (node (lf 17345860153) (lf 16239836560420) (lf 17345860153) (lf 17345860153))) (node (node (lf 57750676) (lf 58803832) (lf 57750676) (lf 57750676)) (node (lf 25952612009) (lf 8951422426589230) (lf 25952612009) (lf 25952612009)) (node (lf 114383) (lf 5992631513925640) (lf 114383) (lf 114383)) (node (lf 222127) (lf 14316489177130) (lf 222127) (lf 222127))) (node (node (lf 14103628297) (lf 30112562230) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 14043233425462) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 7331836686534664) (lf 64872167) (lf 64872167)) (node (lf 218441) (lf 16241715608626) (lf 218441) (lf 218441)))) (node (node (node (lf 100997) (lf 51199096) (lf 9023448223373416) (lf 100997)) (node (lf 8468059687) (lf 15418171356200) (lf 8468059687) (lf 8468059687)) (node (lf 32132404879) (lf 14522662278152) (lf 32132404879) (lf 32132404879)) (node (lf 33870417) (lf 5992772710976548) (lf 33870417) (lf 33870417))) (node (node (lf 21241353) (lf 34142485556) (lf 21241353) (lf 21241353)) (node (lf 15717393957) (lf 14044588185644) (lf 15717393957) (lf 15717393957)) (node (lf 126615) (lf 16383601597488) (lf 126615) (lf 126615)) (node (lf 17488499299514) (lf 6485629070234662) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5262036981152760836) (lf 14041363290152) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 5660817756472759322) (lf 14593515615284) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 6381115388755739682) (lf 11425703021576) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208165) (lf 8390121199556650) (lf 208165) (lf 208165))) (node (node (lf 23800924809) (lf 28504570964) (lf 23800924809) (lf 23800924809)) (node (lf 10890807817) (lf 13768892387386) (lf 10890807817) (lf 10890807817)) (node (lf 31333140648) (lf 6485213532145678) (lf 31333140648) (lf 31333140648)) (node (lf 210263) (lf 8317005554812984) (lf 210263) (lf 210263)))) (node (node (node (lf 52252295) (lf 26216560680) (lf 52252295) (lf 52252295)) (node (lf 23533014671) (lf 8951009304419368) (lf 23533014671) (lf 23533014671)) (node (lf 28105874121) (lf 14522663851022) (lf 28105874121) (lf 28105874121)) (node (lf 8813030826419378) (lf 9018903611069476) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 76309) (lf 26221277242) (lf 76309) (lf 76309)) (node (lf 8470687283) (lf 8951422158153772) (lf 8470687283) (lf 8470687283)) (node (lf 47643) (lf 34393341500) (lf 47643) (lf 47643)) (node (lf 6886012574028577854) (lf 15965226039334) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 5299825134215644166) (lf 23126929452) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 11126790997698604) (lf 14595931543604) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 8530729332999330) (lf 6908249828777992) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 212277) (lf 16378886649904) (lf 212277) (lf 212277))) (node (node (lf 14376786475) (lf 17482437426254) (lf 14376786475) (lf 14376786475)) (node (lf 31329718981) (lf 30117298248) (lf 31329718981) (lf 31329718981)) (node (lf 65918635) (lf 8174888038719502) (lf 65918635) (lf 65918635)) (node (lf 209257) (lf 32779566140) (lf 209257) (lf 209257))))) (node (node (node (node (lf 4650039322884967428) (lf 219513) (lf 16799526607932) (lf 4650039322884967428)) (node (lf 14642600491) (lf 8948672842192936) (lf 14642600491) (lf 14642600491)) (node (lf 14651005509) (lf 14045649344584) (lf 14651005509) (lf 14651005509)) (node (lf 17074804303) (lf 8319473818849294) (lf 17074804303) (lf 17074804303))) (node (node (lf 104075) (lf 12805219316782) (lf 104075) (lf 104075)) (node (lf 25950509737) (lf 12530044397612) (lf 25950509737) (lf 25950509737)) (node (lf 6128983214008076308) (lf 14522670142502) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33354359) (lf 8386546981433380) (lf 33354359) (lf 33354359))) (node (node (lf 79387) (lf 17482170301516) (lf 79387) (lf 79387)) (node (lf 16929599868054) (lf 8949635720180782) (lf 16929599868054) (lf 16929599868054)) (node (lf 24422989) (lf 6483700898339848) (lf 24422989) (lf 24422989)) (node (lf 34560655552) (lf 9019316733239338) (lf 34560655552) (lf 34560655552))) (node (node (lf 14103629349) (lf 27690310708) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 7471893155181622) (lf 100933) (lf 100933)) (node (lf 60132005) (lf 13487288907784) (lf 60132005) (lf 60132005)) (node (lf 205119) (lf 9023440707180592) (lf 205119) (lf 205119)))) (node (node (node (lf 68101) (lf 23128259628) (lf 8600956045414468) (lf 68101)) (node (lf 62218925) (lf 14591099693096) (lf 62218925) (lf 62218925)) (node (lf 62233285) (lf 17482429036622) (lf 62233285) (lf 62233285)) (node (lf 33873513) (lf 8597238751192084) (lf 33873513) (lf 33873513))) (node (node (lf 27829018251) (lf 27423184948) (lf 27829018251) (lf 27829018251)) (node (lf 16655125669538) (lf 12530061700140) (lf 16655125669538) (lf 16655125669538)) (node (lf 111315) (lf 16246161070122) (lf 111315) (lf 111315)) (node (lf 6777679273082794040) (lf 8177090014781476) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15277104901262) (lf 42793080) (lf 15277104901262) (lf 15277104901262)) (node (lf 48589992) (lf 17478134067246) (lf 48589992) (lf 48589992)) (node (lf 34553049809) (lf 11288263542792) (lf 34553049809) (lf 34553049809)) (node (lf 205077) (lf 16790399776810) (lf 205077) (lf 205077))) (node (node (lf 14107824649) (lf 25818643514) (lf 14107824649) (lf 14107824649)) (node (lf 101959) (lf 15421664700470) (lf 101959) (lf 101959)) (node (lf 8671741968485542) (lf 8388192490790920) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 216397) (lf 8177091893829682) (lf 216397) (lf 216397)))) (node (node (node (lf 69127) (lf 22591334440) (lf 8601373730987116) (lf 69127)) (node (lf 14914706987) (lf 14594342955048) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252630158) (lf 12662662262792) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12956659814027344) (lf 11429461117988) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 25097) (lf 30112564790) (lf 25097) (lf 25097)) (node (lf 15719494197) (lf 25814954028) (lf 15719494197) (lf 15719494197)) (node (lf 31765077) (lf 24717850680) (lf 31765077) (lf 31765077)) (node (lf 17346910781) (lf 12116923801638) (lf 17346910781) (lf 17346910781))) (node (node (lf 5263726381305709572) (lf 22590058536) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33603544234) (lf 27699223604) (lf 33603544234) (lf 33603544234)) (node (lf 117443) (lf 6204150064894984) (lf 117443) (lf 117443)) (node (lf 204071) (lf 12255704933424) (lf 204071) (lf 204071))) (node (node (lf 31317117577) (lf 34141715582) (lf 31317117577) (lf 31317117577)) (node (lf 5911824443228325896) (lf 14181208202298) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31332602024) (lf 8314800894396430) (lf 31332602024) (lf 31332602024)) (node (lf 212315) (lf 8319479455993912) (lf 212315) (lf 212315)))) (node (node (node (lf 37385) (lf 13767023562796) (lf 37385) (lf 37385)) (node (lf 12118160657550) (lf 30108874792) (lf 12118160657550) (lf 12118160657550)) (node (lf 28105611464) (lf 14522665423892) (lf 28105611464) (lf 28105611464)) (node (lf 15733664309) (lf 7330466055086116) (lf 15733664309) (lf 15733664309))) (node (node (lf 55913107) (lf 27430831692) (lf 55913107) (lf 55913107)) (node (lf 15986880039) (lf 23118016556) (lf 15986880039) (lf 15986880039)) (node (lf 114397) (lf 31999188030) (lf 114397) (lf 114397)) (node (lf 34560931567) (lf 15965226040358) (lf 34560931567) (lf 34560931567))) (node (node (lf 23532490375) (lf 12530340097070) (lf 23532490375) (lf 23532490375)) (node (lf 17062196783) (lf 17482160576564) (lf 17062196783) (lf 17062196783)) (node (lf 27576901) (lf 8597099701624840) (lf 27576901) (lf 27576901)) (node (lf 213303) (lf 16241447173168) (lf 213303) (lf 213303))) (node (node (lf 5372024290913567754) (lf 17483242732628) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621769) (lf 27430811724) (lf 31327621769) (lf 31327621769)) (node (lf 32823853) (lf 12251141530638) (lf 32823853) (lf 32823853)) (node (lf 205711) (lf 16244131530812) (lf 205711) (lf 205711))))) (node (node (node (node (lf 83589) (lf 212349) (lf 15969252575294) (lf 83589)) (node (lf 8200149541) (lf 13217537481768) (lf 8200149541) (lf 8200149541)) (node (lf 11688645606021706) (lf 17481623730248) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34288291535) (lf 6485214337452052) (lf 34288291535) (lf 34288291535))) (node (node (lf 53302923) (lf 14594747181102) (lf 53302923) (lf 53302923)) (node (lf 25816291496) (lf 14041878652972) (lf 25816291496) (lf 25816291496)) (node (lf 8600134121530564) (lf 15352404156454) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 13491047004196) (lf 66973427) (lf 66973427))) (node (node (lf 95899) (lf 27700031566) (lf 95899) (lf 95899)) (node (lf 14970409) (lf 25815478318) (lf 14970409) (lf 14970409)) (node (lf 59095757) (lf 8383657005292552) (lf 59095757) (lf 59095757)) (node (lf 199555) (lf 12667217014826) (lf 199555) (lf 199555))) (node (node (lf 7661178377) (lf 41482292) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336935760900) (lf 14182029761590) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 16373517940744) (lf 27577895) (lf 27577895)) (node (lf 200005) (lf 12668290756658) (lf 200005) (lf 200005)))) (node (node (node (lf 18098693) (lf 50412611) (lf 8389851421921360) (lf 18098693)) (node (lf 6589011495) (lf 17477328726056) (lf 6589011495) (lf 6589011495)) (node (lf 6020685853485732934) (lf 28486725716) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33873457) (lf 19880507412) (lf 33873457) (lf 33873457))) (node (node (lf 27829026447) (lf 28505319476) (lf 27829026447) (lf 27829026447)) (node (lf 8202250803) (lf 7190416834196524) (lf 8202250803) (lf 8202250803)) (node (lf 111255) (lf 28366108720) (lf 111255) (lf 111255)) (node (lf 33356411) (lf 8319476771639332) (lf 33356411) (lf 33356411))) (node (node (lf 26147) (lf 34134097020) (lf 26147) (lf 26147)) (node (lf 8471737899) (lf 14043220831284) (lf 8471737899) (lf 8471737899)) (node (lf 17622443342032) (lf 8314800089090056) (lf 17622443342032) (lf 17622443342032)) (node (lf 214297) (lf 8176266186360874) (lf 214297) (lf 214297))) (node (node (lf 31317118629) (lf 14593535027258) (lf 31317118629) (lf 31317118629)) (node (lf 52792967) (lf 30112542774) (lf 52792967) (lf 52792967)) (node (lf 27576905) (lf 8389841758244872) (lf 27576905) (lf 27576905)) (node (lf 216399) (lf 13493731358776) (lf 216399) (lf 216399)))) (node (node (node (lf 37556871) (lf 25813927464) (lf 37556871) (lf 37556871)) (node (lf 14910508559) (lf 7472853348814888) (lf 14910508559) (lf 14910508559)) (node (lf 21274189) (lf 14311926571016) (lf 21274189) (lf 21274189)) (node (lf 124531) (lf 6204153822991396) (lf 124531) (lf 124531))) (node (node (lf 18702447680520) (lf 26220230710) (lf 18702447680520) (lf 18702447680520)) (node (lf 8201194005) (lf 15420588333100) (lf 8201194005) (lf 8201194005)) (node (lf 62041) (lf 28374507580) (lf 62041) (lf 62041)) (node (lf 6849983639570143292) (lf 12254362756134) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 15691170269858) (lf 23126894636) (lf 15691170269858) (lf 15691170269858)) (node (lf 17205014647962) (lf 50395188) (lf 17205014647962) (lf 17205014647962)) (node (lf 118467) (lf 6907837511914504) (lf 118467) (lf 118467)) (node (lf 203051) (lf 8175442357940272) (lf 203051) (lf 203051))) (node (node (lf 31321313929) (lf 17481632119880) (lf 31321313929) (lf 31321313929)) (node (lf 31325523653) (lf 14593526114362) (lf 31325523653) (lf 31325523653)) (node (lf 29152811) (lf 6485625849009166) (lf 29152811) (lf 29152811)) (node (lf 207763) (lf 8390123078604856) (lf 207763) (lf 207763)))) (node (node (node (lf 22584560772) (lf 14179340426284) (lf 22584560772) (lf 22584560772)) (node (lf 16378903743630) (lf 17477328762920) (lf 16378903743630) (lf 16378903743630)) (node (lf 43603) (lf 15347303339044) (lf 43603) (lf 43603)) (node (lf 16807930421) (lf 8597103459721252) (lf 16807930421) (lf 16807930421))) (node (node (lf 28183) (lf 58820288) (lf 28183) (lf 28183)) (node (lf 5588619149531696150) (lf 13767268132910) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 113307) (lf 15972903735376) (lf 113307) (lf 113307)) (node (lf 17626477227230) (lf 9021515219640358) (lf 17626477227230) (lf 17626477227230))) (node (node (lf 31052357287) (lf 14042168596526) (lf 31052357287) (lf 31052357287)) (node (lf 21869721578542) (lf 30120388660) (lf 21869721578542) (lf 21869721578542)) (node (lf 30722629) (lf 7330599735944200) (lf 30722629) (lf 30722629)) (node (lf 198969) (lf 8176266991667248) (lf 198969) (lf 198969))) (node (node (lf 25144153739) (lf 41482360) (lf 25144153739) (lf 25144153739)) (node (lf 8177095005538440) (lf 28504551508) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31871310509) (lf 13488094214158) (lf 31871310509) (lf 31871310509)) (node (lf 216433) (lf 15970863194172) (lf 216433) (lf 216433)))))) (node (node (node (node (node (lf 9733) (lf 207221) (lf 16248963387452) (lf 9733)) (node (lf 8245948290520738) (lf 6415398032922664) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54368971) (lf 34150121598) (lf 54368971) (lf 54368971)) (node (lf 31871047852) (lf 16786641680398) (lf 31871047852) (lf 31871047852))) (node (node (lf 71179) (lf 30115977260) (lf 71179) (lf 71179)) (node (lf 25135) (lf 7189592200469548) (lf 25135) (lf 25135)) (node (lf 108179) (lf 14527769911332) (lf 108179) (lf 108179)) (node (lf 64349412) (lf 8597240898675748) (lf 64349412) (lf 64349412))) (node (node (lf 48049799) (lf 30117299784) (lf 48049799) (lf 48049799)) (node (lf 33200369319) (lf 7190142224722990) (lf 33200369319) (lf 33200369319)) (node (lf 128723) (lf 16799283079276) (lf 128723) (lf 128723)) (node (lf 17347443321) (lf 12117461196842) (lf 17347443321) (lf 17347443321))) (node (node (lf 8104385361822854) (lf 23395366958) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 67207856) (lf 58783796) (lf 67207856) (lf 67207856)) (node (lf 61196997) (lf 7331012052807688) (lf 61196997) (lf 61196997)) (node (lf 215355) (lf 8599304093605936) (lf 215355) (lf 215355)))) (node (node (node (lf 99975) (lf 210303) (lf 16798721298494) (lf 99975)) (node (lf 46488235) (lf 8948810281147432) (lf 46488235) (lf 46488235)) (node (lf 62233291) (lf 8951426453121100) (lf 62233291) (lf 62233291)) (node (lf 16455422287022) (lf 6485626654315540) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 105133) (lf 26218133550) (lf 105133) (lf 105133)) (node (lf 5516420955310679586) (lf 17477865596972) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 48729) (lf 14524550246442) (lf 48729) (lf 48729)) (node (lf 17487962426550) (lf 16789594470436) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 49100427) (lf 28505337940) (lf 49100427) (lf 49100427)) (node (lf 31748661) (lf 7473266470984750) (lf 31748661) (lf 31748661)) (node (lf 48719) (lf 7328538151626760) (lf 48719) (lf 48719)) (node (lf 209815) (lf 8386547786739754) (lf 209815) (lf 209815))) (node (node (lf 14105727525) (lf 14043242338358) (lf 14105727525) (lf 14105727525)) (node (lf 30788651653) (lf 13768355516470) (lf 30788651653) (lf 30788651653)) (node (lf 64869095) (lf 15961199508488) (lf 64869095) (lf 64869095)) (node (lf 213321) (lf 16241715607602) (lf 213321) (lf 213321)))) (node (node (node (lf 51712645) (lf 58801187) (lf 9023994757965904) (lf 51712645)) (node (lf 6589009423) (lf 12529525877800) (lf 6589009423) (lf 6589009423)) (node (lf 28105870991) (lf 34150087804) (lf 28105870991) (lf 28105870991)) (node (lf 33872465) (lf 16787446987796) (lf 33872465) (lf 33872465))) (node (node (lf 14179607584390) (lf 42793012) (lf 14179607584390) (lf 14179607584390)) (node (lf 8201201173) (lf 12804940657708) (lf 8201201173) (lf 8201201173)) (node (lf 126687) (lf 15972895346736) (lf 126687) (lf 126687)) (node (lf 66975419) (lf 9023439096567844) (lf 66975419) (lf 66975419))) (node (node (lf 84517) (lf 12804412699688) (lf 84517) (lf 84517)) (node (lf 8471205403) (lf 24460160052) (lf 8471205403) (lf 8471205403)) (node (lf 58983) (lf 6203875186985992) (lf 58983) (lf 58983)) (node (lf 202021) (lf 8389846321647658) (lf 202021) (lf 202021))) (node (node (lf 31321313959) (lf 26893958216) (lf 31321313959) (lf 31321313959)) (node (lf 9816541705) (lf 17479207811126) (lf 9816541705) (lf 9816541705)) (node (lf 6489412817325690920) (lf 9023985094289416) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 217429) (lf 16792278825016) (lf 217429) (lf 217429)))) (node (node (node (lf 43851399) (lf 30108894760) (lf 43851399) (lf 43851399)) (node (lf 23802498703) (lf 14041353328680) (lf 23802498703) (lf 23802498703)) (node (lf 21273161) (lf 16246152157192) (lf 21273161) (lf 21273161)) (node (lf 64349875) (lf 8174478674646052) (lf 64349875) (lf 64349875))) (node (node (lf 47001235) (lf 30113613370) (lf 47001235) (lf 47001235)) (node (lf 5552520258781471764) (lf 8951009841290284) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 47699) (lf 32002333756) (lf 47699) (lf 47699)) (node (lf 130687) (lf 8597653483974694) (lf 130687) (lf 130687))) (node (node (lf 7394316839) (lf 14179339115564) (lf 7394316839) (lf 7394316839)) (node (lf 21723557161004) (lf 26876088372) (lf 21723557161004) (lf 21723557161004)) (node (lf 124611) (lf 8596687384761352) (lf 124611) (lf 124611)) (node (lf 202035) (lf 14317294483504) (lf 202035) (lf 202035))) (node (node (lf 8175442375036040) (lf 17482168990796) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 29180138181) (lf 24997064762) (lf 29180138181) (lf 29180138181)) (node (lf 65920747) (lf 8385581955961870) (lf 65920747) (lf 65920747)) (node (lf 209251) (lf 31165807676) (lf 209251) (lf 209251))))) (node (node (node (node (lf 9739) (lf 214393) (lf 16386939738172) (lf 9739)) (node (lf 88621) (lf 15416292300840) (lf 88621) (lf 88621)) (node (lf 8247326714725514) (lf 7262026287585352) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33349199) (lf 8317824551395342) (lf 33349199) (lf 33349199))) (node (node (lf 73355) (lf 26217609260) (lf 73355) (lf 73355)) (node (lf 23802501801) (lf 11980305882156) (lf 23802501801) (lf 23802501801)) (node (lf 6128138514200037396) (lf 16247770109988) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64342228) (lf 7331015810904100) (lf 64342228) (lf 64342228))) (node (node (lf 14952969) (lf 27423207500) (lf 14952969) (lf 14952969)) (node (lf 16929735402662) (lf 8949360842271790) (lf 16929735402662) (lf 16929735402662)) (node (lf 128667) (lf 17624188387438) (lf 128667) (lf 128667)) (node (lf 34560918209) (lf 8315629286219818) (lf 34560918209) (lf 34560918209))) (node (node (lf 6587436581) (lf 50412596) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 34124396596) (lf 101059) (lf 101059)) (node (lf 62245541) (lf 8597649457442824) (lf 62245541) (lf 62245541)) (node (lf 197951) (lf 9023165829271600) (lf 197951) (lf 197951)))) (node (node (node (lf 83603) (lf 217471) (lf 8599306777960516) (lf 83603)) (node (lf 62216875) (lf 13766462826536) (lf 62216875) (lf 62216875)) (node (lf 62235341) (lf 17482160601164) (lf 62235341) (lf 62235341)) (node (lf 33873517) (lf 8315626333429780) (lf 33873517) (lf 33873517))) (node (node (lf 20733455) (lf 51216436) (lf 20733455) (lf 20733455)) (node (lf 32664022707) (lf 7260510700989484) (lf 32664022707) (lf 32664022707)) (node (lf 36375) (lf 14526160865322) (lf 36375) (lf 36375)) (node (lf 6777925770117435480) (lf 16789594471460) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 29838095510) (lf 58820216) (lf 29838095510) (lf 29838095510)) (node (lf 25818393768) (lf 30110445614) (lf 25818393768) (lf 25818393768)) (node (lf 130783) (lf 6203737748031496) (lf 130783) (lf 130783)) (node (lf 211217) (lf 15965762910250) (lf 211217) (lf 211217))) (node (node (lf 7663276553) (lf 24469106742) (lf 7663276553) (lf 7663276553)) (node (lf 8036082504795268) (lf 8950873744513078) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770855) (lf 8316999112361992) (lf 62770855) (lf 62770855)) (node (lf 211277) (lf 16791473519666) (lf 211277) (lf 211277)))) (node (node (node (lf 43330181) (lf 51199100) (lf 8601373194116200) (lf 43330181)) (node (lf 6319525391) (lf 12804402738216) (lf 6319525391) (lf 6319525391)) (node (lf 8389164252632262) (lf 15348101308424) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33870385) (lf 6203878945082404) (lf 33870385) (lf 33870385))) (node (node (lf 25103) (lf 12806293058614) (lf 25103) (lf 25103)) (node (lf 15717393941) (lf 14182027140140) (lf 15717393941) (lf 15717393941)) (node (lf 8670640303869078) (lf 17620552187952) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16809515581) (lf 11704606938150) (lf 16809515581) (lf 16809515581))) (node (node (lf 5263726381306497570) (lf 14178802244648) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25145726619) (lf 30113559604) (lf 25145726619) (lf 25145726619)) (node (lf 118501) (lf 7329775102217224) (lf 118501) (lf 118501)) (node (lf 197927) (lf 8601227433662506) (lf 197927) (lf 197927))) (node (node (lf 31319216805) (lf 58818718) (lf 31319216805) (lf 31319216805)) (node (lf 14112033289) (lf 7473130642643002) (lf 14112033289) (lf 14112033289)) (node (lf 16042568028328) (lf 11289068849166) (lf 16042568028328) (lf 16042568028328)) (node (lf 214359) (lf 8177092699136056) (lf 214359) (lf 214359)))) (node (node (node (lf 6977933276680327) (lf 17480963652648) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123999911) (lf 14591109146664) (lf 32123999911) (lf 32123999911)) (node (lf 30253883085) (lf 28357195790) (lf 30253883085) (lf 30253883085)) (node (lf 125557) (lf 6486041118662692) (lf 125557) (lf 125557))) (node (node (lf 11422411283) (lf 25007290426) (lf 11422411283) (lf 11422411283)) (node (lf 7664854567) (lf 30109921324) (lf 7664854567) (lf 7664854567)) (node (lf 42571) (lf 34418262076) (lf 42571) (lf 42571)) (node (lf 6886012574026480702) (lf 16240104994854) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 5299825683971458054) (lf 23126931500) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 21732013664300) (lf 30118287412) (lf 21732013664300) (lf 21732013664300)) (node (lf 117349) (lf 7330462296989704) (lf 117349) (lf 117349)) (node (lf 219445) (lf 16791205083184) (lf 219445) (lf 219445))) (node (node (lf 5370334616419582986) (lf 30120426580) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31325522569) (lf 14595959859276) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 8315625528123406) (lf 61707947) (lf 61707947)) (node (lf 199021) (lf 34393324604) (lf 199021) (lf 199021))))) (node (node (node (node (lf 69253) (lf 221561) (lf 17624163474492) (lf 69253)) (node (lf 8199099941) (lf 11979751185448) (lf 8199099941) (lf 8199099941)) (node (lf 14654151237) (lf 14183088299080) (lf 14654151237) (lf 14654151237)) (node (lf 17074789935) (lf 9023161265868814) (lf 17074789935) (lf 17074789935))) (node (node (lf 44899979) (lf 26222877742) (lf 44899979) (lf 44899979)) (node (lf 23802239144) (lf 12804923353132) (lf 23802239144) (lf 23802239144)) (node (lf 32940337813) (lf 15348109172774) (lf 32940337813) (lf 32940337813)) (node (lf 31780407) (lf 8597653215539236) (lf 31780407) (lf 31780407))) (node (node (lf 81563) (lf 14596229081166) (lf 81563) (lf 81563)) (node (lf 94777) (lf 14044588709934) (lf 94777) (lf 94777)) (node (lf 32815701) (lf 9776435043336) (lf 32815701) (lf 32815701)) (node (lf 34560655552) (lf 12254899627050) (lf 34560655552) (lf 34560655552))) (node (node (lf 7663276583) (lf 28495620148) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 15418175026230) (lf 11428729413) (lf 11428729413)) (node (lf 8601235784829092) (lf 14311925774344) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 209815) (lf 9023578146135088) (lf 209815) (lf 209815)))) (node (node (node (lf 9703941) (lf 26217626668) (lf 9023443391535172) (lf 9703941)) (node (lf 62216869) (lf 30108837928) (lf 62216869) (lf 62216869)) (node (lf 62241485) (lf 30120407124) (lf 62241485) (lf 62241485)) (node (lf 29151825) (lf 12664263700500) (lf 29151825) (lf 29151825))) (node (node (lf 23529856647) (lf 27431573556) (lf 23529856647) (lf 23529856647)) (node (lf 16654588003474) (lf 12530062748716) (lf 16654588003474) (lf 16654588003474)) (node (lf 114393) (lf 16383600024618) (lf 114393) (lf 114393)) (node (lf 6777925770114281528) (lf 8317827504185380) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 18979) (lf 51181688) (lf 18979) (lf 18979)) (node (lf 50426536) (lf 17478134069294) (lf 50426536) (lf 50426536)) (node (lf 9022690991124688) (lf 11288264067080) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 206101) (lf 17615036643370) (lf 206101) (lf 206101))) (node (node (lf 23800925861) (lf 13768901300282) (lf 23800925861) (lf 23800925861)) (node (lf 20746823) (lf 14592988194870) (lf 20746823) (lf 20746823)) (node (lf 119401) (lf 8599298724896776) (lf 119401) (lf 119401)) (node (lf 218445) (lf 9021516830253106) (lf 218445) (lf 218445)))) (node (node (node (lf 10228231) (lf 22566168616) (lf 9023586199198828) (lf 10228231)) (node (lf 14910510607) (lf 30115188776) (lf 14910510607) (lf 14910510607)) (node (lf 8389164117101710) (lf 15349175054344) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 12956659814015024) (lf 7329778860313636) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 41481) (lf 30115982390) (lf 41481) (lf 41481)) (node (lf 7664323093) (lf 25814956076) (lf 7664323093) (lf 7664323093)) (node (lf 45653) (lf 15971286831160) (lf 45653) (lf 45653)) (node (lf 16807942749) (lf 7330466323521574) (lf 16807942749) (lf 16807942749))) (node (node (lf 23264053893) (lf 22590060584) (lf 23264053893) (lf 23264053893)) (node (lf 33603544218) (lf 28504533044) (lf 33603544218) (lf 33603544218)) (node (lf 117411) (lf 6485625043702792) (lf 117411) (lf 117411)) (node (lf 208167) (lf 8315767530480688) (lf 208167) (lf 208167))) (node (node (lf 24876765833) (lf 14595414075464) (lf 24876765833) (lf 24876765833)) (node (lf 5912387943877872648) (lf 8951011720338490) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 120427) (lf 8385169639098382) (lf 120427) (lf 120427)) (node (lf 215387) (lf 8389848200695864) (lf 215387) (lf 215387)))) (node (node (node (lf 19157513) (lf 13770112929836) (lf 19157513) (lf 19157513)) (node (lf 16378903745702) (lf 17484855966760) (lf 16378903745702) (lf 16378903745702)) (node (lf 30119664844) (lf 16787447004692) (lf 30119664844) (lf 30119664844)) (node (lf 16808995413) (lf 8174890991509540) (lf 16808995413) (lf 16808995413))) (node (node (lf 55913093) (lf 27431632972) (lf 55913093) (lf 55913093)) (node (lf 8470160935) (lf 17477865631788) (lf 8470160935) (lf 8470160935)) (node (lf 113363) (lf 14527778299972) (lf 113363) (lf 113363)) (node (lf 34560929519) (lf 7331840713066534) (lf 34560929519) (lf 34560929519))) (node (node (lf 24606232199) (lf 12805218006062) (lf 24606232199) (lf 24606232199)) (node (lf 17062194735) (lf 14596199980084) (lf 17062194735) (lf 17062194735)) (node (lf 27576869) (lf 9019312169836552) (lf 27576869) (lf 27576869)) (node (lf 214327) (lf 16378886650928) (lf 214327) (lf 214327))) (node (node (lf 5372024291182003210) (lf 58801272) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31329718921) (lf 27699247182) (lf 31329718921) (lf 31329718921)) (node (lf 28613165) (lf 12663458394126) (lf 28613165) (lf 28613165)) (node (lf 211313) (lf 16381571008572) (lf 211313) (lf 211313))))) (node (node (node (node (lf 99973) (lf 213919) (lf 15970863194174) (lf 99973)) (node (lf 14642600485) (lf 7471066642406440) (lf 14642600485) (lf 14642600485)) (node (lf 11688645606021700) (lf 15420865158220) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288291503) (lf 11289874155540) (lf 34288291503) (lf 34288291503))) (node (node (lf 88715) (lf 30115978286) (lf 88715) (lf 88715)) (node (lf 91699) (lf 14179318130732) (lf 91699) (lf 91699)) (node (lf 7755433910044820) (lf 15972892725286) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874167) (lf 14315683870756) (lf 64874167) (lf 64874167))) (node (node (lf 41760403) (lf 27700033614) (lf 41760403) (lf 41760403)) (node (lf 16255315497) (lf 25815480366) (lf 16255315497) (lf 16255315497)) (node (lf 115421) (lf 9016975707610120) (lf 115421) (lf 115421)) (node (lf 201607) (lf 6908804147998762) (lf 201607) (lf 201607))) (node (node (lf 14107824679) (lf 34132786228) (lf 14107824679) (lf 14107824679)) (node (lf 28642218693) (lf 30115195958) (lf 28642218693) (lf 28642218693)) (node (lf 29150759) (lf 16785836374024) (lf 29150759) (lf 29150759)) (node (lf 202053) (lf 8597655094587442) (lf 202053) (lf 202053)))) (node (node (node (lf 18106885) (lf 51216542) (lf 9023170124238928) (lf 18106885)) (node (lf 8468586027) (lf 6556822717099048) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853485732878) (lf 17483234340948) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29139505) (lf 14313536387092) (lf 29139505) (lf 29139505))) (node (node (lf 11978432910470) (lf 58803764) (lf 11978432910470) (lf 11978432910470)) (node (lf 7664330277) (lf 7260785578898476) (lf 7664330277) (lf 7664330277)) (node (lf 108231) (lf 29976721456) (lf 108231) (lf 108231)) (node (lf 32831035) (lf 8389845516341284) (lf 32831035) (lf 32831035))) (node (node (lf 84643) (lf 34142485628) (lf 84643) (lf 84643)) (node (lf 8202774059) (lf 14180660309044) (lf 8202774059) (lf 8202774059)) (node (lf 52837) (lf 8385168833792008) (lf 52837) (lf 52837)) (node (lf 218393) (lf 8177090820087850) (lf 218393) (lf 218393))) (node (node (lf 24876765863) (lf 30113610810) (lf 24876765863) (lf 24876765863)) (node (lf 54365831) (lf 30112544822) (lf 54365831) (lf 54365831)) (node (lf 31773257) (lf 8600947992350728) (lf 31773257) (lf 31773257)) (node (lf 218447) (lf 14318368225336) (lf 218447) (lf 218447)))) (node (node (node (lf 39654023) (lf 13766486691880) (lf 39654023) (lf 39654023)) (node (lf 14914706959) (lf 13766475419688) (lf 14914706959) (lf 14914706959)) (node (lf 21274185) (lf 14527762571272) (lf 21274185) (lf 21274185)) (node (lf 30729779) (lf 6485628801799204) (lf 30729779) (lf 30729779))) (node (node (lf 75283) (lf 17480967322678) (lf 75283) (lf 75283)) (node (lf 15719492133) (lf 14041890199596) (lf 15719492133) (lf 15719492133)) (node (lf 59093717) (lf 29985120316) (lf 59093717) (lf 59093717)) (node (lf 6849983639570135100) (lf 12254363280422) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8033879178167428) (lf 12804949570604) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8202775085) (lf 14045636759604) (lf 8202775085) (lf 8202775085)) (node (lf 118435) (lf 7330049980126216) (lf 118435) (lf 118435)) (node (lf 204075) (lf 8316179847344176) (lf 204075) (lf 204075))) (node (node (lf 6486041818646664) (lf 14595950946380) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 27030030985) (lf 8951424037201978) (lf 27030030985) (lf 27030030985)) (node (lf 62773995) (lf 11701385712654) (lf 62773995) (lf 62773995)) (node (lf 220075) (lf 8601229312710712) (lf 220075) (lf 220075)))) (node (node (node (lf 26879528068) (lf 14182429793324) (lf 26879528068) (lf 26879528068)) (node (lf 16378768215182) (lf 11980288056364) (lf 16378768215182) (lf 16378768215182)) (node (lf 58963) (lf 14523474927652) (lf 58963) (lf 58963)) (node (lf 6705727369736931380) (lf 9019315927932964) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 41758355) (lf 51216504) (lf 41758355) (lf 41758355)) (node (lf 24878343847) (lf 14179586566190) (lf 24878343847) (lf 24878343847)) (node (lf 114379) (lf 17622171189328) (lf 114379) (lf 114379)) (node (lf 17626477223134) (lf 8319477040074790) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 31050256007) (lf 14179607551022) (lf 31050256007) (lf 31050256007)) (node (lf 34544644785) (lf 28485658676) (lf 34544644785) (lf 34544644785)) (node (lf 30722597) (lf 8597237140579336) (lf 30722597) (lf 30722597)) (node (lf 201017) (lf 8317004481071152) (lf 201017) (lf 201017))) (node (node (lf 31590275755) (lf 34132786296) (lf 31590275755) (lf 31590275755)) (node (lf 8177644761352328) (lf 28504553556) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31869737645) (lf 14312731080718) (lf 31869737645) (lf 31869737645)) (node (lf 218023) (lf 16245742149692) (lf 218023) (lf 218023)))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 16386402865212) (lf 5639)) (node (lf 8245123388097674) (lf 6556135522326568) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 61709003) (lf 50395256) (lf 61709003) (lf 61709003)) (node (lf 16317982808236) (lf 17611278546958) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 11279883) (lf 23128240172) (lf 11279883) (lf 11279883)) (node (lf 12868137) (lf 7259960945171500) (lf 12868137) (lf 12868137)) (node (lf 109141) (lf 15352403632164) (lf 109141) (lf 109141)) (node (lf 64349396) (lf 9019453366887460) (lf 64349396) (lf 64349396))) (node (node (lf 10761) (lf 26894727240) (lf 10761) (lf 10761)) (node (lf 24608853655) (lf 7471617203530798) (lf 24608853655) (lf 24608853655)) (node (lf 108187) (lf 17623916806252) (lf 108187) (lf 108187)) (node (lf 33881725) (lf 6908254392180778) (lf 33881725) (lf 33881725))) (node (node (lf 8104935117636742) (lf 17478142458926) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34410426544) (lf 34150087732) (lf 34410426544) (lf 34410426544)) (node (lf 61196965) (lf 8175436989231112) (lf 61196965) (lf 61196965)) (node (lf 198973) (lf 9021516561817648) (lf 198973) (lf 198973)))) (node (node (node (lf 75403) (lf 211867) (lf 17623358165054) (lf 75403)) (node (lf 31856089771) (lf 12529507526696) (lf 31856089771) (lf 31856089771)) (node (lf 31864494789) (lf 30118312012) (lf 31864494789) (lf 31864494789)) (node (lf 17486886575278) (lf 11702191019028) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 27425576068) (lf 17480965225518) (lf 27425576068) (lf 27425576068)) (node (lf 5516420680164066322) (lf 13218612276268) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 61017) (lf 28364535850) (lf 61017) (lf 61017)) (node (lf 17345866345) (lf 17614231336996) (lf 17345866345) (lf 17345866345))) (node (node (lf 79509) (lf 28505339988) (lf 79509) (lf 79509)) (node (lf 31748649) (lf 14179597589550) (lf 31748649) (lf 31748649)) (node (lf 65119) (lf 8313700577454088) (lf 65119) (lf 65119)) (node (lf 218023) (lf 22833297450) (lf 218023) (lf 218023))) (node (node (lf 7661177353) (lf 14180681292854) (lf 7661177353) (lf 7661177353)) (node (lf 30791801541) (lf 8950598866604086) (lf 30791801541) (lf 30791801541)) (node (lf 61198023) (lf 16236078464008) (lf 61198023) (lf 61198023)) (node (lf 214345) (lf 16791473518642) (lf 214345) (lf 214345)))) (node (node (node (lf 76421) (lf 58801219) (lf 8390129521055848) (lf 76421)) (node (lf 14911036967) (lf 8949360036965416) (lf 14911036967) (lf 14911036967)) (node (lf 32132931215) (lf 34124396664) (lf 32132931215) (lf 32132931215)) (node (lf 33872433) (lf 9023436949084180) (lf 33872433) (lf 33872433))) (node (node (lf 7689) (lf 51181620) (lf 7689) (lf 7689)) (node (lf 15719492147) (lf 8949635451745324) (lf 15719492147) (lf 15719492147)) (node (lf 126663) (lf 16246162642992) (lf 126663) (lf 126663)) (node (lf 65922747) (lf 9023576535522340) (lf 65922747) (lf 65922747))) (node (node (lf 7125357093) (lf 25813924904) (lf 7125357093) (lf 7125357093)) (node (lf 16525325867) (lf 17479207775284) (lf 16525325867) (lf 16525325867)) (node (lf 52803) (lf 6485350165793800) (lf 52803) (lf 52803)) (node (lf 204069) (lf 8600952555753514) (lf 204069) (lf 204069))) (node (node (lf 31317118601) (lf 27430829132) (lf 31317118601) (lf 31317118601)) (node (lf 14112034313) (lf 30115198010) (lf 14112034313) (lf 14112034313)) (node (lf 31332864681) (lf 10189557213198) (lf 31332864681) (lf 31332864681)) (node (lf 218453) (lf 17616915691576) (lf 218453) (lf 218453)))) (node (node (node (lf 52240007) (lf 22591369256) (lf 52240007) (lf 52240007)) (node (lf 32124526247) (lf 14178792283176) (lf 32124526247) (lf 32124526247)) (node (lf 41549) (lf 16785836391944) (lf 41549) (lf 41549)) (node (lf 64874163) (lf 8315216164049956) (lf 64874163) (lf 64874163))) (node (node (lf 47003283) (lf 30115984442) (lf 47003283) (lf 47003283)) (node (lf 5552520258781464596) (lf 15421662079020) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 47691) (lf 34393335356) (lf 47691) (lf 47691)) (node (lf 17347436095) (lf 22296426534) (lf 17347436095) (lf 17347436095))) (node (node (lf 5298136284355380230) (lf 14591655979052) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11126790997698604) (lf 17481623703604) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 124579) (lf 6486037360566280) (lf 124579) (lf 124579)) (node (lf 205107) (lf 15966568216624) (lf 205107) (lf 205107))) (node (node (lf 8175442375035016) (lf 27690332238) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31327621829) (lf 17479744679994) (lf 31327621829) (lf 31327621829)) (node (lf 62772939) (lf 12113702576142) (lf 62772939) (lf 62772939)) (node (lf 199017) (lf 31703727164) (lf 199017) (lf 199017))))) (node (node (node (node (lf 34315) (lf 215971) (lf 16799258171452) (lf 34315)) (node (lf 6588487205) (lf 11842330056744) (lf 6588487205) (lf 6588487205)) (node (lf 105037) (lf 15420595673160) (lf 105037) (lf 105037)) (node (lf 33349167) (lf 8388193296097294) (lf 33349167) (lf 33349167))) (node (node (lf 79499) (lf 17477875334188) (lf 79499) (lf 79499)) (node (lf 25950510765) (lf 11980306930732) (lf 25950510765) (lf 25950510765)) (node (lf 6128983214411523092) (lf 17620549042212) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 8175440747327524) (lf 126583) (lf 126583))) (node (node (lf 29193) (lf 27431596108) (lf 29193) (lf 29193)) (node (lf 16929735402646) (lf 7049679613228078) (lf 16929735402646) (lf 16929735402646)) (node (lf 8811378329097370) (lf 5780013451320328) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 67501280) (lf 8385998030921770) (lf 67501280) (lf 67501280))) (node (node (lf 7661178405) (lf 26885001268) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 7190418176373814) (lf 102083) (lf 102083)) (node (lf 64342725) (lf 9019861925654536) (lf 64342725) (lf 64342725)) (node (lf 201023) (lf 8390122004863024) (lf 201023) (lf 201023)))) (node (node (node (lf 99987) (lf 219519) (lf 9021519246172228) (lf 99987)) (node (lf 46488229) (lf 14041341782056) (lf 46488229) (lf 46488229)) (node (lf 31867640517) (lf 8951426721556558) (lf 31867640517) (lf 31867640517)) (node (lf 29153873) (lf 6486176410133524) (lf 29153873) (lf 29153873))) (node (node (lf 23529856651) (lf 26886311988) (lf 23529856651) (lf 23529856651)) (node (lf 32662972051) (lf 7471616935095340) (lf 32662972051) (lf 32662972051)) (node (lf 60951) (lf 14527771484202) (lf 60951) (lf 60951)) (node (lf 6777925770117435448) (lf 7331840444631076) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 29838095502) (lf 58820220) (lf 29838095502) (lf 29838095502)) (node (lf 25818393768) (lf 30110447662) (lf 25818393768) (lf 25818393768)) (node (lf 114335) (lf 6274106492733448) (lf 114335) (lf 114335)) (node (lf 213265) (lf 16240641865770) (lf 213265) (lf 213265))) (node (node (lf 14107828777) (lf 24469108790) (lf 14107828777) (lf 14107828777)) (node (lf 8036632260609156) (lf 14180672379958) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 8177086256685064) (lf 64868007) (lf 64868007)) (node (lf 212301) (lf 7331842323679282) (lf 212301) (lf 212301)))) (node (node (node (lf 51718789) (lf 34142502014) (lf 9023585662327912) (lf 51718789)) (node (lf 14910510631) (lf 12804403786792) (lf 14910510631) (lf 14910510631)) (node (lf 7825252091006094) (lf 12662659117064) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 27566641) (lf 6485353923890212) (lf 27566641) (lf 27566641))) (node (node (lf 41487) (lf 26222881846) (lf 41487) (lf 41487)) (node (lf 8202250789) (lf 14594344003628) (lf 8202250789) (lf 8202250789)) (node (lf 111193) (lf 17622162800688) (lf 111193) (lf 111193)) (node (lf 17346914925) (lf 8174478943081510) (lf 17346914925) (lf 17346914925))) (node (node (lf 5263725831013024772) (lf 14591119108136) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33737762475) (lf 24997033012) (lf 33737762475) (lf 33737762475)) (node (lf 120549) (lf 8174200038640648) (lf 120549) (lf 120549)) (node (lf 200999) (lf 9023439901874218) (lf 200999) (lf 200999))) (node (node (lf 24874666633) (lf 50412664) (lf 24874666633) (lf 24874666633)) (node (lf 14114132489) (lf 14043769247802) (lf 14114132489) (lf 14114132489)) (node (lf 16042568028328) (lf 7329638468569102) (lf 16042568028328) (lf 16042568028328)) (node (lf 218455) (lf 8317830188539960) (lf 218455) (lf 218455)))) (node (node (node (lf 70153) (lf 11980317154348) (lf 70153) (lf 70153)) (node (lf 32123999887) (lf 8951421621282856) (lf 32123999887) (lf 32123999887)) (node (lf 30253883081) (lf 29967808526) (lf 30253883081) (lf 30253883081)) (node (lf 16271074901) (lf 12116655366180) (lf 16271074901) (lf 16271074901))) (node (node (lf 22309397) (lf 26893960776) (lf 22309397) (lf 22309397)) (node (lf 8470687271) (lf 30109923372) (lf 8470687271) (lf 8470687271)) (node (lf 63051) (lf 31193878590) (lf 63051) (lf 63051)) (node (lf 6886012573489609790) (lf 16377544472614) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5299825684776764422) (lf 17477874023468) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471211567) (lf 27411912756) (lf 8471211567) (lf 8471211567)) (node (lf 28627557) (lf 8174887233413128) (lf 28627557) (lf 28627557)) (node (lf 220469) (lf 17615841949744) (lf 220469) (lf 220469))) (node (node (lf 5372024291182269986) (lf 28495638612) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31329723081) (lf 30118346828) (lf 31329723081) (lf 31329723081)) (node (lf 121453) (lf 8385994272825358) (lf 121453) (lf 121453)) (node (lf 203117) (lf 14319978842172) (lf 203117) (lf 203117))))) (node (node (node (node (lf 71301) (lf 199555) (lf 17624968783932) (lf 71301)) (node (lf 14641550885) (lf 6415535471877160) (lf 14641550885) (lf 14641550885)) (node (lf 5984586550283113540) (lf 14595405162568) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288293583) (lf 9023436143777806) (lf 34288293583) (lf 34288293583))) (node (node (lf 53288587) (lf 13770113454126) (lf 53288587) (lf 53288587)) (node (lf 25816292524) (lf 25814919212) (lf 25816292524) (lf 25816292524)) (node (lf 32941386389) (lf 29974100006) (lf 32941386389) (lf 32941386389)) (node (lf 33353331) (lf 9019865683750948) (lf 33353331) (lf 33353331))) (node (node (lf 79507) (lf 30118856270) (lf 79507) (lf 79507)) (node (lf 14970421) (lf 14182027664430) (lf 14970421) (lf 14970421)) (node (lf 32815693) (lf 9776435567624) (lf 32815693) (lf 32815693)) (node (lf 34560655552) (lf 8315766725174314) (lf 34560655552) (lf 34560655552))) (node (node (lf 6587436553) (lf 58801204) (lf 6587436553) (lf 6587436553)) (node (lf 5840188786643076100) (lf 12806282834998) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 15961199507464) (lf 118375) (lf 118375)) (node (lf 222127) (lf 9023990462998576) (lf 222127) (lf 222127)))) (node (node (node (lf 18092549) (lf 26221296698) (lf 9023993147353156) (lf 18092549)) (node (lf 16241464267940) (lf 22580062248) (lf 16241464267940) (lf 16241464267940)) (node (lf 8318658068976836) (lf 30120409172) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29151793) (lf 8316176089247764) (lf 29151793) (lf 29151793))) (node (node (lf 27824823943) (lf 27691621428) (lf 27824823943) (lf 27824823943)) (node (lf 16655124874386) (lf 8949360573836332) (lf 16655124874386) (lf 16655124874386)) (node (lf 111303) (lf 16795916888106) (lf 111303) (lf 111303)) (node (lf 6777925769845846072) (lf 8599302482993188) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 20003) (lf 34134097016) (lf 20003) (lf 20003)) (node (lf 95803) (lf 25817541684) (lf 95803) (lf 95803)) (node (lf 15491736383696) (lf 7329637663262728) (lf 15491736383696) (lf 15491736383696)) (node (lf 211225) (lf 16240641866794) (lf 211225) (lf 211225))) (node (node (lf 24874667685) (lf 14043779209274) (lf 24874667685) (lf 24874667685)) (node (lf 54366919) (lf 14592989243446) (lf 54366919) (lf 54366919)) (node (lf 31773287) (lf 9021511193108488) (lf 31773287) (lf 31773287)) (node (lf 210255) (lf 9023990731434034) (lf 210255) (lf 210255)))) (node (node (node (lf 10231303) (lf 26216523816) (lf 9023998516062316) (lf 10231303)) (node (lf 8468057615) (lf 25813905448) (lf 8468057615) (lf 8468057615)) (node (lf 107089) (lf 28355622920) (lf 107089) (lf 107089)) (node (lf 12956659812966448) (lf 8174203796737060) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 21258761) (lf 24470417462) (lf 21258761) (lf 21258761)) (node (lf 15718443557) (lf 13767012290604) (lf 15718443557) (lf 15718443557)) (node (lf 31765065) (lf 16246164740152) (lf 31765065) (lf 31765065)) (node (lf 16807942717) (lf 8174891259944998) (lf 16807942717) (lf 16807942717))) (node (node (lf 30781297317) (lf 17477337152552) (lf 30781297317) (lf 30781297317)) (node (lf 33603540122) (lf 58818612) (lf 33603540122) (lf 33603540122)) (node (lf 120551) (lf 11700580406280) (lf 120551) (lf 120551)) (node (lf 197931) (lf 12668021796912) (lf 197931) (lf 197931))) (node (node (lf 31321318057) (lf 26885025864) (lf 31321318057) (lf 31321318057)) (node (lf 5912387943877871624) (lf 15421665749050) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29153899) (lf 11426507803662) (lf 29153899) (lf 29153899)) (node (lf 217435) (lf 8600954434801720) (lf 217435) (lf 217435)))) (node (node (node (lf 27022135943) (lf 14041901471788) (lf 27022135943) (lf 27022135943)) (node (lf 8385998717799566) (lf 22581145640) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 30119664840) (lf 15346766466084) (lf 30119664840) (lf 30119664840)) (node (lf 16808995381) (lf 8315628480913444) (lf 16808995381) (lf 16808995381))) (node (node (lf 28493292676) (lf 27700068430) (lf 28493292676) (lf 28493292676)) (node (lf 8470154775) (lf 17477865633836) (lf 8470154775) (lf 8470154775)) (node (lf 113355) (lf 15352412020804) (lf 113355) (lf 113355)) (node (lf 34291445487) (lf 8177090283216934) (lf 34291445487) (lf 34291445487))) (node (node (lf 31048683143) (lf 25815497774) (lf 31048683143) (lf 31048683143)) (node (lf 21861264550958) (lf 27681397812) (lf 21861264550958) (lf 21861264550958)) (node (lf 28625477) (lf 6486174799520776) (lf 28625477) (lf 28625477)) (node (lf 219447) (lf 16791205084208) (lf 219447) (lf 219447))) (node (node (lf 25144679083) (lf 58801276) (lf 25144679083) (lf 25144679083)) (node (lf 8177645701663940) (lf 17482446339150) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16805829165) (lf 8316175283941390) (lf 16805829165) (lf 16805829165)) (node (lf 213361) (lf 16793889441852) (lf 213361) (lf 213361))))) (node (node (node (node (lf 71303) (lf 215421) (lf 17620136927294) (lf 71303)) (node (lf 14645748269) (lf 15416560737320) (lf 14645748269) (lf 14645748269)) (node (lf 54893259) (lf 14183625169996) (lf 54893259) (lf 54893259)) (node (lf 34288279215) (lf 8314801699702804) (lf 34288279215) (lf 34288279215))) (node (node (lf 105099) (lf 23396675630) (lf 105099) (lf 105099)) (node (lf 7933291059) (lf 30109886508) (lf 7933291059) (lf 7933291059)) (node (lf 8600134121530516) (lf 14523476500522) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973415) (lf 15964957603876) (lf 66973415) (lf 66973415))) (node (node (lf 41760395) (lf 17482447125582) (lf 41760395) (lf 41760395)) (node (lf 31748663) (lf 17480562572334) (lf 31748663) (lf 31748663)) (node (lf 58043085) (lf 5991532002289672) (lf 58043085) (lf 58043085)) (node (lf 201987) (lf 7331016616210474) (lf 201987) (lf 201987))) (node (node (lf 14103629321) (lf 12806291747894) (lf 14103629321) (lf 14103629321)) (node (lf 30789702341) (lf 25817575478) (lf 30789702341) (lf 30789702341)) (node (lf 31247911) (lf 17610473240584) (lf 31247911) (lf 31247911)) (node (lf 206149) (lf 23907039282) (lf 206149) (lf 206149)))) (node (node (node (lf 70277) (lf 26894744648) (lf 8390126299830352) (lf 70277)) (node (lf 6589011471) (lf 7190141419416616) (lf 6589011471) (lf 6589011471)) (node (lf 6020685853485730830) (lf 17483234342996) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33872489) (lf 16237689075732) (lf 33872489) (lf 33872489))) (node (node (lf 14177456166022) (lf 58820148) (lf 14177456166022) (lf 14177456166022)) (node (lf 7664330261) (lf 7471891813004332) (lf 7664330261) (lf 7664330261)) (node (lf 126675) (lf 14527773057072) (lf 126675) (lf 126675)) (node (lf 33355323) (lf 9023164218658852) (lf 33355323) (lf 33355323))) (node (node (lf 85667) (lf 11842340018216) (lf 85667) (lf 85667)) (node (lf 8202769947) (lf 14592978742324) (lf 8202769947) (lf 8202769947)) (node (lf 54885) (lf 8596275067897864) (lf 54885) (lf 54885)) (node (lf 220441) (lf 8317828309491754) (lf 220441) (lf 220441))) (node (node (lf 23800925833) (lf 25005977658) (lf 23800925833) (lf 23800925833)) (node (lf 60657287) (lf 17484859636790) (lf 60657287) (lf 60657287)) (node (lf 31773225) (lf 9023160460562440) (lf 31773225) (lf 31773225)) (node (lf 211285) (lf 15967641958456) (lf 211285) (lf 211285)))) (node (node (node (lf 43848327) (lf 13770111881256) (lf 43848327) (lf 43848327)) (node (lf 23802500775) (lf 13766476468264) (lf 23802500775) (lf 23802500775)) (node (lf 21274185) (lf 14311929716744) (lf 21274185) (lf 21274185)) (node (lf 6669628066400871474) (lf 11704338502692) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 13380115) (lf 25818646074) (lf 13380115) (lf 13380115)) (node (lf 15719492117) (lf 8950872402335788) (lf 15719492117) (lf 15719492117)) (node (lf 56994505) (lf 31730751548) (lf 56994505) (lf 56994505)) (node (lf 6849983639568037948) (lf 12666679619622) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 15690632610948) (lf 25814973484) (lf 15690632610948) (lf 15690632610948)) (node (lf 16793237045) (lf 14183076237364) (lf 16793237045) (lf 16793237045)) (node (lf 124651) (lf 8174474916549640) (lf 124651) (lf 124651)) (node (lf 208171) (lf 8386548592046128) (lf 208171) (lf 208171))) (node (node (lf 8175442375036068) (lf 30118329420) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31327621831) (lf 30113591354) (lf 31327621831) (lf 31327621831)) (node (lf 65919723) (lf 7330050785432590) (lf 65919723) (lf 65919723)) (node (lf 200035) (lf 9023441780922424) (lf 200035) (lf 200035)))) (node (node (node (lf 13766479907972) (lf 14591657289772) (lf 13766479907972) (lf 13766479907972)) (node (lf 90673) (lf 6415536008748076) (lf 90673) (lf 90673)) (node (lf 109267) (lf 15348108648484) (lf 109267) (lf 109267)) (node (lf 6705586425683814452) (lf 6486178557617188) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 48049811) (lf 51216508) (lf 48049811) (lf 48049811)) (node (lf 24878343831) (lf 30110410798) (lf 24878343831) (lf 24878343831)) (node (lf 128735) (lf 16248990390376) (lf 128735) (lf 128735)) (node (lf 17626476174558) (lf 9023439365003302) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 31052353159) (lf 14591924414510) (lf 31052353159) (lf 31052353159)) (node (lf 50688176) (lf 28486707252) (lf 50688176) (lf 50688176)) (node (lf 26511909) (lf 12662653087752) (lf 26511909) (lf 26511909)) (node (lf 205113) (lf 8177091625394224) (lf 205113) (lf 205113))) (node (node (lf 25144678027) (lf 34132786300) (lf 25144678027) (lf 25144678027)) (node (lf 8177645701663880) (lf 17483251645524) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31871060172) (lf 15962004813838) (lf 31871060172) (lf 31871060172)) (node (lf 219505) (lf 16383181627452) (lf 219505) (lf 219505)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd9b6236b94725b28b865c4626309e82bd897ceae38d8f0e1b2625b2d48b95895c90e24487626d562531c68761893cb462e6624b0328309890c12a314621b2d49b5d1dfcb220adc27a0ad4017886a1d6886877e0059b6a6caa20216f9aba692a0c61df801619b827a048841185bc27a85b621b1df80161149aba883db2a880c6766d14fe3071a195392ce4a3f861b740b8e991dfc27a09b827209d9a9a6ae9af6880836e6c2a1b60ab9b2a16885a66929b6a071a19633283f60fe83ee1a7869a1df61b709b9a9a880836e6c2827a8839a4a02682c22c8a1b5880c2728809ab90acc27a0ac6203114a1dd0acc41a0ac4017005827a8808b1a0af809a6ca9a4a16f858a6daa1ee6bd6203005827a8809b6239a9ada2c3a21988fc27a0288b260af623b09e8b22880c0920af61732d18b95005e1726bda202892845200561ff0b580ae68c4017892a23e0e89b5e0db9a9a2cda23a85c9af60c59aba87fa1fa1508eb238e8e9e0b580168939b622b7a241893c46a892c09285c9af609e82c22c89b6a1639b29891ce423a862438878bb23af8fcb2a58e4a3f2623f106a20988ee1726bd8e6a88ea15a0dba2038809b0988ec47239a9ada09ea2026c2836e6a6848e1229b6668c8bd204aa217114840d880c5766ca617339a9ada09ea202692809a88582c22c38b1a85c9b5d88dc43e6ca621f2ec83dd885e20269281c6026831639a827a8859aba887a2366c2836e0e8a1fe6a6a15a6d785d287e8b3682e8eb22b28d8e38e8e9e0b580a6018824a1ab62378809a4a09ea23682e8cca86de1b66da623788782ae1569b2a1698d0a6da62332ffa22f2ef8bc2287622b3889b6d889c7326d561fb106a1f9888cbba311621f885a20269281c609ea1961589b6a174a1fe86d9b0987fdaba106831639aa1fd885e20269281c609e84566ca9b62885a1961589b6a1698dae6c286565e462171159b626ca82ae39a9ada1a7869a0fb83f60fea2163329b6a1699b0a0e8a21b3219b5d885ce6a6b69b2a6d19b6209ea0ba1df9b6a1698dae6c2836e1959a9a12196391dfc27a82e9b46071809a62e98c21df82fe1c88a1e24b8d150bfcad601882fe2b58062351a21308286211dfc27a82e81c60268e6a6b698ba630836e19585fe1809a9a07b848624a912a2668ad61df8061880e202883e1ca2c89b6a16f9b29882c3a26d78e6a6b6a17785da1c9881c27a2c88cca0b0803215a62030ab9b2a16fa1f187fc36e0e89a9a8569b5e2cd82d23a78e3a3aca1fb0f78bb287dc46a6d861f36daa1ef3328d0987ace9e879d0323ac61e312f8409877c27a0acc0920ac617f125a17e6ae61db08d86a985fc47212c84ae85f61d72c8a1c9874c27a0b061cf117a1cb09ea1c702482c186bc5de6d161931c680a22c9875939ae1ae117a1928344e473918e69870c27a2c382b586fd02e3ab61af117827a026a1ae6d88b1a0b061bb3a7a1b340c8ec586bc09a117a1926c2827a0b08b226daa1ae6aea1b286dc5a66ca61b36da9b2a36b843255161af117827a02682c22c39b5e831812210384c686acc566d961a7004854d868c03e103619f26fa19b290893d3ced00e3ce6197332856d864c0920e4a18f09e82b1862d00e3a261872bc80720a961832f68136104617f68c9b6604aa17b2f4840d85dcb1a85ccc866d8616f158856600c8aa20b04c1328c89ba29b4c0b3028a9e304418b09c80ae12682d5061c18600f818985accca344616369b9b2a16d9a49606c8d223388c26065b536d4a161859c28608b823615b5b536d4a092316a0a1858db5282660b303996c5829c0aa2cd82d56d4db5231f8c5682c5b538298c6682b5a370f283ba2c38b9168bc1362874f532c18d05394ce523d49a361289ac53d4c4ba1299a21394dab268b84aa6d44e4f53e81de5444ba72e992922df93ad256d0224098e4e3948f5239e87aa2568221857cffa3d4615b6a69ada11d9ab9855d31e2de93312e9cb822de92a52e8cba62a68ba1854ca5223f89ba266614f0cc831a69c610f29488da202889d1f5ca5684347b71f587b6266614b2f48c49851cbd610361438508c9e3249fa5850deb63209eb984fe12e310613b3648d8e2b5423f08f8061200cb360b647f7200896e1fd61371c689322c7876184cc27a2c982c184bcbce2f28a1d84ac22e08c8061849d03a3e0612320588a9847c27a09f83c5846ca5a2668de22874f7b3948f79845ca561db880a235889d844ca52237a10f1db88a5842c76e29488de22761073628df9840ca522388a3629a4c532f48415313cc522ab8c4d1a9c40610382362f58bda28746a31a98a1a1a860ff07e823a09960fb30b8c3206060f7138831183ccb062e460ef090825983ac53e17c60e707d81de08860e346191822b560df26d863e35860db31a8c5e802494b23d894a271891d835c22a096573f5cf862e5ac60d3692a0cf0849b09832db666d88c626b64127047812628760c72b18a9e830c09a0b060bf09c84a619d83dd82ec1c615a60b709a829d) (ReplayFast.packedGroup 6 0x1bc617702b82dd84dc49619d83de0f68a8600382dd401c05e00c804e62e98c224389126d5a1364019ab984dc44a1bca1822a78bd61d8886228750072449b560059a6e09a8afa01c82a63a2900e3c48fde4018b166d88dae88086d5401c9126d5890e01780320059a6e2be8762899881e6d88dae33fcbb22fc4cfb0a1801669b826a33e8416013812a15c9a3217480ae0b64cfb0059a6e09a8472130a1fd1bcc44a104449332d8abe2a8801669b826a2be80720a98e8e3f9900633e8cfe36b89126d89b562198bfd120c716244873111fdada0059a6e11f831a6a6831617e866511fdada1bc85fa85d866e124847288d9aba11fa1360059a6e2ac8b5a2d49b666d78aea120447f19b80ca11f9a3188ddada1bca17612484da6d9a0ca31b9b5e86bcb020e2a259124c5fa0a1849286b83020c4838a2d6a2866d744830a1801669b826a10784822ed83de3ad900e3a2829e01ca0ba69261af17e82860108569124c66e17e82866308ab20c480d20329a3211f9aba1a68e366d1826612492e111fc01669b826a11f841e04383da3ad900e3a2a1ad85dc6f217e828688da26e2aca1760c4626f0a185fa15962371bc85fa0a1a26e85da23589bc6f217e82862ac856588ddada1bc85fa87d82860c3838a89b9aba84ddb2a0059a6e10785fa0a1a1363a0902e3aba2360439a3283d9b666d1a0bf2eda0bd89bdb5e6b686f2895c4da8a162370059a6e880a1f187dc28611ca1f600f804e0c48ab215c61f711c828688d831201080ca15c9a322af847e87d623711c8aae2d684166d984826ae46f36b69a9a1bc84866d146f36b686f240b8e8286bdb2a84dc01669b826a10da1a66da8cca84d9b622bc829a0a7a16201e9b562c7893234461370a18cca84d801669b826a62e98c22c4a0c20a5829e8588afe2baa0ba6d59b5e180871a02789321ed875d830cb120059a6e019807a01c9b56692871a24ca0c1869c26a2be85ba0a646f36a69ada86b8f1a3ab8e9a0a1801669b826a174a1a60b38b2e2a18b3a6d1800e02b9b6668ca20e0f89aba2f484de04a841619b86f23728c45883c0168899a6d86bda9a6b682860059a6e86b856215a8aa22af8cca6daa2260059a6e2be866e09aa2366ae9b2a16e829a3a2900e3c4a20e6d8845a30062373ab8e9a0f783da2a1800e0b5620f19b9b2a36b86cd86bdada0a1801669b826a013803201781ba07381c6692807286ba20e1598aa22af8cb63348cca6da8afa17082a23a28e8e4038fe63f78e66401a2366ca801669b85c22bea26e6d88dae8958bf189bc01669b85c201c98ba63081e224389126d588421d862370059a6e106841e1049ab9883c01669ba20e889c4366ca620f19b801669b9a4a01c826a6caa162882829586bc01669b81c669280723ab8e9a6a69ada09a8a7e2a182d600380ae68ca1ae19b9b2a85884360a8a20b3a2900e87ecf121b261f309a841e0f661af0139ada0a1a1ae87c9b6186bcbaa2eca1ae87dc4166ae61f30059a6e09a8baa8729aba107a20e0f661cb116841186bcbb22eb9aba1379b65869c01669b826a17485fa6a6831a0b46177010856184dc5fe0728569833cb0687b5a3726f8999549c01669b8ada2bea1f1402cb520059a6e09a82a60a58ada39ac3162e54e4324c8d1938ec09e84d4e3709f801669b9b2a858858616e9af66da85fa2a3ccca82e401739a9ada40280160dd9b5e2a38c8687d424b0468179091c24a09180612a3ce6a6b6900a005837685d9b5d0b0cbba30040174028e6a00583a26d79ada3219b6211a900a88280170059b0a5498e6a8569a9a6ae827240283166d185de0b48e9e38e8eb20b0a1fa19d9b29176cb0e87242ab00383e1005db0a6a6a1ae40282c26a68e6a549a15a6ae82720c5801600382ce3a78e3a6ca8eb2880a1f9005d00a0b082aa6a68b2e2a38a8629ea26e5498e6a8569aba09ca2360c5827a00583e26bd8eae3ac8e3638e8f323a782ce00080a68339a4a07181ee68d806224387821c6a2250b0c09239a900a09e83ca2c382c1005d52639aa15a6a69aba09ca23640283160058a862a28b360f89b5e3ac8eb60e88e3a3909b0a3a78eca176a1a60b362973ada246062626f39aa26e6b662932ed9b658a3cabe31161c713580ca1038aae0c45527114827a5498b0e87162832f18c01549e28e114a2826c2a236402801639a9b5e0f282e26d195261759af68819b6a35495418a3c45239a827a048840e2f18bd2832628b3329b698a0d00a8a083a26d78e6a6b6a28731b9b658a0d00a0e89b5e39a9ada2f484523219b6289fcb1a30062172f4827a04a84de885627b4038f1188dce6a6b6a2722c6a2366d8627711c826e17782d20b38b3a02b9b661379a3189cc41a872626f046a26b0669a31899c90e2449b5688ec71a830c8661d8485f09ea0c1210c85e2108a1d402c09288e4e7f40b8ec1395c6761b24e473958e7d340cd020788e464026257340881e89542bf09e8b0e0af623b6caa23a6da801609ea23e0af8b0e2c69b5e)) (q (ReplayFast.packedGroup 6 0x38dc5de84d410b11f9b0a0059a6e6ca859e1199b622bc8baa1129aba106826a04282a60019b4619da25e0f9410b6ca841a3a0902e3ab8e363a2900e3c48e8240b8eae11f9b0a0059a6e6ca859e1199b622ab841a0a1810a0439a3203284ca0c285266d1a0be19d86ce6d98da683ea22938dcbaa0059a6e09aa2020f94dcf106847e6c2801669b826a0a982962ba831e6d7900a6a64d0328c893d210c7b62e446d309a831e12c82d1124c01669b84be6a69b460c7a27511fc47e2108dce38d8d0212486fa6db9b2a17e9a9a174866e1b4844a6ae46d36d1801669b826a8b0902e3c384666d88da61b44dcf38d98c2340849217f847e83b9b2a17e9a9a6d185d219b828685f8dce6ae92b23c7a2bd373c28634085fa6a69b4685f8e36630849217f847e210a0ee1be9b6e180869e37d92b24b784c63739b6553ec12a8a64e376ca84920059a6e62e98c2106844210a9b626ae869a1a78c074018c09210db2a34085fa6a69b4612485d211f82860059a6e09a98ba6308842692a16201ca2aa6ae869a1a794fa38d841a110a17e6d881224018bc610384c61309b6668c8b3a30180ae2c082de6d78e9a0c9902e3a082a138de2aa6ae8e363a0902e3a6801669b826a5499b5e0c98b360b4844a85f54fb0059a6e2ba94f938dc01669b9a4a01c8e358aac01669b9a4a01c9b2a09a842a8b0902e3a08e35210c47e8aa84668aa9b2a124801669b98ba630a2b66d588426ae842a63098ba11f84928aaa2b66d588426ae828634085fa6a69b4685f9b2a174866e0059a6e09aa2c240b8e828ae8e3738d94f98aec01669b826a00183da3c7ceb240c8f1e1bb48432c5869a1a78bc62108c0d8ade2aa6ca8d0217e9a9a6d1849215685d20059a6e09a87262bf807a8ae9aba10aa2b63a0902e8b0ce9a3aba1358addb2a0059a6e09a82a60a78e3616e83166d79b6a2c0a2b58afc01669b842a09aa0be0f69b6604384d268c62bb8aa849262e98c21a6869e401808e8a162ab8aa9b618abca860b762ab6ca801669b844234085fa6a69b4612485fe19b847e09aa2ae4038eb68aa844a6ae849688762b73448b962e8892a2d387f18abcd0217e9a9a124855a17f847e3a89b2a0059a6e1109b46174866e09a98c28aa844a6aea1363ab902e3c382361ab8d8a1b286d216e8da66da9b6e3898c1234362ab0059a6e11098c283b92bd8a1c12205354fb5499b5d340c01669b94fa6d88d02865c4426ca4d0353e9b620059a6e340a2aa6da8afa124866e09a9b2a8a18dae86594fa6d8847e8ab844a6ae8bb2340a2aa6da9b2a36ba2860059a6e124866e09a80060f9a2b33ab902e3c386cd8abd4fa6d88d028aa9b6a6caa28636b95458a9e1be3a054fb124a2a608d94f98aac28633285698a9cd028a8c286334856953ed8ba630900653e629f3ed8f3d8a6c4c210354fb11f846653e62870a1801669b85ba8a2856989bcb022ff626786d8e8138dc01669b8aea09a8e35890c2862a88569865c2a63a2900e3c486d538dc2a60a78e3620054fb340828615a8aa22af8c0d340c04e00c81ce3409b2a10684920059a6e62e98c210a84426ae9b621a7814e401c84a21a8a1d340c1c6005a16211f828619886660de85221499b466a6a17e53e48030c99a991d8cb123424493899847e0059a6e1d886fa6ca9b6e1249b5e0eb880217f86028339b6a16e8d01353cb063424d030059a6e09a98ba6308afa36886da3c4900e3a282a601e8ba21ed9b55200db2a0a1801669b85661588cb633281ba07381c66da9a4a8588afa36880724018d01124c47e1d886fa6db9b2a89982860058802159856233281c66da9a4a8588d4e12448030059a6e2ba9b2a6d1a2660a1826a17485fa6a68b360c988023a0902e3a68eae86582da84d80ae6ae812a68c48030059a6e09a829a200829d865c01669b826a3a68eae0b4a13611c84b26ae8c526d9476389982860059a6e09a866217485fa6d19a9a1d888028659b5e2ba8b360c9829e3a0902e3a682da0b480ae11c849612c9a326aea2426d9619711f95270eb8669200c2860059a6e01c9a4a071a1966ca85ba6da476319885fa6a69b4618085fe174a26611f82860059a6e09a98ba630876215ba1962a88aca3349b6a2be88020a9829a019807a01c83266d59a4a6d787b6094824e1d68cfb2118a1d200cabe0059a6e09a8e8240b8e9a33e9b5e2cd832620082d202b84721259a326ae812a1054cfb2ac8aa20eb8b951d8c66217e9a9a6d1860217f85d2899847e0059a6e09a803201781ba071855e69280721d89b6a33e8d1624381e23998fe63a395260a94cfb0059a6e09a8a9e2b68b060a99b5e3a08b360c9902e3a68cf91d8c01669b80720a1826a2be82a63a08e8e40b8fe63a68e66078890e2449b561d88a9e2c29b5e2cd832633eccfa0b484966ae47630059a6e09a98ba63087621d787b66d78b360c982d2052a17d899c47e0a1801669ba1fe6aea25b10a9b2987fdb2a0059a6e110a1fd88dc42a1109aba87fdb620488bc6) (ReplayFast.packedGroup 6 0x2cb9b4611c810a6bd801669b826a3149b6613184ce1349aba6a69a321a18b3602b810e6d783ea2c18eb64038ea239a82cd314cb2e2ce8b326a69b5e0e084932c18b950eec3ba6d88c061249b65301db4611c810a6bd801669b826a13184ce1349aba6a69a3230185ea02b8eb689182dd124c3ba6d89b4611c810a6bd801669b849240c8e863ac8ec63019aba3148f1319c9b29314c01669ba1960429af66d184be6a685ea0059a6e3148f0f1619b29314c26a151800a0a94c0709a868610ba21d124ce9e6d1801669b84926d78b063019b0a1b4a25e6a64c072c18a8f0eb868b2e5860f2ac8d09124c3ba3159b610eee0c26d184720429af60059a6e09a9b2a19c83ba10a9aba13084be68c9a9a02b85ea0b7847f3a8900e3c886ed0eec10a6bd801669b85866d1867211c826a0a98e8240b8e9a3ab83de3c49aba6a684c217aa17668c42ab2af8d090a5c2de00383e9042db460ee84721839a9a0a58f0e31484923a0902e3ab8e9a11f9b0a0059a6e0429ada0d0826a177a2760b482ce6ae8a860aa43bb11f9b0a0059a6e0429ada0d0860e0ee8c0685682963c39429183db4611f9b0a0059a6e0429ada0d0829618385d287d8c523c382861a2942a0f38a8e89a4c53042a20e6b6468b04282963c384923a0902e3ab8c526ae8f1e68c84e21a24f1f042819a6b64c530a5810a0a18f1d183c10a0a582861838c526ae8f1f136a0ca3becbc6048a1c9314c60e0429ada0a58f0e0059a6e10784923a0902e3ab868a138a2691a2dada0059a6e1078689183c10a6b682963c3801669b8c066ae841e1248e8240b8eae183868b6d9a0be6ca460f11f9b0a0059a6e0429ada0d08c066ae847a10782963c384923a190323be86523a48fb63cf8e8240b8f1a3ab828609a98be62e98b66308c162d68c526d88af23218bb28878c8e6d783e21a2868e001801e045810e68c8a8e18386121bd8dca3498c463748a9e4148b9240e87821ed8fa66d589e220a872d314cb5a0429ada3019aba11e801669b841e0a58f0e1248e8240b8f1a2ee8c4637286f5301c1220a5810a0a18c521058bc6832429711f9b0a0059a6e0429ada19b9b2a167843688282951b4c5de2ce86d12a3cb528a6449311f9b0a0059a6e0429ada0d08fe10a5c47e6c2801669b810a6b68342167829504cc132287410b1248a8e042801669b98ba6308f1e6ae869a1a79b2a1108c066d84f1f2a380168969a6d2a3c47e6c2801669b8f1e2a34f1311c84be8af9ab92a3c4922a3866e042847e6c282860059a6e63082366ca86ca3c4900e3a28fe20c783526a69b5e1838dce09992b52a3c49240283162a350ab89e8e892a3c66e2a38fe23a2900e87e9b292a3c47e6c282860058a8e69b500b042900a11f9b0a0a1801669b8a8e501500b11f9b0a0a1801669b831e0d49a9a6d78b520c3804215a8aa22e54fe30a59b292a3c5aa16b8a8e6924f1f1679b29395cb5a2f4a1a20c444936d184926ca8f0e0c5828688d82963a2900e3c4847e0058f1e0f1810a4029b623f88e566ae500b3c383160a1a2360a58e8a4038f1242a9aba19d900942ac47e0058f1e0f19b5e04282868788bd286a4fe32f1a1e13c7c3160e09a9a6ca8286042a17e11f9b0a1778f0e0059a6e09aa2360a58e8240b8e9a8b082d26ae8b3a89d9b662f48409124db4611f9b0a0a1801669b826a124831e0d4a21a6a69b5e6ae8dce68c84a20439b2a88d86760f686363c74c272af8c01124db4604282861249aba6caa23619d940d124c10a11f9b0a0a18c261248fe1309c286042a1823c3847e0059a6e3a790323efa0d20718e3615b9b6a2af8cb63348cce2be840a42a801669b826a63084be13084c66a69b662288b3a5188e022a58c2651d621b042847e6c282860059a6e0c783526a69b5e2d4a2198a6c0ca0c46237005a23669b628b2c0a25f2d4a22b0e08b95886c4be101803e0c24fe304884053c3c47e6c2801669b85aa16b9a4a6da8e370a18fe11b3cbb612a810e0f8410b38d9a9a04280ca13286ce1129aba106847e6c2801669b9b2a16782963a2900e3c48e566d14dcf1328b520e0a2491b3c47e6c282860059a6e0c583528868309042c44a6ae9a3204284a26d1410b1129aba043847e6c2801669b9b2a167810a1b342970059a6e09a82951b3c41a0059a6e09a9b4619d83da3ad900e3a2829a2bc84666d8410b11f9b0a0059a6e6ca859e38d9a9a042844a6ae841a0a1826a0d49b5e2d49b4619d83da3ad8eae403902e3a28f0e37386ce01e84666d59b621c68b0a36ba28a2b54e371129aba11f8e366c2620302b849a09aa2020b58a7a2a1829a8a99525880c26a3a68e9e40b90323a08eb20a68a7e5494e370059a6e0c7841a38d42970a6a1a60a58af26daa0c26d8616305e80c62664a8f2a39b693c5cfe63c5613707185630a18561549c10e12683e1042c41a1129aba0429a9a11f9b0a0059a6e0c78e3709a84666d88af26ca859e0a68e8240b8e9a3ab8e366d1500b11f9b0a0059a6e16786c9))) (q (q (ReplayFast.packedGroup 6 0x3be4dcf09f8dcd860c2828606103270a10183fca5e83f627b28e8a7329489c229c62770408ba26b7626b02d80f600b817d897c22a08182672978265835ca5e835625b27c8255895c04207b6237090825f297825d889e0ca358540b2969409886c07e03d4e8b33b952d34fcd3e3a2620f16c85c274461fb294a1f9865c51632b4f4f8658f4d3dacfba3da61ff3e390453e0cb0e2e64e733e0895e40e8e7208861fb28d88e229b61f728d88da21b61f34058d5987ad01e3d3504b35a90124138a4e4128dd5878cd7e29386e234c8dd5872c90a266463b18ea1bb34a8d69042ca5e042491b23d891986aca5229c61a31da87a9867ccb2866d01a865d01e3fc41cf29681cd6a0c3666a0617f2349efd856cd6a306a15a4084f8f3ee8f8d3dbd04e3db617b2d18c413c6c2823c661773c48fe9390c8fe390615b32b8ff73fe8ff540dcd62186c61a40d54135048d6183bcb7a1ea60eb2028a1d506ca2a506461b40e9015185c6162658619506cd7634988f62698cea50660bf35e8cee509c6be36e540f5038d59508c9f227d86a9507c8f633a891d3a6ca5e3a65403223818549fd40249f541b2478f823e3903a3ee901641490463568dd23158db1504e12640554032979402502c2068354f0723fa19d3b9c5f21a48ee640e8f05500d40249f540701f814d3b8d04e3b854035048a5e500942651889765068a3a3868a71500d42235da0be507940a34a94068379012413904a5005407508941e33b940530ccc3283060d30468061832cf124044f974138f9625860c334d8d3e2b560bf381941e5068a5228e8a7225d94223829426518927d743ca5a518899637d5b6b23fa1996d9cc6e35a5b574168f773fe8f756bdcd2a18ca0e96a6c9ae2de8d693b3e13a3b35a4b08a8f3d3b3c6aa1ab855a3b35a332d48b99505c15e018540f25587a9500ca5e2938d323758dd21b886ea306940e5009416090817609758c3297a0ed262c98a265a0ed340c8fe34058bf16e9d0d62ec5f23bad01e3ba4e774078e7562dca5a37d8a1a0965463296a0d540bcd863608ad5402c9063608cd53f8ca5a3628e0124fc8fe24f4fc32c08c0124dc8fe24d41071dd8999040c10200a81053edcb022e64f8730c8c3a2b54f4b18b85f13cfca5e08182593c8ca3a0954ef33cb8ef13c6cbc61034f1341390493c3c242297a0ee1aa81fa08185693b3c4022b54ecb0bd86253b1c76e1ff4ec340e90353aecf8636e901e40f45cb14f85c93acc7ae3abcf8240e8f493a8d01e3e14e9b081a0ed3a2cb4637c4e7b35d8db9304ca52304429f01e829d39ac9be2908939390ca3e1ce8939301c122136a1792d8cb622d789990a4cbd231141cf362810b3508df5008cabe2b181ce15b400b0059a6e0029ada88980220029ada11c810a6bd801669b826a3908c066a682926d7834a3f88e8240b8eae3b08e7a154801a87c8e6939ece420029ada0059a6e0a49b5e0d28fe23a0902e3ab8c066a6802211c826a2a483de8959ab939adaba135a2691edcfba39e429339080220029ada6d184720429af60059a6e0a49b0a17583423f88e8240b8f1a1bb42930429af63a29b6a32e801669b8afa3908c066a6838a2d4827e008800a6b68e6a0e28b520429af60059a6e09a98ba63085d2181860a15282923b39b563f9807a1ed4e8b3908c066a6838a2d4849139ac30e032a269390c10a6bd80163c39a6d301c00a6b6801669b831a0429af66d185ea008847209a8fe23a0902e3a68ec20b380121514b2f39f8e811edce8e0a9454f2c78e410eecb520a5cb022e542932c287b62e740230429af63c49b45002db4611c810a6bd801669b826a0a49b6a1658afa32e802219b86866ae828213084be1319a326a69b6602b85ea2ce82de3a68e9e40b90323a08ec6153800a87f82a5008c10a6bd82926da8cba0059a6e2be859611c826a0ee9aba0a59a9a13384ca2cb9b6668c810e0fa8eb64038e8a3b28fc2154800a00882a62a5842e2cc9b628a29b5d0a5c3ba6ae810a6bd82926da8cba0059a6e1659b4611c826a17a854a3b38fe63a98eba3019a321349b662ed8b3a0a54c0704380ae8ab83e90eec10a6bd82926da8cba0059a6e1659b4611c826a13084be1319a326a69b6617a80ae2ce854a86e82dd0a4c01669b8c060ee8ada2bc9b620a48a83113a2810a4cc060ee9b4611c810a6bd801669b9aba1a18e6a68c84ca6a68a8217a8eb640382912a0db460429af61a184728af9b290a4ca8229e826a3a88eca0b482921524e6b39a801669b8c060ee8aea6d78af26d881528a284f939acc060ee8a7a6d184720429af60059a6e09a84c613384d26ae9a9a68c868617a80ae04382de87a83e9301db4611c810a6bd801669b826a2ea8a862cb9a9a17a8e6a6d984c61348c066ae9a326d8868602b810e2c482de3a790323ac83da3c7c41a3004e6b2ea8bb62eb9aba6d8844e314cb123004b2f12f84ce8a49ab90eedb460429af60ee8b2e31485ea1759a9a6c284ce0de9b662cc84926d74c53) (ReplayFast.packedGroup 6 0x8edc25a5eec1fa5ccc08e07b4ed3172a1e23c48ed15c0d7325c097725ee8cee83785ca3b790295ccc9a633a8a2a4af891e34a8ea25a3973240fa0bd8eccf8e3b657a35f0a1fa5e85af71b89af55e1c9aa8c18f923b797861728e0e5f345cb1af85c95e1ce0e5e163af039983229c98815bed6fa33c8cee384987d5bed6fa33a8e125c6625b286a2598eae0de62ee0ca87857b35e0988e62e97c940dd03682f576b5ec976a61e98bb87886e207d853e34c98b98e9d76e61f98765ed81f634aa1e21b8853e62ed8ba41556fb5be970238296fd8dbc2368db63a31d181ea39a637f8df87ed8e7ccea358639b3078ddd8e5c50a3078cad8e4c50a1ba9eed3f5c12a3f5638f2f888358e2c78a3e5627f2f1a27d8e1c122103638302fa2198dfc08a894637b1c88a1d504ccee50447871e18d658ddcc3e37f4ddb1b98dd9509cd7a5094a972a5a29e1cb63733508c368d8636f36286a98dac4ce31263671938b7e35b636340b8df58d7c02a0c3635b38595dd8d5c2a63d0cf423a54c2f30d8c2e2b5635328ea1a98d3d03e36c634b2458f6620e505f3da905d38fce3e40963472c1860e83c63433318d098cfc632358633b1db88998c2cbe28c2882d8cdc4de8526333025875505ac15e05a8061152c0ca152632f291a12a095632b21f819232b4cd71568cd58adc80a22a62932c9a251569c9ea09555a32778835567c97e28755971c98919564c7263368935504c64a3584eb31ca8a263ac89194afd4122474e8b56892be28e822a3a288ae5694e8b3a289aa26c959e5659591569ca6e54bc9760964e8b5688a3a54b959e26ea1aa381959656480e65698b7a3a2902285787ae1c9893a075a29225655ab07d862e088559b0258759565d5a228e89ba86a8e0630495aa87e88de565959a28b8be220195a68ad8e898c9ccd282e552f56a95a6385952d8c8e1fe36c631f29381f634c8e3e4178dd154bce8a405a1268c1952d3a2d2be08a95aa3a282598c6c19a32a6317046814d8c4c996096630f28e89c229b630b2778db18c1ca2a0778cf624763033508e018bfc0b603e62eb3858d76349a2e98becd8a37d410703181058bdc85a0534ddb3078dd98bcc95e35862ef35da2eb3068dd18b9c86e025875d8b8c8762778dd18b7c3fe1ab62db049814d407c9ba40762d735d8d2637462d31a78a1d8b3c24209962cb02080f93abc7ae3ab89158b1c07e053803e03e489784b889620661bb18fa1b98b0c76e227554f04f80613a2c2063a2954d503cb7a50362bf2038a1d8aec992227501b08290198add0163d788353d9cf663e2554f837954d3decf7a3ff60ef1daa0ed8abc1fa01862ab3498d7637562a72f88ca98a6cb1e1d66293192952d346c80a2264d0f3468aa2343621f28e8a6d884caea82d620f07e81d1871e12e31261873508df5853cb0a1d661330baa21183dcd5a25587a1839c80621d60a70278759549cc1e1ba8ddd506c2e2185504f020808a24e503b08290330308999407ca3229a501b07f8061256c9b225646a70a086a5403ce125065003024a1313fec9aa8394fe716fa20d0a7cafe0a74fd70a0a1c51bcc2821bc4fc709b9525395c2823954fbf0cba14d3eec33e8294fb309ca21d3cbc26a86142cf09b82cd152c27e83d427709d8549154c276154454709d85450b5c26e0b542df09b82dd0b4c26e0b443e309c83e10f6c2720f643e709c83e50f7c2720f743eb09c83e91cbc7161cb47331c587311cdc7161cd492323d89210a6c26a0a642a709a82a5247c8f6247491723d8915249c8f62494dd72938dd5376ca4e3764dd32938dd121fca4a21f4877292887521eca4a21e42a309a82a13b7cf2e3b74fa33ee8fa138fcfba38f4f573ee8f55009d00e0094fab40c8fa93cdd0323cd4e8740c8e853d9cffa3d94e633fe8e61258d01e2584faf40790193e6d03a3e64f5f40e8f5d3b5d03a3b54cbf4138cbd3e7d04e3e74f034138f013cacf2a3f54f433ca8f413c9cfe63c94eff3f98efd399cfe63994cbf4008cbd2a5cfc62a54fab3ef8a95278cfae2784fa73ea89e13e8cfb22784f9f3e889e13e6cfa627849633e6896138fcf9e258402738f80258a0cb360b6c26e0b64ddf2938ddd837cd2a8374d3f2968d3d39ac8fe39a46cf09c86cd53ec28253e624b09fa249301c28230161470a0a145841ca5a8416123295a1211d4c71a1d4475f1c6875d335c90633541d324281d10aec27a0ae430f09f830d0c4c27e0c444070a0840529dca5229d4a6f2948a6d29aca5229a430b09f83090c1c27e0c1430309f8301251c8fe251493b23f8939250c8fe250481b1c888191d5c71a1d5475b1c68759227ca5622744170a08415102c28210244130a08411103c28210348a329588a1226ca5622648a729588a522aca5622a4e032968e0137cca5a37c4dfb2968df969bc01669b456f0a1856d15cc28615c456b0a18569159c28615960bb0a1a0b9098ca5e098425b297825937dca5a37d4dff2968dfd87ec9c287e500b34d90093bec282)) (q (ReplayFast.packedGroup 6 0x38696fe8fb93e54d4c1f25a593de19581f24d496964cc53535a58a3a3bb862a34389aa4d4970233d93f55c0ca3a86a897218a8eee5a581de724970237d8a1a095570307797864fd535338693515bedc66509c56208b82551d9c6561d981f25a593594d4ce0650997b11d9c65607c96961d993515a5ca3a565c22a095476707c8a3a3bb86561d993113bbc2360954e7b289872a8d2476707c86563438cf24d7933e1af81de72041f307c8eee19593561d98eee39e81d618a89b64f693ee28a8cea2478f924de932e3b785c93e8ccee4dd853e3859f6d3b6cfa241141f33b687665658cee07c8e1a28ea1aa2678a723bb8d0e895865639ea136075a2ca5a5933e4d186be0399b395a5ccee18a8d2a5a5936a4dd81f61e180e663356971af853e7d355973b681f23868a3a29c8eee1d98d0e895865639ea1368b2935e4e093b24f8853e0398cf26be4edb3bb8eda4cd50633858d6d3b6ceee1d981d6195862a4c48e163b64f8f14887093b6cd2a8f19329248e3c640d97ad1d9c1f2195876624893591d9ce7a1d98eee4df47671d981d63bb93324f7862a28a8cf61728eda3e389aa2474eef24881f1252e3b217247671d99881248d7ba518476707c8a3a386a1aa25c897662d93f507cce7a075865618a81f21d997ca7d8988e61d97825c4853e1b88e0626a8d3207d85f23bb87b6088a3ae07c865639e876628e98811d9c76638397691e3d70617297bd1d9c1d618a971661e8cf65e1906107cc76638581f228e8766381a1aa270899e1958e7a07596fa343a13618a8ed21e3892261f978a5c6983607d853e6688785248ce121d9478f3b4972e5f497965ed81f629387851d9c1f2343865639ea136075862a25296fe2698ed21d9972e5a797d207d8cf229392be1e18a265e897951d9ced226988f6248971a5a28a4e87881f641490568498fae39d896235a82221d98b6a037878e5b2a1fa27096e21fe8a265654ed334a8d265e2492333c89a64af8d6227490124058f1284989221c9985a08a93fe391e1e24d7494b39e81d6195862a5c0894a26d862a0759702349a3c65a58cee3b48e464d4569718a81d65c08d268f1967e391a3e140dccee40d494b18a81d6349a3c639e86565c9894a08a937507cc65639e81d618a89b661c822a5c381f25ca8d2a5f097028f0894b39e969633ba3b907cc6560758e7a5c3862a61c822a25296fe5c2988a33c8d7e07c494b19581d639e970e26d862a5c08d26252a1e24158fae3588cee33a96f5252c94a8ef97655c3c62a8faa40e382970e5df640f38498898fae40e5f058738fa98724e0a40f38297c561cd8725de8e0a5df58734fb970f26d8e0a5c3987233b85ca8eca3058fae3ea4de8d2a8fa89b64fba3e35c0a3e28fbc6e28fb63eb5dea3ea28a93d9902c41e10e8436797640710a842e7b4625700aa255900c09a8ffcb2287463b74b986e64cf502b40a86e24ba502b1b786ea4e14f7f2de931d391c22a8ed4d6700b804e07b494b5d98cf25a0478723d87863df8f928498f963919016088878e359478b8328d691e1c8f625289221e2822239b8e463e5902a1e1478b1e2879a3e5901235963fb289891d1efc7de1ef89992d3cb4e2d289998e9c8c63ac427309c841e0a750ab10a843678946db0a690aa1b658bf8e9a3fa62f9f518fec58e1659d4d8e9dd928e9a02d8fccb1a11aa1d18f7ce125c363d326992ff33c8a264af4e7b02381ee07098c2071804e010a3de8f48236075865618a86aa1a889fe8fc92fe0fb8e798f8ca2a8f863931ca891939ecd0e0538e7a4fd93de4cc92d633da3f939ee39239ea3e24f84e7b8f8932a4f993524b38cee1b1a0de1868e798e4e39228a932a4b38cee8fec5121b19ed98e4d3e24fb93364b6a1fa33c93b203e85120399ae54bfc08e07b890a013825207586a605292fe8e493e228993c58e4ca2a28b93b94bfcd0e4bf93f64fe93de4d693324c18cf68e452ff4bfa3e38f88d268fdcd2a4d863e3269a3e24af8cf24cd52ff4f8932a4f993524bf8cee8e463f3149852285163eb8fa93d98fbd32a4f9a22733b8d768898dd58fac9a68f992be8f88cf25c263e73498d2a5df63e333a92bd8f7e36e0719731333ccce82e63db332a0b98f5ce0a61c63d338182361c28526148808e07b804e071a3cf1aaa1461a84bef1b18bee80763cb1168f198e9c5867db638b0fb86ad5dae38a418c62a7d8976a26a942608a9061509d76a28a8cf68c18ea240f94264df638b8e2822a4cc638b8ed9331418c62a7d8976a26a8a2a33da3063a8903e509a3b64df4ef33bc90617d8d7b25c456ff8e996fd616c8f626981f25c6978a5f48d2a07da0de14f92be40490266689f622898f961ed988a61695aa87e878a60d41f32698d264af8d62289901240590263c4a1261ed8dd624881f25a786e25a241f33c48a4e23d81f287895aa07d97a23e5878a5e541f3293977a5d5a1fa4d7974a09681f28e282218f1c9a68f0ccea8efca2a4af63bb8eea3aa5a563bb075862a3b49376) (ReplayFast.packedGroup 6 0x1fe8b7a42f56bf07c86655aec87a199569f131968f2f484095a1c33e72656730e5a18d580d7065ef853e5dd55f318f864a57c55f72c682b5152cb5a152517b28c89ba86a487b21e917954bcaaa2b38d09465caa62b28d09058c16e0588061464c09a251494327d952e250516f02680a224e516b2a78c49458ca4224d515f4578be62f89535457d6e22fa9545454ca423bb4dab0a182821a8915121ec1f226e8a3286a8e1a21e91964648daa4ce487b07c887a46191824cc8dab5a58cdb08ea0d608a81ea080a0d2097487b18a865607c89ba28ca1aa386967234c86fa3818c1222b887a2378cda5b28b7a6a680e62568daa4cd4cdb07c8c1218a8a3226ea1aa1be8e1a195967221e88de2368d3238188ae33696ba2de9a9a039895a4c88dab0759695336cbe228b8d7607c8c1218a8a3226ea1aa1be8e1a195967221e88de2368e0622b8cda4058f5e3b0960236c4cdb34c89ba28ca1aa3819a9a45791628378cda24d893e07a875a2a68a9e36a94164c74dab57d8c4614286ea3079ee921ec9ba28ca1aa3818c1222b8a525a18daa87e887a45b90524158f5e3eb916a5b4a0de28b8be2580ccda24d872620e516b26e8a3286a8e0645b905a3fd905639d8fae30488ae306882e459916a07d89b68378cda24f81d608893220698caa36b9ed65058c4d20bca2e20b487b23f918e46296ee5b8a3a23068806580905a3dd887a054823e4cd560334ca1e23748dde5a78d721ba82361ab8a1e58083fe10088195a1cd326a690123db8f1245b96ee306876a8b849df277887545bcd3235da2ea375916e45c93261ba941657e4dab34c89ba28ca1aa3818c1222b96ca5af89b6306a2ea5c5905a3368f763fd893636a882e21496b936ac9ce36aa31a21e567326e8a3286a8e065a1968a5a38d2659c967a8ba97ba4158a2e5ed567326d89ba28ca1aa3818c1222b88de59c80e62de9a9a2569022075a15e24e87261eb57bb34989ba28ca1aa381a2ea20b90565edd6763eba1fa6a6967120bcd762f889ba28ca1aa3818c1222b88068ba90523d78ec220b959236c505f2018c1a20d905e37457b33328761505c23a1e3a0d608a825e07a820250557af3428b1e24e57a327c89f61ab57173828d76358cd628328dd15c2cb620c448172058061390c9be39056f72f08819565caae2e4517b07c959645e56db023809624e55974cb808e29095955a0c6c25c2517b45e932d45fc6ae8c986a145ed17e45e823a08f811a0188202835423f08e8262097820208f52438308dfd1e3ca42835823a08a8976080825e24e811a02580611d9c0928fc41f31d9878e4cb878e1d981f25c196f619596825c28a2a33a8e165c592425b6576704681815c5e0de4058f5e3b0971627788ce8e357172f88db1495d02e30ccdf630c8df9490c22a29182553e4ca1221b4edf09086a9303c97626487f92fbcabe34449238788ef26bd423b08e81fa096478f1d981f2195892218a97764fa986a26a81de495925a08a8d0e6208cf68c18f923b7878e6309726720820209786c604695da0508061248c76607c865626d892249092465e8822a343986e33b971663097263bb8202097942215a8a460468aa22af984201881425738c0e2fb571761b8cee08a976634a97ae5c586be095a02e3baa3d55e8c76624893d95e5cf421cb4923195876624893560778d0e33c81f27208766248862a34a93ee1b1a3c61d992d2469ce061498709248c1de33c876607c86562488d0e5de91a65ca86be72051a75de822a46991aa63097267208202097811a1b180620509561248d79634a81de33c876626d81f2195862a34397a214983927109c8224885860909726719825e15a8abe36394fa1ab57a318a8cf2248870a38192be2888eed248d7c208a825628a892227c8e06743a3e95e5c1de33c81f2195866e14f8d0e7198562072823a096578708ea20d5e0c41e7a9576b08a825d5c9c1fa630571718a8e060958a2240d986d5c3cd8a2628df55c0c88e23a56ff20188795bec2028ab53533868fa1418d85e30896553e8ceea86a897225d98b53bac9f627ca31237d4e7b2de96cd38fcd7a2f88dbd1e1c176097476707c862a5a587664d48d2a3ba89a61e18fa238f8e063868e7a40490623584e7b3c4a1e24ce4e3f07c96961d993523ba8fa238f8d0e28e8a72207a33228e8a7622b8a72269931e4cd872a33a9fee81b8da639e4e3f1e189a634a969618a8e3e3818e1a4cd8a2a33a8d7a35890124058f123b0a1e236c96e62f9814a5524e3f5a58a3a18a8e3d418ccea4cd4e3f29c8a7626988f634a93364c7932233a81f6236a1564c99062292876a38f4fa319581f21d993523ba878628e8eee33c853e0778d0e5be47875a58a3a3bb862a34393164e08cf22698d2a07781f663aa3c61e18e0629c93693bad3521d981f25a58a3a3bb865618a932a5bfa1aa25c8eea4f98d0e4f88df636085663e84eeb07c969628e8eee1d9935207d93764ca9af63ba90568788e0a4f856ff26d937634a8e06)))) (q (q (q (ReplayFast.packedGroup 6 0x93eca5a86081222878d8610464f72c48b1625164f32a88abe2ff5c6f71b820e6c464ef2f1840993ac64a40d64e72c6a1d10fdc3f61ab64e32c8a261889cd2688961932908f0686464df2c48d05936de6a789843673564d71de88a9934ca4228752ff19292fd933c3ee13a57af5eb9b69932c17201864c727b8a1609564c311b814d92fc0e65d263fb0778cf28fe567f33a8cee59f64bb0a0846d921e4867a1614308aa0d6097811a85064b725ca2f98cfcd2a8cf64b30dfa4af02f80fd92acb2234264a717e84e9928c8a222a876e23c649f0a39d41926ca5a3629a2e1ab61938648945867c8ce308a19e3de9941867cc225bf55a300a802e05e4ec727088de3b14dd78678d69274cfea3fb8f123d78dd627495a1925c1e607a8061924ccee2f88db53ffcf6a3ff648f356861b1868db15ccd732095648b73ba1ba786638b7a6a01e10a9d857d5cd8a6f156ab7d58cee33a96a97d5d6b633c97f9681d98e67f8c6e6815bc708da3896e9dc026e9842a6f15e2f78b9e6e7d5867a7f35e2f9229e5e19c9e2d922c68619d9f49921de463549e99920c4122a7a1d191fc71e240899991ecbea32a64771338e0191cdec673884427be42fb0be830d91bdec67b6891271447ff1ff87f22c2a25191ac0b6919c07e03f5f6b7a09f6a19ea005918ce2286a615b5bf8f7a32b4d5f349a159253cd5e2538d6d3acc8c62de8eb1917cd263068ddf377a45b6d596fd654c9a66544bef059a1211ebc8c61eb491b2a78bed1ebca261ca89b66a68b7a4059022849a15e246820e1eb64573508d3615a640727088de29b52ff26d81de4bf63b725b8a6d8e4ca268e4614308081c2018587f850987d5c5cd265c54e3f28b8e3d8e9c9a28e9636726da3653acc9a23ac42fb09f82f9770c352770552734c95255eecaea5ee5e9316c9e9186ec41e901502b8ed8dca40a4cbf26da1b923ec8fa32f4ffb18b8ff9371cb1e37164530dfa3818c1cb460a558772f4987559cc08659c5a3726aa3050a7c26a0a74e571368e55403ca4e403590726e9905229cd26375481722988a21de8815225c8fe68d412f23f8a42287812e22564331c68aca2a98a4290c5fbb79f9f021089ff945dd1767ee85a616e9d217eedf8280785ae750518f913911a2fa922145ddfba761859e8074ebb3ae917633a918d3aeccf233b924d247ccf63ae891d913cbe22f990f1824cb925b8a091912d052911cec236c64432f8905f22c905d87dc71a1c8a1f590fc9ba28c893590ec71a2b28aa626e8a3290c643728da1a990ccd0a24d642f3658a1d90acaa62b0a077300814a2ff595333a995176be0727bf8c6281d5caf31188a96a7c3960ae568724a89993efd68676b8fbe72b83466a7642714787015e0d7827405daf5a19ade73a832276b64170e6a1c18c8ca4224e62a708186211bcc1221bc4f4f22ea1a23d38cb1717d9a22ff8bbe37c595328aa3222475943233a2a5641ca3224e4dc724c875d36dcdb62748dc563fc12a2f49c5d62ec9b662ea1b963dd8fe641995210d98f5641c42264158ff65e98fe10a994188ec02a00f814d646e41664684361109991646d8fe10f991952cc0962c5a239529d4ae5298cea52c64231b093795b4ca5629496d1907cc1a4a6641b5988e125965a1305693d1648da12676844264863cb048a3c9626c2860a086b13eec26e3ee4b2f89982a1154cb2e15458936249899641c41e6416417670997a10e9905904c122101640f2d483058fccb0e0e980860ae63d70e3a3d58fbc3b214d59132968a5238a58c728089fe8e2589362498c60d19911624c34a624598b1f980fd0becab60be8061626d8fe626835666244ef02f80b613b63eb4e5872a4e263e32968a5e8f8a34a4e963e329793418f5cb5202f830d8f0cbb20f858930d89891594cc1a59463bf2d683058eec0ca0c0592f641997a0c6992d8ecc0be0c2593b02f830164acb520c258ef64aa3b263b834a64e63b30cc831a644592b63f998a0c999298ebe26612d634b1b893658c9c0aa883631b2d6830932eccba09d631317782d18b8c4a204383e18abc0aa0b662ab2958a5e0469f6112dc0ae12da20f2ce82d5855cbf62b560d3046817d7dbc0ae2cd82d57d8c0b605f5eb32d6a2497a4c5a216a9d494aec6e64ae5dc30d283566b35d0f04a84d610354fb01aa0b5113cbc611394f9726c7d28645c5f137840d6bddaf671785b673f5af7162858670d5a8b3498e1237459a32ee8bfd63ace0a8aa58cf1f68b0a022875d376cd7e3764417048841562dc08a2c287da1d6587f7e79eb23219f9961ecd263585877131840d61cd86e7479cae0cd9a7161bd86e0c7834e6a7586f6c38322770586b1e08b91516cb7a51656875a1834a0cc836269456875a183560c99a895a1d686696585b6169e5a74f841e7b3585b616842210d9cc9616dcea10a9e1560dcbd28e157d301385695efc89e31257bb0c982995edde9210a9d7d5ddc3260cc9cdd5b8d25a2de92095b4c85a23a50bf2da804a00e871a43480f6) (ReplayFast.packedGroup 6 0x53b8be62f8927e05294c91e9d4e21e994ba87e8f5a532905220188b653b8f5e28ba38d1e9d4ae53892a64d494f2692948634c81f629389b2039876a1e98f962588e6e41588765368ffa51b487752b92a66929486538935253c90d2433a67245e949a381a1e11e9c8be1da87a652b94e24a9935253c89da30688751e9d4ae53892a64d494f2692948634c81f62938f723dda1ea39d905a3d694ba26c80e61da88be25887a623d8726536990607595aa51b4f5b52b94e24a9935253c9a4a5218d3228e8a72381a2ee53b48373d688359a1c0b65d94cff10b8cfd9a0db3e1e69ff199fc05600e814d99ec05200d814d98acc6e321a0a9982cd8a387645f22ca45d8f4d47251b94764039465548ce1654863134aa8be24a55b57349a3d1624e5560c18b52624552333ba629547c27a982a261544c0860af550b5429f1a31a9f0d542cc7a31ba079541ccca159487f6d5887d540cae63ee94ff1cb90e33cd8e9d437cd8a296a499393d35254890de5448e4e403951d437d51e4ac8e1226d90e24378d7654295062dea672692950253f863e1b89049542cc1287e88de542432b0caa3117cecbd61045d2b74a9d0a7d3859e7ce5d2b74a9d4a15e9f8974ac5761619d2999dce1a45e667328e8cd999bc0ae12282d5102cbd6102666b23f890634556bb5ae8661336c22a5c98eee3369731999cd8a37c66632c1860e2e75c731e6872d70dc10e0f6550f71a9c7216e9c352f6cbda103550b542882e54365ff08d813e052a3cd40bd02e97f665f011805205e56bf5af8661335cd3a3356393268a3918cac8c28ca50bf1c790bd3abc9a23ab6363350a3613c3e62e3c354b736b9ae520ec0e652d474f8ff874e874455b1568839996c0e652e6657242890615a664384584d29906653202a4d5978c092978664f25d8625992cd8a08d8a5a1ab9a2e60d897e3f8637b240a3795e4e01e79984267b6568b1ae9791228c80a228567f59f976e33c968997dc80a97d88a936fcd7a2f98dbd83aca5683a66478018dae82064cb216884a2264167059a4c991ec51291e540f039940d990c80a235a33951fc64e18f947d6d7db5e759832277b65772e89fb12e1cb861918d698b7c2468b7806118ecb7e18e47af95d87ad626c2366265457192864e515663f01a8af20a84dc70278dc598ec2ea036504b349904998dc09a86366330cba32598bc2860a086a198ac94e4058ec292466272c58b1224d633f33ba33d3decc223de648f35d8d2692366232ab8c01356d0563eb8d59987cac63004dbf1b08dbd247ca2a247661b02d80618e7c9a68e760f733aa0f58c2ca2e8c243eb12a83e9985c06a0a866131dea10d983c8528cc660b2a980611d3c74e25166072bf82a5980c0ca05e65ff3e1a30197ecd42188541f28a941d8b2e2568b265f725e8a1d97cc73a1fd63b728d88da8ed8d1997bc8da29b65eb1d3a43d967e3a2967a495979cd0e28489f28d0874e2c4886d3deccae3de887d8bcc3ae2e85c6f1c99c6d254c9528bc47a32de89ae3eb87a22559a9983dc8c683d494f191894d83dca261ca8b7a83d649b9268a1d978c4528a165df106a2d9976cd423f860f726ba0f50b8c2e20f065d727088de29a60f72458f8a849a15e405a0f5253cb7e253649b362a49a974c6ae973cbda20662f33eba2f13dad0463da883532fcb7a32f65cb17f8999340c9ba34065c7270876e23787f159bc64a18f966d918c7fe8dfc0961fc559328e959171bc1d6641559326e96da71b4ec72708a3a9184d6f237876e270a37e3b147a33eba1ea35b95921e865c304e901996fc8ce2fa8835247c1de24765bb1079d4d68bda2e1a965b72c08b910b9c2e60f065b32908d0d96bcb7a2318cad96ac23228765a725da431183ca9a18365a384aa59f4068895966df8a16d9d296bddaf67449f321649c69965e4325b6a129964cb620c3658f2a98ab62e55dfb75d9fa60c79df990bcaca2b0872290b658b2a98ab62e45caf2ad871e2b0872272b65872aa8aba2e552bf26992bd960c02a053657f04680b605e657b188861634e856d94fc1f294f6293028a29195dc2120878eb13e9c9623e965732a78aae2e5656f2df8dd595ac7e62e8656708b8571958c09a939655f2a78aa236548a7071856d1e2cd262298b7e1e2655b3308d0a2a68d49955c3020c180d22d8629b8079f2210d9d8571bc9ba340a29a64148971dd8895273cd262734d6310d9d89273c9b63078d6120ec28615582fd20cc8322738839693da4e71b64b7386a4b686a545b2df9459853c7ce853485f2c9885d954c5221bf541f269941d953c236952cd8a1ab65470938a1d950e5021c2653f14987111a2cb061a2653b2c08b922ab8bfd94dc09a07b653314786fd94bcdae82542ab2a782a994ae4f21d8652702d80f5861ce1a86165233868705947dfa674883566c45a4f084821e693651b0849c7d945c46230241ff185862207f856d944deba7e98c6e7ed650f112a285942e4f293765073508dfd940c46630264ff25a8a1d)) (q (ReplayFast.packedGroup 6 0x544c3a6544557728289fe26655732f19d0d55bd7ee308963d38bcd4238b556b88b8fc1492c5ae492555b0e7a4e1555c4629055553385a0f5552e32a86855476b495370669a2954cc11a96097654b6ce0a889432f699832e72852c34b09c6a0879a454b0c2120839afd448e3ce1038abe15a4ef31b88d323bca1e1412cb7a412511b40e904e03d49df1da88ba30689de6a25117626a2dd43eca1e20fa2d943dca1621b4f4b3d290f655a4f4b43e92d93bccef23d250fb5518e8a57795e607d911a445a35a4d495ee248a6725624f4b07d853e3d250f769292d9255c4d214b483735d8a2e2f888ce2018c1a25588353b6ceda38f50f305da23520bc82e3a250ef1349769439e26653e482f439882e4d4a1fa8d69a4a43d95ba55590f243b95be07da67255d892254d50f720b93528d68a3a692a40643d95ee445911a57995c699ca6e291781525da50f728b9a4a4d4a35a2f890f657a95665708d7634c905d43dca2e69293528d690f6448911e55b89b699c8d2a18f958e40d954943dca2e692a35a34990ea43d90fa556a67226d957a40d953943acd2635d94cd414ca2e417482f270a1fa8d692da4b18a3a8d48a2e90192d62f88e1a4b292de20ba2ea35d92ce4148cea91150e756b90e643aa35a4b09352692a67256c955255c81f624895318d6e70a9c0a6d2381a35a9c5ca3a86aa71325da0d59c2e7029c295e99c3ce0686a670b38395e59c0ce8a8d693524b5a35a4d4a7019c1c97237c555b18f95599c0ce164b6516f45ba3fd9bfd2d62de92c1407d01e90f8b0a1f38b999bec7e623c461f2ac8d4615b861d9bdc90e3435c7301b9c719bcce061c1494b33d81de68d862e25266ef8b89a9176ec2ca76e66eb24288fe28397319b9c08207b66e355a86e256266df098825e2658a1a37d66db0c1a3ba0c08ab600a823d76ec6de76e66d70238255232ca2623266d34b78e0a4b6635b8d695d99b3ca3a29d659345e81f1853c852853559b2c295998c6c4ce8c662af266860a9644cfb0258cfa8b64fd386d8fd28ab863e2e244831e6806e2fa950101dc07612066cb02e80f59b1c7d203e5a330e09a313c1c0961d68f068945a9f0ea8669338c0866a748fb1e080f9150cd2a338854223e66c3132a6013d0cf420a766bf01f80f9464c0a246463033cf8a1a8c066bb5be89999add05a39881b59accc623219a019abc0b688666ab38191798b4c69a8b466a728ca4059a8d17a3439fc19a7e67638696be1c3669b56a878d9a5c88e31366934a286e64ab668f53a86e61ba928a6929479185c28609f861571ccae671c654b090a5492a2ca8a0b643e32ce8bb612783e12a1e1b686f818a2a18fc59a2de5a775849a6ff66239889caa0cf9b5d988c28a0d59b5d6aede721e69ab9985ca3e1ce886d97de02a79a849e77865ef2958a4697d659b05d8e022848a1a22a8992099652f995a0ba3348a1d4afc23a05a4cf333c864a4af61978608bc604c8411461cb7e8654d5f2308d5d3dec04601481813c2deea4614ee7241856d254c15a3de469334a86923b989523c264f71448e895baccea5ba64430639ae1611ccf661163af7ba9331461e3ae4cd4ebb3ae91857badeea4fd8cf64f75eeb33b8cf24f8481b2968de6049881a2875ee37b89eea3159ee58ebccea4ca56ab08a907a41ca129546ca9a98855172468c514acd6aa60397f633d96b1492cafa9855187492918633d9269206e12e2208819393d5165468e8a39392b15a3c1ce102968e37c60db8eba0da7fd8c567fe63af7ffa00e320a01986ee3ae902a1ba78163af7379d421099cbd8e3c63603882218bbe52e82862e30d3833672862bf774831e74e550f01ea3561cb4fe75438fe69665cff16e9cfd8a5c58e74a60e7839858216b9d01839dd121659f31597ce1659743f701882460fd4eaf2968d422668a0a37d48cb232872a3ab5d0b02083aa949487f306887e8ba5c6730688c235d99423fa89573db8f12839895637455ab023a141536ca3697b54cf28ba441532c97286a54bb8af8ad5526c0d60c24a978089d4e10b9e692a4cd763838dd129fe62e3628d421aba13209145531c58a95041c4d25c0888e299976631388e637a81050f6e2963f1401b0f683de001801a29f8a9215482a524fe4f6251893e21989be56654871358b52892483b0388839433cbb28b847bf1ef8ba13fed80238498093cbc4423cb43e72ec83e5166e3ae0a8458b1628ffa43385ba1619c65162d4861629d4a1669d01162c58a16f9d09521dc3270e858e71050cf3fe9c621659c813fec5c216d85927d34f5b00f802e03d4e771fa810139bc7de2e84a4f2ba82a1276c31e0a849633aa8ebe0f8c2d600383e121dc9c229a47a753894ae4a99352692822a53c94861e994ce1e1944221d8fea3c4952638394ed21dd4e228e87a6533a40652e88d221d94ae4a9822a1e994ce1e19442538935253c8a3a307850a29d88da53b94ca22fce0e650487752b92a608a87a6533878651094e24d494f2307850a3818caa) (ReplayFast.packedGroup 6 0x283826663584ce65a897e282a47621c995e57192ae0d4834e6589896577c7e691955c700099261338c1a65a55c300099262838a0a26084ca099897a28184ce22a996a25f95bb91d939230693a5563c7821e6879e656a60e6574e7f000992631b819265a84e26354adb06398d529ecb0699a49db069989506bc1ae65745472b68afa99a996d000c8fe0008afe2bc995a09dd4b265940030008e9e3a1897e18a89820b18622151831e23f89da0a6807a65694b2563994d000c97e18a89820b186221519956177831e23f827639f8e82000a2820b6996229e89da01e806a65698ce62540030c788fe00080aa2768a4e6258afe65898ce6564a8b02b84ae0b3454715ea65665142776539956177897e18a89820b186220c78a0e2828906242859e1ab8572651867215182760048a8956cc07e240890a046a61956bd58e645843263c558f110842a65951ef259a4fd46eca9a2a78c45453c8fe934514b012805605e5133233981d3f9cfe644c9e9270e85ae720513744da0e674a513b44e96b1450c042013817944ece165ad51378a591ed44ccfe67a4859e1699c4144bc37e46e512b44a9f1631f9f1d44acc5a3199f111ebc25e44e87ae44b91322368a3629d8e1a44a512f44e825e452914228ea43a9019136554912d1ebc25e44e871e1c88ac22ad8c4622688de44b88da44c914e4508e1234987ae90e9135562c79a6d8557b1429129556c79a1cc5233046888e0329231552ce0e719550301b950148dc50a48d51cf01e91cd53acd425a34cff2bc8cfd504cc9a98a52072bf9205115c45689f524b0d392493cbcbba3f04e7716d8f2d2bdc3b639d40772bd8075503ce0a8b5527b3308d4d498dcae09752530219559493c45e905524711a95f504dc1369734bdb04d8bd948fe1f6097523b26b940d0bfc6160bf5237056a19d48ac8b28564a3f8dca5051d3ca3e1d34b8726b8b85488c8ce91e430326d94110bec2fa0c0520f385a4913b2cd463b2520701e87350bdc2f61884cd73638cd5480ca46290a251473cafe5e5829d46ec0be8c644e31389eb146dcaf282d4fdb3f68fde86fa18a8f080060a951ab747833e72751a312784b278d51978f7970545cc8e690d88ed43ad0ea45c9ce60cc9d6545cc3260c69efd43addee76a834a72a50bf2978a1e2608259427c28200b805604a823d426ccee61150932bc94f941ec20e715506f4159476514946e62e944d415c20695e4f7708a809a09e823a297825a25d81ee8508a422a9871a8dea34224d4f0f30fa5990c1c4720c19db935fd0be497487f81ea082315a0851c3cb7e1438cad097c70e097887e4704c0f240a42d21fd06e1c3825e4738a3a08a8a5e2408c0d097d06e35f825e4979a4a63091aa25d8d2a18fa432491887e075a3c63818e0a5c3926121fd06e2b28eee27c8f0d097d06e3a6906e0908d7e45c905625d8a3a8d4919690c8a6e3818d7236288ae0978eee05481d621f91b649e924e26d8c1a46788f6416a31e3dd876a5bf920e87e922121fc87e46e900e468487f26d8d2a18fa3c64948c1a21f90ea61e876a485a1fa41e5057630906d3dccf7241589dd421cd2a07d8f95420c976630507b42092053f8c98a3f8506f424907a1c3906e35fa43a28e90863bba4b642681d6403909d20dce0e20d51d70d78352696519f3068d32374515b2449c7d425c53a17d4d7f1c391d6496a43a08d8a3a01797311c3c70e496870e35f909542fccea491508333a920d41fde62787843673450477959e1210d9cc535fcd7e08a8a5e19b890228e8c0f4d4a42d1c3cd7e19b89021c38a5228e8c0e4d49045303cd7e1c3a43a45c8ac22b28ab62a990864268d063858cea303907e9628b7a8288e1a310909e306a099303d09a3858a3a29ca1fa386908220d909d1c3d09235f8056012a71290c976a1c381f245686fd1c3caa62ad8b961c3a42a518a71219b805e2b29a4a15c871a00e804a03d8c0e23b91c660690be80e9f6619c9ff542fcb7e42f4ebb38494e91c3cab61c38aa62e58a5e9c48ac2310866e08a8902387a42e90c8a462a98ac22ff8aca3418eb91c3e71290c8d7e38781f2015804a5da870e456c5220604ebb3ae9b513b6c9be4584a4b35e8a4a2018ed9411c22a90b4f5779a9ede109a0213b1ccea47c4dbb641a40290f4d7f45c8d7e29691f647e871a1c791fe35e8e1690e91f236e8b6a2de91e227087ee23891ea2f89952077915936ed1fa47f8e1690e91f233a8a2a35e89b6230919e36e8ec6411903e2708f563eb940e478519f48a91fd3b1c9b63b18d1e34aa47e467820641e4ec736e8ec287c4d7f47d917247e92023848c1a35f9a8a415a1ea4168f763fd92363b191e148dc8c226b8b7a1da954948cc4e2060522b1af915947bdd2a47b9cfe83951ef74a85a683951c71c68722291886d465ca5228e82368de517347b923a48c917248d871a2b28aa628ea4b63bb923e0758d0a90f900e48a517345c91c648a91961c6a43e48c51c7471923a1af8d7a48d89a6385891d))) (q (q (ReplayFast.packedGroup 6 0x9a38a1a04254e714998965399a4a4a854e714986fa6259a4a1e994e686197ee27c8e1629c981d539c7a64ab8e1261154e353994e1625c52619954e738594e5611d2a289e981f2e88ba681357ef53993524aa52432a68aae490435b5fb834e0d69ce95fbdeb60d19d1d5c3ce2229d4ca72a4a176329570723696ff28d8a751adcd8a1ad568f4bb93421b79365340e43e8298d0158fc4de02d888e04a818158dc88e23955ef2ba835682d55e72968a5631348432c28841571c09648055bb2c3839a2e555a72eea26d563d6363859639495c25e3129256310552b11ba1ba8d64d873608d863e192413f3cc523008b1a44d4ee733b93e9399cfe62299135367db3a6cf8d9e6cc4a7b79a849677849db7f69f521a19e691dfc77e6a4454718b8545240c62e17248732c28b0624d477f1df9dd5217c9ba5eb477f0d59ca11d7c90a3b945d3236880a8b9454714f9f310cae1fa38742db67f9a0a35499ad09dc6523bf8ea5078c4860ca41bf2ee8c51004c3a20af4003004993e276801264f800263c87666599512321996106bc8fe242a535004c00263c845e00098f206b877e004989600098f206ba4026398392086994906bc01200098f265b81ae06f83160da83920e6992665299622b88d5221799622cd989602a897a259995a1fe879a2e28fce86d82da18b96c506fc00298d98f106bd8e6004820e625401300098f259c800211798f1000c8fe24281ae000a6e6639400306f98d6000819a64f4003283898206f8266004996e06b8872000994a2828a0625e897e09d992644b996a22a81e214795b9078c0be0ea890623f81e20c2427706f98d601c8a7a65883262cd80ae1518e8286d8275078ca9a34441bf004996e06b890623f85d2344401321c841a01c8a7a6588aea17082a63a0a1b606b8002652801265681be649875e0ea81e11d7ca7a6588b360c981ae0228e8286d88fe64fa66e63585d21d787d2327995d174caaa56c41e329e99622cd832607898d602b82770b584ae65541e306b808a29e996223f80b603f87d26578c8209d41bf240890a06b808a09f80be018813a21c401321c841a01c8a7a6588aea17082a63a4a29e3a38e663a0a1b606b80026528906242891201d878204083160e19926078801206fa28265185d215a4a7b06b8872106800265288fe0ed98ce656807a2bf952a6398a7a65b85c20a98e928a7848e01d552b57981ad2b6ca0e569448f1e0810106bc1ae64f8002652848e0eb95ee625806a2838a0a25f8ada373992665583221518e8286d95c614c86fa37d86ae9a3943d2b6d8d60639895123d896658958e65881ae64f88722b6995e123996a31595292b6c1ae64f96fe21c448f6258ada65898960d595ee5a3970106bd89606b98961238192635448f58f848e1e095ee22388ed123d89658f958e658878201a83461518e8286d8002652996a12399260e28b523ed8c62659563f625834601a854606498d63a0a1b657b8002652963e658968e5c0996a1238c62649a1ae659568f21c841a5a3563f0d1806a15181926358e8286d8c6e65a9232649850a3ee55ef57b963e625568f2078852473995958fc1a664f448f123a63157bd89621c8002652963e57b83ae14699625a3995e5bfcc8254a568f21c84666598a0e2828a0627a8c56063996a635888e42f818558fc9ea25986fa86a55ef625853257b83560c899626498dce2b655ef01a85463a0a1b65718ad9151c872106854682d55c711c84d2132996a8c9992554ac466659487354a8316571853621c552b54a806a01c989657998e554ad5c654a8872000994a57b996214d852e0ea837a11c98966498fba3a78e8629385ba65355ef0eb8535563c8fe56355e723f890a9b955031e69501571d52a21c80026528a0e2828a0627a86fa42f99726538da216e933554ad96e23f8d0d21cc87264f4e7f33d8cee574487321c99620d2994e10d88fe0008e7e65248736538436000994a23f8872649831a39fd27e07c8e8921cd94e10d80026528a0e282838a49f8346625a3d617e99561ab9946161867254a4003000992621c8e7e64f827e57198d606995b262555c706481a2625995e570c07e02f838e6624e7f21c993e000992609f8e7e62595b206698d539fd96221c993e18a828a03783ce39f54d72ee8c4921cc002649887265a912e571487330594d65708002649887225e8a0622a8dce65883525798a0e282897e8ee8f3e38092ad535d5c221c95ee58f98960d394d63058a0a25f8e0158fd5c257b8c1621c80026498a0a25fa3b22d499620d48e02535d4d6308944957bc00264995e70df95c70879895570d95630588722838a0a26086ae09695c21b995c630692f9571c0026498a0625e88aa046a6c1570cc1e4ba487300099262838a0a281897a25f8982133a47613288aa09986ae21c9372571938521cc00264989062838a0a1ab890a653995619c994615c82f2570851e26084ca099897a28184ce22a88724b286c24f448735708522260800264984ca) (ReplayFast.packedGroup 6 0x5bda4a08a8eea9b79c4204e825605b870a1c1823a0178526023845e74282fa7539b3e0c89de167fc8ce801584f4e4815a4bb579b06681a6703a46a6cf54471429301410c022287503f33da02d32cd4466d499fe4de984e40f90423eb8ff64fb979a71093be233a00623a93ea26d9b664c0850a7b78cb2712cb7e0175b67909851e8dd8c3e18a9ede3479b6680a5c4330295b68085b6323a983a230a0056d4da3e4e65a0b4e38be24e854475119a0a68fd17a89e96d78cc96d67fc5a0b51199ff65aa022302917a94fa27a94e8ba6805596b45ea27a65ba53e65a8102662dede0699b3d65bd96e3d299732fa93c565bcbe22f992c565ac05e45ea53e89e99670408ba21179495511d39a9509445613d3ee38f93bd511d39a80895b66139ede1479445613c1b20668c628019c0e5c0a0295e6cbe24ef55b756d979a61355b72f98be256d54475119fd9391ce464e0596390f884e3044c272a88c25365cbd636556d78fa938d351d6d686042f735182f55f9dd4215e9f495f3cbe62fa97e55cace1e1c1562f3078c1a58b55fb1b986ea5ca4ddf3078c1a57e4c2b35d8d7a5f348b730a88b60568ddd657cbe25f842eb0ba83c118ecd268e6a0ca18e4f6f7969fca1259dd5277cd527b347a323487a1174d1ba17448bb22e8b7a2774caf2bf82a1277cc1a32b8fea3db8f122774fdb10b8fd9656cf0a8eb595790ea671205d46a205555b2b9955927ac9ea9ba55ef01a95ed654c096853540313494015eac13a3024d5f3848d5d48ec8d248e508726d908559ac27e9b652bf037a62126ac2824af491f26a891d33cc1de33c4dbb4008db9589d30605693cd361c71e1c8966930ccd8630c511b23f911952ee13a52e4c235898c225ea594f23fa62688c44171059529652c27e0a084e5651e22e300593f7fd9d3a0c99dd1649c03e0c445d328d85d163cc8da346549b05ca6112d8c99a2d894992e6cb0a2e64bfb2fea155614cbea2f99851635c9966354f0f350a2a508fcf0e08e825e08f4f0f3c381762658261639cb4645aa171635ce3237f58cf8be89968b358bb20f8856287589b0af846d610cab26104f8730f825e3e1586730b8185612df3276f85ea7dc58477758c7e77658432af8c49532cc2a22da45a503522327c94c93ffd2223ffa5bd3dce1b63ee49532348f7287a89b6039a0ed1dac76a254581f0c69d395fbc9d265050533498be235d8e0e41457db1428c1e1ba89d232a579b2fa8f49418d0623068c1e592575392888e95b5ca1228586a95accc6a7b34953142895159ac8aa09753bb0409b1d485c1f29545213610921259a8e1a5f6521359a8e064ee9216484984a692a6725d4979a3bc96d559ae7164ee50a742994ed594c3660d49a7553cc3266a354e728c89ba8d1887234054df53798663089669537cc1e59454a32aa952e3404cdb98b8cd93d0cf4248142bf02482bd527c32676f54976cf9d4e0d5a015524c6c6927548f6c6833e772548b515973d51ed4565ac54770978a568de5047411947a10a947551ed47a74e4d4b3308d49520c42a7834b6725b89722d9547b41184227395477795841e7b250ab93690aa96e9edd42ad0aa1089cf951ac71e1c8889a097545f86e945e51a842210f9ccd51adcee10c9cb5517e1ba9028442922544f0e8a1c1512c12210454474de93021b993f108fc16a08f472b231872a20c543f50f820e0849aa950fda3e0879c4945bd16e24d4b9f2d38b9d50ec376870543301786fd50bc05e49f542b9c1a55542bc44a5e846233508206188a3021388261429cb7a52f506f89e88e53aed2ae4aa900e4a74a3f45e81ed187ceba1e9410b2aca28d017c526042a62e017928642ba67251a405f28f861e017851e149814a4a592aa4a88a2e381a5221e98cee4a0a3124ab8d76307a44a6a24a3f042823a0908e9a11286331a8a2a21ab410b187805e147852613f810a1178631042d42a429810a4a1a6da28f8e1a51a4a3f5138e0651d8c1e549a17651a946e08e8e0651c906e650945a87e945d042c10a4a14633149851e017861e18c943228f810a50b8e1a50e542f52397ee50b543b50f86de5204a3f28f8e1a4a8543350c943a042928950ed48e386949518cc05e147852641587a6511823a042856250e947a18c9d161619f3550ed0561af9439511c05e14990564aa86be4a250577dc9d3241585ae16a9fd638d9c7550ed49e522863214f9d167dc9f3616d85ba84d950672250577dc9d3215e9f3d187c05e1c1410b08e82060989056187a249017c6fa042917a539862a14785265af805e343943a511947653c94de53d8cf6385a02e1af92ae3a694a1511c6e6511944a4a78e9a524544b5128cea33d946d512c7a62699441511d2aa3a6949d510cc1e5c5543b50a9442512944650e81de4034a3f9a49281017d17a149a18634389f22868a7229d97320528ba28cc88e6016805e11784662ca8a3d5fbc6e2512548f5fb86e61b7948d5fbd47a1ba94a1042d4e61be851e149943e19992a23a68f3e)) (q (ReplayFast.packedGroup 6 0xaec28284e9f39081c19270041bb0639bcd05bc00e05b9ed23169ed505bc00e3238c7680640270a79fe5003c00e06e80260be8ce21188b1a6cfa416805816e0c5833e0ae9de200aa31905bc00e00982fa05b8ce26cf881e219924e4919ff2805836a0e482062b99c727789f8e3cca29e2cd8fd10bec1ba003802605b9d4e17983160be9b3e44b9de20c9a30680542fb7538bba037832252582fa7788b46373a1168da45e700981ba003816e1799b3e1ea9e6a44b9de275384662e69c0e3cba0162cd8aee43881892e6c466134895614a83aa1c145e717981aa80147ab00981ba00384c68f245e7179802706e800e05ba022009a0161ea9d4e1178b9a59c9b3d2e6c7aa753845e2fc9de22e689a279a881e2149ff2540849a7038c4b134888e500a6965d982025184bf3133836a14a47ab2689e6a10b87aa6cf912e778832644b9de22cd89a279a842e2ec83da70384d202d97662238b9b320a0051eac81e57b8e928a79c727fc8c82214a005009c1ba003816e1ea9de22d1a022207924e75389a279a8bb210b8bf20c583226cfa6ae70380ae0438fc63ad80262e69ff1009c07a0094bf34939d4e2689e6a10b8b462fc9c0e2a18e82424829e6cf9ff20ec8b9b1f68b992fcc4d22fca00606a9b3e0ec942e14c4bf3134924e7538b4620788522239ff231291ce2a79869268c4c62f48b3d1eac1ba003816e1338382052852906ec16e80a87aa268800e1ea955606e49a3268a0152bbcaea207885a219a0067fc807a3e041bb80a81ba80587aa05b89a32168c6a80141bb75389a21eaa02a003816e207a28a77881ba97d885a219a0067fc85e26cf83b207645e32bf807a0c880aa1e594fe88341db14aa6ae13e41bb1ea89a217840273cea18a09a87162bf920600982a624381ba076a6e672149a31ea846600347ab80a800e1eaa02226898951eae02a808800e1ea924e62547ab6cfa02a8089d4e2fc9de2625a02a2ce832280887aa10b9e6a01a8af2106816e3af9c0e16684b63a78ce67fc88522bb4ce73cda0222bc826a2eb881e1c592063ea890e3398cb63d4a02d3afc00e1308ebe0eb85293afc4c21c1852d2fce022753a02a62587aa106a02210b9e6a048800e12f840e2ab8a9e88a47ab80aa0221ea98952cfc44a8e147ab1ea924e00347ab808a02a00387aa6cf89a32688aef317a005268c3b295a47ab7538af280a800e05b87aa79a89a2778a5f602a83222ce90e60b549a301a8af22078dce0e09c0e1b38eb63afa18a3ce8e4a0a98c5e33fa0062149ff2481872e33d8782998a02d1eacaf2003844a1ea9de20c894fa49f8e820eba1b67e386d27f647ab048800e112816e0e084be49f8406903834e7e385fa97f400f00399fd17bc41a3cb45e32f18fc1003c5e6003438f0e39485003c00e635448b02180be0dc80f511dc41a863400f003951266240b31f98ee9003dede65ba0227b7998a05b881e2149ff265a9d4e01ea0227b7843a67399d62da95c2778831a46d91ce3d08e82268a1b686f8c6280a848a79a846e11d927e8f080b20ed800e1789f8d122c8ae03799ce675963e703848a02ba66e02c82ce2cf87aa3d18f9617b9fd9179c85a05b45e32ec8aee3a08e923a5a1b686fa29e39282ce8f08fb21cd8bf217985e2044811628a8d7a3e947e318289991f0e6ca03f87c21f8a2ad67fdede65bc1b2801596b321a015659c36a86345db10685d9635e0228058c867b75897315a015613c09694357c71069001338cb1a1188ce15e6c41a59c577f0c994472a18e820a7518f106a4e53e0c7921cb4eeb2d183a63e045371068c090bedb3e75394960c88b0268c9de105bc2fa05b8eea5118c0a808918e5df853693d9edd5dfe62e99c9969511d77e51183ee11c866e1199e6a106a0223ec8eb6862a27a10681026cf845e75390922e89495511d44614a9ede1c2a4f5511d4465dfdede89e9799511c53289e99660174eeb0be816e5118f8e3ba9a3d598cd8a92654470be944659896d79648711598d4467b7816e0be8eea14292ed511c16e0be8eea28e9662511816e0be96623ba917a5b542070e5839a08156633ba8526302996e808544797581866139c0d420cd8a37ea2fa220897229a4eeb420a3510bed44605b8e9a05b94467108eea0be823605d83ee83f86310bed6625f7973a58c82fa142a0065df980a30795264168ff665098055dfe1065c098cd598dc426928706625870902ccb4202c82d5588c88e8cd54475119399584c51652a54471c29c42511851e4e654474e69c4258494467b75613149805e7f6961270395a294980e26cf56134c084a21129e6957ec41a0534cb31068535081e682805416f32ca7163ba8cb2081a00605b82fb23397dd081c20605d9769081d61205b822a0be820609996325c0a02a30798090bedfda0be95fa58c561305b961267f97dd584c16e5daa0d65c098d505bc16e3bac8ea80188ce6d8416f05b822a1e19a4a5849fda57e8ee9584c2fa7f64eeb58886e258442fb5f1977e1b79661) (ReplayFast.packedGroup 6 0x3860a268814d105e106105460b675816e148800e035814a8d6860a13494e23f4965e6d4460b148814f625a56a63394e1035c16e035845e024996605b80d6182845e024924e978814e046800e611965a9a28c7e187de5e1269c01182c0d6024816e117800e863830b1489081035c00e05b8b0a6758bca1f789a22d680d614983820dea35a88e90923b68312355810b69293e9035cbca2c287de05b80d623a8a5623c876e14a81422d6830a034804a8ef816e44b827e0038bce2d6830a03480428ef810a46e861e2e594a617e860a2258d1246581ee16247df05b80d623c99d62c2800e1f785260e09a328d69092281cc6631fa0191f7cbca05b80d623a8a5623c8b0a003852a04e9b665d48a062848b6291487de5964b6394194291f7c61e3e08b5264aa40e1f784920348b62182861244d91952f3cd428d88eae22587ca1f78ca12f2c16e03588ea23c876e6758b0a14784ce13297522fb901d035d9d62c2800e05b95566258c8a37383822f38b5a138a3be0c28d420358df62848bca5ef5b678ee9a4a9b0555714784be13295556d8e2be7de4bcf2d18c4e31191ba2f3a2c289354fb023a4c53b6de327e0842e7444b0b675800e05b8b0a23c8eda59694fa149a35a6d88c4a2688fd20819b3e12687e67978c7e7965b6323c84a668ce50e8e881f21c154fb68c852a9be844a6d8970253e5b63633805d3b6c8f223a876e14894e21478eda31289a2597c51e8d685220818fd2597a56a42498e731f8326750565f06395113b6cbee50198cd2c2d9d6003816e6258c8a2688b0a14983b268fa3592c2c00e6259b6205b89a214a81426eea5260038c8a2e8989685c8b0a2d184923b698e61db91ba1ff9b6625d89f228694624509731596d65e5965bbb0038c8a625a17246ea6de53e800e59793e96d9c7fe25c8df56d8c00e625816e26899d614784d2555d5568d65b5306782ad6cfd5120638fd168cc52a1129a3168fc2ae06a951168cc52a05094e253ea5261df59ff148a6ae1df94e1675d08200359cf3e9a16165bc5ae800596b2349131635d8d69bb9dbd635d8d60c8a2e274458d7699831e6bf58cf6338c5a7509dda0c89b31633ddde75183226cd4c8b3229ffa31f9ff5322cc8a325a009625d8967ff8c5a7fe589731c8c8a806555755582ad5b5ddd279584967f1542f12996312e3cb8e50b9f7e0c79d3d59cdd120c89dbd588dd4610b9e61567ca9a0c24f833e0a00e6ff84ba7f2552b54a9fe21e79b2554ac7921e59b2d53ed52a53e558f6ff83266e655570678fd1424d09280255377fd9d3a0d59b2954ad52a6eb84966ee552b12b84a276655136999b3210b9aad15fd4fe740857e70e54ff15e85aa71854fb6fc9dce1269e4d50bd42e2e342af0ab9ff9529d4a674f9a660d99d11529d4a60d383526cb54a77df83566bf44ab8039e5a12a9bfd525c18e0678009521de4e74c842e7f3542f0ce83267444f833e083566cd9a2a12e9b213e0dd466e684ba74c477f3e0877d490cdf29998409439e506490830d081c206776509374f842e7964f833e083260cf9a65407c9ee285a6d60534fd37008fc76e6842e6ee4f8374f9b2e0c89dd5129cf821299dde1259e613e0de4e7f4849e7734d033ce8a5a9418dfe25ca555328cd0e2ca4b8f7759ca20d49dbd129c4b21299d99105df3a37e42af795842e74e4207728842e766416f081800e0ab816d0c6c3226b442af1c29ed20c68ffa31f9ece47d82ae3f18b0e0dd8c3276996323e0834b78184967b042af7b48c7e7b38b463fe91f63229eca0c6952a73796220ab8c3e1368c3276988ee1f98b8e6b4832252a42af54a8ffa0ab9836633814a682431b09e828254a42af54a8bd210542930a4831a0cc9d3d0a4dca20d29dd5081c00e081814a0ab4207081816e00382924248292439952a1c28c8e3288fd27fe8b46340849295a84da407a01e0cb94a5439c2921c29611438cc3e41ba6cd0a4cfd22d182922c383a22e4a27a1c490836008e1660142932d1952a0a08bd21c282923408c3e4958b8e239a6cd340ca3a54a8bd22d1a14a10582363628a5a420959e8be42933238ca27fe88ea1428c3e563420705b800e0a4820634090933f48fc72c3a171340d52a2f484da3408a3a3f48b462e8a5d63104d0332394e2750831a776420708182af144a359081c292340846e0ab82063f48b4689e8b91081cc8e3288fd27fe95125c082066cc4d031378c8e1d6429331391ba0428292024a2623f1a4aa28ea5d65b58d0232392b2807429354a82922d18fd33238c9a8024fc7142a4193e9ca5e9ae4f975be82613e0c45260d42675be8265395d4ea3954f538d489ba3434f47024814a8634f3b25f8a0a37c42fb89580f504ac12a0be4eeb89e81013afc0920044ce786f83e1338c1a654d4bf310ea0091f0c0be01f87c12e6cb9a699836274f4b9b0d283466cb432f0cb83460c69a912bbc7822394ae706c9ff91c0c3861c047ab1e0a2fd1d6c19a70045e729186a5118c7821d642fb135a601))))) (q (ReplayFast.packedGroup 5 0x13280ca03585262f2951a0c4a5060468549105d52a2d3430b1c29081065c196076a4521c041970c281da06584163408bc9105c1960c280d6105846614a44178c18c8a538419706581da06e83820c280d65968bca4208526941a106302841612a885a31c419707681ba0e0830a0358bba2d694d6311965a42085263028e568458c7e0658c967959bfa1289fc5065dbfe6cb81967fd430b42081da1c084ce361827e148830a02f90e62f2430b1c0852214781da1338bce0358c0a491885a538830a54d47032f381da03587021c2924652aa3822e6460718187e11c0d082076870206e4c8b4918b992f3cbce03583ba0764bcf42081da0e08bcd31fc85a23c4c730c28c667ff406f01b9559076c1da420456318f9739076c0d607685621c289a2119a5023cb885a5968f6e32596d530ede52713891279945632f280d60768c3e30e85621c28522134851e3cb8c725388c7e3224c73035870a147885a30245632ee827a2c69255072c1ca1584b4f7fd9b2a1e69fdd076c0d60768bca8418ef9129c122501432f11a811a8bd41db0358766076870a50b84ea076c1da129430b3258c7280341db0c294e2076831a01f80d69b282920c6992e961a56a2d3832e56c98da06899752d3c2962e887ea2d342fb02082f9076c0d611981da3f08aae0a541db076877d0cbdeca6079dd10a4c29276997767b3431b0c6832e7694c8b5639bad31fc19e64f441710592412e6cb9a7379ad20d59ecd2f3c38a1c443770dd87e6021a4ad06ed54633881b92d7c78223c4b5706a9ff92c2cb46223a1492bdc0ba40c47df2bda6ca2d3461f27d90f50c6c32e0c69cdd182e12e2d58dee31044172d79926101416f2d495b9053c9a210540d705b814e035814a182852a0e4800e1c19081182c16e00380d605390821488f45053c0d6052800e05b814e18284be268852a0e087dd182c16e00380d6052814e8d6813e182912e1529b3d182c00e035814a8d6816e05387de6258dce5709b3d152e6c26928549053c0d604f814a291800e05b814e18789a2904a146182823668b99be31699c5187c16e035814a053800e2f3a35a081852a5968b0a0ec90923228c7e312861d2c2cb0a8d64bcf003814e129c4a65964bcb2f2988638398812f2ce1238598892d8ccca85982552c2db3e3129a3d1f7ca061f7460b6708c5a672414f675816e148800e053860a26894e261198e61f7e00a316a00d182c16e00399d605399fe1488c8a59794e1053d9d605b8522) (ReplayFast.packedGroup 1 0x65c0e6530400f00380d742081da065830a13280d6138a3ba9418bc9035c1da065830a)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14317174956040),(3,67223612),(4,31321311876),(5,14315832778760),(6,2749611535194500650533),(8,31590016667),(9,2697482936376529801253),(23,25950509608),(27,22279225379337),(29,22280832846357),(44,16455282543241),(53,34418524732),(64,52514953),(65,2374719880105242485391),(66,58814072),(73,17209723298955),(74,22995090575),(75,4512023976665494671),(76,4511425704497862283),(77,27702433451),(83,9024746523022986),(88,3735817413582200452),(89,3735818307338051204),(90,3500961729889246852),(91,31319215781),(97,27694546063),(98,10351220562611727),(101,8950596987539465),(107,55397013),(110,23659614268),(111,32946117292),(114,25012299415),(115,34426681015),(116,12252775786643),(120,10351223251427879),(124,28504847017),(127,8672010660048550),(129,4257390820953446950),(142,81555),(143,17546997218948),(145,6838640511356036),(146,23395376774),(150,41759894),(151,105667),(152,41757838),(153,3500504126221522052),(156,10278584881795109),(157,10387643768006696),(164,8174891275679785),(165,31870799016),(166,10280715588489253),(167,20075359784997),(168,10280715587439108),(169,10280715588487684),(170,125675),(171,4258728101975980077),(172,44124717),(173,30646816933),(174,4529722125584520842),(175,61165733),(176,32140282028),(179,10347922430381574),(180,10351222040580135),(181,10351220965264902),(182,4403832719413408364),(183,10351222040579590),(184,4185791312452470920),(185,4185544952321740935),(186,4185791311645839495),(189,15898943250070),(190,28498274953),(191,1144975072032375490286724),(192,13238136807418933),(193,1087826157248697011297833),(195,15829951401606),(198,6203878968162345),(202,34560645833),(203,16314610818692),(210,6204139864350247),(214,4185826495331062281),(221,16039733447305),(227,16034633162377),(238,31870767271),(246,1913118077396995599),(247,10492234943715371),(248,5378642594998538279),(249,10492441101620746),(250,5372203513187933706),(253,2309344393912365157508),(257,12805221734026),(258,17273598859435),(259,16103756617354),(260,16105367230090),(261,8177094318133820),(275,31856088719),(277,62215845),(280,15695472822345),(285,22591899693),(287,20280716586030),(288,1967268544432590345),(290,43862665),(291,44110409),(292,32944540840),(297,27425592969),(301,20218434833935),(315,8385998717784711),(333,62232621),(336,14539545719369269),(337,6486164599762485),(339,64326293),(340,539329297475363698656260),(342,1107140187201357281563780),(344,15418980364857),(345,32529542323),(346,32528492178),(347,32529540754),(348,16655125669522),(351,6274108105978421),(354,16791486146613),(358,1025597568283200200196),(370,2843054472614098266644),(372,1201689731894826499412142),(374,61164077),(376,1025256141130255059465),(377,4006599298135447178),(379,32140284461),(385,4006810751190003367),(386,2319524362032626900122),(387,125671),(389,48328355),(390,6795940444041697372),(391,16245767637147),(392,17548210688159),(396,12875014419602),(398,1182883712692788157993),(418,64344744),(420,158751875405889236039834035226),(424,49112234),(425,4006951485453719178),(429,17548612031642),(435,20493313791503),(436,10351841726713381),(438,2237308051263606821),(444,31455797931),(451,6633810580958370345),(458,22829384112713),(459,11406618723912196),(460,11406619797654020),(461,11406619798702596),(467,7508381876430980),(468,15696548434117),(469,14595962014340),(470,16236883769393),(471,55407795),(472,64349421),(473,121509),(474,4510757211116079),(479,8174203805136937),(481,27829026458),(482,1182883750148394479657),(483,14663329332884),(488,3887010409666778010168),(489,44101672),(490,19229116489),(491,51207214),(493,219929),(495,4439755275993698454),(496,4006599574488698505),(501,16383207117454),(503,2153214836029421326980),(509,15970888681608),(511,1996074744839839223940),(512,1921456566119264700936),(517,4294759441364491396),(518,2375008709303050016922),(523,30244114476),(524,22829382801988),(525,17078459981),(526,14595416696841),(528,4439755827360402070),(535,16660370139796),(540,16042431721685),(541,17622442811593),(542,25952604724),(543,4620076147974144080),(549,8670639898832007),(550,16383207118022),(551,14321487285390),(552,16383207119502),(553,32529540757),(554,16383071587470),(557,2310319543990647855),(558,4512343262007856),(559,12956593108326960),(562,4088545416614408),(574,18423023689),(576,5552840766824147476),(581,11970670340647492),(582,64345812),(583,4512205958838325),(584,2310319747458951702),(585,11970670339852308),(589,16797136956100),(590,15147331848340),(591,16799419706004),(592,8600202433871508),(593,16797136160916),(594,8601358593589),(595,13238136269204009),(596,17077411401),(597,16449771231375),(598,6795092920142669832),(600,3746602165178009931815),(610,64845471),(616,62743211),(618,6837817086647940),(627,2310319824515919919),(628,3405734601147296029246),(630,9019454172198971),(631,4185541234463371824),(632,7642403933415576602),(634,211),(641,16386944717372),(655,17622424167556),(658,605617491527142007141914),(659,10281059184822788),(666,17622442815696),(667,30256771280),(668,34418833609),(669,34418833616),(670,4617678786312042543),(671,2355461254855378162308),(672,31869461163),(673,13689750181400079),(674,10348541979414031),(675,16867604394673),(676,26267918593134),(677,4620001234596689965),(694,108180),(697,16245742139441),(699,28105611337),(701,8670640303837831),(706,8425104664516239),(715,10386268703705604),(719,31453437099),(725,16245742139401),(727,30119663689),(728,32941106836),(729,16386434642598),(737,6777925770106137129),(739,8175441031493673),(742,8174890999904297),(743,2153160793249573589142),(744,61182120),(745,26887666793),(754,66699393),(758,27291900075),(763,16383070527115),(764,4259567977453869605),(766,4367838968524921506),(769,32123213479),(770,62232748),(771,8952115813512346),(772,59091664),(776,4582918007268367930),(777,63822508),(778,17479744419448),(779,4602202692574348450),(780,9024753373896354),(782,4402421075440597034),(786,32132915855),(787,34154060974),(788,32945591468),(809,1182883855498317189200),(811,10278585283660292),(812,25816289325),(814,10774465836771379),(815,25855734878775),(819,33199580821),(821,32812922551),(822,29578851999),(825,7017952859361398823),(828,4511930545908277),(830,4511425704496552090),(831,12815647305127461),(835,125652),(838,16383207119558),(847,17626477220583),(849,27292948651),(850,17487963212982),(851,64349417),(854,6904026559683809368),(855,2292093078384439344),(856,2365440418530687476269),(857,55650955),(859,4187377981426866377),(863,15421668127349),(869,17488499274923),(871,4620287241299982344),(874,42759220),(877,13378874294458428),(878,30254913701),(879,13378874288141869),(881,32935873173),(883,31319215759),(884,13449243308649582),(885,605581067329868977434672),(886,26268053304879),(887,14179599441460),(892,17626477227246),(893,34426713334),(894,34426713326),(895,34426711278),(896,34291182830),(907,17694116118711),(909,32932193941),(910,32936921749),(911,13378874284210235),(912,28642218644),(913,6888057052015427196),(914,208749),(915,23398997036),(916,8385581962780168),(920,217873),(921,8601641915861045),(922,28641167508),(923,31329723048),(924,12006060325873672),(925,20080732949013),(926,8950591349117492),(927,7470923440745004),(929,201509),(930,50419756),(934,49114783),(936,215893),(940,4263160532183048),(942,4583127874401488916),(943,61174437),(944,213885),(945,7472512983429749),(946,15898807721622),(947,2125489689980095513754),(948,17479207285367),(949,213813),(950,4257883677040603181),(951,33603544223),(952,211767),(953,15414402017845),(954,34418806921),(955,57767572),(956,8813154168373),(958,62223531),(959,204601),(960,211771),(961,16798207543956),(962,28495639157),(963,17548210687135),(964,211839),(965,204605),(966,16309915047562),(967,31871060013),(968,59061396),(969,204607),(970,208745),(973,201541),(974,34426707155),(975,48053914),(976,2960719208271909),(978,45152300),(979,1182540840989068910600),(980,67234529),(981,4620001647718856749),(982,44111497),(983,213837),(985,174925),(986,13412679838374474),(988,26745981390345),(989,43335317),(990,27694548623),(991,13765133521460),(993,8988677133917858),(995,34410421929),(996,8847524773337796),(997,6836922118378628),(998,7516303143849202714),(999,7444245549811274778),(1000,34426700447),(1001,1163698193149439382459524),(1002,7083676930625537058),(1003,215929),(1004,10492441102145579),(1005,16317849112744),(1006,20217631100425),(1007,8174891275718697),(1008,31871062700),(1009,3068227756445686286),(1010,7335878509758284834),(1011,8354801285421109),(1013,12530075127439),(1014,6579097431457682981),(1016,34288006815),(1017,16792291452981),(1021,217969),(1022,34150121601),(1023,4511171138065453),(1024,51730597),(1025,8812409389685402),(1026,34289608370),(1027,8744182524436),(1030,6838365632402564),(1034,6556823548657215),(1035,2356327461936969899682),(1036,4439367835568378503),(1037,605618015212231006646325),(1038,4439367835577029255),(1039,4620279818109614133),(1040,2310084218940549592243),(1041,7330466882428973),(1042,1182883750148397366328),(1043,15147331818117),(1044,8744182521421),(1045,6556959620233269),(1047,1182883749944928280141),(1048,8951426734153300),(1051,17622439926988),(1054,7330463907602441),(1055,4293630999095958058),(1056,58818689),(1057,14539473367370807),(1060,4259572526912403501),(1061,5590769656972200982),(1062,7473122464012341),(1063,44908171),(1065,13766476485160),(1066,9019316742717485),(1067,29711229613),(1071,17209450118810),(1075,10492441772709391),(1079,4601426640569988762),(1080,9024754858432687),(1082,4186670920545378345),(1083,32124526239),(1084,27832180383),(1086,2309849960703845282948),(1093,4510438269624323204),(1094,2272956472969282801801),(1096,1728055325344053929098),(1098,8390129538368048),(1099,32124522121),(1100,15420595675720),(1101,16792295131189),(1102,50397748),(1104,23395378831),(1106,26218151055),(1107,17209721459866),(1108,55932564),(1110,4256613390003505724),(1111,27425561140),(1112,32805857988),(1114,16454885153966),(1115,7755433906362533),(1116,17621231967432),(1117,8601229325293621),(1118,67224277),(1119,12875014419605),(1121,12956661290934313),(1123,31852922925),(1124,16797136145029),(1127,13449243308629559),(1128,6485621688262183),(1129,25949459073),(1130,2143142813759340562441),(1133,10281332988987908),(1134,34154072750),(1137,31730014915),(1139,2678969353654309),(1141,3176313734648058376),(1147,17209454072986),(1152,30659676804),(1153,22276404709925),(1155,13378667588909109),(1156,28507678796),(1157,28504841897),(1160,34425663201),(1162,2309720447592456206),(1164,32132910735),(1165,8812890987055),(1166,13251881105418313),(1167,31734471363),(1169,62214309),(1170,20081805642249),(1171,61170341),(1172,32931924617),(1176,34142510222),(1182,64875241),(1183,23129511976),(1196,55672949),(1198,3356740709502443052),(1199,4186670233060135433),(1200,24734928956),(1206,2292234984099442741),(1215,4511930544069173),(1236,34284602015),(1262,4618735559811035144),(1280,16452052925583),(1282,66940575),(1283,26267918594670),(1284,17624191783473),(1285,14663332742303),(1286,12668992315049),(1287,23381431069204),(1288,58029746),(1289,15143297181332),(1292,25952344616),(1294,31317905061),(1295,12667239600170),(1296,2292234987864354863),(1297,1244544569842616847),(1298,31455795371),(1299,31321315493),(1301,25813905977),(1302,13766475698740),(1303,16241463478317),(1304,66928278),(1306,62496963),(1309,33612203674),(1310,25813873204),(1311,7190141431224377),(1312,1810957439385584294437),(1313,8315216152000557),(1314,25817600057),(1315,2253823276285522374697),(1316,4257176889704340009),(1317,27963232271),(1318,15489719164551),(1319,3320497155124253221),(1320,15490524221603),(1321,8175440755718185),(1324,62236869),(1325,2253678104809418547208),(1326,300138674135202012910626620570),(1330,2292234982895410702),(1331,2310320030809103949),(1334,30255718093),(1335,17482441619567),(1337,16041893009608),(1338,9024747328854187),(1340,1700095637231528856072),(1342,104069),(1343,6272996782402085),(1344,3699591022661129),(1345,32932195507),(1346,9023170136834159),(1347,1804118820303951909),(1348,4257390679756397064),(1349,32945580204),(1350,62246572),(1351,5922332856618116),(1352,4406371918309929),(1353,26268053302831),(1355,125603),(1356,14183638325391),(1362,8744171510320),(1363,7226149638311044),(1364,8606197258825),(1370,4277625690750802074),(1371,8951012538252399),(1372,16309646347919),(1373,17281662946454),(1374,26222877745),(1378,2180467588098120782405),(1380,15490524221588),(1381,31602362568),(1382,31326310597),(1383,15760158183046),(1384,23395376773),(1385,32140284620),(1386,26080788117),(1387,8318034482592301),(1388,28362481289),(1389,30118336621),(1392,31327604361),(1393,59882181),(1399,16039733695110),(1401,62766766),(1403,20080191621641),(1404,12530330399278),(1405,31854776485),(1406,27416660013),(1408,15418175057971),(1412,30115188785),(1416,4293419473298552877),(1417,14179607572495),(1419,14182027689583),(1421,16452060024975),(1423,16452051345033),(1428,4257177645632221737),(1432,2355966820887724914330),(1434,12530342776479),(1435,25817575993),(1436,3320501209573380617),(1439,14592988473910),(1440,15401365563437),(1441,2273370874297187904661),(1442,6768197922744877),(1443,6768205737049151),(1445,59063956),(1447,16448965925035),(1450,25810504836),(1452,8174883871946800),(1454,48589876),(1455,55669430),(1460,62242513),(1462,29584632453),(1464,30117299817),(1466,3826309070866127924),(1469,16314218419850),(1470,6836922120737924),(1471,34418827469),(1472,16454074603663),(1473,34418826957),(1474,2051487103508289498246),(1475,17485003858112),(1477,2292234987870138424),(1481,49102483),(1482,34150122168),(1484,29583553682),(1487,25817575481),(1492,8389301825016974),(1497,27694538374),(1498,81550),(1501,6203733590430247),(1503,1893942594608318991),(1504,3212766662235806251),(1505,23932512403),(1508,4403828865601927213),(1509,10315903189158404),(1510,23799861805),(1512,58029738),(1514,62232715),(1515,16659698002580),(1516,64346803),(1517,2365368574519478876717),(1518,10281059185872421),(1521,51726893),(1523,27430804013),(1524,32528492171),(1526,1182883608516483116591),(1529,4257672150975017525),(1531,310085905415750858023664688),(1542,27702431825),(1549,32123738283),(1552,32677665966),(1554,6486178827104311),(1555,27432149675),(1556,27411929645),(1558,8174891812573229),(1561,1206439822641313962605711),(1562,31333140553),(1563,4185825804378198565),(1564,4185825808144715817),(1565,16447756654218),(1566,1182883750152165175352),(1567,8319482697179192),(1572,523249332865300922278940713),(1574,8319547118802088),(1581,31326309001),(1582,8811376986659482),(1583,9023990740877365),(1584,49102486),(1585,29979664045),(1589,6485353944873001),(1594,26267918594622),(1595,8178122433841193),(1596,16385488820934),(1597,15348110280749),(1599,32123213455),(1601,30254925972),(1604,67485376),(1606,16247773284397),(1608,9023447024861229),(1614,12530342776457),(1616,12956661827803696),(1617,4277449768890357914),(1618,23668278926),(1619,4277238524682803354),(1620,61186757),(1621,15490519745695),(1622,55655541),(1623,14044575887469),(1624,16799421016781),(1626,30118350929),(1627,4402837091334253093),(1628,14040012216877),(1634,17615844081724),(1640,32140282060),(1651,305071034699754559213655626884),(1665,8390129547567212),(1666,27430829165),(1668,14177451138575),(1677,45666839093),(1682,93855),(1683,16242531438700),(1691,14311925762056),(1696,2364142396675182580260),(1698,26267917808238),(1702,13238136269738552),(1703,25818391177),(1710,1921998196476869644842),(1725,6486178581737525),(1749,1182883712488643258900),(1751,2143575159334322085929),(1752,3753480243902445609),(1754,32805857940),(1769,4257390680574286350),(1777,33603542701),(1805,10488934797694479),(1810,13286660960873),(1815,9024755801114828),(1819,30254860821),(1830,14389802781321),(1858,12736898866825),(1899,4295746327951757392),(1904,6486037373407781),(1918,2180901626505864466473),(1931,16241731885115),(1976,8390129538333744),(1978,28495637045),(1998,17273598334602),(2005,34274631341),(2008,14177456166025),(2010,4619016622739333179),(2011,10351427123695119),(2030,4258728515105497133),(2077,62248164),(2084,1154438288970005233854572),(2092,26875029513),(2093,10280714513697284),(2094,32528492181),(2095,6849983639429609013),(2096,8989020060222626),(2097,31586339477),(2099,64344755),(2100,27690344070),(2101,81558),(2102,16386971770940),(2103,25855734900791),(2104,8530729332961332),(2106,8811239547181722),(2108,32944540872),(2110,8988470416315526),(2111,41756302),(2112,34418825929),(2113,34426707131),(2114,15489718391438),(2115,15489719176334),(2116,16385488818830),(2118,1216004116748851499054230),(2119,15967659050632),(2120,16383070510219),(2121,213845),(2122,13353362459780),(2123,8425243860378778),(2124,16929735398023),(2125,25012299413),(2126,8847113526539938),(2127,2347050046295766572186),(2129,17271987721866),(2132,16935246204054),(2135,217929),(2137,63530651),(2138,32943220915),(2139,12806297311397),(2141,196465),(2142,17486886589134),(2143,8177091625390640),(2144,27295045803),(2146,203557),(2148,16796194261652),(2149,2310120247737564354731),(2150,193393),(2153,10281885027553317),(2154,34418833624),(2156,201523),(2157,199463),(2159,199467),(2160,31317905573),(2161,2208537054542600690842),(2162,8670640300698771),(2163,59859621),(2164,30646815364),(2165,64313509),(2166,65631922),(2167,45174949),(2169,201515),(2171,64342195),(2174,59087561),(2175,195413),(2176,938299795181423119),(2177,16860746438821),(2178,20143009196076),(2179,10351839440555526),(2180,10281058111080964),(2181,32122948239),(2182,44110470),(2183,59093200),(2184,17486887373998),(2187,8354875116201114),(2188,4277449768890374298),(2189,49102478),(2190,53565575),(2191,51728549),(2192,30783661714),(2193,203559),(2196,15696548432516),(2197,55650951),(2198,128660),(2199,48053902),(2201,151333),(2202,14178802278025),(2203,31871062732),(2204,59853357),(2205,7048991621537800),(2206,67224265),(2209,27425592964),(2210,31870771879),(2212,28507736741),(2214,4403828864796645421),(2215,207685),(2218,58531465),(2220,10528656672188460),(2221,16383072373902),(2222,14321487261326),(2225,27432933513),(2226,28506663561),(2228,4006951489215751851),(2230,4511425704498387076),(2234,26267918594639),(2235,2365587074143080468541),(2236,31325254321),(2238,34426711227),(2239,26881102468),(2242,3510866666515115055684),(2243,59089097),(2245,27425578628),(2248,29046966420),(2249,10351839440555529),(2251,7226149638835332),(2252,28507738309),(2254,16383207118025),(2255,6777926045390630453),(2256,65923812),(2257,64344776),(2258,6768202503454263),(2259,7570559579949422684),(2260,67224280),(2261,11441799867419140),(2262,45154860),(2263,15829951401605),(2265,25855734900777),(2267,66942642),(2271,7614145052086405),(2274,4403828452479785005),(2275,9857678891559956),(2276,23376050819604),(2277,12956662094667823),(2279,6777926045398510136),(2280,55939717),(2281,3665026206672904),(2282,4512343271700023),(2285,32002907853),(2286,12530342776463),(2288,10492439491008010),(2289,2310249386641485844),(2290,62217387),(2291,6591733046523018),(2292,8951421601861652),(2293,31320526473),(2294,32931145365),(2296,15350261967935),(2297,17484859634295),(2299,16037454370953),(2300,31317904009),(2301,8949358694822519),(2302,11971013400369717),(2303,32928516740),(2304,32928516757),(2305,30256766665),(2308,25010198699),(2311,7259546762141224),(2312,7894102409771565),(2316,56732355),(2318,59091651),(2319,32808217284),(2320,8315624722817039),(2323,14044990863981),(2324,46485129),(2325,34290362002),(2328,3898583486015310984),(2330,26887659145),(2331,4402421487757457456),(2332,4258306301824622637),(2336,6556135953077380),(2337,2254762350482360162346),(2339,605636534121103834003544),(2341,7507624615810182),(2344,8389301556581518),(2345,4293948553828589226),(2348,13767695733380),(2349,17553723327163),(2350,16241464264867),(2351,13768355507209),(2352,4258587777631851652),(2354,16387099433670),(2355,8386754767575718),(2357,16383071558791),(2359,32946903764),(2362,1182847685961388684853),(2363,16311526185131),(2364,63822540),(2365,50419761),(2366,4601426637877237402),(2368,62232753),(2369,34426707127),(2370,32945580236),(2371,27426903684),(2372,4295746324730533944),(2373,31863169701),(2374,16237689075769),(2375,2180901626364667392041),(2376,34284602040),(2377,22586135172),(2378,64346828),(2379,4006950936773473429),(2380,25952345773),(2383,17620690885289),(2385,8811378329097365),(2386,34274628767),(2387,66942634),(2390,34156178102),(2391,34157218490),(2392,31854774933),(2393,16655125669531),(2394,31327604873),(2395,605581067328768385769513),(2396,61723304),(2397,4618735559811059768),(2399,23395376777),(2401,61165731),(2403,61179560),(2404,17622435721897),(2405,7755433897440902),(2407,1163753587530411975191178),(2408,595841836815570931299456132),(2409,55936663),(2410,8811378329097355),(2411,6633810580957598256),(2412,125661),(2413,31870799048),(2416,6838367111687812),(2417,15489718126728),(2418,2272956331817464852147),(2420,4510861654089348234),(2421,17622442811081),(2422,34288006839),(2423,4511425704498366509),(2424,53565093),(2425,33752981709),(2426,16798347274957),(2427,8812476094559374),(2428,8177439544283784),(2430,17548210687126),(2433,10278585284708868),(2434,34559869115),(2435,28509049029),(2437,8318177032639689),(2439,31869458595),(2443,95907),(2445,23129574037),(2446,3573301278731210887),(2447,10281334062729737),(2448,14252499100335),(2449,4620003841104210512),(2450,17553043578028),(2451,16934164587686),(2452,16383072345223),(2454,13766475403273),(2455,23396695183),(2460,15487969608863),(2461,34284612289),(2462,53565603),(2463,53577388),(2465,27694538377),(2469,17486880005263),(2470,28639315103),(2471,17553716243632),(2472,9022685866682424),(2473,30254931657),(2474,59091585),(2475,44113545),(2476,16386429344305),(2477,26330309598216),(2479,52499078),(2480,12185803234954),(2481,14388847512708),(2482,22588232324),(2483,67224272),(2489,28493292681),(2492,50688129),(2493,125525),(2495,13767022268972),(2499,30256771201)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29802,get4 s29802 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29802 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35e8619150c5424d685425af85c600ba67645e8e064df93fa3bc96b9171d3ea150d6be00b862a15085c699d917a38189b64d7933e4d896ba3498cee40d971628b8c16306934a8ed934d171d356150d6be290802e150a67645e8e0607d96ba1a285c64e089224ff45c75ae81f645e8e0699d89ba34a862a0c08cee40490163c48ed63b085c614f86be24885ca82f9f4e075820e28ba55a6bc8f2e4f245c730488ae34a862a4e1a2ea4dca6a6236936a1719c6e25645c783790163b08f5e171a3aa8c293c9171e30a4db454334a802e18a841a07d89b64fb937a422908e35e8e16199831621e8cee40d853e1afa33e27189d62728692404901642186de3b88f021508ed63b085f61a585c636d8b422ec89622bc8fc9240ca3a87ea27a90193c238688934f3954a4fe468b84d9425186c6be24745cf07589010b1c6be40f412f7b6868a7b3403f3699b8100bc03e0fb86a25e8851e98b802e0b18236095814a6f181c60508a0a45f85fe18085fa4b9973213980ce854403f00b82c618a812e3a682424d4a62e26298c225d898299c995628e85ce05282562a98ab600e8f762e5803e43590d243690c24318a2e2f883f504bc02e0b1814a173812e4aa8a3a08d8256075a4b618a92ae4a992824a58d263829032407929e4a6a6a62569291173ca3a08d814209586fa11286a2141c1c628f412f00b8a3a92d862a04b93fe14193f64c293e226d8d26304917a22b8e063078b7e461a19a35a450700b8a3a92d812e052823609581d64ff862a1c28e064fd93366d593c504bc02e28e823692d813a095814a29482c618a90ae186a62e1c289ea38185ce04b93064f093de03885062f8923626e994e6b893ce9a9810104bc62a26d8d2604b92f6145889104bc0e234989b618a85063478c1222b812e2f8a56d04bc12e4c84d1f4ca8d0e0be9eea6b945cf49881d628e8a524f9a49626e994e4fe8a3a29480e24f2930e17385062f88d1e40e9ae142bc02e28e823609581d692d82c618a890e1c28d0e0be8e0642b9032038995a4c185066b950af4fe89ce4ce50333498e0a8f143fb5bc971a58192365b9402f42b802e1479f56387870900bc2c64a8802e0fe8a4240c81ce4fa93f24fb8e0a355503300b8a423818d574fa93ee4f6932e273c0e21f043fb0b192a200b8d5627383fa1c249cf29086fa4c089ce4fc4d5700b8a462909032355870940cc62a38193ea4c093ee4d593be4f6850634a89a6224cb7e2f888ce375402f186802e18a93024fa932e4fc93ee26d812f33b944100be62e08d82c62968d8a8db8d42976802e51d85fe15585fa5cc814a3bb89ea967914e04ba496598810222480d900fc03e3ef98ee9b2903203d49cf27393554b9c3ee139811a5e898c6018951e2a9a23211b50af69286190fec23642b83fa45f50af42b8eed355c23636286ae0fec3fa2cf49cf34386ea141995a7bb461b0b186650fdcd2635d8e0a33a861a8e7403f64e989100bc05600f802e01383f50b1c2c607ca6aa07c82c626ea43298b852621e865608da6729a7915205281d645f845a0fb89ce4fe935a4fd93064f086ea1428d55273ca3218a91a64f5935e4b98cee35d89cd4f5c62a28c91a634989b64f58cee35d83024b690161ba8ec24bd8be228b8db14f5cd2618a930a4f1895a1ba88b64eca6a64f451a78fd85cf4f293fe4c3923625685cd0b1d1a60b14f6f91581e63db42c70b181f2425ca42630a5a633642c74fa865621e85264f5862a4fc93ee4d5a3e626d8d764b68cee07da33e61e86ea4048c164c08ee293383ee0b190961a853d74fa887a195862a4fb93567d5a36e26da33e07d8d2a4c0853a052901240893be3b88ff617c85f612cc4b212199413d1cf463858e124ff52634529261495d45a51b8b825b143f798b83f5490cbba3104ddb4c592e23769339465d576380512330792e543dc51614294353f8cc567c14f6f25c8d365eb4f4f44886312d3cfe22d3a54939ccf4e3db47c31928e710e1c3861f0408b022a6c5053c44a0534b0b1378b09439c59e53f509b082a63922ece1222e4fdb2bc8fd90c1c3160c14ca73838ca5413c13e5ea476b2348769407c15a532485f28c885d05ac176097816918ec6ea18e40d70359edd3f4ce060354f8378d821e6ac49137169efa2449f2130ccc323e0825d3e6ca4683aa1c523dc8f628a8f99292ca2e2924cbf4d78cbe4ec414f048814d0c4d21233a83113e0cc3e9414dc3370a1fe68d4f6f6048e0e6034f4f3858e126054f474fd8e0e4fe430b28a830939cc9b628a8e713cbd04e3908eaf39580f939cc1de68d8e7233c4e5702e80c28544def83580ba9af4d870398f4d355cbe27b94d1359b973d340d39e1929319338d6fa8354ca39109bd9322c6e64bb4c7f2a7959531cd62e55b47e31f893a52f3dea20699aed256c8d22de80e62569a992d3d8fe88d47e38d293411c0c8e297c45cf4eda4064f5454b3b585cd138d83e87e982912ac9b68fe431342696dd0c2ca2e48441db28ea0d625d8a6d) (ReplayFast.packedGroup 6 0xb283fa4d88d260c181d64c4864a25693450c1c02e0b2936235d8a3a3bba5320c143fb060802e07d82ca28ea1fa901a5324d883fa19295f259d923659e43fb35d89b622f8cee44898790c1c9b6186864e12c42cb00ba676386a27a072a53e1938b7e95d41f700ba6f2060830607d93520b2926649a988e99c97ca3bc97110b2c1820c1814a28e814207d822a09581d604e8d2a18f89b60b282222568d2a609982e4bf96c90b2ca3a08a82561479352901825e31382ca17c94de0fe45f345195a90fec02e142863a0179ebd0b2c25e49d95a907dc30614781824d4802e07d8e061a4a35245e81ca94f8eea25d82ca18d80e2098a3ba6a341f70608a3a0c1822a09581421479352052813a29481f60fe85f21ff85f630386ea44f95a91bacbe223386e91ffd822486921e59180e62348f961429526054a6b517cd26e49c95a90fec1f628e851e4d4814a270a4061e28a6e30a88ae0fe87fe28b8d322f8905e5e9964e1b8850a17c47ff052935214783fa5e78ef25b743fb615966648d986107dca3a08a82560758142052813a34a863e0fe822207d81d68f1895a5b0422390e8c1252881e608888e50feca3a08a82560758d2a18fa3c626d851e4d4814a00b8a52270a4061e28c4e0fe81f61ff8a3a147935208a814a00b8a524148be2248994e3779fb5248d0625929fb614284667af47ff097916656a43fb075a3c61ff8a2e08a8be2248994e0fe9fb640d8c21248d85e48d96551ffc25e48995a91bac6ea1428c1e34c97ed17dca3a08a825600b85f61bf478b28ea406097a62e99c430700b818229487fe1e293f61e2818228e8d2a18f8306386892232f93fe4ec90122568f120758eee391492334a802e28ea1fa90193fe4f193d2248a5324c249231ba88b51e2c02e0608a521e287ff381a6ce8d4a27a45e81ca94f8eea259897225d87be18d87b70388ba66c3478b060814a0c18e1a1ff878a4fe8d3200ba5324f093ae4c188d22f897d91e2c7fe060814a28e878a1ed8eee564830a248931e4c895524ca492334a8ef233c93751edc63e34a81d607d895a4c741f726d8d2a0c090261ed81f612c47ff0608306386814a28ea4061ff93fa34c8d764f094ce4f347ff060814a28ea4061e2802e94c87fe22fd3224b8901e4c947ff35d89b618f8d2a0c092da40486ea3c4919e4be478b34a81820c18e1a052878a4ce830240593ca4e18ec21af920d1e2c63e0608306386814a00b8a3a94c8eee07591a50c1c02e89e8306072461b00b86fe40a878a01741f707da38d17dc44a45f45f32748c1e22f45473fd88bd12cc02e50c43070c5863603893b9072c02e0178711060c18207284b2425853a290822a095a136050813a1478a5e23f802e518976a1bf89762648996017a4326738aba474913e46091ae14f830512cd3ea072c18212c853a050909604e851e29788fe00b94625da86fe25d89922658202149805e117846690c99ce59a80f6193a58654b861a94781ca1a58dae46244b312c853b00b972912cd35612c8e164fb44b34fb81f618f8d2a00b932e0c08cee40490223b88ff612c937a1af9f8a541854512ce36e7d5853a052930217c85f612c93bd147c02e94c418300b81825ca41cb5239fad060c02e1c1891e1128466117813a050814a01785261478a5a27a8d0e00ba54e1a5892208a976a518823a59a97329498976264899607280c627c8e02402a0fa060810630d87fe2e8a3324959b5e2ca986e233a0e251f9d1d248cd0e11786964cb491f00b86fd1b7cc827b3469744da1363f946933858e0e599461b59c9afd172dd7e7ec834e6df4543307a39685d8a91091cd8a09186ad12acd2633a8d5a63a42230588f9504bdaea0669a3900bc12e017802e69296be290814208a825604e89ea0528a5e8358f7625d8992265a432653a4ba3e9412f0c5802e692866500bc12e4fd812e15086561e9822228e812e150865600b84aa381917a86a8a7689e8eea3438e6e038937e656861912ac4aa4df85ca1af9331172d17a1be8656038851624081026b444ab4cc937e17193dd088d3ea04bc54219585ca28e812e0888e0645ea1aa29da27a3ba8e6e4aa8d0e0388f0a2e99b79088c54204b86564aa85ca088917a1bea676150812e26d865618a80e24ff8b7e1458d5e4f4a6a689d4223150812e19592aa172812e26d862a03893e24cd8f0a077894e405902684987b612a82224f1895e87e895a4ec412f385812d186db7a6ce86be495412f26d85ca150865600b862a186a67645e8c121be869204b92864ab8cee349971640d8c1a28b929a236929504bc8ae26d812e4ce8b7e1458d263578dd64c98be223693211a4d28a22b89b64e18b7e1458d263578dd64dc8be2236936d186c542195802e18686924a785c64a1469300b8542195861a35e85423438f0a8d990163b086924ca8a2a36c8be205293211a4c6561af812e1bea02d186d3764c589ce4a2412f2df851633b86be04b45cb4fb854200b86564de932e4a886be548814a4ef45c7)) (q (ReplayFast.packedGroup 6 0xa186a200b80ea09e827e7cf9e2a76d9d02125871a0a3912614890b1164c71e140802e03a86ba0a082861a8827a01680361a1905674c86fa164804a28f9c751c7c50200b80ea1ae828209e805a00d828678a9cbe15e859278c9c4e1be89da28f8fd11c6c27a0a19781140cdaa00b80ea2b182822aa82864628c02137cbe678b413b04e80e9097dbc603a40fb2a69169017c9f23e440575eda015012cfd27f6403b00e805690e91f500ec02e015803a2b08ab62a9804a90ca43a1e889be48280fa3008b925b880e66dc4057015805e47f4057015805f1eb802e2b08aa6300923e99f40570158ec647e4057015805e097878a47a425f1eb825e2b08aa628d923e2368c0200b970d017c7ae2b28aa6341825e2b0871e137805e48fa10e05d9352300a3ca14084669529eda7bb9e2219d91c1137c4de01587ae2b28aa63418ac247a8bfe00b8e1a913a0ad137c05638184de385921d137c76a1eb405720787c2015878a1ed40572a98ac22ff87ae097871a00e8722015a5c6237a10a35b946a13484de96383a693047c32a9881e2b08bfe1eb8aca341825e1c6878a1ed8be29718d6e55ea58e0ec9f211edd1fa47c955247847af47d87a24968d7e00b8aca2a98d060978ac22ad878a30091c6235a0911e8d25e00b8be603a478f3549f211e2c02e99f405f0978aca2b4871e2a998f28438f86017476b5c1825d1d3c7926d246931109cf918dc6363d59e2610c9f25140c7ae55e802e14080e9150c80e88b886d0f2c6620f244ab024a1d61d3a1910c0c22a1e1825e50540eb0c086921508f4a03a81d6507a1264058f8a8578cea20ba35a48e40eb0c080ea28e825608a92de0c08a3a095822a41a906608b8eee3d286921508cea1da882e1e0a35a039a6fe12a88ca25492ba4b192ca3938146526954d1a4d2d61e286920c091124438f4a08a8f3e99c9566561894a550478b0c0910e03a95ea8d695424b5822a3cf99565598ef2561476b0c089b220b45cf08e816a5da40eb3a2830228ea6764d48e1a92d92b61a4882e3d2a35a39f8d0e0b195861f0864a03aa6a2964927d0c0c3025609106442a35a3d2876a55895da26d953e2528cee8cf86924b490161e38ed6173476b69292d11b9e54e38743030c095e22d392d10c0d5da3498f4a54f95da8d68302405a12668d869242592d11b8c31e77545431a4882e150a6763a245430398b7a1e08f4a1b88c0a539854256f92de2f88dee6dc45433d2878252889ba90c88d22de8a328d68d76349854239394164ad92c633b864a28b8be21e8a34d1b8c9ba536825e2dea35a1b881d61b989521da911e4b7941639346e78d695ca54e8d2619289591b8cc1221499051a4d5ce3d286925758d7644090fe8d6882e57489ae4b3a672692957e55786e218f90491a4d5ce3a293524b3455b13f855a15d463b10f84267969e663549e3118dcf56108843e7a7461b2a5861a7628432735461b10a84427a746176fa9bfe3549c0917dcc56317a07917cd50a7caa09e327a085168c5a27bf9f123179f15168c5a23208c6a7c745a33f89f0115dddae31e8c92823455b31b8c9e81f453b31d8c8e82345274af9b5e2009a6d147c4326e444b313085290b2d43e69384324b04223904945d072d00245b41836bd90e6168857670c410b6bb8586698405f997914a619402f00b8182692810a9488f46017415b2e09831017c05e00b8182042a52294c8a3a69293f64ff930a349850a307814a4f1815a90193b296b8ff212c8fae2e19335056c182692805e042802e94ca52205293c64ff930a307850a4fd93d20618c4e056922a7129bdd017c02e060810a9489a4a3d1802e060810a692891e13f852601781ca4cc89021908ba204087b5072c182692810a00ba532948891e017814a49889b619381ca0888d262df8d6a40490163c48ec2376940e30792ea0b292f5088d3864ce93ca1af9521072c05e193802e9488a3a04ea5326928236050844a11986ae1a88d92155855a5cc91ba26e88720728b7e7ea9fa63078be24bd41cb4f28b7e07241f733b8221042c1f604281810fec2361ab4307050a5c10b2c6be38f41f707d802e9bc422319286be7e241f705281f623c802e1bf84b21498b7e2e881021939f9a6c380ea44c41f714e818200b9a4a2968d4218584b207d8d5626f813a90ca59d07dc02e06084b21858d422969a4a050813a3558a4239a82561c6a5a1072cbe27e941830608a3a07d81ca08a825608891b246b95a9088c18228e813a07d81ca052851e08a8256050822289e8e060b24223075935208883065d2a4be5d58eb25db43070c18d264039742484960e2de88d22f88c1e32943075d3975a55497710b2c18228e81f6072814a1479352901878a0b296165d5978a3b4975e5cb86e622d42cb26d93520b28d260c18a2e414967a93a97210c1c9b65c7960a59d86e619292d90b2d75a58692365d841cb00b818207d82ca381a27a45e81ca94f8eea2e8935a385864e2dfa4be6c342cb07d935a07d935e06081f6) (ReplayFast.packedGroup 6 0x7e54ff36c484326aa4edb3b68ff272e84427914ff310a84327484d971a78d953f5d3a21b09365368cda263e991610f9901368cda210d84426634da366f843a65d4d9f56b800266f842e640403f3678da200f9b89368cda236b9b85226cfd622646973fc9f01157ce661a5855e44d4ff761c88be3fd88f20cf83667274ff723c9872698833a694464319094793f8cff64008fe2696500310e843e6994ff76b89a7610d9b313fcc4427394fe31109ad13f5c96e88743eb0ec8531043cbb604383e93f3c11a03280611e8c972993464319087a12e7cb062e74fc37ad8c567af4faf0d09add3e9c92a3434f9703297093e2c35a3e283567364f9335086253e2c3620d6416b05a8a993e1c4c25da4f772f993ed3dcc04a1c84f5f07480613d5cbd21044f4f2c68f1d2b4cf4e2b49ee61089e6d2b4c43e2b44f4f7f39e4e1099ec13d2dee676c849678647132f4840d168cb1a0b0457700b836e1c4455b168855a32185753cbd7c621b4f1b3f499d13c2c85a9b34b832749695106c41a2e04acb10694491e2c41a2b242c310682c1140c41a14044b3106878912ac41a12a430710684b103ac30603a41cb10681c900bc02e03a4f03106a3153b8c41a3d34b4f1068b4d3b5c41a5464ed3106a239129c41a1294d471068d453b3c41a56d4c271068c25179c41a17942bb10682b936ec41a36e4a932a480e93b1c41a6514e9b1068f193a2d89a03a4e7f106944d39ac41a8754e4f1069439391c41a8654e3f1068fc1383c41a90441bf10681bd377c41a3f34ddb106a4f536dc41a55a4dab106a635369c41a54c4d93106957135fc41a43e4cfb1068cf9255c41a2554d77106951535bc41a7ce440b10684092f6c41a2f64d6b106a679357c41a8ff4c531068c51356c41a8f34d57106a64934cc41a93b4d1f106a285345c41a93e4d07106a481339c41a8fc4ce3106a3ed336c41a8704cbf1069835329c41a5a74c8b106987531dc41a63f4c3b106915d30cc41a57d4c2f106a40130ac41a8b14c231068fd5301c41a3014c0f106a181302c41a8814c03106a1452fdcbf603a4bfb106a0c511ac46a03a4bf3106a1d1114c45203a445f11780e9119c46603a445b11680e9050c14203a444711180e9112c44a03a43f30fc80e90adc41a0ad452b1068529101c41a101452f106852d104c41a104440f106840d1a9c41a1a9451b14680e90fbc3ee03a4b8701f808e6cc820e71f441f0008b86108841e6404b8765d842a63e453f216880d121e46e30e84264569fe50dbc3920e8839e0db841a07c887a195900285b890e2e184861068a4207289be12aa0c6958a40236e853d152e33e33b854a405453f10690025808bf214f97c233b944a5e44bf35de974633ba0126ce879a7fb44877a99f3e7d09af276d9f4601b84863dc8f312e1c1f221e827a1ae86c600e93812e0c08e09390068b64b43038a6592b5df82354a0092b4c43278249df2778ad27c449df108843e7a1478f1e38ad610c97922779ead2b5de227808d527854ad310c9e152b3e1b63394acb7169c7e03a84368779c3d2b0cfd28084abb094a5452addffa74e843a7b2403b00ea6990c1c03a0c1416700e8165058c03a0584aa700e902d0aec03a0ae4a9b00e8f95099c03a0994a9700e94b92a4c03a2fe4a7f00ea67129ec03a5be49ab00e89a928cc03a29f49db00e9115275c03a33649d300e95a9273c03a92549cb00e9019271c03a8cb49b300e8c2d26bc03a3b3498b00ea0c1257c03a84a495300ea139253c03a2b5406300e8061252c64e0fd415b2df8159248c6c61b09451247c422921478f7c4878e7ae49036959c960cd9cb923cc44223c9b120c79aa123cc34e0c89dc51d7c42a1d748cb2329d7610a9e85232c44210c9cc922fc8be0d4949d22fdca20ce9d111b8df7e1b89d3d22de07277c833a7e7424700e824521cc02e30245cb17288720d483566c748736a09d2d20bd776728480f2039d3e2fc9ecd203c80e10d84427c4480f75d843e73a480300ba1dd1ffdd4a761843e73d422300b822203a47c316e9fc11edc7b665b9d391edc59e1699d6d1ebcc8a4e947a351594ad1dad1ce81b475f0d39abd1c8c13e05187191c7cafe01e83521e49796293471b00e8ce11adc75e41045d74de86ba4cb45930d39ac115fcbe665c450330c94e911bc8c223398390bfd78605a414b0a0828608d86b5014c14a03a404b01291562b3827a00d8aaa0a1804641c96aa3cf86620144183060857d016c46e51780e9012cace09e805a00d8aaa0a1850201282fe45e8a3e34585890bfc76a1408ace09e8aaa0a186fa014cd0a44d404b00b80ea14082820a186a21e88ac609e8aaa1da804a1c78592740842e3009e2d012c03a0a082861a88ace2b1827a0168036014827e2aa871a1c8912601286fa41582fe46685d6612404b3f4828209f8a7a01247a31b186ba476478b2aaa61d1dac02e03a8ac60a0827a2aa8c0251747230a082861a8802e03a827a00d804614890b20a380f60389a651c6c282))) (q (q (ReplayFast.packedGroup 6 0x19b80ae0879a5102bc33669a9a7a68785de2ce80ae11f82dd056c1fe05685220b687a5080d4be53494ee22e94f5056c1fe131816e14886fa00b8202419a0da14988b612984422f9a1fa0569d65080c02e05b86fa14881fe29885923fd84c20a0820277e807e2f981220b68a9a4fd45932e8a57287e903208d86f10d3ddfa1b8844274742030a08b6a3fd8122129807e87e8a9a2e941ff00b82ae08086fa00b8eda05b85220d387a607fa1fa2e8840a2de90ba30e420300b82ae05b85221be8202164864e0d3ceda0d381021f9840a22f833a41246174109485147dba63f18442147459300b85229ab85920d3c34e3b645934a890ca1c842031be802e3b6816e14888ea080a6ae05d92a20d3d8d623c8892240833610c9cb1080c02e3b486fa3b6816e148976a4a8a21a08098d610c844224042af0ab834e10c8442731434f79f842a75a42030d3892210a859105bc61608084ca12f85221be802e1d7816e3b6a4525da92a24fb88e62f9834f544834e750416f1d7861608084be14886fa00b816e09f848a188809208f46234a893ee2398be61884923147818e224da5610c9a75147c51e6e9475f1858e1d193d76a4a8461708084be09f852200b861687e8ba220d8c3a10246238029b320d99f81185c2021be8e1a91484be148802e1858ba220d8eda1c3840a1e99852594461700b84ca5da84ce14884fe84482b20c3c70e4f088924fd420300b853600b8ed68a284ca2168522491830e1be802e080a45252992a23048d761e99496185430f13284ce12f827e14886fa00b86222488ed614d83ba87ea3b60408c3a193820231f875e038924669c42038978262080830d31fd2ae087a41e6dd4c3b1c88ba5248c02e2488bef4fb8b871b1932d248c4ca5da462312f85221be802e3868ed6239827e08f86228d748e74fba54e90848371488801193de427df842a4919d1d0b6c6fa1c3a1fa3868a3600b82da8f28efa41a885a2128bc614884be3bb82363048a6e075810247b8cd2377a3d251698710b6c70e268a3b61be813e87e8e1a28d802e294883619385222cf86a62a78abe31f8d0a0b68be65379a023549a15193c8361c382821c8864e192928520dc70e0a087221be813e87e8a3600b8a5220d852212f8ba20408ff62e99fa62f992a920dc9a22cf86a631f99ae66c8c5666a470f00b81fe151870e1be85363b68d1e28e80960238b4a6418eee14888351c3c70645e854600b81f21c3878a232d0e214a470f45e81f2151802e14aa27a3068ba223284c61c348cb00ba6ce89e88e645e81f22e8a35225b854614a8c1a28e8bee57e808e0958a1622a83061c3c53600b861a1c384091e2cdfe4888df91c3ce122df92ad151c02e14d805a1298d1e0488a3a3f8809602390326418eee1048abe24686fe07ca1661628c3a083878907fc62a1bf802e28e81fe148862a35a8ed215182563bb895e025807e641870e20dc07e14d84be2b28abe95c891a3998ff62488c3a2e1470f14d82c9151c02e2328e1a306883628e81fe148853638184fe294808e94395fa367812635c85462df86461028ba22708a6e22b870e3fa8f126a29339151d2ae6a2905a4aa85464a54c1b5da96960238f0120dc02e35a8b8228e81fe148802e14d862a20d84a640c8d1e04884be08d824e02584126418abe95c891a3998ff64a1483728e81fe148802e14d88369018ba22accba6102483707f88ca1488e1a193929a30692ad07fc8ca386802e14d81fe28ea4063138ed25d9976a2d2857e6e98ab231194de12e930e4bd88364be4c477a5a01a10a9d812e4c64a40d4b4b383823640c4a7f0879b3107fc02e2328e1a29f8a3a566a34690f81fe3bb808e35995f92acd0427f341ff192959a90f853631f8b3e367852a0e083b218a8c3a8e28c462e48ab22d281fe18f967d311ca52957a5de2d6c08e0b24a7f2d6a62e00b853628e8a7e08d90321028b7a192931d2d6c02e2328e1a14a853618a8a523948ca63678a3a30a83c62d68c4684b824e0b24e5300b8e0e00b85361028d6a2de8b823b4824a30a821e5448e5259086c258748cb18a8705102c8ca424440736e802d04ccbda1028132101506b3b5a5b5419e30e2e8505f87e8535415c04e00c95f9414c4760ad8032890504b0d49cb210c9c95410d04210c842a7555043730844279b503f21e86fd34ccaa282e422300b8d32088503b5a09699248c92251c4f675ab901e4c64d5b272a1ca01845571558d593b8d726692822a00b89d65e8909e3b8413704d96f6016472b8e48f661ca50374b8901e57f5033095808e347502f3549fc940aced2886494b28a8949365c15a429436f0db802d140c28214045f731685f50fdca2a0fd4d47351802d334ccd2365502701ea6053f3c27e3f3432f024832d333c60233349af98b89ad408c286332894d3e6d5e63e647df0ed87dd407d696406c04a274501700090161088432663501765d842666f50130c99a9509dc2760b4500f6849309402da2a10c9a21400ddc67e99502) (ReplayFast.packedGroup 6 0x3fb8ec24fb8dbe4de447f00b84a214a84de29181462168d9e3e6824e01289c684c868a11f44df94095fa01f8b5912ece02263a1228ad88aa53e95f912bc02e0469142092a6c2312888a3b480c697e8e029328d3615c847d128d76a8358c4a2658e01125c9f228682564068a120c381ee06182763878de6125811a04fa4a1125cd8228689f2095808e00b95fa21688a600b847f4fb84de4de430f07b82761b942d304f806107bc0ae00b8e0e3b8802e04880ae30081862958bda383823645389a209d82d2450824a5688ed229181ee3bb42d397ba4a1061c02e02b82ca09d81da1be8186383a3ca3558a460b4418700b80ae061976a0b2827607686fa953830e3b6851e40396261858186147976a1758b922f984a2797430f00b818600b8c269538762399976a4cb42db0b682ad061c18636942db067851d0b4cda623a846e5da82ae15f8b4a129825269342cb387827707680ae386827600b82ca14a8a3a90182d23b4870e2d28c1a6148616092851e4c1818e12884ae6b0837e76842d3236a3b630485d10b2e5023b5a2228ed427738681da02b86fa381802e31382d2207a1fa061976a0b68bde8f28276216886641a899e26e8d760c3900e58982ca11f906228a8cea1258b7a4ed8c1e4bc44978129e8e92384a24c3447f11f9e8a10a9d7911fc6c63df42cb31382ca11f9f868098d52803447f12e906233aa0122de92f10c3cc4e0c3847e10a9c067029bf66ff9bea6fe94de4188cf61c7447f6ea9ba231a9b9d0c3dbca6f08c6a6ef41870618f7a1c842db0768e1a02b82d204fa1fa28e8c4e29484fe00b976a0c382da1a9962663898d211098d90c3c616147900e5898be631184ba4bc930e22e92f90b4c4fe00b8c1a0c342779408a362168a6d076c6fa00b81da20083961d982760b4834f3fc9afd0b4c02e02b81da20083961be876613882760da85260b49ac26ac9aae0d390363208c5612b80166b18c4a402434f1698e6a6b242d3138802e0e5836a1498b360c5847e6cc9b2217784960b480923a98efe0d3a27239a8aa26ce85b21609a466bc8c5622981c615a9b3628c91b911fc02e1498b3610c9b4e177849619d847e0b445276a89a9210c9a8509dc6fa20082761d9836a0e6802e149859208784322079dc67e484965f19001164c5261be81da20082761d984e20da802e0879f827dc9dbe12584827dd88523209f79149c02e1d981da1be880209d84e20da821e7919d961498c8278f452778d885278e848246884ae7928c4a6ed44e30e5839a00b83f6138821e79044e3138821e7df44e300b84320879fa50fddb726cb84326af434f00b86524b08d5230b9b390b2dfd640b9f7109dc766200836a0e5839a0c581da02b86fa00b82ca30b809a09d834e10c8f820fd8ff23c0818e6ed43f700b821e6b29abe6a185a63548f0217786526888ef686d8a890d3c34e7dc821e6c8434f09e834e76f9f7e6bf9e3212584825f19f750d3c21e6a49aae12589d22fa92f509dc34e09d830b29f9f8109dc02e0c282760879b810d3df920879b4d09dc02e0c2821e09d9ac21259aa10c2db123c0818e6fb427708785a66dc9aa235485de2cd82750a5d16207b42632508945076c0ae076802d084d8c24278a79076cb3e05dca9e89c416f22b846e1f5996902bc0ae22b816e05d81da08488c223388d2138421302b88ae05b817611b88c248b8721076c1da02b816e00b8be6084417705d87860988a168ae42135da8f8605d846e1c8828698b91ca12c9e2d076c16e02b88ae076416f02b88ae381816e3868c1208488ce234834e0a5830a87e93aa4ed894a4eb430b30492120c293ca4f08b7e2698cea923429705b80ae23488ce22b82968c398250d3c02e2f9857e0a5e1fa4ec4213148816e1e980ae234929287e88361c3416f148816e4a8420323394c505bc83605b802e4fb932e2f9949105cc77a05c889d05bc02e14d82020a5816e14886fa00ba64217b8e3e2f18bbe13e83fa89a8591080c16e1be802e2fb8b8d02bc0ae0808aaa00b852230c834e05b86fa14d872208493ee4a88b862e342130808aaa02b802e14d87222c4852230c834e2f7816e1be84fe3818e1a07fa5ea040821230e9871084d2ae1e98d2626d8ba637582123ae420319380ae00b8f1e2ef83fa05b82c213e853618884b21738c261488c320d38bde1be84fe21688669ab8526164800a1fd8e1a304a3b620e92ae35d87a608083f6399945a31f464f00b80ae191cbc63c7462300b80ae0518535164c4b214d87224a893ee4de86c2635434f02b8522056802d0a5c52200b8ed63ed41ff417802d056ced60a540af20d81fe130815a148976a02b92a10cdcd6e28740db25b897603642df08da60a28740af07f84c2131816e14884721be80ae0b788be1b8a56a6d842df1be8472148816e07f84c613080ae00b82de0cd84427e79dc695a832677e43377469d26748a56a315834d0b7c1fe130815a5da93ea191932d02bc02e6358ff623ca5721bc80ae698818e6e540af)) (q (ReplayFast.packedGroup 6 0x10c9ec9160c0ae16086fd174c78a174458302b80c6016809200b858208d836e11d458302b80c6016863200b80920958a42160463300b824e36a81f2195836e0798631108c4226b048b71b789de10f84323209e111b7c8b632486dd22ddff63219ec9225c1b27b4478f7b4a00a31ba01918ec78e1e2863a2478ad5174d7921749f211e2d79210f84227a645d310c9e21031c8723dc85d21d980c5174c78a3be85d28db8e1e02b8efa174887221a86fe216a1da979a36e0a0808e08481d62f1a3ca219802e90fa30e29b8e3e5af81f204087a236488961438c3a5259bd5225c1f23ae87a503ec0fa2a78a463bb8ac903ec09200b80fa2c8a192160478b21c886a3bb8ef917fd59e0ad45d31d9802322d81220088cca02b802e5ec991a368878a85988960718e368f68252023869e1bf85fe1a989da17487fe333877a5a148970088cca859a5b2095478b02b802e00888b65ec8da2646878a0a1814600b812217985ce29181c638da3da09380621a786fe17f85fa89598ba333865624a8c12225911a4a88b9e3ef48b70a180ae01680c61c88871008c286008887222d872203148b700b80221a688b621c8a465cc802e008869a21c8a46071825522dc02221c8a4600b88fe22f80c61a688b624d896a232cefa1a7900522fc8722918a5e08a9a4a212a52e24f48b721988711a6ca1a2808a0e27d869a39147ff8598256071973100ec7fe8a6402300b80ae016812222f802203688f200e8a463b3403b00b828622d803a3dd402300b80ae22f80221ff48bf00b80ae8a6805a048991a23280da23988f21ad8b4e22f48f33628d6d22dc02e646805a1ad88b63bb48e727c8a4641584a691585123808c7632848cb00b80ae8a68023368991a01682863348022290803a1ad869a33ea43e22fd32e3b993ed1adcc0e1ad8ac9008c0ae0168cd200b88b63878a3a0958eee0088ac922dcda264681c6023824e094a6e635f8fe2228c1aa07a489316f85c275047ff1ff844210e9ed90aac2aa2b248377b888363218c62811483720da041222c04a05a436761c83520d9486f27b8a465d448436c39dc2698483b0ea8cb120dcc6e81440db38680d9058c1622a6481708d8a462a547d70eb8cb11efce5a06d478b2918b611e1e36e345475f2728f9113dc9aa83f44e702d80be1398f5613d47072728625163cafa2bfa065161c586756858e741458716e85867d646fb1be9a6669f858e69746fb1be9afa16e9af11bec5861659b391bcd9de6798c56678469709e828201645d39748a1d16cc5d216c4437216853507acab61a5843e10d9d6900aca4200a81ea1b94167059a4d601846e79658255065c0e206546e305988151a2c0923c0465b5448892110842a6b046533c6991e1109a0d193dcaa1109df10cfc33e72546232628df1185c85261345d71759d9e0c89abd175c3560c99a85174c5d277983226d245d30d5901116cdd52729833e69a45a75888c45164cf3e19643670ce836669442cb02b852d053cfa20538a360b280da14b88da840878a1648a1a3628d823f580da133917a86a825625d85a62298f91169cd0e1988d124ac9f89164cdf625c9171137e00a5409fe50b2d6fe053e6ce1e280da14b8c3e41b40db948802e16480da137a52200b870e0b2814e01f80960238fe264181f2140e27a2d042cb948917a07c878a03688ca00b414f03684de00b8d1e01640db0b2a52203680fa8408a36137935200b814e45ea1aa29d81f239b8ab10b2c0da03e84de00b805a140a69d03ec0920b240db5bf88da2aaa10228d84de948935200b8a5a1c2814e1e2917a86a940203e81f2259897225d84ce1ef81020368ab245e81f200b809236a89c5164c406024858307c8475149cb42138c03e36583f5137cf0a21c44bb1b19689060c1826bd44af7b19ad27b3950276944a32f48bba016449707f870511fc0b6018430f2838af625742df23f94b240542db04e806106bc1ae2b642d33f4a02d0b2cbf200b427742a9046325985906fc002108997d061d18e3cb415b0d991d5031c0ae00b80c6056853621690463148bbe3b5818606f841e63d841a35d8e4283c985a076cc9e31a81d907fc0ae1bf415b02b815a1bf41db41f9ed610a9cf1056c02e03180ae21c815a65881fe07c906a076415b02b802e03198f6107887221690462128186056887a07c82de4fa893e175824e36d93ee6168cee3279ed9056c0ae00b80c6056985a07bd3ea2df92a1076cba6616418721a8535047c1460b440c701680af07680ae1be802e09d818607b811e0b280c65daa0d625d89920b682ae0c38f0265a807e8df430f835899208a8a462028d1a37990bd0b6e50212c8721031ca5603182da94084b2291880a05188a22278de625e877a10689c5031c52a295811a092a57e9b080c63b4877a0f18a462028d1a2d185ee37a8d9e210886d047c276387849600b80ae22b830e07b8186295827607686fa13f8e0612884ae12e8c162208dea30d847e047813e9408d9e2878a2215f8caa) (ReplayFast.packedGroup 6 0x32c87da00943e32d59b320229ffa30583e231e9ed10f8c10e13083e90e3c5568028b566cc808a7e09d4286d83e20e39dda1b49fcd0f8e1be86d808a3059e5e016810e37383b27768cb20f8455731a9ff914edd425f985aa0129c7e071841113ec44a79744b757b829e80299527f943870e19f81068c1a27fe408b022875a7b4408b7009d4266f99c20379b3201f808a1129e5e1b38eb6862a24613e9ffa14e84b677695c292c838680287d27e08aea7f9835201ea0b514ec3160df853912dc4b60c9a56a80244fb0379b32022844a7979c021b38c6a80283b23ada18a305810e01f9d4266f99c214c84fa2d4a3d692c87c61fa87da1819fe6124917640944fb30584f9022cc160379b320438cb202283b2836410f02b855280883b2281a009022c0de6cc9c02750826a3388cb220ea00a0c5837e7e08aea2cc9dda12d8e9e879855612990563b49e5e0228bb60439fe619b871601e8faa1668cb615b97e5155c3167009dda12d8e9e3cd9f82750881e2149fe601e872e481859a1e0890e16aa2ca71f40df0379c020639b31154c0ae3ba8ac1152ccb2151c0ae0658ac114fc7da8bc453b12d9dd9149cb06408450f0d883468028cda75045072818c9631388da7fe4503241841e0a08bc625344e375ca00610a9e8111dce2a3fe90a90e4c09211d85da13883925e69f7e0879b2d139c18e6ff44e317685127b342bb2c182ba40886a912ec02238c4297023824e094a1da47b81c60a5413327d8a0e08d813111fdd8e110a0a90d9c36611f44ab3e2884111fd87211f94f2698447f0d591a9104c07e046847d101c23a7d8433744a8c9a14e409b026a09e8258c627c6432b00b9399026d4127c98c563219f29004c09a00443037b296b27b542fb2aa8ac62ff86950adc8520258d1d0aac13a27386e50a2cbfa10342632c48645065c02200b819689e828e0be8512098971282c803e37b9331098c02e0a2a2721c3813e05180229b388da0a382fa8d4899e27aa27a28e819645e80da0128a520988e1218686a617393364c78be622e96ea82b42635c696ce5bc8e7a2f98e163614197098802e06586ba1b1802245e82aa1998d0e69280228d4897628e917a0a2802e4e08eee08d8cd6359973215589ae1ff8ec90aac2fa0c04263098802245e81f20aa8d0e44d42ab008917a07c8a3a1ff8cca0c04197008917a0a2802e89c828e0aa82fa0c081f206582b50c0c02e0a2a27200891363f9808e14142fb0088f510adc02e1c385023ba8659065c02e18680da84081022e884e210285260658e0a36542ab0a3802e0a2a2720aa802245e804a2688d0e0be8aca2cf921612f84960ad8a36840a1aa2e896be2d98cd625342fb1258bd6008917a00b828e0a2a2720aa8a5207c852a10084be0ad8a3686a86b61e896bd0adc02e1c384a614098526cc42ab00887090a2c28a098c02e36e82620ac428b0a2828f21c802228d802e10d8a750a2c0220a3917a28e8d0e0a28b290a3d17a28e8a729838a750a2c02245e8a722e8826307c8495088e08281e8c867c3421312e96921b096b507fc1fe6d1a0321e6a03907fc1fe6d0879e80d41ff1e5874d03ec02238940f701e8a4d031cc0e0cd40676468da2179402300b80ae0318696160806607f812201f84a629180fa008991a3688d4617985ce03d810202f84e687e8eee4fb810287e92a20be8212985828e1b187e620b853d084c10287e932d07fc06603180ae07f839e01f8582048802e646802207c88fe1a584a629186a6084a36e1e184e6257421300b858201981fe129807e07c8656387a1fa3048eae26e88529569161072da069ac99863159995019c06616080c602b80fa048802e368991a0088696072808e34785e6094824e35187862878d6e363921627382e6353821290f8e1d084c8523048e1d072c06602b80fa00881ca40f818245481f1072c06602b80fa0088582072858a40f41cb0aa802d019c58203180ae03e812200b8fe200886960728222173806602380960a2858a00e82620ad8aca2eaa572084880e1e990a25198ae22de8b6e0698912337a4722fa85510add422275428b02b81ca16080fa00880c604882221a585ce023a25a02b81ca16080fa00880c604882221a5802e3b78aca0c08919088c02e0888c023b741cb0a2858203180ae03e812200b81ca35b8d8e8d08d0e2c1880e00b81ee217808e34787022e9428b07f866600b80fa03180ae160812200881ca23c8d6e3008a1a27c8fe21a5903205189ca3b289520a28852228428b2ca832a2e841cb03180fa16081ca4a880c603e80ae00b8fe2084858203e802e04880228768411084c50e128a572203835673b8c5673c41cb03680ae008802e87685462b2832a95c8ba620340fb07f828a16080ae031869600b80fa07c86560db97c608498c2026897609881ca30294210a2c1fe0a280fb00b8daa16080fa0ad428b07f862a0a2802e38181f221e865610197c639a84aa45881d626793ea4fb86c615293551bfd8ca10f98ad18cde12)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c10600b81ee015819607889a2125828e2918a4207c852a0c18f8605b857e820428f00b819604181ee0788056048992202b82823bb86a627484c24fb8be6820819e70b41ef06580ae0158282041802e21c82621918a461c88b163bb884a0a5869e62f932d015c2b20a380ae08d86ae3628bca04182b221c8a4600b80ae08d84963098eee1ab89fe2828db612c872201586a282e865607b42b3041802e18682b206580ad0ace62e5e8a54e3bb89d23d141e30bd81e20ac9d4d078c1e235842f703581e27c942bf6e7844270641070418801068c1a26f341070088f8e00b810605dc12205d840d041c2be1a8849619581050afc36e125410700b97c6302905207c8a42464894634c8bf102bc02e0a68fd202b81060089d4e42a80d63be82b310e8025041c02e02b81060ac40af02b802e003829b40e86c61ae97c1011e21a9ab80462a642870a184226b8428710c843e6a9424b2f98025026c33602641e310f8691068dbda10c9bb1062daba79e4107008857503fdff679e842a75940df204a5a9036c13e051816902cc85a01640871a688c901cc34a769406f0088e21009c06e7b4875a009a01a03680de01b888e5c088ee207878201c9d4201692322c2963e31d88521df808501cc026806a216036802680680de5c0806e2149232776811a7b49fce797847a223881e1a580721379b32101841101cc0da009a01a01b9ed202c8071037c06e7b4875a01b86962e080da009a01a223806e7b4811a7d88071036c0fe01bc026806806e00b80ae2b0a0229b380da89e808a700818e6cc855230a83b21488506802408b134a695021d1ce7f9408308b806101bc02680689a2797806e776826e13f808232c83160219c02067818e1269b32338807e20e839614ba00a7e09d422cd8aea7f3818a1778e9e3a98f261bb86f60f59e2e1a38dca0a185ce41d8faa34b808a3818caa85d8dd1022ce7280840870208026255a019020c06e776802680680826cc80867fe819e70080de8028b361179d422ba84d202280b6092976601f85320ea9f8214e97ba3a58f2a0419fe61ea9f828029ffa0679c0201f8b8a2b5a01e2c795c68bfa4066928561041c8ce1c740df13483e9022c31614c40871179d42009a01a2689e5e0219c0202281021f987d2802977e7f9408b75083160ea8a868809f823a0917616a829e71f9fe61f48dc5021c0b6134888e5d94083009a01a66f99c206a818e7fe9c02014970258d810689e406f009a01a44b9b3201b9232037406f009a01a44b8b566cc40270099ffa020806e06a9b31020ded22b980270099b3202181a67b440270218c1600980820e9878d020c08202d808630595de1e3408302181e20099ed20209dda0dd8089020dc027b49e5e2ed80820098b3a06883d9078c02611480260219ed2068cce6022cc6e80240870098086111808a6cc83961548cb1022c546009808602284c2037408b14b8445021de5e009808a009809201b9b320e6836a776849e0639c02046845e57e807620784dd01bc0260e5806d020c0820c5808a00940830c580267b480826cc8362143a00a1148e89020c0267b4808270083161228102776833280287e6068408300980826cc83160219ed2022c54a11740870c583620afa009020c0260c58086949406f1548cb21174027750808a009806e0209b3202d831666f99c2577a00a0c983520e19dd9020c3560d18322020406f01b81e202286967b481a66cc841208ea57d078c29a01b805a7b48696009808a7508c161359dda7f381a66cc841208e81e23a78e860a79fe6654878d078ded20699b322ce802e30581e27e0928e0ed878d0a6c08a01b805a7b48696009807202d8412129807e08ea0d2043c8d68bf40730699b3101bc06e01c9b320099d42043802e12d844a3a09e5e2b39dda14c837a0c2410f151852d01bdd4201c9b3201a8026022826a11c84ca1309dda7978b3a8c98bb60468e9e3a184b601d9fe61c58afe3ea82a232d804a151806e45d8cb27e083c65f985aa2c19c7e023a0ba38da16603dc9ca0bd89ad01bdd4211c80726cc808a1329dda8c98e9e3a1802613084b601d85463aa8f2a7978bb62ce806e8088c661f5a00901bdfe61c58f363a1806a09a8e0602b87d68028aea29384de1e6806e2898faa2e28d2233c407721480963c0407302280b6009807280283b2577407302280727e0853a305810e0099d4201d8cb20df9fce77686d2046807e57e8e9e2148e8603d9fe501ddd422ba808a01c9f8214e8c16043829a3a0807614c837e7768ace13e407713284c27768ace7974073305810e009808a7509d0a0ea883a71f807214c84ca1309dda7978ace95a8e82884a009009c08a3058b566cc802603f83aa01da0d903fc8967fe40777509d0a71f8072043883a66f99c214f9fe62bf807e91a87de1e0849280788928d58075009c08a7509f8200983420d4831e020ded28028dce77640277e0a51a0228b566cc80b67508c160208556802838e3a083e2016810e0ec80fe) (ReplayFast.packedGroup 6 0x2395fa21a824e3b1415305483190b2c43609ac21e0678072009865a169842e794832679a82ca077847215d83161c5802610b8af22eb826a132820602a84822cea20e1028e9e1c78e863ea8eda32d924a3539e650c9cc5a009421f75183260d0807269985760eb821e3b643430c9802631584090c9c326699433b10d84150c9c1aa10d9d390b3c66e22942b77de9f767e185e276f42333cca29e86d8e920b3862e0a8419f01c823214b88520ad84c2067831b06a818e6fe42b75f18232031c852031865a06a82ad08cd7c60258f0234780c619681df063851d04ac02683689a20ab8c82102410328289fe2868ec5031c86614d40771fe833501cc10210d81ba144812a03181de01c8e4e01d83420cd81020c9868901dc10201d81b9077d97606986fd031c51265e407304a8026031823206e81a6176812a1a2881e040807601c81dd031c12a0248102048a5e229180c608d8d7e23c870a01b9989077c51212b412b3f881a601681de06e812a6928c21077c1de3f880e60cd41df3f8831a0099cde2bc810201682b67b181221e0833a57e808e8e89c522fa806a1cb92128a78e9207782a10cec1020c9c8e20c9418727e818508cdad21099aad031c12208c80c50cbe5d60cd429311c852d083c20e0a4426f007845e02484360098be609e826e0cb813e2a6840d0cbc45e10d868e009426f007845e14b8472134832e01d80260e4820f3159b3677784827fa401f0ee833a114846a009857e6b49ece7699e062b7826e2cd8bb201c9ec23ee89623a7a1e68f08fb2007866e1a18fca7a98cb6229820e714457f0ee833a11a802632181a66cb43bb0ce81ba02485120cb8f0201d8026207835e12b8c7601c435f1e89ed6321a00d0d0dad21c69ecd0cec3c2011433326c88a90c7ce0218986e5080c2023248c5e7b542037b28c627ff419f6ca819e68a416b0ac901e16041031f18691011c046040805215d86f66b481aa7b288527b1832687e83362e8879a7b34103011816a08080261a3814204e869a08a8f3e040870206583420699afd05ac27e09ea5861df857d040c53208e8169011e21a02f831e0ee80461298b8d011c10201f8f5a011805687e902a88680be0c7a6ae0ee845e0d7833a12983310d7dece0669bfd0cec35e0ce9da50ccdf7e7ab833276f43bb0ee81011dce1fa304a461139c18e70142931399b2d080c2021f5829206e471b1e69ec50a4c7d6491a21a04080be0c782920eec7e61fa8f5a01f804688780550c7cf5a01f80460ac420308087d6491a6ae2e683ba0c642039ab820252c88660258b1648082b223f8a5e08aa231080c7d60468202216853605082fa1c682b1080c7d60c783361fd8b0208080521bd86937b281aa6b442030c783361fd82021fc87722e5420327082021a49ec91f5c576119431f0c787c706c81a66ca47af7dd9f7a1e49f7d1e9deca7b387927b1423308c809208d8d051e8cc623159ecd198c6622b4478f03ea03d105c7f610583351e2ca5227a8ab903bc0ee0cd476f01b91791d6c76e0cd474f27083351c8c8760cd44774078489008c02211d471f00887d5084c022084470f00890f5164c022164470b0088e711c0c022522464300886411bdc02237646ef00887ad1b9c0221f846bb0088d011adc02234446a70088c711a7c0224e9469b0089a091a4c022584468f00897cd19ac0226574667008970d198c0225a3465f0089139195c02238b46530089a9d18ac02225545e700892b1177c022644458b008a3e1160c02252a457f00890b515dc02232c4533008853114bc02214b456300896a1155c0224e3455300897e1152c0225f7454700891e514fc0225a9453b008939114ac0225cd452300897fd143c0225fc450700897f513ec0225fa44f700897f9137c02260344db008978d12dc02246f44a70088669127c0225ab449b0089639125c02258a44930089631122c0224e7447b0089341111c0224e5443b0089365108c0224bb440f00893a1101c0224c643ff00898110fac02260043e300898090f6c0225ce43cb00880ba03483c90f5e646822413328081310e9d7c601642ab29082a90e3c0223d9438717680590ddc7f60cd436f87e83350d8c80a8ce83350c8c0220c8435704e87190d4c1421c6434b00886610d0c0221989ead04dc13a04d424b014885a09243370cd80220d093890d1c6c2009434300891de2e0433700897d50b6c1420b643270088e32003432328d970d0c7deca6b487967b1430b52d9ad10c1c23695942f713d81690b4dc8617082d107cc1f207b42b3008928d0a5c95e3d7428f136805907cc5ba16d9c9107bdd9275385be7114197008865d041ca5a3ce8df288b898902bc0224204057008939900bd806008c022015802e06580ae04181ee0ff870a322a1062f241ef041819602b805600b8bca8bea106073a36e34d97d21c44107065810600b81ee194810600b81ee015819607889a202b82820a381f23bb89d24fb8be62e1802507cc056125802e290886e07c8305)) (q (ReplayFast.packedGroup 6 0x10f8051169dace6c28c926c485ee1679a62169881e219851623491ce6c145a76b39b0a32495a66c4459f17b8469165db0a6c685966c49afe4939a6216e84422339b1a1659b126bf8dae69889a26aa8cfe3f78fda8628472869831614c459717b8465164c4ba17c458f2c58f1d162c50a40d86be12645870c09ff631b9ffd106c8d2106457f16787c109bc26e0dd44170d286b661f418b062841515ec05223481e914fdc1e7058c567064203080802507fcf6a36c419f0fb8439062c37606788d21578189077c4061af840d06ac1aa07f81dd053c14e1c2426f234826d13ec4fa1b1853d01dc0ae01d88d22d7826d159c66603e455f19d851f95384390c8c32203e44971428495140ca3a1d38a6d136e5da10e44b71a8843b136843a12d8b8113cc3061c844ef1d3830629b44eb3508a5a35644ab20284a9139c21201a44cb014846112be62e2e044ab1d6889d04ac12a0bf40673a680650c3ca020c342bf0af9bf90f2c20a0f2410b0429afd11fc47e80a40870218459128cbde22d44831939dd111bc24216441872798185040c9f204041e302b81e10a1c28601a40df29180dd06fc1be66d424798b824509ac09609a40372ba858d00ac03600a442f1e08751109c7821d543371fb8335106c7f20cd44131d18335102c8d60cd43f71f383350fcc7d20cd43e31ce83350eec7ba0cd43931ec833503cc0f20cd435f1d083350d6c73e0cd43431d283350cec7da0cd432b1f283350c9c9be0cd431b1dd833509bc26e6db430723883350bfc6de00942f39448fc23188c867ea42d3180a5c90b2c11a2b442b727780267b384267964297144a17d01cc7f60cd82960ad80726b642b71e4879e6b542971fd82960cd42a31e4879a00242977bf9ade1e59ef50a4d04661687921e99482738426f81e879a81741ff07f806909ac85289442338259b861e6a069077de7a81c84327fd41ab01a81aa0fd81de1e5843279d421f18c9fb9086c8de0cd41f31619fd674c85967cf41ef0fc8021074c11a1b9941a0ac418302b83e21368ef20f6416702b81ee07c82d102ac1a60639be1013ce0237e897226384ba1dca5b500cd8be0e340232ab8ac62af805a00c84a202a804e2ef84ee0b6890a2f080220748a920598a1e28e80560868aae2b18abe016803212880aa2ef84ee0b6890a2f080220748a9205981422ae85660bf416f708819a7c341672948a5a5b4858a8aa80ae05b878d02ac0322b18aae2af805a2a48a9e02a824e094821a059890a0608a5e88c416708c8ac62ab8abe01680322a4814204e8bc2128816611b88ea08742330168bc22ef878a02a421b12884f102ac0aa0868ac600c89f6050813a29e8259086c0aa28e80320ca4183010890a8348a5688c40ab2af8022095822a0c180220d28182101404f01f84ee257403301684a22b18032013807e13b904e018404f07484a202a40330168bbe2f08a9e2ab850263d8aba2b18042013803227195f9074c05a2ef83f9033c1a67c340232ab8a9e008823626b40232af8aae2a78ac62a981d20338a46014866600840cf12884f22b1805a14d80ea050813a2ef8bc21288abe03384ee56c84128aa895e2aea22e4538f3e0a58a3a937a4a6157932d033ca9e016853605081d22af8aae2b18aa62f084a2692821a0b686e2033821e606846e2708771087c05a2ef8bc200281a6660997e2ae9079086c042834889a8ce80ae03e833665a80e66db40ab08480a9074c05a1288ac610d96d205080ea13c84ea2af8ac62ef8bc20bc8fce257890a4538aba93781d217e855e0e3415b12a815a0d68fae69c420f02b84ba078420708d86b107fdaba10c958a81541df6dc879681841ab1e787926d684326ad419f07f8375046c6ee10e40f70d7802501cdef21e69efd01ac07201a819e493841615d836a0c5826d01ac07201a80f6133852d03dc11a03d415306a8659046c07201a89a217b865a18a81dd03dc19e105843606780720a4806a2688026196840a081848274d842e794406b01c80aa03d806a130852d03dc07202a84be14b406b01c819e01a84160a48436009819e083406b02a81220a0819e01c85760c583ae0e0806a6c99a666cd9afe6a4807a2bf852e1309a2a16685aa16b857a6919b3a6bc808e2c1a3da38d824e03d406b01c80aa067852e13084e614b84c201a818e6e6406b15d83160eb838214b8472130831a10d8026048811a8c98e9e3a1a63e06398da6379bea01a85ae15e808e7029be657e825238d883e8b4411b0639bad01ac06a6fd9bae6fa9b8e2bfa32616a8b2d02ac19e01c821e09a811a6cd9fea0548afe01a857614b85360c583ae0e08472207885a7e19dde7ff80aa1e582321cb4153067833a09a411b09a821e067811a0ce819e6c9807a2bf98b262b807215d85360c583ae0e0886a6bf9a9238f8bbe1069a4616a82a23a0a1b61b49b21046c26a087819e01c82ca105811a15d852e0eb838211c8536207821a0ad411b09a819e0b284162c0815206a99ba66d9bfa71e811a) (ReplayFast.packedGroup 6 0x2b88ea29582d2266865634e8d0a62f400f006811a0f883f200783f623a8a5684783c6104835e23f83920ca800e285822e093895e3f38f06034909a0bb899a3308332352400f006811a0f883f200783f623a8a5684783c604e8a4210488fe02a83920ca800e22180ca3f38a1e273817a07e978655d86123e5400f006811a0f883f200783f6847832a0e48a420aa82564268e3a1ad84ba003411b046805222b872615293da1038a262f888323d88ea204b8916085892504bc40e33d932d046c01a09a83422aa835502ac11a112801a0fd801e0fc811202a83c216040ab00683f204680ae13584ba02a411b04681121468581046c01e21481ee0168b162ff41171759a560cf9cc9044c31602b801a0fd83f200784ba12985c9028c60606540431298365003c0ae0039d2e15f838d006c01a0148b5d00ac5ba0e3401b0068b16213846210b89ba00a401b0068b1e02584c9006c01a0258052109401b01489ba6da809e1188aa20108aee079804a007861604e917a058801a953806d006c04a15b801a1468406399834a0de875e04681f1006c48e19084a60398019010c01e214809610989ba1188b1e6da917a093869604e89ce07988fe2a8995228e8aee058811220680a201082e61ae84a60bc40a312380be39580a20ef411321480961db8425010c40e0448042069870e1be82ea15a411340d850a010c0e601040cf16183023278c7a80340ab02a812d028cd420d2401f00784ba00780ce117846a014809a03d970202840f702b810a08840a300780ae033846a01480f604480a20429c9a82041133218c9281e9c2a72681926df40f700780ae11780520429f0e72680aa6ba40a302881926e18c9a6dc40a370b8c9a709401f033813a117846a014a2922c980a21188326480a23e09e801e72680ee0ee841629a84ea01b401f0148b2602884621408b2688f83160289202014a292118846a11780ce00784520c9827a0e4917a01b82aa0f2a1523db8dea3788d4208188361ad834a10e86722f3401f0bf80f6007923206e40cf2c980a201484620fd98b6140845e02b84ba04280ce005410b2338549022d9fa6678c7a68640430c29ae1006c01a05a845e001c01a05a80061129aa9001c0426c4808a6c58c5e6c28c566c380066c69afe36b9a6216e801a05a84fe62798a66549b064098e823a3843e86f8f1620a88221b386d606d868219f8e62278408b6c080066c69afe0109b1236b9a6216e8afa006816a02285320c586d9022c0066c69afe36b801a05a84c61349aaa68986768ac90cd010c01a1198169006c16a6bf801a698844210a9b126aa844e8f29a2610d9495006c01a0d3816a15d839a945843606c401b05a85760e69b0e1159b122688041001c16a6bf819a6c480066aa801a15d8442698839a2689b0e010cc566c5401b0019aaa1128169001c19a6c49afe0f481d2698801a2c780063ada18a39d9a4224c826a6c28c5e3209b166c3891a010400704280060228e8d001c1160669b120749a622bc9afe10c8e760a99a420018e3619b83e5022dafe0228112045c01a2c781d26989afe16da16a24c9a41044cf160669b126bf84321b2410b0669b120749a622bc9afe10c9aee042867a0f9800688282a5006c19a0749a626c49afe10c816a13f989e6299b06045882620a882209c9aee042867a4098e823a3a1be3c5801a0f986d604481563668f9e1ef42730669b126c181162099b0a0749a6201e9afe10ca0ce6c3838231583160f19b1646d92323a09a2686f90ce6c041176c1819a0749b1209c9a6201e8af26bf843205a84fe6299aee042867a409950e3a08e8e3a488d286f8f168a7801a0f986d61cd8112055811636688f639781b509ce0ce6c1819a0749b1209c83836c39a626bf843205a85323159b1613384d26a383665119a2509cc1d2698819a6c49afe10c83169bd8f41074c19a6c49afe10c845e05a419b05a8b12873819906cc866074419b2c4816a0668a826aa419b698816a6bf842a119416b6b3816a0669b1606c8c626c441b36b3816a0669b1606c9b0a14485161429afe654885a11a845a6c19a626aa82722ed8e8286fa26e0f7802216241b306c9acd074db0a6c39b061e4837505adace05a81d21448469074db0e6b38c866c4416b0f3815a05a408b19d9b01010dafe6989aaa10a8b460748382149849a010808a68984726c0867670d8eb686290266549b05126c596066443f6bf842a3a58e4a1199b1236b8cfd0e0daaa6bf9aee19e84b5074da626bf85ba04285266c6408b0109a266989aaa6bf842a06699526c185320c583825119a8d010c19a6bf940237384d22238b0a0228f0e95298426aa843a5d9867a01085726bb419b6b385a616a81d20669a262c295a601641d36b3850a1679b1216a81d21258be212641d36b39afe1679b1210f84526aa81d21579b01074c5a6024859e6c49ace1458c8e6c7827a2d198aa62880fa298819a689888e85ea13e6c085ce2af823685981d116ac5a66b39afe2169b12))) (q (q (ReplayFast.packedGroup 6 0xec022144800a219807201f886a12c8ed600e82760a498f6107904661681da011831a1d6924237981260209005011c00a00881ba12e403b0088512002886601c807e21a8c2612c8ed63d385a22c6818606b8542033819608a80b1002c06a00280521c7803a291802239f857a36881ea230804e0ce805e187a0ea13e8045013c00a014871e00e802239f804d01ac00a014871e00e80220e883b6013c57a01681ea01a88c2054403b01480d22c08a4600280221448ed603285ee12c8c2603580ae03e80de15d808a013803a06540df0eb83a242a40d70348b02291806e61a84f1034cb0203484ba0148ed607040d32c080d20b08051034cb020348ac681d40d33ce8a5a29180d22868db601440d32918b02034800a34f862261a8bf62e584f20eb804d034c0ba010813a04140177cb9ede36b9f25002c05200585760ec81b60024017005800a01480229b3804f144819a035403b259999a29a80ad005c04e00e805229184ba00588d213b4017032851200890466f48ce60638015013c5de00e805203284b20138022259897a0b781be56c8419013c03a2c0805204084b20b08a46002802236d80de08b822a0138d1a1de811d013c17e02d80b201a403b014800a008813e0e1815605d8201002c05200288d22308022144804e03281220348152009806a0809eae2f98ce60ce8c762d18bd2737861e12a96ee05e85ae00e4153008815231d81cb12a84f9054c0220d884f9034c04e23488c2008857626883b20d884fa01a404f013838615d839a0ec8151013cb0212c8ed60348159002c0220148512002998265f804e411821e09e8b0e3098ed6065404f014804e032cb02191404f014802200285da07a400b00885760e6800a013809e138400b008852e15d83b2002839a03284c238f818e0af404f15d83b20e680220ab8b023b585ee040804e0c841c328d986a13b41bb1d38335008c022014401b006843903ac0ea10e41b719b84e506cc24610e41a30818439060c66e060419b19b8299065c81610e41938b4843905ec2ba10e417719b821105ac46e10e41638768439056c3fa10e415719b8f55053c66e2b2414b3bb8439051d0f210e413b052843904de36e10e4133335843904be62e10e411b88d8439045c25e10e41138be8439043d7a210e40e319b8ef9036c1ce10e40d32548439032c40210e40bb3628439026c6aa10e404308d843900fe2ee8054023051803e216869600885ce01040672f9840d00fc02211c8576019827a06b836a5e6839a2148856216809e02880ba08d809a0958c2e00f85de03e8d8a62e403f01a881e1038be68bb803e81a950277f40bb01a843a02cc6c210340a308e80d9026c4ae103806608d8a5206b98ba3628306027885a214979a15d839a2f9806e08c40672168066027861a01ba54e10e809a3dc840d027ce0605380ad026cbe60d140670088f86010c40e0e386c6092402314b80220108092008c0b20488021010c17646380420a1806602b84ba18d40670398305010ca4604f885a008804228390160a28255010c85a04f8022339804202680660c184b9019c146216869623e80ba0308042019809e04f8a9a0088ce60268852291848e0e780a2095823604c843a0b286623508d5e103830e25185d21b08a6612193d9028c13e008828a04f802230b824e216809a20f8a4618e840e4fa8a6684685122f986a67c7409f102a65223e4067051810e9a1404304f80220108ce621687120ad8066223a685019c85a04f87121a581462a680660c188da2de851258981a1019c13e1c4885a4fb85122f98f4a10840430dc80be17f402301980b1001c74e001401b090994a099400f525853d001c0ae1644003007801a0ca83f20e483f6003830608680ca0088112298800204e8006010869601681ca04d80960fb82f60ac82e20b9895e0b6825620d81c284686e5010c0ca146800e000813a0ac969608e809e222400700080ca001851a43b82b1001c01e0328022028800e000801a0fd83f21a583c22e082b1000c022032801a0fd83f20078002001843a01080a3133828d010cfbe1df85b213186760454007000801a0c5802203283f60fc801e0fb805a1338041000c01e00683f60fc800216c800e044800229880ca001898225f89062828a0e096825e09588a60c7400700683f20fd800e00780020d983160328a520e4832a00183ee1a882d206540071df8fbe10e86761128115000c31600380220068a520fd83920fc832a007800207280a205640030c58022032801a0fd84be0018a0a28386f200086ae10e86760114007044806e007809609f800e044801a29483920fc832a00180d204e84e9001c31606587020388005044c01a003832a8d44023006800e0c18b16032801e11684660088bfd032c01a0038a3a032832a9c340eb08d90dd032c0ca407800d032c01a003821a0c180c9034c20a2668d4201b40cb10380ab108855648d8539003c112160811a00683e20d788fe0e4832a007800e0e3804a0d280ea) (ReplayFast.packedGroup 6 0x4c05200480b200986c60e34013014800e0058012019801d004c016014800e004801f009a0ae00a9d89004c00e004801600f801e81b9ff200a9d61007c00e004801600f805e0079d7e7648c9e0169d71007c00e004801600f801e017851601f803601e829e3a4a29e0208732243807609487fe00c408305088d201d88fa89580b6013816d01dc38e62f81668598f21007c012005800e007805f7b79f2e00a9cf9007c01e00fcb16000805e17c401f003826e01381a61799b89005c012003801611a803d005c00e014845e007876682b801632783d6016c04e1794053004800e2f78be600f8c86005845e00380122f7803e2f78c820f58be6000804e2f8805212980a60c5876a76440532f88b7a00e404f458a43e0338325004c00e0048bde2f98be2013801632483d60008ebe016851601480c206786be0b19d4e3d09ff1013c3ae0048be2003838e01386be05a80a1013e02e33d804e45e8021004c38e003801282ba02e0218bc62ef8075004c00e004807e0218b022f18bbe01d99da674876662f9d4e85985c20229c860b3810d01dc6be056401300985ba16f9d8a0049c8d012c00229b400f0038b062a38d0e0038b06183986a0c98a422e583a25b6807201681220e2a1ee49e80be1c18349003c4a6003854e3e9804a01c8d0e02080ae12e8076035865209b407703180ce1d6807649483aa03b81e20aa40830038d0e0d281e6093892e23f80720238a3e304806e020940a13681de0288025003c09601c8d0e290800e39a820e0328149003cd0e01c809612e80ae129800e03583aa09b8b1e87ba34203480e1003c0ce000800d038c0ae035844a7da81a1025ca5228e8d0e21788fe26e893a33181260258a6d037cb1201a88fe02240cb15d83aa06d40970008096032400700180e902ac00602a40d700180f5034c00604240cf0018b5d032c00657e40c700188e9030c0061254077001807502fc0060be40b30018535029c0060c440a30018699027c00619a4093001994d022c00688c4087001a26d020c006206407f001a4f101cc00694a406b001a509019c00694040630019c5d017c00666840530018561013c0064844047001855500ec00615440230018549006c006151400f0c9a321002cc1646540070148006006800e0db800a30984b215d803a03b80f20e583aa028811e27181e6071a4de44d932d002c00615d803a0e5800e006800a008809e0db80460ab84c612e887d011c00e001836e008857600e8396002812a02780ee03c88c2066804618681b203e4047001800e006802213081c900ec00e001801a00280220dd835a00e80461318646027836e12e887e11f85f631aa095011c03a003802200280c60dd403b008800e00297c60dd400f001801a15d800a00888d200e839601184c213184560034047001857600e8396002802201197c606a4047008800615d803a0e5809e002886621a826e062856500ec006234800a008803a67c9ff667d80fe759809e110a07a81c832202180e204d403b001801a234802200e82a201182ae027807e21a84b2138856608f804e10386c2147404f008801a00e82a200188d201182ae01785760df83aa1c984720c5800a74e9dd21eb807a0138cae3a0a1b67db9bf9017c07e1ea404f0088c261d887b5011c00615d8022006803a0a8837e0ea87262dd88d20c5800a13084c60119d3a7749bfa8369ffe1eb807a16682621ed4047001801a0a08576008803a0a8837e2dc88d211c8316027807e29180a223e840e02986c21b18042013807a32b8e8286d82d664d9df664c8046120404f006828202880221038be62919d6a642990e75c80470218786159403b234803a011800600684c600280227f7805e8364047234803a0138045017cbc6163404f00682822de80961738489011c006006803a12f84c211c85760c5802275799ea67b9c1280c9dea1109f6e8158e9e2f18262053808686ca05a7d785ba17a8cb900ec0220ab88667579e7210a9fdd006c52e001c51200e88d2008800607a80920878122002855a0558cbe31d801a0199f0100ec0220028006156803a02580460488cbe31d81560068066011802200280061568122055803a025804231d84aa3018846218869614499927c0998e76c9ee60648a1e2309eaa18285ea1c18529011c0060e9803b008800a00182fe144803a0ad821e1288c962309f26011875a13e403b0018022144800a01c807e017855a1a5812231d8156058803a01881c6271403b008800a01c80c206e804602b9f1a7c98c8205b4007144800a0088ed6219884a01c803a038a3ca01380c205c806a0cd804625c8006044924101ac022144800a219807201380be02d803a8f28472098845623482961e99f0a7399ef26f490ea76a85ba01e9f6e8998cad013c022144800a219807201f803a04884b201888fa00e8bc603888663b5800a008804e0cd804625c80060448c7612a8c41013c00a008890a00e80e22f1886a3b589861d6808604d8c4215984ee02b85f1)) (q (ReplayFast.packedGroup 4 0x103400b4078009007cbe21ca400b028840e1228406077800e07d807200940070048002007802e00a853a0288022005869e103800a1118a3a23f800600c81de00386ba6698a4900cca3a294822602481de009400b0048a2e20188b228e8cea02a800a35e81fd002c01202e81160018ffe260897e25e800900bc476000402b00480021d389ba007840e5548445008c01e1228e16103401f407800300480ae0004017007901e0079a4a004802e2f88dca1c280fa007802a005802100ac02e372870a00483da1ba8491008c012233814604680c604b815e82080b20d4401f0048dca1c2848a01b801e000c00200b401f0048a3a45ea1aa1038446554874d006c21a1404017060849d004c022011801a2e0400300384ba2f883ea23380020049fbd000c3ea0008013192838d000c0b2015822a29784ba7e880020048a42037804d004c3ea12e850e01a8cea7f0400f00484ba004834a01b940a101801600380b22f986c6009400f26e800e90f8a3a01240170048e060d2806e502800e1118a3a171804202e81321ff8099004c00e00480ae385865e005801e009870a0d2803a0368d4228b8d7a0188b1690f85e63708505007ce160274017004865e1af870a0368349) (ReplayFast.packedGroup 2 0x2c0060068012007901e001800a122840e02e804228e8a56231955211189ba4538092003802211e400f028840e00184da220800e1ae9f9d008c63e34a895a0758149007ce0645e80120018a3a381832e008848a1419696075801e137402328e8e060cb8e1603984f60048eb20759696))))) (ReplayFast.packedGroup 1 0x20048006005800a1a783fe5a581d60068b7a039a3a61db8521))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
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
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z578:=zu 11 0 [9,15,43] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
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
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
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
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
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
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3175:=zu 61 0 [57,53,45] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  intro h8 h12 h16 h56 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u16 (R u12 (R u8 (zu 15 0 [14,11,7] (by decide)) 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,31] (by decide)) 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 (zu 15 0 [11,7,47] (by decide)) 8) 12) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29802 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 56 0 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1083,(zp true [19,21,22] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1889,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u124 124),Z1889,Z1889⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(zp true [21,41] [32] 0 1 (by decide)),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1204 8),(zp true [21,22,28] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2971,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2971,Z2971⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1390,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1390,Z1390⟩,⟨bk109.2.1.1.1.2,(zp false [51,54] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3263 u95 95),(zp false [20,23,27] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z983,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u15 15) u48 48),Z983,Z983⟩,⟨(R (R Z1673 u94 94) u95 95),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3589,(zp false [23,39,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 61 3 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.2⟩,⟨Z1113,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1113,Z1113⟩,⟨Z1975,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z1975,Z1975⟩,⟨(R Z2834 u120 120),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1258,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1258,Z1258⟩,⟨Z2205,(zp false [20,23] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u12 Z1427 12),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,9,27] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3322,(zp false [20,27,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1000,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u15 15) u32 32),Z1000,Z1000⟩,⟨Z1771,(zp true [26,35,41] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,30,33] [] 0 0 (by decide)) u95 95),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3641,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u15 15),(zp false [39,53,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1152,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1152,Z1152⟩,⟨Z2025,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u124 124) u126 126),Z2025,Z2025⟩,⟨(R u56 Z2852 56),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1311,(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),Z1311,Z1311⟩,⟨bk107.1.2.2.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,19,22] [] 0 0 (by decide)) u15 15),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1475,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u90 90),Z1475,Z1475⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3488,(zp false [20,39,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1022,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u15 15) u126 126),Z1022,Z1022⟩,⟨Z1837,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1837,Z1837⟩,⟨(R u56 Z2647 56),(zp false [3,53,57] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3708,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1177,(zp true [19,35,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u56 (R u8 Z2059 8) 56),(zp false [3,39] [46] 0 1 (by decide)),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1327,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1327,Z1327⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3183,(zp false [18,27,51] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [14,21,35] [] 0 0 (by decide)) u15 15),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1528,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1528,Z1528⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3553,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3553,Z3553⟩⟩,⟨⟨Z1038,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u15 15) u124 124),Z1038,Z1038⟩,⟨Z1870,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1870,Z1870⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3769,(zp false [27,57,63] [] 0 0 (by decide)),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 59 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1093,(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),Z1093,Z1093⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u124 124),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [6,33,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u56 (R u8 Z1217 8) 56),(zp true [21,22,41] [] 0 0 (by decide)),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2175,(zp false [17,51] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(zp true [37,41] [16] 1 0 (by decide)),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1401,(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),Z1401,Z1401⟩,⟨bk109.1.2.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u56 Z3269 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z988,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u15 15) u90 90),Z988,Z988⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3601,(zp false [23,51,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 62 1 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.1.1⟩,⟨(R u70 Z1127 70),(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1982 70),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2838 u120 120),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z300,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z300,Z300⟩,⟨Z1279,(zp true [21,26,35] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3067,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),Z3067,Z3067⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [41,62] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1435 u32 32),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3337,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1004,(R (zp true [14,26,41] [] 0 0 (by decide)) u15 15),Z1004,Z1004⟩,⟨Z1778,(zp true [26,37,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3656,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [14,47] [32] 0 1 (by decide)) u15 15) u48 48),(zp false [51,53,57] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1156,(zp true [19,28,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2034,(zp false [3,17] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨(R u56 Z2856 56),(zp false [9,57,63] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1315,(R (zp true [21,31,35] [] 0 0 (by decide)) u32 32),Z1315,Z1315⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z898,(R (zp true [14,19,35] [] 0 0 (by decide)) u15 15),Z898,Z898⟩,⟨Z1489,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u90 90),Z1489,Z1489⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3495,(zp false [20,51,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1026,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u15 15) u32 32),Z1026,Z1026⟩,⟨Z1849,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1849,Z1849⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [6,17,20] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3715,(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1184,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [6,17] [40] 1 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z455,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),Z455,Z455⟩,⟨Z1360,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3232,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z958,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u15 15) u48 48),Z958,Z958⟩,⟨(R (R Z1543 u14 14) u32 32),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3563,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3563,Z3563⟩⟩,⟨⟨Z1042,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u15 15) u126 126),Z1042,Z1042⟩,⟨Z1876,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3799,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 59 3 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨Z1097,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1097,Z1097⟩,⟨Z1949,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1949,Z1949⟩,⟨(R u56 Z2797 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [21,62] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1232,(zp true [21,22,62] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2179,(zp false [17,63] [46] 0 1 (by decide)),Z2179,Z2179⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u12 Z589 12),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1411 u95 95),(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2329,(zp false [3,6,20] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z992,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u15 15) u90 90),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,28,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3609,(zp false [23,53,57] [] 0 0 (by decide)),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 5 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1134,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1134,Z1134⟩,⟨(R u70 Z1987 70),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u56 Z2844 56),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z341,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z341,Z341⟩,⟨(R Z1301 u90 90),(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2225 43),(zp false [20,51] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3075,(zp false [17,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (zp true [47,62] [32] 0 1 (by decide)) u48 48),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (zp true [22,47,62] [] 0 0 (by decide)) u48 48),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨Z2475,(zp false [3,17,27] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3395,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z1008,(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),Z1008,Z1008⟩,⟨Z1782,(zp true [26,38,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3674,(zp false [24,33,57] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [19,25] [16] 0 0 (by decide)) u90 90),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1162,(zp true [19,28,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2046,(zp false [3,27] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2860 56),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [26,41] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1319,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1319,Z1319⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,57] [46] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3171,(zp false [18,20,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z907,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u15 15) u48 48),Z907,Z907⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u90 90),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3501,(zp false [23,24,27] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1030,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u15 15) u32 32) u126 126),Z1030,Z1030⟩,⟨Z1858,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1858,Z1858⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [6,17,51] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3733,(zp false [27,39,63] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(zp true [21,22] [32] 0 1 (by decide)),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1193,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1193,Z1193⟩,⟨Z2086,(zp false [6,53] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2950,(zp false [17,23,33] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1368,(R (zp true [21,47,62] [] 0 0 (by decide)) u48 48),Z1368,Z1368⟩,⟨(R u45 Z2312 45),(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3238,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z967,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u15 15) u90 90),Z967,Z967⟩,⟨Z1585,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1585,Z1585⟩,⟨bk49.1.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3572,(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),Z3572,Z3572⟩⟩,⟨⟨Z1065,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u15 15) u126 126),Z1065,Z1065⟩,⟨Z1881,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u124 124),Z1881,Z1881⟩,⟨(R u56 Z2748 56),(zp false [6,23,63] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3817,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 1 (by decide)),(R (zp false [30,33,39] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.1⟩,⟨Z1104,(zp true [19,22,28] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R Z1966 u6 6),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2828,(zp false [9,17,24] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [22,37] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1252 u72 72) u120 120),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2201,(zp false [18,39] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1417,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1417,Z1417⟩,⟨bk109.2.2.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z996,(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u15 15) u90 90) u124 124),Z996,Z996⟩,⟨Z1755,(zp true [26,28,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3632,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [14,31] [16] 1 0 (by decide)) u15 15) u32 32),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1148,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1148,Z1148⟩,⟨Z2006,(R (zp true [41,47,62] [] 0 0 (by decide)) u48 48),Z2006,Z2006⟩,⟨(R u56 Z2848 56),(zp false [9,27,57] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z345,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z345,Z345⟩,⟨Z1306,(zp true [21,28,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.2.1.1.1.1,(zp false [20,63] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3105,(zp false [17,39,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1467,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨(R Z2484 u80 80),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3433,(zp false [20,33,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z1018,(R (zp true [14,28,38] [] 0 0 (by decide)) u15 15),Z1018,Z1018⟩,⟨bk107.1.1.2.2.1.2,(zp true [26,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2634 56),(zp false [3,51,53] [] 0 0 (by decide)),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3683,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [19,28] [16] 1 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1166,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1166,Z1166⟩,⟨(R u56 Z2052 56),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2866 56),(zp false [17,18,53] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1323,(zp true [21,35,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u43 (R u12 Z2251 12) 43),(zp false [27,54] [40] 1 0 (by decide)),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3179,(zp false [18,23,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [14,21,22] [] 0 0 (by decide)) u15 15),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1517 u94 94),(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u90 90) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3519,(zp false [23,27,39] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z1034,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u15 15) u126 126),Z1034,Z1034⟩,⟨Z1864,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1864,Z1864⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3739,(zp false [27,51,63] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z183,(zp true [21,37] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R Z1198 u95 95),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2962,(zp false [17,23,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z512,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z512,Z512⟩,⟨Z1383,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨bk109.2.1.1.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3258,(zp false [18,39,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z979,(R (zp true [14,22,35] [] 0 0 (by decide)) u15 15),Z979,Z979⟩,⟨(R Z1594 u32 32),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3579,(zp false [23,33,39] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z1072,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u15 15) u48 48),Z1072,Z1072⟩,⟨Z1885,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),Z1885,Z1885⟩,⟨Z2759,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2759,Z2759⟩,⟨Z3828,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 57 3 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1089,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1089,Z1089⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u48 48) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2783 u120 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1207 8),(zp true [21,22,35] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1394,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1394,Z1394⟩,⟨bk109.1.2.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3264,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z984,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u15 15) u124 124),Z984,Z984⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u90 90) u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3591,(zp false [23,39,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 61 4 (by decide)),(R (zp false [30,51,54] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.2⟩,⟨Z1122,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1122,Z1122⟩,⟨(R u70 Z1976 70),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2835 u120 120),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1275,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1275,Z1275⟩,⟨Z2206,(zp false [20,24] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1428,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1428,Z1428⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3326,(zp false [20,27,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1001,(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),Z1001,Z1001⟩,⟨Z1772,(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3652,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [14,41] [32] 0 1 (by decide)) u15 15),(zp false [39,54,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1153,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z2026,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u124 124),Z2026,Z2026⟩,⟨(R u56 Z2853 56),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1312,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1312,Z1312⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u15 15) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1477,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1477,Z1477⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3489,(zp false [20,51,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1023,(R (zp true [14,28,62] [] 0 0 (by decide)) u15 15),Z1023,Z1023⟩,⟨Z1840,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨Z2648,(zp false [3,53,63] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3710,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [19,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1178,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1178,Z1178⟩,⟨(R u56 Z2061 56),(zp false [3,51] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1329,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1329,Z1329⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3184,(zp false [18,27,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z936,(R (zp true [14,21,37] [] 0 0 (by decide)) u15 15),Z936,Z936⟩,⟨Z1537,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1537,Z1537⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3555,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩,⟨⟨Z1039,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u15 15) u126 126),Z1039,Z1039⟩,⟨Z1873,(R (zp true [28,47,62] [] 0 0 (by decide)) u48 48),Z1873,Z1873⟩,⟨bk113.2.2.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3773,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 59 1 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1094,(zp true [19,21,38] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2787,(zp false [6,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2176,(zp false [17,53] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(zp true [37,41] [32] 0 1 (by decide)),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1407 u95 95),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk109.1.2.1.1.2,(zp false [54,57] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u56 Z3275 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z989,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u15 15) u90 90),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.1,(zp false [3,27,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3602,(zp false [23,51,54] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1128,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u90 90),Z1128,Z1128⟩,⟨(R u70 Z1984 70),(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2841 56),(zp false [9,23,39] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u8 Z303 8),(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u90 90),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1292,(zp true [21,26,37] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3070,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3070,Z3070⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1444,(zp true [22,41,62] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3339,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1005,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u15 15) u48 48),Z1005,Z1005⟩,⟨Z1779,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3658,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (R (zp true [14,59] [32] 0 1 (by decide)) u15 15) u124 124),(zp false [51,53,63] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1159,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1159,Z1159⟩,⟨Z2038,(zp false [3,20] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R u56 Z2857 56),(zp false [17,18,20] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1316,(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),Z1316,Z1316⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3153 u126 126),(zp false [18,20,27] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z904,(R (zp true [14,19,37] [] 0 0 (by decide)) u15 15),Z904,Z904⟩,⟨Z1491,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2505 49),(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(zp false [20,53,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1027,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u15 15) u32 32),Z1027,Z1027⟩,⟨Z1850,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [6,17,27] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3716,(zp false [27,33,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1186,(zp true [19,38,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2076,(zp false [6,20] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2942,(zp false [17,20,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z459,Z459⟩,⟨Z1361,(zp true [21,41,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3234,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z959,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u15 15) u124 124),Z959,Z959⟩,⟨(R Z1544 u14 14),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2521 113),(zp false [3,23,33] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3564,Z3564⟩⟩,⟨⟨Z1051,(R (zp true [14,38,62] [] 0 0 (by decide)) u15 15),Z1051,Z1051⟩,⟨Z1877,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u48 48),Z1877,Z1877⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3800,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 59 4 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1099,(zp true [19,21,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1955,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨Z2801,(zp false [6,51,53] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [22,28] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1238,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1238,Z1238⟩,⟨Z2180,(zp false [18,20] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,27,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(zp true [37,62] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R Z1412 u95 95),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,27] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z993,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u15 15) u90 90),Z993,Z993⟩,⟨Z1731,(zp true [26,28,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3610,(zp false [23,53,63] [] 0 0 (by decide)),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [14,21] [16] 1 0 (by decide)) u15 15),(zp false [33,51,57] [] 0 0 (by decide)),Z35⟩,⟨(R u70 Z1137 70),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1988 70),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2845 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z342,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),Z342,Z342⟩,⟨(R Z1302 u90 90),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3076,(zp false [17,39,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z776 u95 95),(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨Z2478,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨Z3417,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1009,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u15 15) u32 32),Z1009,Z1009⟩,⟨Z1784,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z1784,Z1784⟩,⟨Z2626,(zp false [3,39,54] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3675,(zp false [24,39,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(zp false [53,54,57] [] 0 0 (by decide)),Z88⟩,⟨Z1163,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1163,Z1163⟩,⟨Z2047,(zp false [3,27] [46] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 Z2861 56),(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1320,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1320,Z1320⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3173,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3173,Z3173⟩⟩,⟨⟨Z908,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u15 15) u124 124),Z908,Z908⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u90 90),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3503,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1031,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u15 15) u32 32),Z1031,Z1031⟩,⟨Z1859,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3735,(zp false [27,51,53] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(zp true [21,35] [16] 1 0 (by decide)),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1195 u95 95),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2956,(zp false [17,23,39] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [31,37] [16] 1 0 (by decide)) u32 32),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1369,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1369,Z1369⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3239,(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),Z3239,Z3239⟩⟩,⟨⟨Z968,(R (zp true [14,22,26] [] 0 0 (by decide)) u15 15),Z968,Z968⟩,⟨Z1587,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3574,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3574,Z3574⟩⟩,⟨⟨Z1067,(R (zp true [14,41,62] [] 0 0 (by decide)) u15 15),Z1067,Z1067⟩,⟨Z1882,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u126 126),Z1882,Z1882⟩,⟨(R u56 Z2749 56),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3823,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 61 1 (by decide)),(R (zp false [30,33,51] [] 0 0 (by decide)) u95 95),bk65.1.1.1.1.1⟩,⟨Z1106,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1106,Z1106⟩,⟨(R Z1967 u6 6),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2830,(zp false [9,17,27] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R Z1253 u72 72) u120 120),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2202,(zp false [18,39] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u12 Z1421 12),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3318,(R (zp false [20,27,30] [] 0 0 (by decide)) u95 95),Z3318,Z3318⟩⟩,⟨⟨Z997,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u15 15) u90 90) u126 126),Z997,Z997⟩,⟨Z1756,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3633,(R (zp false [24,27,30] [] 0 0 (by decide)) u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [14,31] [32] 0 0 (by decide)) u15 15) u32 32),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1149,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z2017,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2017,Z2017⟩,⟨(R u56 Z2849 56),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z346,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z346,Z346⟩,⟨Z1308,(zp true [21,28,37] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1468,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨(R Z2485 u80 80),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3434,(zp false [20,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1019,(R (zp true [14,28,41] [] 0 0 (by decide)) u15 15),Z1019,Z1019⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2640 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3684,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [19,31] [16] 1 0 (by decide)) u32 32),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1167,(zp true [19,35,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u8 Z2053 8),(zp false [3,39] [40] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2893,(zp false [17,20,23] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1324,(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),Z1324,Z1324⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3180,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3180,Z3180⟩⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u15 15) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1518 u95 95),(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u90 90) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3521,(zp false [23,27,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z1035,(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),Z1035,Z1035⟩,⟨Z1866,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨bk49.2.2.1.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3756,(zp false [27,53,54] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zp true [21,38] [16] 1 0 (by decide)),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1199 u95 95),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2965,(zp false [17,23,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u48 48),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1384,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1384,Z1384⟩,⟨bk109.1.2.2.1.2,(zp false [39,51] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3260 u95 95),(zp false [18,39,63] [] 0 0 (by decide)),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z980,(R (zp true [14,22,37] [] 0 0 (by decide)) u15 15),Z980,Z980⟩,⟨(R (R Z1597 u15 15) u32 32),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u90 90),(R (R Z1597 u15 15) u32 32),(R (R Z1597 u15 15) u32 32)⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3581,(zp false [23,33,51] [] 0 0 (by decide)),Z3581,Z3581⟩⟩,⟨⟨Z1076,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u15 15) u124 124) u126 126),Z1076,Z1076⟩,⟨Z1886,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u124 124),Z1886,Z1886⟩,⟨Z2770,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩,⟨Z3829,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 57 4 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1090,(zp true [19,21,26] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u48 48),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z194,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),Z194,Z194⟩,⟨(R u56 (R u8 Z1211 8) 56),(zp true [21,22,37] [] 0 0 (by decide)),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1395,(zp true [22,26,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk109.1.2.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3265,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z3265,Z3265⟩⟩,⟨⟨Z985,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u126 126),Z985,Z985⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u90 90) u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3593,(zp false [23,39,57] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 62 0 (by decide)),(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.1⟩,⟨(R u70 Z1124 70),(zp true [19,22,62] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1979 70),(zp true [37,41,62] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2836 u120 120),(zp false [9,20,27] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1276,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨bk43.1.2.2.2.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3047 u124 124),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u12 Z1429 12),(zp true [22,38,41] [] 0 0 (by decide)),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3328,(zp false [20,27,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1002,(R (zp true [14,26,37] [] 0 0 (by decide)) u15 15),Z1002,Z1002⟩,⟨Z1773,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1773,Z1773⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,30,51] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3653,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [14,47] [16] 0 0 (by decide)) u15 15) u48 48),(zp false [39,57,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1154,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨Z2029,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u126 126),Z2029,Z2029⟩,⟨(R u56 Z2854 56),(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1313,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1313,Z1313⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z883,(R (zp true [14,19,28] [] 0 0 (by decide)) u15 15),Z883,Z883⟩,⟨Z1480,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1480,Z1480⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3491,(zp false [20,51,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z1024,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u15 15) u32 32),Z1024,Z1024⟩,⟨Z1841,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨Z2652,(zp false [3,57,63] [] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3712,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1180,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨(R u8 Z2062 8),(zp false [3,53] [40] 1 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1330,(zp true [21,38,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3211,(zp false [18,27,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z941,(R (zp true [14,21,38] [] 0 0 (by decide)) u15 15),Z941,Z941⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3557,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z1040,(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),Z1040,Z1040⟩,⟨Z1874,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1874,Z1874⟩,⟨bk113.2.2.2.1.1,(zp false [6,20,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3774,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 59 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1095,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z1095,Z1095⟩,⟨Z1939,(zp true [35,37,38] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2795 56),(zp false [6,39,53] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1228,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1228,Z1228⟩,⟨Z2177,(zp false [17,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [17,27,39] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z579 12),(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1408 u95 95),(zp true [22,26,62] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk109.2.1.2.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3300,(zp false [20,23,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z990,(R (R (R (zp true [14,25,31] [] 0 0 (by decide)) u15 15) u32 32) u90 90),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3606,(zp false [23,51,63] [] 0 0 (by decide)),Z3606,Z3606⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 3 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u70 Z1131 70),(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1985 70),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2842 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u8 Z310 8),(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1293,(zp true [21,26,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3073,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3073,Z3073⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u124 124),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3392,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z1006,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u15 15) u124 124),Z1006,Z1006⟩,⟨Z1780,(zp true [26,37,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3671,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u15 15) u126 126),(zp false [51,54,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1160,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z2043,(zp false [3,23] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2858 56),(zp false [17,18,23] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [26,28] [16] 1 0 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1317,(R (zp true [21,31,38] [] 0 0 (by decide)) u32 32),Z1317,Z1317⟩,⟨(R u107 Z2241 107),(zp false [23,63] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3167,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3167,Z3167⟩⟩,⟨⟨Z905,(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),Z905,Z905⟩,⟨Z1509,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u90 90),Z1509,Z1509⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3498,(zp false [20,53,57] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1028,(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u15 15) u32 32) u48 48),Z1028,Z1028⟩,⟨Z1853,(zp true [28,37,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R Z2677 u120 120),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3719,(zp false [27,39,51] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(zp true [19,62] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1187,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z2077,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨Z2946,(zp false [17,23,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z469,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z469,Z469⟩,⟨Z1362,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1362,Z1362⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3235,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨Z960,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u15 15) u126 126),Z960,Z960⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u90 90),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨Z2522,(zp false [3,23,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3569,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3569,Z3569⟩⟩,⟨⟨Z1063,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u15 15) u48 48),Z1063,Z1063⟩,⟨Z1879,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3810,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u95 95),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 59 5 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1100,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨Z1960,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1960,Z1960⟩,⟨Z2807,(zp false [6,51,63] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1250 u72 72) u120 120),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2197,(zp false [18,23] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [38,41] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,(R (zp true [22,31,37] [] 0 0 (by decide)) u32 32),Z1413,Z1413⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R (R Z3314 u120 120) u126 126),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z994,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u15 15) u90 90),Z994,Z994⟩,⟨Z1742,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z1742,Z1742⟩,⟨Z2574,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,⟨Z3613,(zp false [23,54,63] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,21] [32] 0 1 (by decide)) u15 15),(zp false [33,53,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u70 Z1140 70),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1989 70),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u56 Z2846 56),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z343,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),Z343,Z343⟩,⟨(R Z1304 u90 90),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3077,(zp false [17,39,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨Z2482,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),Z2482,Z2482⟩,⟨Z3418,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1016,(R (zp true [14,28,35] [] 0 0 (by decide)) u15 15),Z1016,Z1016⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2628,(zp false [3,39,57] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3677,(zp false [24,39,63] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(zp false [53,54,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1164,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1164,Z1164⟩,⟨Z2048,(zp false [3,27] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2864 56),(zp false [17,18,39] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1321,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1321,Z1321⟩,⟨(R u43 (R u12 Z2246 12) 43),(zp false [27,51] [40] 1 0 (by decide)),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3175,(zp false [18,23,39] [] 0 0 (by decide)),Z3175,Z3175⟩⟩,⟨⟨Z921,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u15 15) u126 126),Z921,Z921⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u90 90),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3506,(zp false [23,24,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1032,(R (zp true [14,35,41] [] 0 0 (by decide)) u15 15),Z1032,Z1032⟩,⟨Z1862,(zp true [28,38,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2681,(zp false [6,17,54] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3737,(zp false [27,51,54] [] 0 0 (by decide)),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(zp true [21,35] [32] 0 1 (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1196 u95 95),(R (zp true [19,47,62] [] 0 0 (by decide)) u48 48),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [9,57] [46] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2958,(zp false [17,23,51] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨bk109.1.2.2.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3242,(zp false [18,33,39] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z970,(R (zp true [14,22,28] [] 0 0 (by decide)) u15 15),Z970,Z970⟩,⟨Z1590,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨bk49.1.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3575,(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),Z3575,Z3575⟩⟩,⟨⟨Z1068,(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u15 15) u48 48) u124 124),Z1068,Z1068⟩,⟨Z1883,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u126 126),Z1883,Z1883⟩,⟨(R u56 Z2750 56),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3826,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 7 (by decide)),(R (zp false [30,39,51] [] 0 0 (by decide)) u95 95),bk65.1.1.1.1.2.2⟩,⟨Z1108,(zp true [19,22,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1969 u6 6),(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2831,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1254,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1254,Z1254⟩,⟨Z2203,(zp false [18,51] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1422,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1422,Z1422⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,6,63] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3320,(zp false [20,27,33] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z998,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u15 15) u90 90),Z998,Z998⟩,⟨Z1768,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1768,Z1768⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3635,(zp false [24,27,57] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [14,31] [32] 0 1 (by decide)) u15 15) u32 32),(zp false [39,51,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1150,(zp true [19,26,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2020,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z2020,Z2020⟩,⟨(R u56 Z2850 56),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u90 90),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1309,(zp true [21,28,38] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,51,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1471,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3437,(zp false [20,39,51] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z1020,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u15 15) u48 48),Z1020,Z1020⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2645 56),(zp false [3,51,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3686,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [19,35] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1168,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨(R u56 Z2055 56),(zp false [3,39] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk49.2.2.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z406,(zp true [26,62] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1325,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1325,Z1325⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3181,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z3181,Z3181⟩⟩,⟨⟨Z932,(R (zp true [14,21,28] [] 0 0 (by decide)) u15 15),Z932,Z932⟩,⟨Z1524,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1524,Z1524⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3522,(zp false [23,27,53] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨Z1036,(R (zp true [14,37,41] [] 0 0 (by decide)) u15 15),Z1036,Z1036⟩,⟨Z1867,(zp true [28,41,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3763,(zp false [27,53,57] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zp true [21,38] [32] 0 1 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1200 u95 95),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2968,(zp false [17,23,63] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1388,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1388,Z1388⟩,⟨bk109.2.1.1.2.1,(zp false [39,63] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3261 u95 95),(zp false [18,51,53] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z981,(R (zp true [14,22,38] [] 0 0 (by decide)) u15 15),Z981,Z981⟩,⟨Z1669,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1669,Z1669⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3582,(zp false [23,33,53] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨Z1077,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u15 15) u124 124),Z1077,Z1077⟩,⟨Z1887,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u126 126),Z1887,Z1887⟩,⟨Z2779,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩,⟨Z3830,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1091,(zp true [19,21,28] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u124 124) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2785 u126 126),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u56 Z1214 56),(zp true [21,22,38] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2155,(zp false [17,39] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [17,24,63] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1400,(zp true [22,26,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk109.1.2.1.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u56 Z3266 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z986,(R (zp true [14,22,62] [] 0 0 (by decide)) u15 15),Z986,Z986⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3598,(zp false [23,39,63] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 6 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.2.1⟩,⟨Z1125,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1125,Z1125⟩,⟨Z1981,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1981,Z1981⟩,⟨(R Z2837 u120 120),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zp true [22,62] [32] 0 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1278,(R (zp true [21,26,31] [] 0 0 (by decide)) u32 32),Z1278,Z1278⟩,⟨bk43.2.1.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3063,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u12 Z1433 12),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,9,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3335,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3335,Z3335⟩⟩,⟨⟨Z1003,(R (zp true [14,26,38] [] 0 0 (by decide)) u15 15),Z1003,Z1003⟩,⟨Z1774,(zp true [26,35,62] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3654,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [14,47] [32] 0 0 (by decide)) u15 15) u48 48),(zp false [51,53,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1155,(zp true [19,26,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2032,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z2032,Z2032⟩,⟨(R u56 Z2855 56),(zp false [9,53,63] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1314,(zp true [21,28,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,54,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z894,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u15 15) u32 32),Z894,Z894⟩,⟨Z1481,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1481,Z1481⟩,⟨bk49.1.1.2.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3493,(zp false [20,51,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1025,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u15 15) u32 32),Z1025,Z1025⟩,⟨Z1847,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1847,Z1847⟩,⟨Z2670,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩,⟨Z3713,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1181,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨(R u56 (R u8 Z2065 8) 56),(zp false [3,57] [46] 0 0 (by decide)),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1333,(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),Z1333,Z1333⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3220,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3220,Z3220⟩⟩,⟨⟨Z957,(R (zp true [14,21,41] [] 0 0 (by decide)) u15 15),Z957,Z957⟩,⟨(R Z1541 u32 32),(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3559,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1041,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u15 15) u124 124),Z1041,Z1041⟩,⟨Z1875,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3793,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 8 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨Z1096,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1943,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1943,Z1943⟩,⟨(R u56 Z2796 56),(zp false [6,39,54] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [21,62] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1229,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1229,Z1229⟩,⟨Z2178,(zp false [17,63] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2999,(zp false [17,27,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R Z1409 u95 95),(zp true [22,28,35] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2328 109),(zp false [3,6,17] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(zp false [20,23,54] [] 0 0 (by decide)),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z991,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u15 15) u90 90),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,28,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3608,(zp false [23,53,54] [] 0 0 (by decide)),Z3608,Z3608⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 62 4 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u70 Z1133 70),(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1986,(zp true [38,41,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2843 56),(zp false [9,24,27] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z340,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),Z340,Z340⟩,⟨Z1296,(zp true [21,26,41] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,39] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3074,(zp false [17,33,39] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u126 126),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3393,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z1007,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u15 15) u126 126),Z1007,Z1007⟩,⟨Z1781,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3672,(zp false [24,33,39] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [14,62] [32] 0 1 (by decide)) u15 15),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1161,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z2044,(zp false [3,27] [40] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(zp false [17,18,27] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1318,(R (zp true [21,31,41] [] 0 0 (by decide)) u32 32),Z1318,Z1318⟩,⟨Z2242,(zp false [23,63] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨Z3169,(zp false [18,20,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z906,(R (zp true [14,19,41] [] 0 0 (by decide)) u15 15),Z906,Z906⟩,⟨Z1510,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1510,Z1510⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3500,(zp false [20,53,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1029,(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u15 15) u32 32) u124 124),Z1029,Z1029⟩,⟨Z1856,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1856,Z1856⟩,⟨(R Z2678 u124 124),(zp false [6,17,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3722,(zp false [27,39,53] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(zp true [21,22] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1190,(zp true [19,41,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2080,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2080,Z2080⟩,⟨Z2949,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z475 12),(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1365,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1365,Z1365⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [30,51] [40] 1 0 (by decide)) u95 95),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3236,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z962,(R (zp true [14,21,62] [] 0 0 (by decide)) u15 15),Z962,Z962⟩,⟨Z1583,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1583,Z1583⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3570,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3570,Z3570⟩⟩,⟨⟨Z1064,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u15 15) u124 124),Z1064,Z1064⟩,⟨Z1880,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u48 48),Z1880,Z1880⟩,⟨Z2734,(zp false [6,23,54] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3813,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 0 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1102,(zp true [19,22,26] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1964,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1964,Z1964⟩,⟨Z2827,(zp false [6,53,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [22,35] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u90 90),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2200,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2200,Z2200⟩,⟨bk43.2.2.2.1.1,(zp false [17,27,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [38,47] [16] 1 0 (by decide)) u48 48),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1416 12),(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z995,(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u15 15) u48 48) u90 90),Z995,Z995⟩,⟨Z1754,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨Z2575,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩,⟨Z3620,(zp false [23,57,63] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [14,28] [32] 0 1 (by decide)) u15 15),(zp false [33,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z1143 u94 94),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1990,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u126 126),Z1990,Z1990⟩,⟨(R u56 Z2847 56),(zp false [9,27,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z344,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z344,Z344⟩,⟨(R Z1305 u90 90),(zp true [21,26,62] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3078,(zp false [17,39,57] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1466,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u90 90),Z1466,Z1466⟩,⟨(R Z2483 u80 80),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3432,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3432,Z3432⟩⟩,⟨⟨Z1017,(R (zp true [14,28,37] [] 0 0 (by decide)) u15 15),Z1017,Z1017⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2633 56),(zp false [3,39,63] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3680,(zp false [24,57,63] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(zp false [53,57,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1165,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1165,Z1165⟩,⟨Z2049,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u56 Z2865 56),(zp false [17,18,51] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1322,Z1322⟩,⟨bk43.2.1.1.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3176,(zp false [18,23,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z922,(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),Z922,Z922⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48) u90 90),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3517,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1033,(R (R (zp true [14,35,59] [] 0 0 (by decide)) u15 15) u124 124),Z1033,Z1033⟩,⟨Z1863,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z1863,Z1863⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3738,(zp false [27,51,57] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z177,(zp true [21,37] [16] 1 0 (by decide)),Z177,Z177⟩,⟨Z1197,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1197,Z1197⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [17,18] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2959,(zp false [17,23,53] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1377,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1377,Z1377⟩,⟨bk109.1.2.2.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3248,(zp false [18,39,51] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨Z972,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u15 15) u32 32),Z972,Z972⟩,⟨(R (R Z1593 u15 15) u32 32),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,24,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3578,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z3578,Z3578⟩⟩,⟨⟨Z1070,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u15 15) u48 48) u126 126),Z1070,Z1070⟩,⟨Z1884,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z1884,Z1884⟩,⟨Z2754,(zp false [6,27,53] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3827,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 61 2 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.1⟩,⟨Z1110,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1110,Z1110⟩,⟨(R u70 Z1973 70),(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2833,(zp false [9,17,53] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1255,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z1255,Z1255⟩,⟨Z2204,(zp false [20,23] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u12 Z1423 12),(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨bk109.2.1.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3321,(zp false [20,27,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z999,(R (zp true [14,26,28] [] 0 0 (by decide)) u15 15),Z999,Z999⟩,⟨Z1769,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1769,Z1769⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3639,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (zp true [14,35] [32] 0 1 (by decide)) u15 15),(zp false [39,53,54] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1151,(zp true [19,26,37] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2021,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨(R u56 Z2851 56),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1310,(zp true [21,28,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,39] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,51,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,19,21] [] 0 0 (by decide)) u15 15),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1474,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1474,Z1474⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3439,(zp false [20,39,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1021,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u15 15) u124 124),Z1021,Z1021⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u48 48),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2646 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3707,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1175,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1175,Z1175⟩,⟨(R u8 Z2056 8),(zp false [3,39] [46] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2916,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [28,31] [16] 1 0 (by decide)) u32 32),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1326,(zp true [21,37,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3182,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u15 15) u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1526,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1526,Z1526⟩,⟨bk113.1.2.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3525,(zp false [23,27,54] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨Z1037,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u15 15) u48 48),Z1037,Z1037⟩,⟨Z1869,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u124 124),Z1869,Z1869⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3767,(zp false [27,53,63] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zp true [21,41] [16] 1 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,(zp true [21,22,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2970,(zp false [17,24,27] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1389,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z1389,Z1389⟩,⟨bk109.2.1.1.2.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3262 u95 95),(zp false [18,53,63] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z982,(R (zp true [14,22,41] [] 0 0 (by decide)) u15 15),Z982,Z982⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3585,(zp false [23,39,51] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1082,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u15 15) u126 126),Z1082,Z1082⟩,⟨Z1888,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z1888,Z1888⟩,⟨(R (R Z2781 u120 120) u126 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,⟨Z3831,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
