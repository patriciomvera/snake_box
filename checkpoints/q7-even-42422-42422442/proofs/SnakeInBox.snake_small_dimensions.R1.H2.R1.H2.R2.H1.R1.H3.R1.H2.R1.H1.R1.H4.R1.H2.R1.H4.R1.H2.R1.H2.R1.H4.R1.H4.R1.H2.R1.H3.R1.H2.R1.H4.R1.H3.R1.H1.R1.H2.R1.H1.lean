import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040449) (lf 1044942872669356044) (lf 57349)) (node (lf 1368227) (lf 927847087293972544) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7600923344060025405484) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 122607358050346) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 882802294725836848) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 7084369458605781860368) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 8265069188806141919290) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 127558314950716) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3539287) (lf 792724797103882278) (lf 44533509398541)) (node (lf 3288702993) (lf 7084387477402337886232) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472097464516) (lf 1144037459111116896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 8560027915313891016712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988168) (lf 878294296917508126) (lf 855780690384879664) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 9371873817837565493278) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 950356287928270862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 801722100888010764) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7674593210272011567118) (lf 1335435)) (node (lf 10846928731713944436742) (lf 1135017070347386952) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1581121) (lf 9298086849239174463532) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 134154579509290) (lf 1826911) (lf 1826911))) (node (node (lf 7379454313395251101828) (lf 3244337) (lf 1062963872007028816) (lf 7379454313395251101828)) (node (lf 10994736881380117200906) (lf 7600959357463881646096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877768) (lf 7822338327135587500096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 1062965524495695952) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248256136) (lf 3309929) (lf 936839987327369254) (lf 936845489248256136)) (node (lf 1466419) (lf 927825094175735832) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1004403881100640264) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 6789194527430081380360) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 864783498371137576) (lf 9003074054247129382960) (lf 1269899)) (node (lf 12416639129) (lf 9371720700947792756776) (lf 12416639129) (lf 12416639129)) (node (lf 1728711) (lf 1044957719029415956) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 855774093314916364) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 7674701296663068655630) (lf 10000343173)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624272048) (lf 9297996782744185028662) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714698912) (lf 1098994319367241776) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42334217707533) (lf 3350935) (lf 936838887815594020) (lf 42334217707533)) (node (lf 59927477755949) (lf 9298167898639304491024) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 1135012667536113728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032777) (lf 74770817318920) (lf 8121032777) (lf 8121032777))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 1098975073886666794) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 756691606870229022) (lf 16443138213) (lf 16443138213)) (node (lf 53331750363153) (lf 14966587404) (lf 53331750363153) (lf 53331750363153)) (node (lf 893009) (lf 8781478916191355863048) (lf 893009) (lf 893009))) (node (node (lf 10551960982613777367054) (lf 918841537910636588) (lf 1071957873766400056) (lf 10551960982613777367054)) (node (lf 34638576115755) (lf 7600923341861002149928) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 127558315409512) (lf 8120967257) (lf 8120967257)) (node (lf 8389566525) (lf 127550328487948) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 936830091722719252) (lf 10134610055)) (node (lf 57728185999369) (lf 9371657637358869921808) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 9298167919530025418806) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 950367285863284792) (lf 1925351) (lf 1925351))) (node (node (lf 13892722831) (lf 3391821) (lf 7231952429390097743908) (lf 13892722831)) (node (lf 16040468647) (lf 756688308335345688) (lf 16040468647) (lf 16040468647)) (node (lf 59928820162573) (lf 1135019264605880396) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 6789068426640514777096) (lf 7181262891) (lf 7181262891))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 134148203708458) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 837756400163045406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322158224) (lf 122608297689100) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727597867093) (lf 8707800026287440527368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12953329817) (lf 864793393975787578) (lf 1098992666072973372) (lf 12953329817)) (node (lf 1564735) (lf 1008898683561574440) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 950356289538883622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204578889967) (lf 936846584397053964) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 155655) (lf 8389599297) (lf 1071971067906097164) (lf 155655)) (node (lf 10773096719422698307588) (lf 1008911880586788928) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 14160461866) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454791) (lf 3326247) (lf 1044936279357980728) (lf 92918464454791)) (node (lf 128105521160329) (lf 7084387473004291375120) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 9298167921729048674362) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 130856849883196) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605750792) (lf 3375457) (lf 1044926379994726438) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 8265006119719660945432) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028197556239) (lf 122604673400840) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598572) (lf 747672308961034248) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520954912905) (lf 878307491057238046) (lf 1062946276330930224) (lf 88520954912905)) (node (lf 66524279136297) (lf 1008893186003435550) (lf 66524279136297) (lf 66524279136297)) (node (lf 778329) (lf 1004403881503293454) (lf 778329) (lf 778329)) (node (lf 17114783975) (lf 90170691190796) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 6567833601843698991118) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1144026468625399884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356228145) (lf 9298113870836938735660) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 1004403883784994864) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3277107) (lf 1099005863165591656) (lf 1138699)) (node (lf 26941055131661) (lf 9371846788543219826704) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 9371864829330008408128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1071984269629177960) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 3342701) (lf 1098969576328626214) (lf 10134659219)) (node (lf 11289668611578869858322) (lf 9298113859841822457880) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412361) (lf 936823494854443016) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976937) (lf 8560081958509419560968) (lf 7449976937) (lf 7449976937))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 882803388063383602) (lf 12550627467)) (node (lf 12953526425) (lf 7600878305864728363048) (lf 12953526425) (lf 12953526425)) (node (lf 2023647) (lf 14161281066) (lf 2023647) (lf 2023647)) (node (lf 17114833147) (lf 1062939679260966924) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 792721505279934484) (lf 13221666949)) (node (lf 31338833174537) (lf 139648916504696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 864791192066850870) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 116010422599730) (lf 942181) (lf 942181))) (node (node (lf 9887797121270329483274) (lf 3178821) (lf 6567833613938326896676) (lf 9887797121270329483274)) (node (lf 59926403915789) (lf 9372080975723843518480) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 8265060189303468556360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 1044909887320064008) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220755) (lf 3187075) (lf 1062947375842476074) (lf 1220755)) (node (lf 16443187349) (lf 774706005379743774) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573325) (lf 122606686879756) (lf 123709085573325) (lf 123709085573325)) (node (lf 7047094321) (lf 936823494652952584) (lf 7047094321) (lf 7047094321))) (node (node (lf 105014166282383) (lf 94568939716652) (lf 8560226100085774745656) (lf 105014166282383)) (node (lf 1126004372998078618) (lf 9298023796645367906344) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 1004393987374891044) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 801737494051029004) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 792723705108496420) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 7379454313390888255504) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377247941) (lf 9372080996614564446262) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891))) (node (node (lf 13892706439) (lf 3408207) (lf 936838887815741476) (lf 13892706439)) (node (lf 12819161231) (lf 7822194189957278826520) (lf 12819161231) (lf 12819161231)) (node (lf 100344827885064449117683724) (lf 9298113889528636407886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 792721504474628104) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 936856480001851434) (lf 10671546515)) (node (lf 135802102669491) (lf 7600923336363444011038) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 122609505796108) (lf 1728707) (lf 1728707)) (node (lf 13724936101522781798484) (lf 8781695088973470040072) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15101075617) (lf 918841538850160698) (lf 1071986461069115452) (lf 15101075617)) (node (lf 35738356211743) (lf 1144006672785539112) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 950360687585460262) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 1044936275599491084) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 991329) (lf 1099008059235991564) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1135014321366990912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819325087) (lf 9298059827641410191404) (lf 12819325087) (lf 12819325087)) (node (lf 16980386013) (lf 116011630624810) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 3195179) (lf 107762877497404) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 7379562399781945344016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 9372080998813587701818) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 936853181668393022) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3514795) (lf 6789203551122010554406) (lf 114908697059465)) (node (lf 12953460905) (lf 7822320290746845429784) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929432590) (lf 1004393985495842824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 801715503818424328) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6789122479188201341064) (lf 89620801847326) (lf 8560145030894435418160) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 1144001175227400222) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 1044957718626762766) (lf 974919) (lf 974919)) (node (lf 8121147497) (lf 10737909772) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 8560081961807954444302) (lf 2483101701)) (node (lf 12282290311) (lf 113262784872526) (lf 12282290311) (lf 12282290311)) (node (lf 4362575921) (lf 9371954890327439704108) (lf 4362575921) (lf 4362575921)) (node (lf 1826975) (lf 950367285326413872) (lf 1826975) (lf 1826975))) (node (node (lf 80396297311661228071944203) (lf 3178809) (lf 747687702123823140) (lf 80396297311661228071944203)) (node (lf 59926403964965) (lf 9298077826646756917264) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 9371873836529263165504) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1099008066416705644) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3342703) (lf 801737494051029034) (lf 12013723795)) (node (lf 12550856883) (lf 9371954879332323426328) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412305) (lf 1044957718224109576) (lf 53331750412305) (lf 53331750412305)) (node (lf 909417) (lf 7674647250169005228040) (lf 909417) (lf 909417))) (node (node (lf 120957017735316) (lf 1144021519011135528) (lf 7231979458684443410482) (lf 120957017735316)) (node (lf 34638710399027) (lf 9371765736944066543656) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 116010826072120) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 1044926379994693644) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 81367887331348) (lf 1006706695)) (node (lf 26940786647049) (lf 7084234350616960499728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 900819989085880374) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1044957721042681906) (lf 942187) (lf 942187))) (node (node (lf 17043571204107) (lf 3293509) (lf 8560081973902582349860) (lf 17043571204107)) (node (lf 11812577444) (lf 711652312061558808) (lf 11812577444) (lf 11812577444)) (node (lf 15772262603) (lf 1135017065582624840) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 6789041405042750504968) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14295441557) (lf 3383707) (lf 1062950674377408554) (lf 14295441557)) (node (lf 134152768077972) (lf 7084369466302363254814) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573265) (lf 122607358050316) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 1098953083654209544) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 837769597188259894) (lf 1062953972912341052) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 9298059825442386935848) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 116009483075620) (lf 15101272265) (lf 15101272265)) (node (lf 139105000128732) (lf 882802288551657484) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 91270203015206) (lf 13745036271621)) (node (lf 128104984289447) (lf 756683910288834576) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 7822284280641524072506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1098994319904112696) (lf 1597603) (lf 1597603))) (node (node (lf 9346855575561) (lf 3375445) (lf 1098968476816998436) (lf 9346855575561)) (node (lf 104465417158798) (lf 9371720692151699734552) (lf 104465417158798) (lf 104465417158798)) (node (lf 130305886871749) (lf 1144027563506466894) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 936836692550746120) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 1062977062656868394) (lf 12282159239)) (node (lf 105015642841255) (lf 9298023791147809767454) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 129757338238988) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 792711602964119564) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454609) (lf 102265521111098) (lf 8560226103384309628990) (lf 123708011454609)) (node (lf 69823216705591) (lf 9297978762848117375020) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1004407181648838694) (lf 2056415) (lf 2056415)) (node (lf 8523849849) (lf 114354578489356) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 855771899660582926) (lf 1138823)) (node (lf 11611185285) (lf 927851487487967304) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 9298077842039919706156) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 127558314950698) (lf 1810645) (lf 1810645))) (node (node (lf 110512261177481) (lf 3326251) (lf 130852622024764) (lf 110512261177481)) (node (lf 10994520700901422022666) (lf 864770301345923088) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259970569) (lf 900825486644019264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 950373883738456132) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817673) (lf 3309923) (lf 828753594928267302) (lf 114909770817673)) (node (lf 97318390276241) (lf 7600977376260437671960) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538450182222) (lf 882780298319052808) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 819747502097350696) (lf 8707746005082144538672) (lf 1269787)) (node (lf 11511308765289750265880) (lf 7379472340983537303592) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827033) (lf 116008409186324) (lf 1827033) (lf 1827033)) (node (lf 8121032793) (lf 792723697592205324) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630618117) (lf 3391755) (lf 882783596854083598) (lf 4630618117)) (node (lf 1384489) (lf 116561319755860) (lf 1384489) (lf 1384489)) (node (lf 106115691389089) (lf 7084387493895012302902) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 1062965522348212272) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 24740152582155) (lf 3195197) (lf 801730896981213220) (lf 24740152582155)) (node (lf 33538393350181) (lf 954842293893496848) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311039013001) (lf 9371900858127027437632) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 74769609359368) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074131) (lf 3277173) (lf 936845484885409834) (lf 46730922074131)) (node (lf 12416606373) (lf 6715371534432717832222) (lf 12416606373) (lf 12416606373)) (node (lf 6510223437) (lf 1098994316682887176) (lf 6510223437) (lf 6510223437)) (node (lf 909361) (lf 7231952413996934955016) (lf 909361) (lf 909361))) (node (node (lf 1302559) (lf 864785690750451747) (lf 882806686598266936) (lf 1302559)) (node (lf 33539064487979) (lf 8264979106917989695528) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 122608298491966) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 4026875916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 7674638249566820237332) (lf 9597689991)) (node (lf 57727112224777) (lf 9371630615761105649680) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 927841586850152502) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349))) (node (node (lf 9731956875) (lf 3424585) (lf 7674647265562168016932) (lf 9731956875)) (node (lf 15839109284) (lf 6862945483724127797272) (lf 15839109284) (lf 15839109284)) (node (lf 1679437) (lf 954875279242330188) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 8559928836122088685576) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1745045) (lf 878304191582781456) (lf 114354578489386) (lf 1745045)) (node (lf 34638441930803) (lf 9297978755151535980574) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085524113) (lf 122607894986764) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 7674728314962298044424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813471) (lf 927848737836482614) (lf 1071964470836232252) (lf 15100813471)) (node (lf 11658900736126696767532) (lf 918826691014000680) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 778333) (lf 1062972118612672548) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1071953475719790604) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 127554087092266) (lf 40133852274697)) (node (lf 97318121808009) (lf 7379472327789397770256) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 9371810782835944980538) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 116011630624828) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898505) (lf 3539285) (lf 7674728330355460833316) (lf 44531361898505)) (node (lf 130854635749518) (lf 7527091320773662916632) (lf 130854635749518) (lf 130854635749518)) (node (lf 8707854109071898132676) (lf 1135023662652391508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330428896601853558792) (lf 1008889885857701912) (lf 828759092486406192) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 7600977379558972555294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 122606285078542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 1044913185854963724) (lf 16443547861) (lf 16443547861))) (node (node (lf 319523) (lf 900825489529700416) (lf 9003074065242245660740) (lf 319523)) (node (lf 106115691405495) (lf 837764096744439852) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1062965521677123622) (lf 1728667) (lf 1728667)) (node (lf 1040505) (lf 134148203708428) (lf 1040505) (lf 1040505)))))) (node (node (node (node (node (lf 90117) (lf 8523620417) (lf 1062957271447273484) (lf 90117)) (node (lf 1466531) (lf 927848738507571264) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 7822284272944942678060) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 116010422517802) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 1062946279820984368) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 8264961079325340647440) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 9371873833230728282170) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 129756532932668) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3359067) (lf 91263491981350) (lf 44533509398537)) (node (lf 4362477609) (lf 8264979098121896673304) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472298815684) (lf 9372081019704308629600) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307497500845) (lf 6494001586253917896712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560971784) (lf 774708756708950046) (lf 882802288551755824) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 954849990474891294) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 1004399483456716814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 81367887151116) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597579) (lf 3285391) (lf 792711602964348942) (lf 1597579)) (node (lf 10847144912192706764834) (lf 112161125761100) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356260921) (lf 9371873825534146887724) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 950357389721616432) (lf 794719) (lf 794719))) (node (node (lf 7379454317793297612932) (lf 3162419) (lf 1071971071261786192) (lf 7379454317793297612932)) (node (lf 1417261) (lf 8265042144118633463824) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 8265060184905422045248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1071979320820219984) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845490254913672) (lf 3342697) (lf 1044926379994873894) (lf 936845490254913672)) (node (lf 32439284424723) (lf 9298086838244058185752) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412365) (lf 116007604027400) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 792708305234821128) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 900827139132686376) (lf 7010591508201761865778) (lf 1532059)) (node (lf 106115288719529) (lf 6863008542915004121128) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023635) (lf 122606553661476) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 882795691481792524) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 8781532962685419290638) (lf 11074084997)) (node (lf 31339370061863) (lf 138549404860536) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115624272032) (lf 9371783759039157452854) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976446263456) (lf 1099000916437008432) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9887652990688889487364) (lf 3375425) (lf 1044925280483098660) (lf 9887652990688889487364)) (node (lf 59926672416781) (lf 9371954874934276915216) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 1144019866925072448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032745) (lf 855758700151930888) (lf 8121032745) (lf 8121032745))) (node (node (lf 1243039678052057092) (lf 3424633) (lf 828760191729549354) (lf 1243039678052057092)) (node (lf 16443138197) (lf 9297915704756752678942) (lf 16443138197) (lf 16443138197)) (node (lf 5436416017) (lf 116009482878988) (lf 5436416017) (lf 5436416017)) (node (lf 892977) (lf 9002839845076273135624) (lf 892977) (lf 892977))) (node (node (lf 86441664369572064459407374) (lf 1008900885470511148) (lf 7674701319752812838968) (lf 86441664369572064459407374)) (node (lf 67623924949035) (lf 7822284270745919422504) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510288921) (lf 129756533358700) (lf 6510288921) (lf 6510288921)) (node (lf 8389500989) (lf 129749620178956) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 1044916484390223892) (lf 11208351879)) (node (lf 89464347790445215167578120) (lf 6346436645261274316816) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3457357) (lf 8560118002699601379364) (lf 10671480971)) (node (lf 12819243151) (lf 9297915701458217795608) (lf 12819243151) (lf 12819243151)) (node (lf 51132458639373) (lf 1144026463994839116) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 666607515668217864) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563219) (lf 89619862323216) (lf 936853181466918954) (lf 2080563219)) (node (lf 93696104730989123407757334) (lf 9297996769550045495326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 116011630624780) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329300565) (lf 8781587002582412951560) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15100813465) (lf 864793387533336634) (lf 1062977062656868412) (lf 15100813465)) (node (lf 35738356244535) (lf 9298167911833444024360) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1004399485067329574) (lf 1827037) (lf 1827037)) (node (lf 140204578824383) (lf 1044932977064558604) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155659) (lf 1024097) (lf 1062977062656868364) (lf 155659)) (node (lf 10773348923201055662114) (lf 1008913531800387648) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140200686117023) (lf 9371810775139363586092) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 14965768234) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499207) (lf 3424553) (lf 1062950677867495480) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 8264979093723850162192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 9371954898024021098554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 134154579509308) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605734408) (lf 3408225) (lf 6789194543922755797030) (lf 10035389090457605734408)) (node (lf 11879686313) (lf 864774699392434200) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 116009215262728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 7674593206973476683784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094446217) (lf 900827138461597726) (lf 1071953475719888944) (lf 101715094446217)) (node (lf 66524279136281) (lf 9298167906335885885470) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 116008006680590) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 10737762316) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3350935) (lf 792711603769704462) (lf 1089541)) (node (lf 12282306727) (lf 954876383787122766) (lf 12282306727) (lf 12282306727)) (node (lf 4362592313) (lf 9371900847131911159852) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 116010288382000) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3309875) (lf 747687700915863588) (lf 1006739467)) (node (lf 59926672416811) (lf 7600977371862391160848) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 8265069192104676802624) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1099005866588143720) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 3211631) (lf 7674701309857208188966) (lf 10403094675)) (node (lf 11289920815357227327522) (lf 9371900836136794882072) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436465225) (lf 950373879711924232) (lf 5436465225) (lf 5436465225)) (node (lf 909421) (lf 8781442887394336833544) (lf 909421) (lf 909421))) (node (node (lf 10805797013) (lf 92369916461096) (lf 936846584397135922) (lf 10805797013)) (node (lf 12416524441) (lf 8264961092519480180776) (lf 12416524441) (lf 12416524441)) (node (lf 1826967) (lf 14966587434) (lf 1826967) (lf 1826967)) (node (lf 16980599027) (lf 1071946878649925644) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 738671706776043540) (lf 13221798021)) (node (lf 57728185999399) (lf 139646433427523) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1004407182454145074) (lf 827427) (lf 827427))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 792723698397610020) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 6198817661073102192664) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1062924286097981448) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295408787) (lf 3219847) (lf 101159096746026) (lf 14295408787)) (node (lf 16443023509) (lf 9297933719155262193694) (lf 16443023509) (lf 16443023509)) (node (lf 114912858316945) (lf 14160314380) (lf 114912858316945) (lf 114912858316945)) (node (lf 663601) (lf 1044909887320457224) (lf 663601) (lf 663601))) (node (node (lf 8191075032088930599054) (lf 94566053601324) (lf 882809985133166652) (lf 8191075032088930599054)) (node (lf 137451705688218) (lf 9371810772940340330536) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101272277) (lf 116009482928164) (lf 15101272277) (lf 15101272277)) (node (lf 139104664527069) (lf 828759092217905164) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3440927) (lf 90170691387428) (lf 1122313)) (node (lf 92919941079177) (lf 7527028265980833103888) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 7379562422871689527354) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1062965522885083192) (lf 1925315) (lf 1925315))) (node (node (lf 13892837519) (lf 3440975) (lf 1044925280483246116) (lf 13892837519)) (node (lf 16040583335) (lf 8264916047727113371672) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947084) (lf 1008919574282502222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 828750301493657608) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 756694357796782104) (lf 1044942872669356074) (lf 12282159251)) (node (lf 105015777091751) (lf 7822284265248361283614) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 127557509644300) (lf 1990867) (lf 1990867)) (node (lf 13724936103172250566740) (lf 9003056017858387312648) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 106113677861009) (lf 927848738104918074) (lf 1099008059235991612) (lf 106113677861009)) (node (lf 69823350956087) (lf 9372080988917983051816) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 1004403883113906214) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 1062950674377408524) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 991297) (lf 792721504877281294) (lf 1204357)) (node (lf 11611218085) (lf 1144019869408149568) (lf 11611218085) (lf 11611218085)) (node (lf 17114325179) (lf 9371846803936382615596) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 116012436029482) (lf 1843421) (lf 1843421))) (node (node (lf 92918464454789) (lf 3244331) (lf 114359947362364) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 7527136352371890192400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1044957721847988286) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773263) (lf 3539297) (lf 801731997163995174) (lf 97317584773263)) (node (lf 11879653521) (lf 900803496411463704) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967695) (lf 116007603879944) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 828737101985300488) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 107212987891742) (lf 8707718983484380266544) (lf 7969822186296669536392)) (node (lf 66524279021593) (lf 9372080983420424912926) (lf 66524279021593) (lf 66524279021593)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 127554087092236) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 7674647253467540111374) (lf 4630585349)) (node (lf 15503646887) (lf 1135020368882270286) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 1135001672419835948) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1004410480854859824) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3211577) (lf 7674593222366639472676) (lf 10403045515)) (node (lf 33538124898317) (lf 9371864802941729341456) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 8265096213702441074752) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 639585914816921608) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013756563) (lf 3482023) (lf 828759092217905194) (lf 12013756563)) (node (lf 12282388627) (lf 1134990677303558168) (lf 12282388627) (lf 12282388627)) (node (lf 5436465169) (lf 1062965519663857672) (lf 5436465169) (lf 5436465169)) (node (lf 7449944145) (lf 8560090965708674318344) (lf 7449944145) (lf 7449944145))) (node (node (lf 14765260954) (lf 819749701120606252) (lf 8560145031993947045938) (lf 14765260954)) (node (lf 34638710399019) (lf 7084387486198430908456) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 122607895838776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816747) (lf 96760244813836) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 855765297221943316) (lf 2617319431)) (node (lf 57727649128485) (lf 8264825971336519286800) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9298059833138968330294) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 1062965522482430002) (lf 876611) (lf 876611))) (node (node (lf 17043571204103) (lf 3342661) (lf 8707655926492527198244) (lf 17043571204103)) (node (lf 129754184655012) (lf 9297870665461944008728) (lf 129754184655012) (lf 129754184655012)) (node (lf 13758980235) (lf 1144024264971583560) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 639585917903945736) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295441557) (lf 3539327) (lf 1071957873766367274) (lf 14295441557)) (node (lf 134152365310100) (lf 7600878300367170224158) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085556937) (lf 116010422517772) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 7231979435594699227144) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805829785) (lf 878304194132918326) (lf 936856480001851452) (lf 10805829785)) (node (lf 68723570860077) (lf 9371846801737359360040) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272217) (lf 122606552842276) (lf 15101272217) (lf 15101272217)) (node (lf 139105000063196) (lf 936845484885409804) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 40133315338245) (lf 3178789) (lf 96767761055786) (lf 40133315338245)) (node (lf 128105521160359) (lf 9297915697060171284496) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 8265006138411358617658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1099000916973879352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854093) (lf 3391829) (lf 7674701308757696561188) (lf 26939175854093)) (node (lf 130854635831462) (lf 6863008534118911098904) (lf 130854635831462) (lf 130854635831462)) (node (lf 130306155323589) (lf 9372081009808703979598) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 1044923083607834632) (lf 8389500973) (lf 8389500973))) (node (node (lf 6715326495144419672198) (lf 864780748853870616) (lf 801737494722134064) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 9371810767442782191646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 130856849883148) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 78069352218636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8265006124671624741008) (lf 107214866939962) (lf 8707800055974254477374) (lf 8265006124671624741008)) (node (lf 69823216705567) (lf 9371765739143089799212) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 950367284655325222) (lf 1826971) (lf 1826971)) (node (lf 1040509) (lf 127550328635404) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1044923084010487822) (lf 1204359)) (node (lf 15369347237) (lf 954873085252239432) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833759) (lf 9371864818334892130348) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 129756532932650) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261243017) (lf 3506477) (lf 1044942876427747396) (lf 110512261243017)) (node (lf 10994736881380184383522) (lf 9298023783451228373008) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1044951125180874820) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559497) (lf 3342691) (lf 8560118003799113007142) (lf 114910844559497)) (node (lf 106114751766673) (lf 8265060162915189489688) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125265038) (lf 950357387037261832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 936823494652805128) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959676955) (lf 878301994170105896) (lf 8560226095687728234544) (lf 3959676955)) (node (lf 11511308769138242289688) (lf 8264916056523206393896) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1777863) (lf 1004399483859370004) (lf 1777863) (lf 1777863)) (node (lf 8121032761) (lf 801730896981164044) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 936826793187835918) (lf 2483200005)) (node (lf 26940786663461) (lf 123156242038880) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691323553) (lf 7527109351664846848054) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764496) (lf 1062972119417978928) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42332338626571) (lf 3244349) (lf 828752495148089380) (lf 42332338626571)) (node (lf 26941055082509) (lf 9298113855443775946768) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1008911877701107776) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 792708304429219848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074117) (lf 3309941) (lf 1044931877552914474) (lf 46730922074117)) (node (lf 12416606357) (lf 6862945487022662680606) (lf 12416606357) (lf 12416606357)) (node (lf 53331750395921) (lf 122605076070412) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449747505) (lf 7674674271766769500168) (lf 7449747505) (lf 7449747505))) (node (node (lf 10551960965571011592206) (lf 864785690951942188) (lf 936849882932019256) (lf 10551960965571011592206)) (node (lf 67624059232307) (lf 837761897721184296) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901717) (lf 116011631378500) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 104457765732364) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 8560081965106489327636) (lf 10134560903)) (node (lf 31339370061833) (lf 7084261372214724771856) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 9371873831031705026614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 116010825252920) (lf 1990885) (lf 1990885))) (node (node (lf 9731956871) (lf 3457353) (lf 8560090981101837107236) (lf 9731956871)) (node (lf 129754184655012) (lf 7084306412609045069848) (lf 129754184655012) (lf 129754184655012)) (node (lf 42336231399437) (lf 9298113888429124780108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 8781289765007005958152) (lf 1925227) (lf 1925227))) (node (node (lf 14295408773) (lf 864780748316999696) (lf 127550328635434) (lf 14295408773)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322191048) (lf 14160461836) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 8560172030501967134728) (lf 2007157) (lf 2007157))) (node (node (lf 123705863954585) (lf 1008906383028650038) (lf 1044949469739221052) (lf 123705863954585)) (node (lf 1423205656265465914) (lf 9298077839840896450600) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 1099000915631702052) (lf 761931) (lf 761931)) (node (lf 8523833407) (lf 1098975073886666764) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 129753110380586) (lf 40134926016521)) (node (lf 128104984289445) (lf 774698308798349328) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912811079) (lf 900822188109135930) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 116012436029500) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398543) (lf 3359063) (lf 8560172045895129923620) (lf 44533509398543)) (node (lf 1450033) (lf 8264961083723387158552) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 1144030862041350228) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127639725) (lf 738665109706276872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573011789929414664) (lf 89620399194136) (lf 7231952435987167510576) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 918821193455861790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 1004393985898496014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041812513980628) (lf 1071934784021839884) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 12953575611) (lf 9371783753541599313964) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 1098994318696153126) (lf 2056395) (lf 2056395)) (node (lf 8523817057) (lf 936853181466918924) (lf 8523817057) (lf 8523817057)))))) (node (node (node (node (node (lf 155653) (lf 1024121) (lf 1044949469739221004) (lf 155653)) (node (lf 1351717) (lf 954868685058244672) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 8265006130714777223212) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 116010825220138) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869319544422404) (lf 3260711) (lf 101165807665208) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 819734305072136208) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 9298113878533520130106) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 129757338239036) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389073414974177288) (lf 3391835) (lf 855775192826593318) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 837753101628162072) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 1144052852273938552) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 6567788562548890320904) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520954929289) (lf 878304192522305566) (lf 936845484885508144) (lf 88520954929289)) (node (lf 66524816023607) (lf 9298113863140357341214) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 950357387439915022) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 1044916484389896204) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3293443) (lf 78069352448014) (lf 1335443)) (node (lf 10847144904496058220550) (lf 112163273244748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356260913) (lf 8265096202707324796972) (lf 35738356260913) (lf 35738356260913)) (node (lf 778319) (lf 1004400585250062384) (lf 778319) (lf 778319))) (node (node (lf 7379454317793767399558) (lf 3195187) (lf 1062977066146562152) (lf 7379454317793767399558)) (node (lf 26941055131685) (lf 900799098364952592) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 918839885153534016) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1062977069569114216) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3178861) (lf 1062940778772791334) (lf 1204243)) (node (lf 63225878470707) (lf 8265096191712208519192) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465229) (lf 122604673794056) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 7231916385199915925512) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550660251) (lf 927848736896958504) (lf 8781478939281100046386) (lf 12550660251)) (node (lf 106115288719513) (lf 7084369471799921393704) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 116009618112550) (lf 1728663) (lf 1728663)) (node (lf 8255332411) (lf 936838887815544844) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 8781587005880947834894) (lf 13221568645)) (node (lf 26940786663433) (lf 138551552344184) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624206496) (lf 7527136373262611120182) (lf 106115624206496) (lf 106115624206496)) (node (lf 843877) (lf 950360688390766642) (lf 843877) (lf 843877))) (node (node (lf 9887797105876965343236) (lf 3506497) (lf 1062939679261016100) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 1134986279257047056) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 9372081002112122585152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 882780298318807048) (lf 7047028777) (lf 7047028777))) (node (node (lf 1243039678253408260) (lf 3449251) (lf 97860561813546) (lf 1243039678253408260)) (node (lf 12416491669) (lf 9371702681051725103134) (lf 12416491669) (lf 12416491669)) (node (lf 6510223377) (lf 122606552645644) (lf 6510223377) (lf 6510223377)) (node (lf 860241) (lf 855758700152324104) (lf 860241) (lf 860241))) (node (node (lf 88521357615247) (lf 1008913530458210348) (lf 7674728341350577111096) (lf 88521357615247)) (node (lf 104466155454618) (lf 8265006128515753967656) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901705) (lf 130856850292846) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 130849266024460) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 1062930883168141332) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 6862945479326081286160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713432342661) (lf 1135007169977974838) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 950373882933149752) (lf 1892547) (lf 1892547))) (node (node (lf 13892706443) (lf 3539277) (lf 855774093315112996) (lf 13892706443)) (node (lf 16040583345) (lf 9371702677753190219800) (lf 16040583345) (lf 16040583345)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 7674512142180183867400) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 107212048367632) (lf 1044939574134423594) (lf 3691241495)) (node (lf 101717107957927) (lf 9371783745845017919518) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 122608700391436) (lf 696403) (lf 696403)) (node (lf 13724936103172250681444) (lf 9002947931467330224136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12953329809) (lf 878307492936286266) (lf 1071984262045827132) (lf 12953329809)) (node (lf 35738356244511) (lf 9371954888128416448552) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 950357389050527782) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 101159096745996) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024065) (lf 1071984262045827084) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 105564055994432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 7527172396562072010796) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 116011227922474) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 3457321) (lf 1098979474886524984) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 837748703581650960) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1135009369001230394) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 134155384815676) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992841) (lf 3440993) (lf 792724797909237798) (lf 88520417992841)) (node (lf 12953460909) (lf 9298023787849274884120) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 1004392885984198664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 8560036922513145774088) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715631349897) (lf 927848736225869854) (lf 1098975073886765104) (lf 101715631349897)) (node (lf 35737953443865) (lf 9371954882630858309662) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 122605076447246) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 96767761055756) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7231916388498450808846) (lf 872488965)) (node (lf 11342766215) (lf 1008919579315667022) (lf 11342766215) (lf 11342766215)) (node (lf 35738222010417) (lf 1008900882584829996) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827023) (lf 122607358148656) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 3408183) (lf 6567788577942053109796) (lf 2885787659)) (node (lf 33538124898341) (lf 8265060158517142978576) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 927847084408291392) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1099005867393450088) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3244399) (lf 8560172046994641551398) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 1008889887468552216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523123217) (lf 936823495659749384) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449976913) (lf 6789203534629336137736) (lf 7449976913) (lf 7449976913))) (node (node (lf 10738679956) (lf 107213658980392) (lf 1044932977064640562) (lf 10738679956)) (node (lf 864792845495894168) (lf 819747499211669544) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023623) (lf 122607358967856) (lf 2023623) (lf 2023623)) (node (lf 16980599019) (lf 91263491948556) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 882795696851320965) (lf 3457297) (lf 792714901499232276) (lf 882795696851320965)) (node (lf 57727112241161) (lf 139651063988344) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 950367285460631602) (lf 876647) (lf 876647))) (node (node (lf 9887797121270329483268) (lf 3227973) (lf 7010555471708161441828) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 7084261376612771282968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 927851482454802504) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 720654014831771656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876933) (lf 3391869) (lf 855785088431357994) (lf 10268876933)) (node (lf 101167016476820) (lf 9371720695450234617886) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573321) (lf 14965620748) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990771) (lf 1062924286098374664) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104918) (lf 107213927415852) (lf 936853181466918972) (lf 8191210140627843104918)) (node (lf 137451504287898) (lf 7527172394363048755240) (lf 137451504287898) (lf 137451504287898)) (node (lf 14564368585) (lf 1004399484933111844) (lf 14564368585) (lf 14564368585)) (node (lf 1139548161054703836) (lf 96761050169356) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13745036271623) (lf 3473695) (lf 855774099891798052) (lf 13745036271623)) (node (lf 128104447402149) (lf 7600815242275805528080) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 7527136375461634375738) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1071972722139840568) (lf 1925283) (lf 1925283))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 1062939679261163556) (lf 7600770206283894702214)) (node (lf 16040386703) (lf 774702706844860440) (lf 16040386703) (lf 16040386703)) (node (lf 100344827939109294114897932) (lf 9371954909019137376334) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1126030764565946570) (lf 87970057519112) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 10671546503) (lf 774708756306296856) (lf 1044949469739221034) (lf 10671546503)) (node (lf 105015777091735) (lf 8265006123018195828766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 127558314950668) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 87970459795468) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123705863905425) (lf 954870335869190202) (lf 7674728344649111994430) (lf 123705863905425)) (node (lf 69823350956063) (lf 7084369473998944649260) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827027) (lf 116009617293350) (lf 1827027) (lf 1827027)) (node (lf 1148553160883421374) (lf 104457765879820) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335429) (lf 8120967233) (lf 828750301896310798) (lf 1335429)) (node (lf 11342749829) (lf 1144021520621748288) (lf 11342749829) (lf 11342749829)) (node (lf 140200551866527) (lf 7822338316140471222316) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 122609505796138) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111941) (lf 3260715) (lf 127554087092284) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 7822284257551779889168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 7600959383852160712768) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1071979319612260414) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3195235) (lf 7674647266661679644710) (lf 114910844559503)) (node (lf 12953460881) (lf 9298059816646293913624) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297862) (lf 122604673646600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 74770817564680) (lf 7449927759) (lf 7449927759))) (node (node (lf 7969822190145161576584) (lf 1135014319085289502) (lf 7674728336952530599984) (lf 7969822190145161576584)) (node (lf 11511056563710617518104) (lf 6862963506918730334248) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 103367511432038938879508502) (lf 122606285127700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131065) (lf 129753110380556) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 828740400788733966) (lf 1409392645)) (node (lf 15503515783) (lf 1144027568137027662) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 1144008871808794668) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 936845485086998576) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3277113) (lf 8560036937906308562980) (lf 13624270987)) (node (lf 59927477723179) (lf 8265069165716397735952) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 954868682172563520) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 666607512983797768) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 96761050169386) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 1143997876692516888) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1062972116733624328) (lf 5436448841) (lf 5436448841)) (node (lf 7449944113) (lf 828737102253850632) (lf 7449944113) (lf 7449944113))) (node (node (lf 14765211796) (lf 837764099630121004) (lf 8707718984583891894322) (lf 14765211796)) (node (lf 34638710399003) (lf 7600896320263237877800) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 14161281084) (lf 1777753) (lf 1777753)) (node (lf 17114816699) (lf 97859890659340) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3227925) (lf 792714902304587796) (lf 2617368583)) (node (lf 31338833158153) (lf 684626316250775568) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9298077847537477845046) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1071972721737187378) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789811215) (lf 3375433) (lf 801730897652367396) (lf 43432789811215)) (node (lf 129754184655012) (lf 6346436649659320827928) (lf 129754184655012) (lf 129754184655012)) (node (lf 15772278987) (lf 9372081006510169096264) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 7010402333927667777544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220741) (lf 13087211555) (lf 104457765879850) (lf 1220741)) (node (lf 134152767963284) (lf 8264961087021922041886) (lf 134152767963284) (lf 134152767963284)) (node (lf 114912724066449) (lf 122607492284428) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846348531) (lf 7674701293364533772296) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805829777) (lf 864791194952532022) (lf 1044942872669356092) (lf 10805829777)) (node (lf 68723839311917) (lf 7600977385056530694184) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564270233) (lf 1004407181514620964) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 1044931877552914444) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 40133852209157) (lf 3195173) (lf 10737909802) (lf 40133852209157)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 864793391090106426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 116011227922492) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898509) (lf 3473749) (lf 8560145024297365651492) (lf 44531361898509)) (node (lf 130853696225422) (lf 7084369463003828371480) (lf 130853696225422) (lf 130853696225422)) (node (lf 130306960662733) (lf 1008922872817385556) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 1071944681372106760) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 878307490654584856) (lf 7010564485504485965872) (lf 1253401)) (node (lf 9076653869361651925158) (lf 900806794946347038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 134154579509260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549861) (lf 855761998686830604) (lf 16980549861) (lf 16980549861))) (node (node (lf 1335331) (lf 1135014320964337722) (lf 8560226106682844512324) (lf 1335331)) (node (lf 69823216672799) (lf 7084387488397454164012) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 1004410480183771174) (lf 1728715) (lf 1728715)) (node (lf 8523849825) (lf 129749620326412) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 738668408241160206) (lf 1335431)) (node (lf 8412490009117514285188) (lf 109962102505544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 8265069181109560524844) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 130856044576810) (lf 1810637) (lf 1810637))) (node (node (lf 6198790635083801870468) (lf 3178801) (lf 1062957274937262148) (lf 6198790635083801870468)) (node (lf 10994736873683535806474) (lf 9371810759746200797200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877828) (lf 9371846814931498893376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1062965523690389572) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844690577) (lf 3178857) (lf 855775192826740774) (lf 114910844690577)) (node (lf 106114751733905) (lf 9298077831044803428376) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 1044909887320309768) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 837761900606865448) (lf 8707800048277673082928) (lf 1302683)) (node (lf 12953526455) (lf 774711502937882664) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 1004403881905946644) (lf 2023641) (lf 2023641)) (node (lf 113643491687329514818043960) (lf 828752495148040204) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 1044913185855340558) (lf 4630683653)) (node (lf 31338833174565) (lf 123158389522528) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115288670369) (lf 8264979114614571089974) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 1071972721602969648) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 24740152582149) (lf 3277117) (lf 90163980353572) (lf 24740152582149)) (node (lf 59926672416805) (lf 9371900831738748370960) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 9298167925027583557696) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 801715503818178568) (lf 1908841) (lf 1908841))) (node (node (lf 1243006692703223812) (lf 3252619) (lf 1062946276330831914) (lf 1243006692703223812)) (node (lf 16443187379) (lf 7084306415907579953182) (lf 16443187379) (lf 16443187379)) (node (lf 5436448785) (lf 122605478772748) (lf 5436448785) (lf 5436448785)) (node (lf 893033) (lf 8560117987306438590472) (lf 893033) (lf 893033))) (node (node (lf 10551960982613777399830) (lf 900814494413422636) (lf 1044936275599523896) (lf 10551960982613777399830)) (node (lf 33539064422427) (lf 9297996775047603634216) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 116012436684880) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 107756703268876) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8707655917696434176020) (lf 11208302727)) (node (lf 57728186064937) (lf 711647914015047696) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 954863184614424630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 122607895019576) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3539273) (lf 828752495416639524) (lf 10671497359)) (node (lf 12819243175) (lf 7822176175558769311768) (lf 12819243175) (lf 12819243175)) (node (lf 59928820162629) (lf 9371900864724097204300) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 666607514460258312) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 878307490117713936) (lf 129749620326442) (lf 1237015)) (node (lf 34638441930791) (lf 7084387480700872769566) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 14965768204) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306159701) (lf 8707745983091911983112) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123708011454623) (lf 100066497855542) (lf 1062963868517138492) (lf 123708011454623)) (node (lf 1423205656064114732) (lf 927833890268758056) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 761883) (lf 116009617145894) (lf 761883) (lf 761883)) (node (lf 8523735103) (lf 97860561813516) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 828759099197292592) (lf 40134926082057)) (node (lf 101716168319113) (lf 9297933711458680799248) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912860231) (lf 9298059835337991585850) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 122609505796156) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3424599) (lf 8560226089090658467876) (lf 26939175837705)) (node (lf 26941055115281) (lf 819738703118647320) (lf 26941055115281) (lf 26941055115281)) (node (lf 1062963875027697860) (lf 9372081013107238862932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307900154029) (lf 7231862342004387381256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560988180) (lf 107212585238552) (lf 7674674293757002055728) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 9371864810638310735902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 116008006533134) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 81366679191564) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 918839888039215168) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 7379562415175108132908) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1099000915765919782) (lf 1663131) (lf 1663131)) (node (lf 8523817025) (lf 1044939574134423564) (lf 8523817025) (lf 8523817025)))))) (node (node (node (node (node (lf 90119) (lf 8389599329) (lf 1062963868517138444) (lf 90119)) (node (lf 55528088969221) (lf 954870336271843392) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953575583) (lf 864785694508711980) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 122607894986794) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3309863) (lf 882806692772347960) (lf 84122371432583)) (node (lf 128104984289417) (lf 9371765723749927010320) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 1008908579166224442) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 130856044576828) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750796) (lf 3318163) (lf 882796790993469478) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 7379562404179991855128) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 14965956650) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 6789149491433807593480) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715094462601) (lf 864780749256523806) (lf 1044931877553012784) (lf 101715094462601)) (node (lf 31339772715033) (lf 9371900839435329765406) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 950360685974847502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1062930883167813644) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3318163) (lf 936826793187688462) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1135019269370642508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592317) (lf 954857687056285740) (lf 4362592317) (lf 4362592317)) (node (lf 1040479) (lf 950360688256548912) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399556) (lf 3227955) (lf 1071984265401319528) (lf 7379454317793767399556)) (node (lf 33538393350187) (lf 9298059812248247402512) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 9298077853035035983936) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1062977070374420584) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3309933) (lf 1071947978161750054) (lf 3422724115)) (node (lf 63225878437907) (lf 954846691940007960) (lf 63225878437907) (lf 63225878437907)) (node (lf 44535523155985) (lf 1004407179635572744) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 7674638242969750470664) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627475) (lf 1008898686447255592) (lf 855781789896507442) (lf 12550627475)) (node (lf 12953526441) (lf 7527091329569755938856) (lf 12953526441) (lf 12953526441)) (node (lf 1827015) (lf 122606687879206) (lf 1827015) (lf 1827015)) (node (lf 8255266875) (lf 1044925280483049484) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 8781695092272004923406) (lf 11074183301)) (node (lf 57727649128487) (lf 139646433427491) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115221553312) (lf 8265006136212335362102) (lf 106115221553312) (lf 106115221553312)) (node (lf 876645) (lf 1004403883919212594) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 1071946878649974820) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 1143993478646005776) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 7600977402648716738632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 936823494652559368) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268876947) (lf 3539321) (lf 1044932977064558634) (lf 10268876947)) (node (lf 16443187365) (lf 7084324430306089467934) (lf 16443187365) (lf 16443187365)) (node (lf 114912858317001) (lf 116009617113100) (lf 114912858317001) (lf 114912858317001)) (node (lf 860209) (lf 882780298319200264) (lf 860209) (lf 860209))) (node (node (lf 105014166282391) (lf 94566053412899) (lf 8560172056890246201400) (lf 105014166282391)) (node (lf 137451705688242) (lf 864783495485456424) (lf 137451705688242) (lf 137451705688242)) (node (lf 5973286937) (lf 134155385176180) (lf 5973286937) (lf 5973286937)) (node (lf 114852565098911132447113276) (lf 134148203560972) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 90170691239972) (lf 11208417415)) (node (lf 97318121824421) (lf 7084306408210998558736) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 1144014369366933558) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1044951124375568440) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 3359055) (lf 882795691481989156) (lf 10671480967)) (node (lf 16040468623) (lf 7084324427007554584600) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947140) (lf 954876378753957966) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 8559955857719852957704) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 1135014318145765392) (lf 1062953972912341034) (lf 10671562903)) (node (lf 101717107957911) (lf 7379562407478526738462) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 116012436029452) (lf 1745107) (lf 1745107)) (node (lf 13724918087124272316500) (lf 8707908112678497615880) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15100813457) (lf 900827140340645946) (lf 1099005860212703292) (lf 15100813457)) (node (lf 69823350956091) (lf 1134999473396580392) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1004400584578973734) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 855785088431357964) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1106053) (lf 8389402689) (lf 1099005860212703244) (lf 1106053)) (node (lf 10773348921001831055364) (lf 107215269593152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200551866551) (lf 900814491527741484) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 122608297689130) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111943) (lf 3162411) (lf 104464342564924) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 9371783738148436525072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 1144016568390189114) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1004410481794383934) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015049) (lf 3473761) (lf 8560081975002093977638) (lf 97316511015049)) (node (lf 11879686289) (lf 9371810764144247308312) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 950350789967396872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 792708304429465608) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007049) (lf 1008913529518686238) (lf 7231979457584931782704) (lf 119309428007049)) (node (lf 66524816023593) (lf 1134993975838441502) (lf 66524816023593) (lf 66524816023593)) (node (lf 680007) (lf 1004407180038225934) (lf 680007) (lf 680007)) (node (lf 1144050111280365750) (lf 101165807632396) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 7674638246268285353998) (lf 1409359877)) (node (lf 15503532199) (lf 113260637388878) (lf 15503532199) (lf 15503532199)) (node (lf 4362575929) (lf 9298167914032467279916) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 1004407182319927344) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3424567) (lf 6789149506826970382372) (lf 2885804043)) (node (lf 24741897609229) (lf 918813496874467344) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9298086860234290741312) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1099008065611399276) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403111059) (lf 3285391) (lf 8560226090190170095654) (lf 10403111059)) (node (lf 11289920815357025861650) (lf 9298167903037351002136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223439) (lf 1004417075240370184) (lf 6510223439) (lf 6510223439)) (node (lf 7449976881) (lf 801715504489578504) (lf 7449976881) (lf 7449976881))) (node (node (lf 120957017735316) (lf 1135014319756378152) (lf 1062947375842558002) (lf 120957017735316)) (node (lf 1531963) (lf 9297978760649094119464) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 122607493185586) (lf 1630359) (lf 1630359)) (node (lf 16980598971) (lf 936839987327189004) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3522833) (lf 801722100888190996) (lf 1105927)) (node (lf 31339370061861) (lf 1144052856904466556) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 7527172402059630149686) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1044951123972915250) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3260741) (lf 7674638258362913259556) (lf 1171471)) (node (lf 130304007577765) (lf 7379409281792660979736) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 1008916275747618888) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 6493893499862860808200) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1253525) (lf 3416479) (lf 1044936275599491114) (lf 1253525)) (node (lf 134152768077988) (lf 6863008537417445982238) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912858284177) (lf 116010288283660) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 1071931485487333384) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843104910) (lf 1135014320024813612) (lf 1044939574134423612) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 900812292504485928) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 1004403882979688484) (lf 14564368537) (lf 14564368537)) (node (lf 139105000128748) (lf 855780690384781324) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 22541129293831) (lf 3490079) (lf 1062939682751217700) (lf 22541129293831)) (node (lf 101716705222823) (lf 8264898028930557345808) (lf 101716705222823) (lf 101716705222823)) (node (lf 7822338331541218279556) (lf 7600923351756606799930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1071979319209607224) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3539279) (lf 1071946878650122276) (lf 1187857)) (node (lf 16040583311) (lf 9297933715856727310360) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323595) (lf 1135020364117508174) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 882793497022201864) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 878296495538143256) (lf 1062963868517138474) (lf 12282224791)) (node (lf 135802505339063) (lf 864777997927317534) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 129756532932620) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 78068144259084) (lf 16980549875) (lf 16980549875))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 8560172060188781084734) (lf 123708011454617)) (node (lf 34638576148511) (lf 819749698234925100) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 122606687060006) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 107756703416332) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 794689) (lf 87970460172302) (lf 1597573)) (node (lf 15369314469) (lf 918844286085726280) (lf 15369314469) (lf 15369314469)) (node (lf 12819292319) (lf 918828890037256236) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 127557509644330) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3309867) (lf 129753110380604) (lf 92919001391241)) (node (lf 58827831877675) (lf 8265006115321614434320) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1099000917376532542) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773257) (lf 3228003) (lf 8560090982201348735014) (lf 97317584773257)) (node (lf 106114751766697) (lf 9371846792941266337816) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 950356287525617672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 855758700152176648) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161560200) (lf 1144021518340046878) (lf 8560172052492199690288) (lf 7969822190145161560200)) (node (lf 11511308769138242404392) (lf 7084324435803647606824) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777875) (lf 1004393986301149204) (lf 1777875) (lf 1777875)) (node (lf 66528306077753) (lf 90162772344844) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 855761998687207438) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 116559172272212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691389105) (lf 9372080991117006307372) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 1044957720908464176) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 111061010333835) (lf 3178813) (lf 792723697592254500) (lf 111061010333835)) (node (lf 59926403964941) (lf 927820696129224720) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 9298113881832055013440) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 87970057125896) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3228021) (lf 882802288551657514) (lf 1220629)) (node (lf 8929061901273685835922) (lf 9372080980121890029592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 1071972718918615048) (lf 44535388905489) (lf 44535388905489)) (node (lf 909393) (lf 7010591485112017682440) (lf 909393) (lf 909393))) (node (node (lf 14765260948) (lf 878304193461829676) (lf 8560226096787239862322) (lf 14765260948)) (node (lf 67624193466427) (lf 7822257249148155150376) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288981) (lf 14966587452) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 101158828195852) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 7231916391796985692180) (lf 2617434119)) (node (lf 57728185999397) (lf 9297843639466133225488) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734143692805) (lf 8265069186607118663734) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1098994319501459506) (lf 1892581) (lf 1892581))) (node (node (lf 9961593089371192508422) (lf 3408201) (lf 7010564478907416199204) (lf 9961593089371192508422)) (node (lf 15839133869) (lf 6715371531134182948888) (lf 15839133869) (lf 15839133869)) (node (lf 13893197963) (lf 8265069198701746569292) (lf 13893197963) (lf 13893197963)) (node (lf 128108541313192) (lf 7674485120582419595272) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14295408773) (lf 878285499884830736) (lf 107756703416362) (lf 14295408773)) (node (lf 1499191) (lf 819742001653530654) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 116010825220108) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 8560145008904202862600) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953329823) (lf 878307492667850806) (lf 1062957271447273532) (lf 12953329823)) (node (lf 1423172670715281452) (lf 8265060171711282511912) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1008925627771322520) (lf 1044957720103157796) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139104597410012) (lf 1062946276330831884) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 104464342564906) (lf 22541666230281)) (node (lf 101716705222821) (lf 7084324422609508073488) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 9298023806540972556346) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 122608297689148) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854089) (lf 3490133) (lf 8707718976887310499876) (lf 26939175854089)) (node (lf 130854635831438) (lf 7379517368183718068248) (lf 130854635831438) (lf 130854635831438)) (node (lf 130306960629957) (lf 9298167936022699835476) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 6125057697579801018376) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 8560090987698906873904) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 9371846796239801221150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 134155384815628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 936826793187459084) (lf 16980549845) (lf 16980549845))) (node (node (lf 303139) (lf 1144021520219095098) (lf 8707908145663846449220) (lf 303139)) (node (lf 11732696719620923932726) (lf 8264979109117012951084) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056403) (lf 1044957720237375526) (lf 2056403) (lf 2056403)) (node (lf 8523849793) (lf 130849266171916) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 747675607495917582) (lf 1597575)) (node (lf 1368103) (lf 109964249989192) (lf 1368103) (lf 1368103)) (node (lf 9371810785588751548574) (lf 927836089292013612) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2072797) (lf 130856849883178) (lf 2072797) (lf 2072797))) (node (node (lf 7379382255801213173892) (lf 3211569) (lf 1071964474192019524) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 7527172381168909221904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 7600977398250670227520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1098994320709419076) (lf 1892455) (lf 1892455))) (node (node (lf 792721505079378056) (lf 3211625) (lf 882796790993616934) (lf 792721505079378056)) (node (lf 864788446778294416) (lf 9371864807339775852568) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 950360685572194312) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 6567833598545164107784) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269907) (lf 878304193193394216) (lf 9003056039848619868208) (lf 1269907)) (node (lf 12416639145) (lf 9297933724652820332584) (lf 12416639145) (lf 12416639145)) (node (lf 1777815) (lf 1004407180440879124) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 90163980304396) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 1062927584633257998) (lf 4630814725)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194036617376) (lf 837769594302578742) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764448) (lf 1071979318672736304) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42332338626565) (lf 3162431) (lf 855774093314965540) (lf 42332338626565)) (node (lf 33538393350157) (lf 1008885489422041104) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 9371954901322555981888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258185) (lf 828737101985054728) (lf 7047258185) (lf 7047258185))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 1071953475719790634) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 7379454321087469649950) (lf 12013838485) (lf 12013838485)) (node (lf 6510223433) (lf 14161281036) (lf 6510223433) (lf 6510223433)) (node (lf 7315726385) (lf 8707691939896383438856) (lf 7315726385) (lf 7315726385))) (node (node (lf 10551960982613777399822) (lf 918828892922937388) (lf 1062950674377441336) (lf 10551960982613777399822)) (node (lf 67624059232299) (lf 9371783751342576058408) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288969) (lf 127557510103144) (lf 6510288969) (lf 6510288969)) (node (lf 8389566573) (lf 114354578341900) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 882786895388966932) (lf 13355786375)) (node (lf 57727649128457) (lf 9297870661063897497616) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 1008906380142968886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1004407182856798264) (lf 1876131) (lf 1876131))) (node (node (lf 113810124972175) (lf 3375437) (lf 7010591500505180471332) (lf 113810124972175)) (node (lf 11879637135) (lf 8264898033328603856920) (lf 11879637135) (lf 11879637135)) (node (lf 44535388872717) (lf 1008918474770874444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 6493920521460625080328) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 900827137522073616) (lf 130849266171946) (lf 2080579607)) (node (lf 34638307680295) (lf 8264979101420431556638) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322190992) (lf 116011227922444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 68727329415253) (lf 8560226073697495678984) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805780625) (lf 107214598504502) (lf 1071971067906097212) (lf 10805780625)) (node (lf 1423205656265465900) (lf 9298086847040151207976) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 614427) (lf 122606686912550) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 855781789896425484) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 96767761154096) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 9371720687753653223440) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181895) (lf 9298077849736501100602) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 127557509644348) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361882121) (lf 3473751) (lf 8707800041680603316260) (lf 44531361882121)) (node (lf 4362477613) (lf 9297978751853001097240) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815690) (lf 1135030259722158176) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127590605) (lf 7674584199774221926408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252196339615170568) (lf 1135014318682636312) (lf 8560118009296671146032) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 8265069173412979130398) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 122605076299790) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 792714901499052044) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 140200686117051) (lf 7527136367765052981292) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 116010288283690) (lf 2056347) (lf 2056347)) (node (lf 1040481) (lf 936856480001851404) (lf 1040481) (lf 1040481)))))))
set_option maxRecDepth 524288 in
private def p31596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc793523b88961a142b9845e982b17342c2493b89ee13c4300464b89923c9c32589379d8e0afc7a4482d9292228a413c82d10c91f3e413893a8c971f3c772864b1e763d2491d8f6506723c6c79881fb07721d3c093832f24d620fe453893d11251f5e93d88a28f9f192c1a28f3a8e7f1f3c2f487d68c973d2491d84c91e4e10b4763873f0c8e192c78d80ad053a223c40d88b71e923d94411c7c107bd1cfe7a4923b1eca1f0439f476b80ca16ca39fc73f0d2e3b1c2648f271e9210b491d8f65182a1dac19f8f1b1dca07ec056803507be22dc45d88bd10362084411888f126e20fc14e80cb0ca213643b4856f0ae63d6493ec44d08e91dae2648f271e9210b491d8f650096011c7ac8ee50ae60f7c45d8821126e1e543b54c159e6207f42648f271e9210b493e8f1a8e7f305410d873ea3fb1aa4369473f9ec21324793873f23fa3d7c93fc6a90da149d6225845f0ed2233c4978938982b3d2491d8f65247e49d47ac80471dca15cc60a527d877249ac92c83d8a4f7252445b527985d63d5293bc82111760f7a93ac4c91e4e07fc10e86910d2e3d7c39f8f60a47713247938f1b03f60d1c1a08f3b1e623d24763842d0772497a494d23b053920ae4158928a4e7252443f48839042220a48dc6551056246a938c6dd053549be372926d8dce1802935c4c91e4e3b1c934c0ad05520a62923c8811173252c44844c99172132416e8f548993491c92084c8a48f07ec78d52419e36140e1d98f488993132477292471172099c91f8f590a063d942b9868524823cec7a48423182a1a5c3e083db1176208449b876b0f2e3d7c933c6af0da1140e2648ee5248e490479d83411d8e3cc47a4812707620d6421183291146206c45b850307ad22e645c8f48a4cb049c19448b991723c6a454c8231151498e0d183c89173491c9208f3b11723d542118f0b03f20ecc763925f815a0acc1eb829924b3496c45b48b99e9222e4919cf1b05663b1a778c2e31dad22e6923924124663c6c77888b91eca3c2c92392411e760d04798835b07722fb42068bf491733c2c2648ee5248e490445c8f5f04f648fc7ac857324b1495e92d883a91733d243e0924724823cec3cb867909923b9412586a311721b24246925f0ed624dc41088bb24ad4986226804b0d3a11c292bd2472482495a92fc56f0ae63d6492ec44d00961a7423948b9a48e490448f881f1172495e7a48ec72466495a42cc1f90445209e4138858a4b349647634c159d8e3d646958f6109fa13941658c150c32161a92dc949111d49667a486851e7648cc3e087950ed624dc41088bb24af0f7c281c2b31e35132692381ff008e140c7b08697043a09ec19f834b1ebe3d247988f650cf21f0426452559102494e4a588a489931d3c0fe92472482132479d45039d8e140c78d44c98472099c13d8f0b1ebe0d6c3cb8765126a206c43f88a309924926004832c8a0702b415b92491e9113f628185e709f9494690d81b4a48f491c7ac869d059e3d847a48ec71e36086405686dd05464924772924b1e620d047b2867f1eca1f147728035015a1b741518d2b24a2249e37b80cb124e21064838840a4a3113426c847108ea493e2e6924d8c321612925c035089a02b40fd83b9024e0a7c447881b10762144065814309b215bc23a52498dba07ec1a2833f06963cec7988f65077219fc3e2874f053e223c449881b104222dc49a88a707b21d941c2832aa48f3b1c78d80ad059e3d8436e81fb1e920a8c34084e50072491c79883b9053e48ee91d888ea48f00e4225833f06823b947b285730196117c921c83d119b24f4466523b903648ea920c277247e3d64921802b008e3b9419c83471e623d947a481fd024e1d3c2b9814324822142922c0ad056e032a921c277247e3d640ff821d068a0ce41a386750d2e3b947988f651e923d84093857303fa1d3c3e28769126a490640d88a3065e0ee478d523f83fe012c34e821c9de310ec778523d927a21da91dc83b0195245e41089170ca91c4630685cb0c791c3638686590e2148e60fd8055044948de423923592a2219a918c80519352a8655085430a6a48c2550d2352462149455052358a7a14cc6634ad7871e0e141c88ad695eb0e241c98af4a38748d48e18427237548d6215842f239948ce7a4842f1e7548c6555852b153d48be02986a3044948b65ce86c5181d48ae149828b0d221b3a914c62b0c721f9c2fd85148db31b6459f86c316e9236e49988daa44f18ac2e885590c791b6636286c116811b5e36c86570dad48963158549099e145a0e5c19d0395484e3169212a44712cc25385b29abf357c6b085b2a4431ba439347558b6618043aa86730f661e3a90fc3cd0f6f1ee43db867289931a8c11344c38992166c261521d889a15fc34c84748dd719e43c986c88dd31bac3748600a437067c0d08028a433253c47952178c5a120426785470a2d48563d783caa427120428d52118f6a1faa907c62b0aa6183c31d4f039e063c841258f28a41b187c0db43c78302065e433895110b906460cb859f03210f161e385ff0789482e34686cea4131be4903c6ff0ce5481637d87010ce5480e0d281cca40316b42ce809b098917662d8859d0136053c1d581928b1315942c485d90af147fe0ce81cca3fb3d8c7b0872f1e4d47ee0fd83b305353e8e0fb820c9d8b3e8c01b80311d893e8e7d1802d1df9) (ReplayFast.packedGroup 6 0x3d8c76b881b8dbe49e2137c26f1e160b7c76b8f1b015e09bc7858f4905ba206a942c4c91dfe07dc942481b8546132477f81f71eaa0ecc14c888f1292206c763426f9e360a8c02b8f3b09923bfc11e826f05c63b5c945c05503ee4a2c11286450c9a082c3b29278a51707dc43f88811292252c43988910416191c93c426f89923bfc11e82a303ee3d541ae8f4904de252443992858dc2082293bd27710ed4a0603085b2a453166c2ce9228917b24bc45e5279815e0a7292ac6a52539488e30f87d0a3f7185c3e8426f90fe223c1374d2989923bfc15681f71a520a647b180af05ce3b5a778c6ad098134be1638f488ecb496c439405780ae0ebc2648eff03ee3d2478d833b067a0ab47728f6500761a1c10888731292223c76387650531234648388d09a5749cc439493983ee084248fc877127a22ec1ee44758906131a1dec2411e150da61578ec680af132477f8f4900ae0d9e1628ec684df0ecc14d82990c9a001c11441318dba1bda02bc3bd09923bfc0fb833d1eca1a1c19d8ee50076084443d890711a221e4497885710ee24f441e88731292223c7a482031a5634bc763826f00ae3c2c49c82411ebe0d9c19b8013004e049409881430ade15cc7ac83690d1e11cc91186ab0ce50da632c891f09b211d21b3c4c91dfe0cf47b2868706763b9401d8d2b1a5e0d9c1b486d7091a488c8fd405780ae0b8416e8f631eaa34a478d493986763b942648eff03ee0cf47b2868700760844439894900ae3b1c447887f1e92132477f81f71e3602b414e925f0c9a0ecc91c8ef11ea9247e0658765815a3c6a137c33b1dca0ef42648eff03ee0cf47b286870076084443c892f10ae015c1018239050a09bc1cf8f5f1e160cdc0098027024a050c2b98f590ade1a8c2648eff03ee1a1c01d821110ee24f441e88751296247c439894910fe495406584d908de123437543bd867a3d9419d8ee51e92015c1de8765050a24e292ac4c91dfe07dc92a476586763b947a4833d1eca0ef43b289398f263d7a3a6c48500510ef63a684c91dfe07dc343803b042221e44978939077924de05680ca8ecb198c3abc65b0da10ef63e0876480af080c2648eff03ee34ac6978f2700ae08e411d82531e163d7c1b286af046e006c03383bd066e0cec19e865b0eae3b947b2893700761a1c108887b0daa241c246922311a247ee7ac844b0ae611721decf2709923bfc02b823b1e1608e41b2820304a63d7c357823700c63b5c1d7833b067a3b947b2803b0d0e3c6c0fb82a5015e0a64449893d10ee084202bcf27077a015a696c7391ec522b636f829b112624f443b820a877b3c6c7a484c91dfe0a941de88731292223c45680af1dae0bb41748f631eaa34a636f91fa915b132477f82b903ee0a7441086df076649e47b140579e4e015c4a488731e920ef62648eff05720ef419e8f648dc3132477f8571806e3b1a1dec1f70d0e082a02bcf0b1e4e0dfc19084c91dfe07dc43f888f06760cf47728f491eca0ae478d925f077e0ecc1de87c109923bfc0fb803b041221e449789390d0e34b46949281053a193432886e1044608943b2876900ae1e042b883610bc222b44a78904a50302b4763527b815603cc061525f911e21fc14d82990c9a49560038224914b0a9478d482390ee24f445d83d6904307dc1528298903702b42648eff006e07dc439881b053a191c108481b90e6132477f80371eaa07dc4498821114e206c785821104121924343823d1eca3cec7a483b3067a3cc41af832a9037206c7af86af10e6132477f803703ee0844104867504721b4240dc87309923bfc01b864b83ee19f4108450380924872264c5030c9609b47af84c90e8e3c9a0d4c6e30e11069e0d481a70051140e28183391035207e0fd83b3084a497a40dcf311e16192c11c8f1b03f61324281827f1ebe1a8c40d8891103e2204111835f1eaa48e476b8f2705de4a0240dcf0b0c96140c13f8f5f0d463c6c93d8239252a07ec14d82990ca2001c005822524aa0cba281cf0b1e3607ec93d864b04723cec41185031e620d6c1118881103e22444528f4907724a0c328829a8a07192c11c8f1b03f63c2c26488231e764a147aa835d044621fc40d88b71e4e10a493d83410a064a2a942c4c91e763c9c94688231e163c6c93d864b04723d241a08f65250a3d8436e87c5253a206c45b83dea50b34bc0ff864b09920a4c348929f0d521b8c942870925424a6c38552a18bf61eac3f186730e4e113c1778516a53f3d8c26487391e4d4a760fd887f111e089494bc0070539208e7a48f0b0d4a3d8c3268f1b03f649ec411829b053a140c05792971ea949263fc8396904713247938f3b085a208c3258f0b1e3607ec11c888f1122206c40f88b111020e5c110800724923cc41a087951ec9208e79d864d1e161a947b1835d1eaa3c6c0fd927b1046206c447829d015e4a5a94dc61b0fa1208e79d8f0b06b63cc47a483411eca22dc2648f27085a49ec41152999ec64a5e1778ed6a52b0ee47a452499e163c6c0fd927b0c9608e4326864f0d460a747af8891112609fc40f88211e762204453835b24920882949c893110648e2948c6df1ec54a3e45b83d690332064006528d885a3d22945cf491eca4a263e083d8a50f0ebc1eb8f48a50b084c325528383f20d6c195489d90fe252444e8308a5031cd47b1481d903a003293dc4c924d7)) (q (ReplayFast.packedGroup 6 0x185c0a94f03a21e098478152a38c361f4a0a5c15b0295493e2d785ad06ed0dd6267860086e70dcc2d8837497431e2c5ccc62f255516163bb8584812318ac5cc40878122021c0144b9f8c5e1ea43c584050fd12e762b3924e9737159422a85749733174c31f4b978e3a4ada56ac3490361298e5ce8a63100a2e7a531cb97173a187c95c8b9b0c5607a432086b90b3a17442e98b9915aa4a8c5d087a90fa21f4c3f386930dc61b5c38586c10aae298c05292bb80f23bca47dc95111f6165295cc81117394ade3c287890ce548760eb921ca56b1f44959c7d30dc61a4c385521d8c5e487420585b10fd14ac61908360a49b159c92652af829e4ab630f81b091db24cc4764b97973a204c5cb52ab8f521fa2954c079030147ee3bb91faa54f0ea40c852a58752111a951c7f917394a3620586310f6a4a343f4415382a61612201c19d08054a7e2b58600a5331abc36952978f561f4294ac07902f54a1e3189286a52316fc2a08634a51b16a42d8928787fa480a438c8c710e14a162ff87d0a4d70d84457c945115d497e4868861928a21820a5c14b0051495630f9240a4931844920c7af0fa148ce317840b039a17fc3f44f6582c20fbc7b2521d8c5e102c8ff48b39166219a7b2c5c30c46066c69681bc9ec71ecc3d886729ec31a2c3694f598ace18542c245818ace1612230c4610b013cc630e854b099e13ea785c68b0e113b962b385809daf079c31f4d2f8dc60d9a696c19702f934a60af888e814f12142d940a5814a003c0534b958f52253630887d092530b841bd48f38e3a1c8433948d786620f12462c61f0fa522fe19883c89167254448444038c62100c0b781cc904716f42b28822915b244446248a5813a1312103c40f040d21fe315887e914712042634891929e2532447c62907ca066c0de487f8c2618fa43bc4a310bf23cc417c94f11ad208e2bc817d104323cc4a7885e8e231aa43f346e181aa042235cc6110c7d1ade03581088d07219c4a888c28ceb18ac38843f78b8618d2106c03f041909be30a84610b05088e041887f129220ba108c6b90d6e16ca103c7b500af1e2c3f4400989923bfc1378f27114a0da41378f2700ae3cc42648eff03ee00247af8253250a21cc4a4888f1146081c197800b10423c6a103c26f1e4e132477f80091ebe094c94288731292223c1b481f70ca2088a004c4c91dfe07dc10380090cea1a3c108803f1eb100260048f0b07ee3cec1399266840f081c7aa826f1e4e3d24212836910450fde1038f5504de3c9c7a4842506d2015c79884c91dfe0d64127928510e621d44a4894b117e22cc92483f6801309bc79384c91dfe08ec02b8f31040e3d541af836903ee4a14439894910fe228c1108009065115c6416887288531a2c3684369840e49047aa43678d161c2a137c42904de081c7aa80571e62132477f8f1b078215c476b82df1e160da41af8893127a0d9a1b4c2071eaa015c79883c109923bfc21481f706d20a6a1b3c64903ee0d9a2b8c2070ae2132477f842904de19f47af86831ec2033c95082f88ae310a41378645040e3d5402b8f3109923bfc0fb82e105ce3c6c7858ed707820d7c02a80af0452491c1504429840e3d5402b8f3109923bfc0fb864d08523c2c1af85711ec60b9c78d8ed7078201541148881129622446948f488ae31b7c78d442985c24a4478d4367914e0caa137c6e109923bfc7a4836700ae3cc42648eff040e3d541d881f7042221cc4a4888f04470a6c78d420789923bfc78d83690446132477f81f7040e24f444988ad1e4e08ec78582eb05d24a32103c20710ee132477f81f70ae1081e45380571e62132477f81f70c92081c7728127252a0cba103c4c91dfe1a1c7b286891eb2088c103864703ee012490e84d91d8e02b4494422389923bfc0fb82231e160b7417582e91e4e3c6c7b18ed7054a206c449893d10ee4a12111d2a51e36132477f9285251621cc76b894905de49547b140579e36088c7aa84291e1634b45ca88731292015c79d84c91dfe09bc793824f24aa4a2c94c422388523c2c6968b9510e62524447887f00ae3cec2648eff04de3c9c12781f706ba088c1108f1b0c9a4a5a214c4291eaa34b45ca88731292223c2648eff03ee0bac174928d1e3534b6137926a88533c6c02b8f3b04de3c9c21484c91dfe093c1528b9510ea252c44f83091a5a0bb476b80f31d8d34b66968f26972b015c79d84c91dfe09bc793824f250909be7a492331e3634bc94288731292223c13788ad85ca4a442648eff03ee0b8c94f426fa54a09bc2108b95075e22b47a48823250922b61d78f1b254e223c4a488b708424a1a137c26f1eaa22b492f92a2a54f015c79d84c91dfe07dc11e8f0b05be3b5c0578298a547015c79d8f4908462fb45cb8389180d497e1988b94915b2e541d784c91dfe07dc11c8f1b115a3c2c951925e915b08e478d8b95075e132477f81f704e23d7c33e82e1115a3d8a5cacf5504de015c79d8b951e92108c919831117ea0ecc78d4b95972a34be02b8f3b09923bfc11e8f0b04ae3d7c69792a11ec12e567aa826f1e363d2491983b317294a969198f48a54725244399284a5431a2c35782710da134be2648eff0d06015c79d81f7047a3c2c16f8ed71a5e3c6c36e80af053a224c49e88770ae315c41084d2f899234bc77f529fa4f23b5a94ec42b0729495636f9254a51b) (ReplayFast.packedGroup 6 0x2d1a998c059013d4cbe0af932d81aa24f2995c7b50fd14ca63f487e707c21c4c0e0850f264f23b443640a780c2029a991c7d30fa2180434986e70e15208635e84c48eb320840bc43358f0e0cd43ac52eb95ce4b7c6048611180e17240ad8a7726462ffc29e92750c76300c2e8860917fa01e43608455260a128c3ca92eb11b94c8e57392df03b22d1c0af8c090c22301c2e4815b14ee1fe4907863b18162ff42ce87a9264601e43f483e1038221ac430931b08322fb22cac59511b61282975c82725d54c8e0679322a64b010404f532381aa300426787250a314c16251885f90be15d20b5c16b26094c8643588eb12794c7e2c9849ea63b17342c2531b82c20e2c0c05319808a11ba97fc6930e11056e0ad851f25fd25260b88948a62f066498ac13703694c4e484923503754c3622a857709ce48be47188f482b74bfc96f855917fa301c3608551180211e457385c70aae2ffc917930d1812184496a8c030b961ddc35c815b1dca302c32b86590d1e1c5c39390a6a5ab182422a92d50aed4c463fc8c0aa61b3024308930ca61f172c453530d826e06da604cc09180d20be24e882f09cd24be309892ea6170dcc0de416982d200a2984c45521394c1e5fe85d10c854c161998134a607133c28a53018c22190297fd22f25be4bf63098640a5f7177c28652f98cfa3e8a97bc7a90fd530264028c088cab209432a437387c20dcc5d08c0aa5eb1844979c5d10c750dce1f083f306e62fd2978c68f08e14a46410817aa4f308ac1bd52758c1a172c31d52718c3249a60ac8777250a06d2428c81910a149963d487e6a4bf1334285522f980e079c4088c0486e708ac198837282b73b942c0815b08e13b5e277860095eb183c31d49518e2e142a4a7c60d0c7d252e02f85b2929305ac01449458a4a1bc44a1c4e70a164ae446f493d8c4a497a499c6e30e1524c634292748c47188c948420d8d120832497c62b1dad248e0fc9278871f0e3c57a491983fa499248ac24d245d241e0fd9268920b07ec93841bf8c5206fa110c1f904410cb60fe832c865707f4195432f83fa0cba194c1fd065108960fc8224845307e4114429d83f60a7214cc1fb05310a7e0fd829e853707ec14d42a183f60a8222dc44b08b51176225845c88bf112c22f457b8aca15ea105c1f704151436312850c8af315942bc45758aca15d20e1c629038506ee31481ba838318a40e047df8c4e1f7a288c6250a21142e312850a8a1f1894287420f83ee083a104c1f70411215649e8854906724f441948ff929623fa40ec94b1039232e4a588ca90a7252c4294875929621d2471c93311c52136499884c911b24cc4464829928a20a2445c9451115240e4a2894291fb253c47e40b1929e02c2470c94f11c117864a885e09183230449849019182248a469c8c111a521164838844906b241c41a48b5925e22d242bc92f10ad20664a488188cab246432a48ff922a19522f0c9030bc123f648285e08b2b23fc2ca483992021652414c8fd0b2902c641c80b0801b20a400652ef8d46089e0fc8226a5db05940dec629037918d62e186158c4618d2230c5cd0c2a1182388c62f0e211ae631786b8a47700f491d481b83f6206a0e5c63103954846317921088db11342364473889a11ca3acc56b0eb104d62b68134843b07fc10e4237840208da320c62b0c8118fe315863e8c7b18ac31e463b8c5618ea2c3c5670b0d160e2b3858288df11342374471889a11c228bc62d0a2d190e31586428917113c24545198c5a146228ac62d0a29146e316851a8a3b18b428e47ef8c5e1fba3f3c62f0fcd1fae31787ea9dff132477f433784060cda8ffc63123fd480e3189202839b18c40e641cf8c62073a3f4c62f0fd11fb631787eca5b3174496c440383ae100a907c5d1241d239e23284fa90cf4b7c5738c070b92298c40286c30ff2302460587a911ce29dc18f8077060a4bb4309862b0ba218fc31d81d9168e057c43348e78c2618ac0f392271dae19045fe859d0b96147c2a8855700fa1f9c6018c0117fe1c4c22a862508f2133428592cb0945219e314851f0c56483c2a68bff1802133406a8109108e254443388e703760704287819b07c21c4c3ee8bf52422302a976c0a50dae3ca2975c1d925d606020e8c63103a14bae0af8b46a5d31bc484552e78bd217fc0da525f8376177c28643f78b86188c0c0925f07ed4b9626784fea5c7046405252dfa5be3012388c7890e214b863d480568b0b18642b381590b094b7e4088c06a5bb18b424085b2a5b73b047d6824d1fe54b66315860f0aa618f2417c82f11c14b5e34886d2a5ab217c24e44f98c1e152427c52d38c52057c0de52d190c20602967c801102630d2966c7ad0f5619ca955c5ff0fa923664a288d8915b171c0c0486f90de22b421a4a7980fa29e2887d2ab221e30b2955c8152555229e31586b8883724f445341538b9e054a02bc6310836015a965d2b911a915de2b28576a5931b8c95b52c788f21282962c1ff069d4afe1a792bf06a1209600689071049054e3bb8152a587057c0be52c180ee0602103c62f040d4afe023821c9223236c43148f7922223da463c10b109f231c42752bd90c2212a95cc95111cd060e3fe8a7e82f3060c2c6817890cb2194312850f118e23ba230c56708c109be2b3826ea5571ff4618510f900630d260ac5670c2e1ddc60a41538ace))) (q (q (ReplayFast.packedGroup 6 0x33f29b9c5fb0fd505b60b0937282d305b40b449518a6a133423c8950a70f183c9c34b118b7617145885233839a18fc2ce859f24654e363fc938e839b17ac2f4840b039a4e329c7c80515914e3620587e8a71723643c9849ca71317442ac86428b2b189423c8594a70f155c32053858cd21c2a9bfc3c7168d4c369b081c2a45f182422a922ea5d711e497552d5a5aa32443fd8c88a5ab1fc44038c8aa16f0fc41fa8b608b83170464542a5a16e0a9496a9135058a3eca152c2a505760ae47dc52d5855a0abc7e650b7a5aa432c7cc82b3216d4b5696a8f97057e42f296ac2a9054e3e7a094c12902e545068c68fdb056645024a0c7f9191517061f78b8c892717049bf448f8aca123c47888f9243223ec413894102fe124c3ce4d2d987a1fec621494782be34b49694589809249f22bdc07907ed124630484cd25aa1cf4986448f8aca16242bd849102fe217441388fb128e123a248c491093223ec9c1c93f0f394bae03c92eaa70305940b08ad0a6ff16ec2e48b24895312dc25485b2a6fb1ab435585b2a6f34de428b537b964e170c67a537985de14529bbc7f918c501b6346806ca4ef49dc105537582c205f22bbc4550aed1dfe3bf878118c54dce0af8b56a6e302bc14c536f87f60f2a809c31705b5227e45c889e9edb3db476680fd20254db63f88aeca6d722cc9a04a7980ee29e29b4c197168d4d9e008809ea6cb16e4986406d8d161cfa006c91b00da00329b1c5130ac14d869938510a6bf2bc43fd8aeca5830e4c960535d8f52068c9adc3ff07954d56228860098634d5461853598d361dea618cc2f18621fc46165355a6aa30dc3fd8c32a6af0e9c1495355900e1fd461a448f891e1e729a9c3e108814d4603d8108a69b100422053418c0618524b6c0b103d225b299fc7a908724ad43f5533b8622029299cc2e108814b7e20487250fd9300e7b187e697f70fbc0cd8909246a4bb2574c7f9186125be40892de92db02c499b896d12de30c43fc8c2c92df270c4e28bfa92db20443ff896d173e30d24b6cae912da25bc5788bfb88124d2a574cae926a2300c615933b267e2fcc5fd86030a8a066c1f7861511664b4a601cae92672309c9a085450c06300c9a65351986a0ffc4e689c926954d3e115828c917f068c3d788be8d9b1b2c3668672a69b2e7c4e689c917de4d2c1f083ff25da066c5fc534ba6961ea430f87d30d262e6496487eaa6971ea491153498dc619ca9a3c31108814d16008861d24a12b9e06a8ae70a1d4d0e0dd819903694d060eb8b48a67f075c5a6533d81aa06ea988c19b26214cee0f28a7ea673079453d4c25801e08da574d33915d2170c61253398b7a16dc5755337a66e20444028c2ea66f30b496fc80b186521f6469887c81634b7c05885d310fe02c40f192dea66b1c7c38d8672a6671f9c3f4871307c24ccc288522f8aea48bc276533391de21c40df4bfd97fa06ea997c69908d94cb62698500a61f1ed43f7530b8b5a131a965c4810a294aae06a81bea4bf11e492f4c0b8c3a3cc42678c0988e61a5427f40e783a2038e07180e70051301e30f92ab2559301623c932c980722cc30a4195812e0652600c69d24f9243e476890e97ff15e490c890b0c292ff62c9850c968f0fbc0cd92ec95cf177c0dd4a778902157a4a7c5cb129d21963d787d282b716b428e40b181622b9c2e48c0681634b7c0ad80b1261e3022285c15f01aa21940be415b9806302496f8c07265e2ff43608ae702b629dc03c8c050c3e142c2ff8b4717fe115430493050eb61f425a3cae70a1606745a3815f0bfe06640588c0925be301c9978bfd0d82056c53b8079180a187c999859d0ff2190460585490fd230041f08479037a128446d886c8a1702c460492df180e4cbc5fe86c115ce056c53b80790c56301430f930b10ee2ffc99985970b3a1fe43208c0b0a921ea43f38c010c021c4c23c84cb09424b2c285487788aa182443b8576a66702c44538c08a65f02c460493218c3e26e2988c3f325a54c2e60480b1026e4ab2983c61f0365301628f80b102b629dc2a28543260e3012975c15f01aa05ec948c86126412fd630981b2839b16c40e649bb88f203544dd932097db4a442bc49bb91b212824dcc5d10c7d237602481ae91ab05640da48678b2606021e1c5fb0a010dce022809e816302c46018c0925d64b7c31c858481634b7c0ec930b0b464cbc5ff8ae7180e172460492eb25be18dc315851f02b629dc4338b4702be4c8c5fa819b016230042a68bfd00f2115436084a311aa237491a8827037a060498d837f06e62fb2058cb4725be18ac975863718124cbc98585a302b64c8c5fa819b15ce057c314877d17fe18242b28c070b92147c53b8867047226ec4dc84cd01aa06ec434886b10da23f443088af105223b43cf87a308fa11fc2878c0b0e261e2c3f58bed07c20e2c98d836306c205f40388225024e0f0c440881d017602c2985d2df03b24cbc5ff860915ce301c2e48c0925d64b7c28f815b14ee219c5a3815f262230042a68bfd00f2115436084a3260a235446e875b246a209c92a818126362fd41bf8bed03364c2a988cbff0c12159426680d526662fd43d7932926214cce314819b037621a447e879f0f464ca4605532383461ebc991532fa5d64b7c28f815b14ee2b9c2a9854917fa300403c85c708f2301c36084a111aa48d495c932f03b2) (ReplayFast.packedGroup 6 0x2eac12c82411e092eae88b823f1e6527764ee8bab228a0b147da4bab855a0abc7ee49dda17243541598f9a93a7274c87482af1fe1274e15982ad1f4927468ac8fbf058a43024dbc355025a0cda4cfc99f136e3ee41588f9e936f0adc9e2499f9fea43b4157915c9337266c15982c52189266e7e182ad1f51266686b83b3217125ae120820a8f9746d41d9914886430adc8ee400597321e245cf893b000a080411b801f269500163d487eb17321e24847893b0852001437190ab12d626643e583210f0a16b42ce83c50e4a266c4cf86c313e227cc95b92070d8a1dd434a89b718f5267e49d896b133e26749a549b78fa212fc308855f062a0a924cdd123216a0ab4884496b8f521fac84786e30f962e643c48b9f133643344b58237074e4ce24cdc65d0cbe4d2a4ccc7a90fd61f2c8fd80051f9e2664170896a93330c843d487eb000a423c37183c517321e243c289b717f21c2c3ba87d10c2241b24b5d037220a0ec4881471d8f1208dc38e90cc8f971ea44628b990f121f2c214893b874e4d1a3e5c7a90fd61b8c49d835f000a0c845cc87890f0a2e7c3e583a712d61c2c1e2899b07820ec49e9914b0f3627744ef92068f971ea43f586e312760d7c002832117321e243c28b9f215626642218441069e1dd41e2870b13360f041d893d3217a0c543e5499b93a2274c9034999973200143d487eb0dc642ac49d835f064216745cf8999087a0f14453899b27a645924cdc35f13360f041d890bd04822eac5d6499992760d7c5cf90d126ba26644cdc99b174526665cc87a90fd6001449d86e321560ec44cc90df8482091c865499b8d8630fa4ccc44512760d7c0028b990f121e143d487eb173e26644cd8bad240e4cfc3088bab90222eaa868c0050f5247ec7e78b990fd61b8c85590df21a2461c1628fd4a1bf00143d491fb1f9e2e643f586e32156437c87582bf1f4d437e15c82bb1fe524ee0028b990f121ea43f5893b211e1b8c89690df08820e9c8558429239e464415c90f4a1bf24ec847912d0f521fac371800517321e2486f93bf062246028b2d3c3187d437e036869721bd44b63d491fb000a1ef42108fcf232601b434b8695225a45928c9cb990f521fac3718321078a00143c487850e1626dc9e98311085126de4da89b7240d46069e5821d21bf459487a82ad239d423e3d488c4a0db20445fb4fcf8842111422083a912d924ee3d488c512761ea43f580051f9e1b8c5cc83112156298c125824121be10f4836493b8f521fac0028fcf0dc62e6449d83112156439485f82b31f4141de0f488a692d7085c3ba834e92773f3c19083c506220c543e59077055a423a3e5c241040a1ea43f586e3000a0c845cc87890f0a16b42d1859d087a0d341a787750f961c2c9df90cd220e078409b86bd0f522e7c317921d035607a4300893b08a2131490386d912d626644d589a7133a0e2c7b2510783120272866c01d003e4ada7e7cb99000a11041d384210f5211141d491070fd61b8c7e790ab8d2e4efc10e4fcfa156298c3a390cd23020b147e751078fa61cfc30b834712da441c8c990f7058243928c9c2b9057a4742883d0cd23260b1c8c050ab8482091c86648a5803e26b436081e5114a268a002cb9f17321e143c487a90c3e1f4c9ed93e108521f449ea87010e0a1ddc3f586e3277e49f415187bd0842001493b9109220a440c85593d9220d49de19083c50fa60a8c3de928b27ae42fc8aa867d048249da9ebc35f27c60ec485e82411332266c902528b86420f148b293d327c900165cf8b990f0a1e243d4861f0fa64f6c21487d127aa1c0438287770fd61b8c9df927d08420012896d28b21e940de1dc83c12239001619083c527c20a8c3de93d7206e4f4c9f1928b06be44b40029122a517473c8f780058d12001281bc67d000a4f7c439925b105a4f741e0911d04824a2c81b82e70e8e46029eec29b0ca24f729efc67d1272082c01f8241223d00161dc83d9000a22ec45b923d24b624e4001829ea7af4f8415187bd27ce0ee41ec93df27ad4f9e87290b107824f961af93e393a2274c90253e1840208dc00f9204a7bf19441dc83d9117622dc20d925b27bb0cbc0058298800b194432383b907b222ec91e841b1272001419753db874e0c5c22053d987620f6433e803f117648f449c53d7916e496c14d53d5859e0d1c2204bff8b6e2ffa9e9d3d307820ec48ad53d3a39e0ee48b2536b8b6e4daa4edc9db13b94f4618d9398a79f152431d53cd83de229a9e5c06d0da14f267c582ad1f114f1e7f882bb23094f1616490bc93b720444ed53c3902230f29e0c9c3102227229dfc015002e4ada9dec6ab0f1d4eee0eb93aaa773143c9dbc5db0c294ed60eb84449ec71fac3f687891ec524460d181b48947172436080790302244425153b38e4a48429d8c1a303654ebe90287d2a75b17a42f583ca89af135c014426f8b9a09ba0dbc6610d9d055e30c8157036d4eae0ce81b2a7534adc3f653a781b2036c01440938342067c0498089005106b60d685eb036d4e962aa8122a7473d8c5cbc7e9172e1faa2bdc5410af5073e0d281cea743167c2d784c49f4719f47d1939f9a5608929cec31d273121f643e845a87fb0ff40e7539b833a06c29ccc1e508894e5e67680d51585481e3719206a72b186c9c9c7050fa54e46266850e96631fe4598538f8ff22b0a67eccf70ff6)) (q (ReplayFast.packedGroup 6 0x1fd41ec52078c5e18ac5f18beb0ff62f9a62dc5f30bc6235259cc5e30b320cfc1a0858094cb18bc318839d14ca316c59c83f3176146de6958d76a3670c2c16851b1867606d2751c7170a5e371408e8ea2a34f1ffc4088cc2a34718c48d18b4f87da0fac1f38b4ea34718bc31891a318860f945ad51a38c5e18c41f183e916c926a68ba9177061e26a41685193908249ea8bbc5f30bc645dc0da5191916e1f041ee5181885e10c471451778c5618c40a781f2a2eb178c2f981b2a2cb0d140da49a9935217cc2f883cd228b0cfc6b849a9842626a43158bc50c5e436e5e587fb178d26a610982191352436a896ce5d086638b2043c10d016e021a4d4c1ff0be617bc2d4862f0c5616ac2f181b502920d1419f837706f2445c11880b7005226c440189a8a1b7436c1098b450be618bc31885e3083e39dc0da833f1c960ee470750db842618bc3158bb910062efa5a2c62f0c62436c3178631168a2cf41f98bca968b18bc31883e507ce2d1288bc5a90c5e16ac318841f05d20de288ac3f507e22d72888c053216944261f78c78a20b107c16e8378a1eb0d7442c50d9815e0a72866c053044d41b6317862b0ffa082e40a88091a05041610582fb020a0b42684c6df0539082e8668d511a1241b4105887324b649cc1518d4d0dbe206c14e8007216a363e6c782e305ba35ea6c7cd8f05be37c26bbc0552169359602e80289a1317cc2f883e10796342269ec3a70519316e317863107e20fbc1f18b45074e2dca5a9c62d0c5e18c462d8b8107e22d4a62dc62d0c5e0fcc1f78c5a96770fcc59c4a658c5e18c459d8a65177d342687a8d50841707dc151820d0412082c018803b0cfa1a1c6b68d651a1234f486c8d76a1eb18bc318830b061a35346ae83b321b72ecc59d83ed177d43662bf89b2a1af015411250cd820a3512864c6a90c5a18bc862c6e30e4d42d63528224a15b053c0f090769ab31bf43394d55873e4d3a5dac39d06f52b661a581b494cb0fd45d141059a82084c2f985f10c5e18c46a68d5900d635746b88137067e06241e68d5521920ee459d8bbf15b2057c2e1817b10c621340828a65100607945d941058c5a2ed48568531020935c62f985e3036935666b88d4d042617cc2f8862f1aba0b5c85a90c5219a356419f83cd1aaa43241dc90d1977e1fec5dd4d599ab242d468485f10b56178c2cc8d3d032605dc3e88ae2a19b35dc6ae8d4d0426086c10c85f30be2178c2cc8339068a0f346aa8d3d0b020ee45db8bbd0ae61c1493e8d64a18b42d46bb87c11ab942d66ae8d091a9a17cc2f885ab0b320d1c1a0834b032635641e68d551a7a05dc1dc8ad89ae3353410985f30be218bc1678d5d219a35c41e68d55077242d45df4d719aba35c468485f10b56178c2cc833f06820ce469e87d51aee064c8628d58a19b35746b885f10c56178c86483410faa35dc3e28be2a19335746a685f30be218ac1e68d5507722ee2862c7c502ee2b8a85cc5b7268142d685a87f5177942d62f885e30fa542b63168631167603545da50778be6178c0d8506d8b4e16a42d585991aa235cc1728d5ea06f02bc44fc89f06113f7e0a781ac9fbb00dc1044cc7998e39a471482531b9d331e6638e3704ae3732663c24f04ba375a5d5d2430189234e2589260913f227c14e483791a620da4e2c1e10359270e2d887e705d61fa24dec539137926fe292852b199126f6297853f198d26d63718706936712d4347804508e526ae2dc922e825704ac0598028933318740da48c59f9a432c1649188914b1d3c94140058f52231430f800503c20ea422147cb82a2160a002c9990f521f443e5934b1732009c00287890f0a16b42ce8b9f26ba0cdc83b87eb0cd6197400f870b27aa4f6c11b8429061a113400b801f088a079404e84c50ac61c94550911521b246dc12088a4933b267487190b504923c024cec99d047a0954786499d9e7a08fc88d49998e0a1ea43e5934b0fa2005c32e8999043a0d1c9a349998e0a1f2c9a58b99004e00143c28b9f133227749ae833693331f2c9a589cd1732167483b881113891f2e0028b990b3a1ea4101865f002a07fc33687cb133227744ce87d30e164f04279863a933b185c30d927c9333260c9e882a317321e2418b93cb1331260e0ff82d08f9707fc3e5898306360b424c1c983273a27240028b990f124f2c53186c31fb9260e10181ff000a27723e5cb990f1226749e5899d04060f1433681ff03ea197c0028b990f1208e49ed89dd136a260c86b91b1234e3f7c01f8689041a21ec46889ab137e139438587ca9357136422d89a7891a1b3a4c1c203078a26d45cf89b307de260c18893b4933b080c1e281ff000a26749ed89a721b646b48d99147055a0ecc4da49a78cda197c3d489a70e1623124d3c1ff040600144ee89c90d8226f49078811138526760ff8203000a27744ccc0051fba07fc4cc82fb133a0b44531499d83fe08041018253048e42b24ccc0051fba080c1e281ff133a2eac86490d513320c344da499d84060f14002899d14c6269c81b830d22e5269e4d58203000a2e642ce91750f36468c408843d114e269a81bc20307660c348984bab9fba00541008203003a09045d58257013a0ea48884fdd84060f140ff820121b6445c8d691b3228e0ab41d989b5133a08ec18691769f9f1a5434c873e9f37186c37f87d29e0b298c361922c9757) (q (ReplayFast.packedGroup 6 0x93e169824f1b9a095468c424f84b6093c68642d39c52373c1288d2082d7041411c816b05ae0f6416983891bd63ac4734805d046e1ad439a8ea88713432439c8e6e85a735c408283d90486096c12e82d702d60b4c043833f16c60e249a985f10be6021c9b78105047218bc3158b59107e0ee46964b63867e04141ec824304b6097416b816b05a617c42f9808726de08e4317863116c630fc5ab8c6707e62d641dc883e96c70cfc08283d90486096c12e82d702d60b4c2f885f3010e4dbc3178631070e2d8c1f08359216e10fc68e818916692d8e08283870be217cc043936f04722d6441f83b9215a2c1241fce4b1a3a394441f8de696b3383c68a8ddf1c3220fe17493d487b304140b582d3010e10841518e011aa202b46b8833f0696389472183b905322efc44a4371896a1b5a199c62f0c564b5464643038c5e18c41818c4119220fd45b143038c5e18c41818c6907de2e4a181c3f307e22d62169c2391c5a397412e825b04863a04692928b1bdd05ae9a68087820a18bc31893bf2782021c199816b1c5e107c1ab830305a6365c1a0834b05d620fa169c3030c6218bc20f8239198e4cfc34682330da105ae08293bf27820ccc0b5823906e2331c99f823308520b4a1b8cd9b020a4efc9e0833302d60d5c0438d9705d60dc441f834b07b120fe1518db71b2a36bc6d58dc5024e0ee436f883f0535366e9df80871b7105ae3178631083e05ac9ec4d97810e0ccc6d981049b071fd465d4333810e0ccc1ecd34f1b8e4962199c347010e0ccc9e093bf020a18bc31883d90742107c6dc43d984720eb41ec836b1b710f666d3823b1b450cce0438dac86074d3c9e240879ae24ed49e093bf020a18bc3188d71010e0ccc20f816b27b238ba043c0871ae218c40aa814927824efc08285f30bde18bc10083031c5a38bc714841f06e20ba41188e251c0202dc1dc802912e20e344f24303840235c40aa814927824efc08285f30bde16a42d58d831d6205ac11883d906ee445c05b80290606365a6c1cd7102aa05246c1805d040217cc2f780b700522ce46cbc62f0c56365a6c8c03924f5021e59c80869b0704348bb4b39a30244b21ecc33f06e2375472f82551a4d0cce2d485ab267e0cfc1bc416b847218bc318841f02d638ba043c2a3020a4efc9e08d91047218bc31883d9010e107c0b5ce5f0486096c99c4087820a05ac10183331b06397c127825b1baa349c59c8341067e021c4d98a071d2e367c2b98e8e82d716ac2cc816b029e064a0b5c5ab0b520de410085f30c5e18ac0c4816b010e365e50a8a0b0ff6283a6c1c1050b56166410183710666372459c8341067e39cc0c98d971366360c73182431be90f661518105277e4f046c8862f0b5618c42cc8e2d1c5e107c1ec820306e20ccc99f8b3906820cfc72181931b3626cc7198d838ae6281c04343d98c6218bc717841f0b5218ac2d58379222e38941758d831c0238fc1ec83b918e61fd463c4d918c5e18c46c88e2d1c5e38a471b841f049609841ab8de31a320ba417583710312360c7008e3f1c4a37dc6cd4d918c5e18c4758818927b2107c1ab8deb05d20bac1b88ea91b3a09747408e511c3236846fb8d909b3b39746ce8d891c0e391c6fbc12710360ee441fc83f065137ae6fb8deb048e39a26fbc24304ba37da9ecce5f04ba3a4a043c08722ed36ce6d98dac846b199411a8028a7af373468c82591c6d376e6e987c11bb54f5686493c305ea4f463578236a78b451492c53c18be217cc1e693c11ae14f0e02e805905e941b6317862b20da496440787f71a014efe2f985f107c20f2c8d183e10be616a42d585e3277e0ddc0da93c1867e0b429dfcd71276b0d14168539d869235c29a7c5f10bc61f42043c5f30bde021a9a5c0d51af1468e317863123464d2c88a9109a2122dca9a5d1a30c5e18c45a88c4d26830fcc61c533f9b9238a46e6823d1bc5372699f8dc9049e37aa99fc2430476373a99ccdf11a4e4a2e357928980ba08da941c6dd0539365e6ce82431b2d3aa6754825d1cdd49de12f8d0ca4b318bc315925920da34144018cfea4b318bc3158cc5197a1fec660522f87720a7c92c83dca45b10e46d643d99036225445e83d907660ee471783711c4936ce6d382431b652ed62d485ab176939ce73982431bf93ac69168eb11a6148b612f825b1cd148766888de31a3208fc6e64d119a2208ec1228d0c9a2334441288dc89d63097412f8d209d1b374c716823b1bdd37661a481b49a6b34d469247c39ba61f0c6ec4dc79b6e1f046e34d358f8634d2742ceb11d1a1efc7424eb18f861f047584e3b8f8638ea8a2d1451c593ab674087c11d5945163e08e42a1a343443fa87f117c143465f387fb17c5396607880c2977f22f494449a981e2014403f410593520c341688105114317cc2f19164820b04144d48309861a1102082c10513520c341688213043217c42f9936f08420a8c5df8e591c1602b4868889f0612193436f88a11d12220c17782eb1b1a48e46f750d18be6178c07780f301fa36dc6c68d2500b2441c0da4e5993520c34168821321a217cc2f885e3036606d421c834b067e1f447238e590f821e545f350d1854626a42f885f326de041418682d104262efc86883b905ae1ce43a38e1f21923862868c62f0c5643445dc4bbf884238b470080ad228a38941dc829924b218bc3158bb9177e) (ReplayFast.packedGroup 6 0xedc058824f0b81242e199862d0ff21c5c65646218566357a1dbc24f076a0edc2e0ce771c1e0acc6b043b78622021c53185c1076e397c21e8db88b8318b43158df105c23a542ccc7170ffe30721dac3b5062a093c043859908760b8c6bc8d250c5a18bc3158d948b330c4418a862d0c5e18c47078e771ac20acc5318b4d14fe308c06a8db91b1e10f472f83b7849608f41248e931baa20fc69343b5876a0ccc317862d196218ac65f808701620edc2978509023a38546b482b31cf914266a08daa876f0ccc317862d196218c45b98a9d22ee4d2a1dac087066602c412785f30be218bc2f182e31c1e39dc1e582ad18f237541dc83d31c9633141a087d0849f0ccc59d824f076a0edc317862d19620b8416f8d7f1c3e34b42838dab023a38521dacb3b076a093c1dbc3e10be617c41db83e10be616a42d585e31a1a0dea1dbc3cb2345093e2e087ff049d0ed617087dd1c3d093e5b485c1062a2cec043862d0c4218bc3188599049e0b8416f8e0b1a0e387c6bf8d4916ca2e045a683b5076e0f4c2848507172616145c3860311fa242c85c424f862a0f843178bb516fe2d4c54385311b5610f454583110c5e38547038ddf06ba2ec4124824b1a2a093c70c4a87951e0fbc5434b538c5a18bc5a98c8296ff18bc3188b4496d317cc2f883e107952a2e3178a8b16bf20446334a8b9a9235ec1ae8d888b832cec1f085f30be20f2c18a83e10c5a18bc315863115162e3456185c119da318c06a8bb505be35fa545c3e10c5a18ac3188a8b16be2dfc1f8871716aa2ed41708e1e95170c541f0862d0c560fcc1fa8a8b190230f438b80d5176a0b8416f8d9296770f84043862d0be617c4317862b07962da418a8b3b07662ea46cd8c8b151632045fb83f501aa30f46a28d3a9b3717cc2f883e107962cec1d9862f1b2f1ffc4088c8e9a8b0b7c5da4ba98c5e18ac3188b650ffe2d7a59dcb691a8a2ea46c68b69062a18b4317862b1cba2cec6928d95a72e35263178d4901aa35b64088ac69a9318b4317881119e13496317862b0c622e345a2c81117212cee5b485f30be20f841e58b4516760b843ee8e8896770f840438631176a37bc1ae8d2516762e8a5d4cb690be617c41f083cb168a021c316862f05ce0b7c7448bb51bde352472e835d1a4a2ec438b8ba89a4b092411e824b1a4a374c41f8e809a932da46a2c43d1b6d2da62f985f107c20f2c19980870b5216ac05891a316d20dec1be83391a8a374c1578d5c9a8b0ab41598d4496d3021c19980b10be617c41f083cb05c20b7c69d8d4907663a245b487dd1a5b18b4317863116e632c406a8a9c96d318b43178b691a5a32c25b4c62d0c620fcc38b8b689a9318b4317862b0c6231e45ae8c7318de03547518a889a7736341598d3a968b0f842d485ab04720c445a291a29a8335041598db69a6310ec6e24d2d8a0e36dc08e8e7c9a57080c1e646ed8dda19ca68ecdad1b6e0ae46d1491583f22452116c22d00d13466695820e8ae315c41974d1180ba02721c4c3891b5904d609a93d6968b49e48d1839f168934368d8837c99fb1b7c14d4bbf977e35446ae82b91a892efe67e8dcd057e374a199cbbf066533f615d82c51c592efe2f985e3036a10842f885e306922efa59cc873041d0cce1998b38992320cc44945ef9a560882199c421066617c42f18d710bde0d0c5df45ef884217cc2f885ee977f1f4483645ef879a17ba450c19b25a520fe3488281103f010c10e427584ea4a2a2f7c5a90c5e16ac318910487b321ec41a807e86e3214c4184333866639dc2178e5e8667109c2158e5c86071984385416b868e1f42082c287063d021e8ba8087061a0c3c8bb40878be6178c0b58dd9010d036669282511ba5021e043816b073a17c42f9936f269e03649168e2f228a0c0a06cc0d9020a08e445082db1a2204d4169c6af085104d609a8d3104a2375a09ac25324ed0366043816b073a17c42f9936f07b2036409a8dad0be2178c21c8e2f0fa20c0a09ac3d9228a03661ec816b0be6178c41f80d922ca376a06cc1050472021c0b5839d01b220fc1ec85f10be64dbc317862b0bc616643e88303026a10e46ea8e97068a16046cf83711d1e15cc67e8cf8826b021c0b5839d020a0e241a2907681b304d41ec80d90bc617c40b580870fa210e41ce85f326de04141c48db71b560ccc19c83b91b5d04d6082823907b205ac04380d908720b4c1ce805d046e0ba441f8ddb068a08042f985ef0b56086419c8135016e08d2169c1051b4e091c6e040d9907e021c0b583a9073a041411c85f30b560b4c1238bbf103e375406c8df0977f021c0b583a9073a041411c85f30b56374c6f780d983fe086419c8345026a03625b1c05d16b31ad411b481f820a0b4c123881e914322840b5481f810e05ac1d4839d020a08e42f985ab05a207fc10c8339068a04d406c8d49103e377a06cc05d046e027435a823501b20bda169ce8105a63a4a41fc3d9010e05ac1ce85f10be64dbc08285e304a620fc5ac84391d261f44756830296b308141c4483f820a021c0b5839d040a094c41f823b07b217c42f9936f04724a2c1c48dfd0be2178c21c8df10fa21f04181483f84723a349458e8087b34e740b543898472368c11d82531b4e4a2c6e042d39c32207c6b6424f8c5a18ac25d81110ac105ae0438105047205ac663933f0d5e093c02e934d046d))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec2c790c991fa21a285bc54d0c7542b634586cea0ef13346ca4223922a014c111506d906a020a69dc3550d2634ea809c5fd03693f6e3ba876f11e53ac63bc924c9d5b20944434ea98ee61c043ea4ea38fa61f443b692049d2f23b447a4e95842208da749c65d0cca1b4271fc6571c7d3076337866b08a23072747c65d0cca1b3a746d37d0d9d3a2603d85370d8e21da742c0e10ab53a0603d8f5a9803012c6004e7788aa426a739d1c726323cf2737cfcf08d939a60f484469cc71c449e54e5fa57a042272ec1372419394625d86d6936f26dc1a74deb8cbe19b43854c8b8dea0c040608fd682ff17240af817e98c7196c9c244ed852a1b346f544e989d2176c2764c3d987a0fcc1f78c62987b322c1fa8c3c9c9716742cf83789bd70a5414586af24150ffe1ff8deb0c7d391e03b8ef29c87084c809437d895e4bc2118c23106f938fe33087069c7716742cf83769c6f016404e4b2b9656115458b4e338cb219a43bd4e2f82be4cf25cec619068e2e72714c78b0fd937561e98b02973b2e746ea4e258d261dea70cce1917c5387e244851c9c334da46bc4e158f521f4a707c6190c01381e07085189bfb13346fbc0d5265137d607480288b0f18642c34df183ca06b26aac2131aa92a3e54780d5190529de2628a77098537be06a93329bd716749954de783c2053c9534de38d2a16226efc05d0141231e489853b118d376e28c851d0902158a6ecc3ff1b6d375e3da83ca9bab49842c34dd383fe0d326e7c15f026e4d0a621cdaf08dd29a636086c314d12d3e1f483e518850f9e5a783e716c9228e2e8854d1145373626680d503764c9c2864dc98c261ea43e992230df61c043b792b711e61f9a2c1c6130b96160a6e3c4e523292e8620c8ba09b8b2d3461180d514fd37062e585849b73104c6dbc7b51b67068c1e54daf82aa06b26d6cdad22ce46d41dc91d09b5b36b48ae83b1229136b61e083b3235d36ae214868b0605369e17082dd0fdd368e7ed85731efd199e2fc921b0b66199c2454da18d361f326cfc20304020de26ced183231a15cc82a4d9b890a01a21f3c3e507cd362626384c10d1e49f26c3cd891b0e16ca55ac53d0a72149455a4d958aca182447e485f90be12726c7c5350d8221da6bfc355069a1d4c19b41cf8822073a6bdc411240522fe3d4841d0fd1103620688be8b03184c2c04b5b81c21c9428d45818b9605642c0416f82de105c8ff45778c1215da1f3c3e307ce2d6a6bcc5c9258121de2dc88768f3b17243ce4235840208d2082c11b02090fae1f591148e3b1e2c38e49bf8a5e26fa6b9c041220d2ffe3018bfe92d719f44b54d7189264dea34cc5c926351426309850886671a641994d698d5210a2588c60f279d08362e48b1083ef07dc1064d618c2635021c4c5cb071104d60f181349abf174c9e64d4983ba48ca26bc51b0a32122426b4d4583de253a6a0c1e7244d250e2668942928b133430589449a770d541a687530ef51e763c0838b0f3934d622686190b0705642c14d319a62203c4038a0e9a63284440a8a449a5b079418a84469a4f18740d94d2586360b6a4e7c9c1139e1bd45134d1d8c3e345694281b29a1b102422249c18de21bcc4e047cb8c321f2a27cc44d08a213e2683c5cb0c1a3b92663c451089e154407085168133113422786650cba17442ac84bf098202643684c81889a1f2a62dc55709f530763dd860097ef18b44854bbf84f208724e9c5ff0fa527464e989d0976b0c349a643f780ee0fda5d8c5ff24452ea6102899f058e266a5c0c79b2185242e30f84510ad2242a5bfc7af0c012d4e1f992aa8f97173c3e54b3b8f5218bc22885690c3e067430045e38ce617042f1880b102e1ffc5228a0f0ce62cec5a98a4c96d309ec95f4b53800a102c1ff83e1173e277c51c89f3132605945b4852f16a628c25b4c19b150d2d4e22685450a7225947988a24967747ec3d48a4c951710142214a87a6d606f2532c61f12171ebc0d186008f870c3479445e38ce628f42e0c81310221fe44028a41141628fc2d5c409000916a64ff8455140d15fe4da87070dca1f9a284c55103ce19021c4c60d0b050cce2bf8472849f104c99541358c26024206cc0d9076e093c2238135049e03641db81e1088d04d604385a90666170206cc0d9076e093c04383a714c604d421c8d1c826b178c2f880d9076e0e9c127808714c604d43e8833d0be614241e48a64826b18bc31590d1240e2fa44038be481b3093c5df8087049e03641db933f07520e7490e83330711036611c824f0b5604d435793cb049e16ac11c81350d5e16a404387c3085203623e1c62f0c5630dc61987fb185d036606c87c31a6a094471d40d981b238b22d5c3b70b560e741d485a9049e0ccc04383898712170662d896c8b570edc1278cc7269a09d22d4c24f177d0ede1278333010e02c41db8bbe8a13375473b82b91c5d0ede2f985e322ca35c41db833f0a11166627992608a13021c19980b10be617c42d485ab079a14241bb91a30b8114262d4862f0b5618c420f822b06f10ede0438509043a1a5c1db4509808e35c21dbc5e30be21f4c34d8e8524b10ed65e38bc30ec22f22127c333010e0ed412782e5076e0c54058890b1d12387c1598d72876f093c17285091a620eda284c24f076a021c1db843b0c5a18ac2848598876f021c19980b122ee1422127c0870666) (ReplayFast.packedGroup 6 0xfcc1f28cb0922731bc1f68c8291171c5c63c47dfa57248d4573462390da4d04476858b0a21180e9ad880f127904a6030812882b718cc0dc80ef02ea07cc03a85ab02b50f9e5a783e68aef16e42bb448f8b8e123a251c5430945124629584908bbf187c99145bf8566492a2bdc52d180914362dc930488f716f45f6417ba52213ea0adc07502b64d340ad847b01de20440bd850d0a622ada286d235121218d49a193be82f7066c0af857a82b711ec2e1815f00ea06e431980ef03e62044286854502b621ac91a8861121218d430393bf1486334403c817b026e102439287eb0fda1ecc758415b899e066c0af88a103760f84067815a8a1b066c0af850d0af706ec06a880b19dd143691a89090a1a333467786070c45143691a89090b8614c428686350c0e334223dc3c904c720444058c8c82b71c94068c15b0fd901d640887ff166a01d43ef87ff234e20442a285df246a242485c931d19f501d63ff8545037218cc07781f30fbe170c0af91a70336108430e8811148e292c669807924d233ec30190b9150e15ec2df890d1226373c1f083ef06fe4f3444588d910c2213c06880d30882302c0bd807505f60c444b681390216029436b8be9103a1b1444084a11e9611ec162822904c549a693487df902249022a0c5910fbd14362a080d50a19469e1e48d9696a74b9c911481981a220622efcb5325e2177a5a9cb5319e24c4459045df833606fc0dd83f30bbd2d4e06a819b16a606ec2efc15f16690f2640883c903be07842ef8d2b902e2a62487c8170ffe2a722efc1a3121e1ebc69583c903c2187440891a70c5e242c7cd87d30df24adc3f387130bbe4a9c40b8caca54f18bc9a351a78792078440891a68a1f0354953850ea53f053c488490f90220f240f0929e8bbf1fa41f080d50a62243c2c6858b2652177c986450d88f2143299cc53103814c3e0d18998a53f205c9eb51a7902e4f52817c7230a3924f666088031a0916fe29880d50b7e188c23c89090a1a4ae449e4f3188264c3a5ffc2c31f3d2ade2a28ab68e373ddc07e902e8a9729c403c8bce8793205c40883c903ca469c30e81a30f6a18bc9aa8911267234ac09b93d724aa1f4c7cd875b0df24adc65a8bff0fce14bc656861d122205540d187b51a564ce431793551e62133c38d854b0e3e118c94f53d7901633028d3c3c903ca469a9eac7ff19854d6e66187f519810f260d18633037207cc1e487b526b54f3e19d8910a783202c56243c990220f2490b52fb90161ffc59b52178ffe2cd21e4c1b90c6607cc40883c88a8f485c173854687930f243d7924190161ffc68243c9a7820fec0d1861d07924bec0da9339068649049df85450c694f363ff8cf0a78b133c70f53c18ffe2b1a97dc3fb12761ffc5f492fb158d4efe303860319f14ee603b93b880eb01d409d817aa7730e1c0c04dcf82be24344308909246a373a97dc90d10c2057c2e1807702f604dc48841c1a57248d406a81c1037e164c97d53b782be07029d0c15503692d6e2a78b5a832717549d081929d63167469a8eb0a73b134c05b53978e0a0b629aac56926a94d669ac834ca70b03c47f9537b8a0213f42678560a6df4dbc0da4dd38406374a467c7050fa9215e42b88ce86eb18b41ba4df581ca37d29b7c61d0bfa1402934c61d24d14dae2d6806895cf035457385930a21373e6e7817aa6d30c1403d8f28a6a701e40044547899e151c965534f88262e5a9a3c4cf0e3e4a7a1d1c40107464d1a605c4cf0c3e1c143e9873f09fe151c605450d90da48d44768909276e1432605c5ff0bf6302c0da490f8fce1fa438983e1268206fc2ee85df0c2a243c287534d899e151c39292caa53f19cc3db929e97fb03545fe534b83762b9c2ee92b9121218d29a1c15904dd4d06436923511da24249dc533f8c324ce60ac8910a25f404c27d4f5f9ebe43f411f912ea6670c3c058532b8d2a49f2905c1a31a552bee6b0932a8f9b0ac483a43918e2242b490587cc870b0e141c88afaa657155c69385fd1811302e280833380920cca2a5c54b18154c9e0b283e903812d3e1f68b4ea6371ae42ce8b9884630914888417182e208c2978c0cf242d2d6e2408b5aa583080c1e252bf9f9e49f2955c063046d3b9634a86931dc94a9e477887103754a4634a870888c309bc1a48460a517198438452858346349a940c14f138949e62fe81b2a4ef19b4384525f82be0f1c0dd525980ca4a0219ac771066932160af816515fd31f663e8c8518fd2ac655d8aa708aa2ac2604cc0909f519d62ab8674a46748dc0845107a20e06fa324c78b08321fa2197c32f0c9224e2916c68912713a5e22a8e97244f148492f521d91e64412115c22b0f1610641bd52078ba618f2234c4691a0d08c63c58230a25b114c896520387ea4d0274bce97236b16ec30485749d633ac495b517781aa13348bb47878f0e16ca207c78b081e4c3a8d8c69508d9468e30f8910a31b1dd43b78672a3031c4436748e5910620f2275c53d0182239427550b78ba242da8bbc1c1264e45da40cc0d3103145de293850ca2eb168c3f351498c26079c9d8474d889e1d3229bc53702152396083884f11c945164238108a25b04dc1c4511788f24a42751d2cd1d45321622a8c84a22b1e7c3f544eb8a7a030437a84eaa20f48dc0834d55861635522c7c6290b1d44163c587e68b1f133406a85271b9a)) (q (ReplayFast.packedGroup 6 0x2baa887caef28564b82618c40d02da30c405883ad03c6443a618d35f0d4e07845788c3108422bac9fc896c986330c40f7936d15dd4d7e353863326be443c970c1e101611a9e0ba816d081a0eb421e84390d4e00149f1933681a3033c06846a782ea05b420683ad084225b40f49271186110361ce9427081a0e84576440da85e05b41ce80b114c60dfc9388c270b7a4b845a4815f081a2fe41f28d29078e21ac53d8861030201f46078d610d4d4b86a17839d016205bc970910e82df07640b7514581aa1f7c8a2542fa4920e74058542d8336497aa14d4290fee1ff46195429986a202461b5249901a204c619416da8520e9c05892cf074e02c440992490c2205b45cc87a90fd61f4c3718789139227348c6922295d32ba461a87ff18592ba64088ae89cbf01e472f92a8901f203c4048c2ca85730bc40a8c32a6eb181430a416d82da49261d388298162204c353c817185905b61d380b102da509c5a4841d100230d2192c61103b24eaa0b6c3a70162204c31481b928520e7c1d583a7016218441f0823906fe27244e589cd138e2bb45f7816d249230d43d4841317f234a4434886b2432218445791fb184e15942de818124461f4c9ba875b0eea499495b877d0db61be41b083631052305c19280530d4e182411285751102116447f5249873e06e41d386110fb2107c9248349122150a6a1483a7101a02c2a14cc33074e509e40980b0a5ff1b8c97f5047895e411aa12c177005e0212a11c49900661bd47d454218dde41ba0a2d23b007a15cc0a2541f9a320892a0ec05b030e02729b9c35912314a661389298a0df4dcc7c88f8b056a3e52833d06720de0ad4835507b85ca49923e6d07b058e1f3283dd07b055a425a5dfc043177d506ea0d9067058a41d2a0dc2b3055e41aaa0cc345035941e683c82b321294dce9b9907b0566425a9b9c2cb056e41d2846d089211a1e6c85450898f2a1e4c844485790ae4dcc15f82a920e94dce7c882a71f15215e8398f8d056641fa0a2c8570289190e246809e80e3078c321400d80e200320d7d325035d15de9b98576a82f11e429685109bc3389c711835b1bc14dce47892b9244d0346392937301a150560ee88a6a827185c3004683886a1a0c694526d8c3e068c9368864a82301e495484330211503e3d491faa81b187c9d5540b82b2493206ec0dd039d50260af838d078d501e0f4894ea3ff47fca02c59f1579239e2fe85eb0aaa239aa01c61d24f21402602c61f18092ade33d8ab6800f1a9436f8006a80349cc92d92390c9a248a859c5a70b3616bc2d0937d050e12ac3695047850a1b4a821d043216609347af5043840a09647af4edba08e410c24c8eda9e3745a424c8f1aa1f3126487c4ec580663b129ffc68b0e0d4ff656387f5157d4fee15282d101614f5e40893d687f30cc41fc83c4a7f31ddc30b92751a0e1cfc3e8869509e61eb438553f787d20f9461f53f58dba02b4065925705393ba67c680f11dd1490e92180caa7e706744c4898724354fc63628aa4a517195c9454e339c664bfa9adc5c726b50f1e03b85bd078e22829f7c2491dd94fb612a824921614fae890823d21d1398e3d48e628a1b115428653e983160104141810f1c6d0ff60ee83fca7cf184c9dd52b387f624ea55dc30d27c52ae630892b2952b2ae454a8abaa5671ea45ca92b324c92ae64028ab8839b075c0e693baa7cb101c0eb843ea7c707a422252c9972a18443d787d30d262e649649210957b184c0ec863e952b2a549f18abc93a7187c4e953e38ff22ae254ad3e30b562a529f1c81315714f8695b9264a5274a4c49145718c8e19442b889388ddb15a42b585f50bee1bb29efc68f08e5436636e90d8a7bb12bc23646438ba6190a9a1c2a30e150cbe449923d08360cba8dbd343102620443fc8cbe95931b7414f4a0b941628fc4048a3c933f46dc10747578eae1fec4038ac88eaf2b0c3f88ac086df0dbc144899f0eae0eb24cfc18d031606b24cdc99f13360b2c15a8f968eaf0a241b786ab08121d5c9de418f831e12f405244b7896e1b5a9ecc0af1036035c4228896a7ab19f410753cd847a083a003c225000e0a729bacfdb17294d6e1c19374a553171c9544afb8c0a14ec31a46758cea2bea9acc40b00094d360ea81ca9fbf06740e847cf89b215bc22a8c431ddd02460f780908ed33ba43a38ef28eb31d642bb41df83be3f7a0a0c1270ae61d3c0a087cf0ed104f6093813ca68f120c26244d589aa14729a1d3431002205c6805343a7aa32ea5c6cb890ff22e329a0ce3f08514c36408930ca647202c5c7530d90162f9a982cb910fea2e3a978c80517154a9e5c7880b17114a464028c60a4d3492c5f087ff17d1492e40887f917c90cb6327832c906f20dc22d51a783ce253a869c051005a03c40414fa98cf6245422d88cb11013e660c6809c97ff03f477642bd857a2ffa2c6c58d0b261282758c631033a4d526e7c07b0b29320e309863a918b1b941e542bd857a231415c82bb1fe9231615e8fd7058a231215ec2c705920af47e64bff99062ffc7cc82cb11892ffe1608bfe9907434c7d482bf21d9219630f8864827f214409f4c05a5ce1f4a5f6d2b9246a2ff2595cb2b163d2d3e30981e90c7d2b9e0ec91fe956f126422d4a43a6b20d420dfc19b07ca06fa03ac81100ea07849ea48cf8c3a233a49ec78b0e4a10643f649139226) (ReplayFast.packedGroup 6 0x10161f88a33146211342c18a2b0ec219bc32e877b0c2607a44b789d902ca18a43c08027066e005c332801f026a25dc4dc838b1432123c09b8a43074e269436a80a30d8e01f47b543f187e216ac51a43f192de27644f583f11462271c5168d5f12ee17241c581e9169e167c202898d0336443c4a349c7946216ac4dd496f92de28b451889cb138e28ca4e5c96f145a201c518496f873a25ba4e4c7f1146925be0f4896e938f2e7c4ddc7fb14691f363e690668c0719bc338865d0cd619942f145f18bee17c42d9420b8416180c680420b841633144038cbe86c3057c1b0496d8c2218ea4a2c47908aa2512497c6df0e31246e83c8f92915b03cc75b439183f21a9448d4183862239a20b6c7a90721037e06f934c82cf059c6bd4091915a060c0b6892f0ffa02c4048819526d924be456818302da024460985d110262d3c058418381224b3c4568c31115a253c0c1816d012204d4309864112da26ec6158c230aa2152453f892f00f220146c78e5d186d26ee3fc816c92db05b404889ba830705b404888ad026a060c4b689bb8ff22bc20c1c8ad0c26147c29681830c8125b60b687f9115a25b40c1894f08f205b42e2809114fe30ac9c3892f100a1b0424884cd08aa182461b885f105e04dc3ad86ef180d060e0b68091115a07a40f38183016125b60b68091115a16544e381d903d225b22cac0790b8a057c4dd879b0b29271e0b68091138e1fe45a649c7915a184c31f859f01222b9c20392cf016125b605887fd169924be0b68091183505b6456816d03b205b44568091125e50a430893aa925f02c4048816d186a22b43f98c331253229c2cf8405880e2b9a1b1c4790e2e03549b0933c83d7033c883416d969222b40b68c27129e024461a8801186106462e3929482db024461a88ad0ade20043f980b1186618446af8aed12da0d8c0af85bd1372147c607816d182e155c2a48a7b183e01e44dd87170e8e45120b6c091186a1fcc61988ad0ade20040588d5f12da18444dc8c0f15da05b426c84551cd2310c0c88a7b00f24cec7774191812230d440080b102da22b418a8e688123024405881eb2491025e5a381972551024620281eb115a05b404b8c33012229ec0f893870e1a4ba460b4091812e22b46a48b49080a10840c8860f01220d8c5768549183e16549078c0e8b2b03540af8543222e4aa20c8c09703d630cc20288ad02da1c3460b86f103d2422a04bc405115a35240f5892f012e24a44e38bf303222bbc0af92a910ba48d495c857b0b2a4b7c2ce8b4e938f06544564595900a30820cac5d1169d06460f58bf3115a10140b681ef012235143078c11139211544e3409783d622b40b681f1270e4e244a789c917e6304422a89cb15de174c04885e903221b5c388831d012e06544e1922a832305b445681f1270e4e244a78191012217a42e98405238e3c1418e8097032a270c14941918b2a4c640c849cb83d622b40f8938917e6253c608938713921154202816d1396298c36b8f0500fa39ca4e5c8ad03e205b45f849c7a10e4cbc236868f2119101645681e9080924a64028a7c880b272c45689cd0ba62bb44e3816d080a2fbc1c3831114c510162cf859d080a24a471449cd969e22b24e5c1eb02da272c5458ab8939722b40f5838b026a2bba4e4c8051831271e45681e902da111a497c80516950d8e456927512da19021b0c5c700f226ea0f5c1eb0f5222b43088361125e079c2ce9387256a49921b0c8ad064a204c53d8b4906c227246074361939a307c06a88ad026a2bb40af89c713961ea4315920f182e133429383072652168c3be878b0bbe2fbc9fb8bf907064c9c0e09177033621ac42e858b08fe441c28788af277202fc05d836306c242d41918eac939b22b430889c9216e303a4e4c8ad026a2bb40af89c917f234a4435886125520e0c5d08bee939322b44e689c908264b2242fc5b908aa148423c885e96d312ec2b14ae983ca111a1a7cb69069d22b64568ae8985b1eac94d8c6292df100422148ad92de07ac40b88ac92df25bc4564c29a71623aa55bc033156d22b661688ad185e204c0f5c5ab016106560f5819497e30c742234a79a7da3c22456c7bd266d20a603e88ac8d4f066c4a34595809211ba206c161277105b60b6882902da10342d58ae8881b4cdc0b6c40d02da1654210813507591656353816d14c602c409a8613169e26e43208595096e3c145f89387014a30a453c8aef900a2bba614caed14f329e47794bf1929e304430989b917e63c14320813514c6310c5f8880515da305c03e92e09823309c4028c2897e7303c4028c1097e339dc60c4ab997de20145f84595816205b42068135169e1a9c30986411372253c55c8bef184e15946078a6315da01f40b085b5096e3c142ca8c431cee305a2cac51f0a92509c60f8c350f06165255cc6a7081a2ae43fc942717e52ae630986410a3e02c45a785b5137204d44a7816d14c612dc3618ab9270e1524a13935f0aca4db43c087f927c5509e5ca93f9869206b29f1ca7f15e2308c03b81610b292ae630989b914c61b0c0588b4f0b3a253c6218ab926be4db473b8c1b8ff2306a9b6c7f918254d7e3fc8c2aa5c3147c43b910f826e06b2407c4551eb51a9e353880f186307a4058480f8d4e10340b6842103c60eb2353cc310d4e203c887882915d710e4002480f901e02c40f08aed100e))) (q (q (ReplayFast.packedGroup 6 0x401a06ec6c5258d009e013800d13e6059c4c980dd03aa4a120b3c0dd001a27cc94280dd004e00344f981e7079228f206ec60301ba009c0ed81671499076e0f68099143e174c512844d0cd6197435c8a45080a1c1c37893091471059e0f685d30fe6229c52240dd944a00344f98027229228f406e81e502cd073e2b9906481bb25f400689f301ba059e69883b7121503761f885c30a4624344308027001a27cc06e8993062a0fec21f837f221e4b0a013c02712ca00344f983f10346059c0e780cf01aa0ff44c941cf801a27cc0b383fb004e25bc3da8a4d03d2068c1fc89df0046007c0e791ff01d9073e1fe899307ea40620b3c0270c5600344f9890b12de1ed45268a450fee283a013c00d13e6059c4c981a5004e033c20881cf03a216c40ed8a4503ae283c12787f71499076e00689f302ce264c318890a804f059c4c98631004e0fc400689f303b625f451e89650a6207744aa841124210776389863112162914303863512124ae49c88a250c3a123c3da895482cf009c1f8800d13e6008c00f81b901da25944be8a3d03ba1c4c0b341dd82be035429886232695059e4b28db9149a03540b38d9312161fd452241679b72059a0edc90b1489009e4b2800d13e60fc422680271326035409a8a3d0a621f2c51c90b9121248d43ef933903b6277c1fa9327149a376450741db8e26103c0b3c7171499009e00689f3143628f40ed8166801b19ac33786710cca19742f183f1004e00344a2836313264d6452687170cd619943938d5f282a07742e88e8f143e253c51c844d002e007c84f90a708aa12645128ef5270e027a1b1c027128a00341f8819b0c3e286c51e81e9139a357c32089b912fa147c50f815f0b5629343d1858f06c628949c3896492ab1fd452649458c0604d400681e9004e0fc400b8023003e25f44a292d9143e25546a48993270e259404f80ed00f20354766495587e2009c00681e9128a4b6450f852b0c2618ac1d7866b0cde15a43328a4d0e4e1eec60e87171d6206644c9815f21460d8c2ab8964928b009c00689cd147207a43098a4507e219ac32e8a250e0e1bc422689b91d1e287c4a284550e6247da3c9c1f1129d0f1e3f88a288147057c1e340278b822554006866f0cba184c0f489cd13723a3c05180270ef642344af90a8804f00340f486131372009c4aa87930f36255c4afc3a70d821b0c4d1495783720fc422680170046007c696908701da027c80a8eeb01aa12644af4793801a255401381e90c2626e474780a303720fc400b8023003e42a49fc8d2d1cd203b404f901b1de603544ab895f00fa1fe42d583111361028e30981e91372005c00f875b0f2642241d380a31de63454402897f144201f44d74955a5020032494c807132920863fd898e8893265c3f889948807456489c82b9218107366a48402804f00341d78569004e18ac30981e9039a35240ce8403925230720e6c1cd100a26520e6c00d004e07a430989b91d1e07340c1c3a7030507360f486131372262c3608d5f12d2005c00f898101460e4c03e8f3d0ff2509c4cb4027804e20444c74027801a073400680270c3e4eea013c00d08060ebc013866f066e075c0ce86310cd615a432e8c1d0c3a1c1c2248445061a273c6d64449880e00320ddc613137100360dd881300190c8e0358820801b180c006813512f900360dd897713d602644b283f10a660c1c30885d113ae28e44aa83af089219ac33780270046197400f8801241e2af45268a25132603b43d484cd0c1226ec1f2819b01aa057c2a094090fa62fb423e910726521e943d389ad0dde1c2c42388df01761e2c273810906160cdc4ef8459001a0c8c81449d7943628f44eb844d0eee341a50dc6330c0528662b08c0892ef25dc30149d987064aa24bbc977037627644008a4c93b3204c0dd4977837625dc4098a1e92ef06ec4bb81e713b24c6c4eb4a038c261134228866b0cba316c38349d9837625dc0f386130cba27644f587a9114e19049c3859d023649943e989331a3a48341a582d093d7275c0dd49d9837625dc4eb81e7114e167493282e505de047a4ebc80d1397204c522497792ee1074a028ae692ef04d41f88977102625f24bbc9cb1a5221ac4368861109a25dc409896492ef14b44bb49cb9026264a4e4c7fd1012293a2c3c1590b0d271e03e8f5a91db01f477945a98ec2281a0ddc1bb12ba1134335866f0ce2199432e88ed0bc6026474789fb03ce469c9c385a9213523b60dd895d141e1b044fd80990b8106ee50783f1138e272409a8975139618bc22886110ad21ea430081990a66005c00f93f301aa057c2ca81bb13f621ac436920f120623b44ff84cd27222e5499487310eb61e2c3ce89d69397272c50749cd8b9634d24e5c805142127262e08a0e938f283c3fc8a149377066c0af8dcc934b03543d185330a21266e0cd8e2e931b10241844953812225465d4899a8b1f13340cd8625262221a44368d9511da254450d454182be163a288c87112a621b4476871707e6150428845238a464dd24bbc15f01aa50424b7c62b0c26068c9aa43f187e2280c4098a308c1b068c20f448f8c6206949aa43f187e2123c519860d145a1b1e315890a8c1b28c41f8848f14664d744dd448f9462123c4038a2c891f0fc451881e90c260ffc4e444058c1a32021f8c3f1146628c440387f1145a28d42028d491319) (ReplayFast.packedGroup 6 0x35f416f8ddc84e709cc70982d50e76387216ac2731c260b543a48e1685ab344c1398e13020600c4128820910f620d42b386a905aa208410080151bba014c041848d092e4f7c70842d585f61cba139cd1305f624a424682d504e6242c70b86a9215909ce68982fb12520b5470b848d04e63872494cd1300620944104887b106a08846be8d4b01fa020c0298ddd05da1ce470e42d590ea081448982d490bf217c1ec490b8e86386a397c875040a0b52139c03104a20824439927300fe38141188ddd04e61abc7b0872f1c35217e43a807f1c0a242c185885e9227159c24684991c2213cc8d8490b8bca165c21e863e90bf344c42f890a841321d41518208921b0b9c16f8e1d22223772485c87d1216352c2fb85a30c9e03c470687e91afa0b9c70e87dd1796109c704490b94ce204c538488b8d52208243ec5f70b4608fc6ee82df1b4e0b8416e8d7d1c3a38343ee8e091a96109c0788a9c90bf17942cb885e8ceb15a42b6820100ba00a42fc85f5013a043c05b420b841619d2275c49909d521e617287e890eb38246a582c50121217e31f811d0c75211621e8da8904315ac2b4868b269101fe03f83d99bfe382415c820507af0b44048437b823a36a203fc07f1bba17e42fb85f50b42168c2d282e11b4e0b7c16e8e1d0a3a35f470681d107960dec18a83d910420f5c5b248218fba2a3a1ecc37b062a0c342fc85f700fe377416e85a505be07447068d7d0b4217d4170851d0b46369c704882107e60f646e2482186f60c342d2807f1bba0b7c2fc82dd03a2168c2fb8da71c120f5c5a683d9858a352a1ebc07f1bba0b8470e82dd0fba38321bdce0900fe377416e8e0d084617e42fb83cb0b4a0b7c0e88d7d0b4217d4170851d1c3a168c6d3837b07ae1f745b943d792260fcc6d4850701aa384c08e8a9c86f7222c637422180a203dc041421f89322f3a03fc21f047a159c1bd887b106a088434486870cfa38447108e171366352c689803700a6193c041807f091a05dc1998d988443087c1ec82e306f608841ad8e030ad60d5c2b683371c120ebc43c88bd07ad0f661bd822106b6380c2b583570ada0cdc70483af10f222f41ec83d79bfe10b415c83d687b308f41bd83d91c2200fc6be899f1c3a0b9410f422186f621cc939821f047a216411086a500aa38741778d7c87b321ec41a8841043e08f410285671a9600dc1ec8e09058a208468980530c9e020c246846f09b20332410c5671366385c41087451c2519162fa85670bca1912410c567096211bc27982d90121193e078864e87b3087c11e80450092344c6cc805302ee0f64248864f81fa35f41718dfe8c8b3024237437b847a0dea10fc23d043e220443a837b9a963f741628e08843f38341ae823d0ace087c416887306f64bbc1138e170c8a4f3401f80311c2226cc689437b847a159c0008053279a4f5468986891c2e26cc708421f9c1238341ae85a306fe169410f837b047a17e42fb856b0ada0f2c19b8e0310b20ec4327832a87b308fc018817707b24f3240ac50701af35dc443884501ad200e1538ff48ffb1ff44018fb3056a3f32401c2cb056e44d23fecfd7227a0acc8c447f1869625423efc5f319511f2e2728e988ccf138474e46238ace383a105c20b0c461fec33347938b722e6a363c801101a341233ac6231986360c66046678fe232f231ac6350a7a14e45514635953e1514664463190262dd2311c20b10061ff43fb8cfe8be7204c67145c18c8e0a7a2cac6df2222491c14e458f9b463f42298c0791eb5148e24c845c89f31ed49a744eb80663ea21ffc47907fd07be01f81ee892300b44d441a5854e06920e6c60910bd008e2e381cc8043008c010448f8dc63c2a245c1e51b5d11260358ec4831f0a240c74171883205c221fccc70019105627c800c881f17cc3334405860213aa1ffc5b909210ff63049364804300849a243f987da480a1fac15917390af615e82db01210fc630e861924f90d8e056924283df1a2443e81f683db438c12690ae83bb07740f68f0304ba096c78641ed83ba3c1c885825f223507760ee81ed048a091c79e41ed83ba3c84126917e83bb090c12582491e51076e246848a834b1b7c1dc829a801b0694301800d03d2068c5fa41cd8a5a4baa0d2c9eb03ba1b1c00640278b3a4992006c027001a069440989e4834b06940dc8027001a0fc4011801f03b604dc0f689e71d1e171429586c10c0607bc076895901aa4bac0e6901a83df279c2e2847903e21e4c9c389ed092227a20f6c027032a17020eec5c1004d076e01385c1001a069401383f1089a005c1c489ed0c2604d45a781e912e2174432089e71d1e147c360909b0b2a11544ac867513d107360f78970834b009c00681a5143627bc0ee86131d6207344f281db0f5207b20edc027001a06940e689e50ffa27da0e6c1dd001a286c0d289ef03b2184c0ce86310ad207320d2ca1b03ba18c401381a5121628fc0ed81d70fe24a3452041db834a286c0ee86311216282a0d2c1dd280a07740d2841515cd06960ee81a503b6009c1b181d9250e28441e4c7f114290d8e01381dd034a076c4e441ed901227d20eec02703ba263c00689851252263c410899726ba20544c441dd801a261431581dd121626520eec1dd1312202401341dd8c5600344c280270c2607a448583ff0891076e31584510ad218445bf41678182)) (q (ReplayFast.packedGroup 6 0x44c31e89451a1636ec24b84df1926205c66449458b6624a408a85f50bca13ec08784c1022618f418e831b1a1636ec24b84df142e2f346068cc9137a145417694211b4a370c126888b1b7d24a60898d3e923b186c27f4223805a088a097c12f02e524669408e3692271a4413d86d08b6f00349d18726892735c424985b70b7a2cb2486c80b1659242e7a28f1507823cba44ec7b10f6623cc9d4468f8d1e3c2243ec2af26664fea43ac8051949217e4088b8e8143004c050484581e23c22347c68f224520869e991ac8faf0b443e5c2a5012105ee0bd870c8e5f3c8c12691868d1f0964858467597ee0032248c4910f963a82333c18d0149193e34793dc8ae33a9475787971cd515a63e28eaa8a5317d42b385e51802497425784fe8923137c33344258d0e24e21eccd092326225a1b5c5f722e9086e10d8090865f15c4197829e8433086404842318492165210fc7c51a45062e0c48db48163010c13e8f9880771f5c48c40318062372c2fc85e522ca17e42f281b50062372c0ff803b1bfe38246a582bf031608c4702836b05ae02c444582310062372c0c58043007607fc2fc85e5029e06cc16a821f05e902c670282310062372c0c580430162352c01d8dff1c2e09740f7834b1c421e5c6d4818905aa07946be80f314e10dae01d8dff0062372c41f8a6304ba385a118c18b016200ec6ff8e091a960afc0188dcb0bf2179410983a704d60a040da8e171bba38140188dcb0b4616941a5833f1c42380c1bc879706b62fba0c5c03b1bfe38246a582bf0062372c0c581d1842602420c5cd4b1a2600ec6ff80fd0162108470482bf0062372c0e882d70316381412d81ef069638841188e170f2e36a40f28a70846300ec6ff825b0062372c10d803b1bfe35a49338e1d1bba2274118433b8462091444e41d1807637fc0188dcb14c6097c122825b1c2e377470286910d5e0e74612821c816300ec6ff8e091a960afc0188dcb03a2003c10c8043042a298c0588d1304be091421684251c2e37747028e0d06d64f420e8c03b1bfe38246a582bf0062372c0ff85f90bca07440f7833f068a38140d9842d0162084c19d821f1a2603f412d8a6703ce0dee5e28811178d087e2fc85f50ad215b410f433b9c0a380c01d8dff0b4616946ee837904860d6c5d242d5821a38da10fc05d0052027408680b683a3053c0f7403b8062372c0e88213031600c46e581d1059e386c7048d4b0076344c2fc85f70bea179410f8e210faa1f1416a81ef067e380c1e68bbd076238343278a731b52047470984ff09c22f6a16ac0311b96381401d8d13049209846ee8e1704e71abc113c6910da1087e0188dcb041317e42f28ad883a300c46e585f90bca2b6401d80311b96159c2d085971c4207bc0e8823904ce09dc13d8ddd1c0a385c33c87970412300492e84c709e6382470d8d4b05960242104ce170d46344c02980311b96384424c86c9123a49cc113835b067e380a0e8c0311b96011c7108d130b42165c91f8345043a384470286911c2e13143cb8261043d00ee0f780311b9600ec02c8279021e35cc6d4403b831638140188dcb04f217e42fb85e503de0d2c710803b177e20fc32b8697067e385c70487d51c36380c1e687970f8a2f9c646809104960f3c1d88ddd1982383402e8401046d00ee0188dcb03de0d2c710818b008607fc2fc85f70bea15a42b3856d0bca0b3c05b8e090faa386c01487c500ba00ec6ee8e1b1a9638140188dcb0bea168c2d285e51c221404272833f06f2380c1ad8c54831700c46e5807f868a07ba01dcc0124ba12c427f403180fe381443a82a30062074470b803b1b32062c020833b1c060f6414193e90cea35f46ee824100aa25ac439927325de0d5c1af8e0d086e0eb201dc2731afa00ec0e88e1707b20b546ee82410d4601549cf820885ab074470b82e1104109ce43a820505a2074470b82e7104107460e882731b3107460e880310ace26cc7088689007e01fc702828910ea0a8c0c580a5091a12ec49c8e1310f6234422d84df1a9509ce09b81ef8bf217940da41d19b52081443a8031022e0b42063c48d014900c601882d504e637fc43a830d092100c616a81d11c26344c0f78d7d01f201442d085f50a2e09cc6ff807f1c0a031c142885f006208245368a6f10f614a483642d590ea09cc1878dfe83df344c1398dff05be377411f803105a907461398dff1a2600c40e882df1bba08fc16a41d184e637fc03f8e05108a344c6be8051018e09cc6ff807f1c0a0a1442f803110ea0a8c2fa85a10bca0dec2488da9041221ec41a872f1c22074424685630ac214743548f6126f5074601885f90bea16842d2808503de05d426c81f30abe0744172851c8e5f17d42d084af0d1e411c2b086a90a390dee139837b1bfd1246689827310fa37fa063c85f1a2600c470b8259041221ec41a80c701de1cbc246849b00f2384c6a58491122635f470d87290ac2144c70e472f9c2e1cbc410c7311c391cbe70b80c701de344c0188259041221ec41a82731bfe217c03f8e050bf216943978d7d00a202146d48175087a07cc17281d08e5f09cc6ff8e171a2600c412c82d5841221cc939890c818f344c0188259041221ec41a884104e637fc42f887505461cbc70987311c3a0b542468d4b1042136406380ab1afa04549b14821891a0dec2b1472f89360b56041805100a6) (q (ReplayFast.packedGroup 6 0x332e7cf82411fe53326835907104824252663ccc7186d095612a90eb1df6098486e42559992095412b8f4a999346f412c8f348563455487282b123a1331e125824121b932fe2f3901299530d1421e81ac98d33d2c9c2903c8d1f1a3c6348241049a3bea650c24b049a3cd2640cf1510363b4a634d0eb1e9608fc8914c5ba3aa3d1c126911e986f448c85882572231254e8e7911d049a3d1216cc2d912a50b268ee90e905923fc261acfad01ea407a619d1790882092c175910c970f13945c34c31887241fa5a4cb491f9930be8bc910d06b645ca606cc1d1819094e177893a8477094c11d824721d5094e8588253224530b654c8805153530ae40b93d698534f5c65d8c27900a32f2612c69124fd308e0f2811e839705a40e54c21984603cc6104c239fe6091c7d64c21a07a091c80f4c1f8fea338a60ec10301fa3fc24a4c0431a2103364a48378818b02ac06240c9946a166c58840038192000c066476b81da01843b54c1b83ce4e1a3fdc7fb172530660d692e708721faa041c02d0105305e20c8e2898071aec601418580b6507404e8185088d304e57481e5283130460f481ac981f398c8db4c0d9d82040426442d7981a3b040798ed285570b5c15547578eae4ff45624c0d81ee03f47b94c0981fa3d3a603c73f069630125ffc135032a029212fc25f048a448a030c06101d92ff621c82f2916722cc57d4007a4b6001a5fccbf91e96096c8de4bf984be097479a425184a23bec12f90ea84a3094c1288f4a97ef12342ae4bf38d421a948914bf1891a11c25f7c1770279239615788e4926f12d427e40c5805a03c406248e5806e24da062cd7711ca03125c1c4bb17052f3e17585b6979b47ec6004ba9895e498254fc4bb153d14fe2a2853e974b1a5c1678bbe973f500443981f6970f00e4921845a97071aa414092d68a7f14e429f4a9f8236158a29fc53f153d2df60558e5896f70a8c18f4acf8c2238524dfc9bf199614d466b4acb8a6a2ab24bbc977159e01ec565497780ee25da50dcb7b14362e0a5bbcb7d170e11545bb4b9d8336432232dc65b0cd21c225a5c0790b8e23644308b4a91d318a447e886911d22ff25cdd421212d0aee15d906a972f3f9486e82af22952dfe37986f5194d2d968778ff7055e457a475c71711d52d865ff8f90969b1b147794b4ba63e06425a4cf2301e240aa57cce971852489a254c4a90d9d2bde57b845515f12b9637d92050d9a4d1a4a2c07900f62b920a0c03d0281135e4cb84d68f1f1ac43c748dd88422512291c67b0a4513b627288dc80430064010428b851613b23e7c48d0f9d103e006840e8a231e8c28841418d0a05024ddc52713752cfe616873e95eb01ac8214af18f7249b2296c3e528110d86296836095df1b0c4b848ad9eda3ba407b88ac95db03548834ae790022cd23bcc41d113911a63bc846895b320046784ad790022b1a137ccd104de338255ccb330706319218cc3190121275e227845113ad227644e8b96951f0fa46344a8b8a864d4a53fc077071a060253ec517001929ee937870894d701ec0044a63801a4e9a527c6ef13a5290e0788fe49483476c8748241224128fe26a855c946b15249814a33842646ca518c60f05b2140427f855324b90a2e10081ff051528b63459298945720345624a298e063562510c2ff060e29ea50dc45516e9285e30d87a91f361f4c3e886f91fb64f82505c60f0a924b924fbc817171127d64068cfe93df499437d92b693db0b5c04848f38e4a003447949eb86160242295d1230e7a449206ec52b01b90a3e40b880d171505ae147816b052523ae2929390849f093c2ce8af4909f376c2af44a18bce17ec3e841098a86171c03c80d506c21cc42a18479282e23ac47788d9109e12843a3810893d31ccc8c349e78bd217ec27d49e581fa41f24efc80b1709275e28e800c9393184c0ec8640937326e466d880519b126e666c89b90ff233724dcc9b90b5632824dcc81319b125c64b88be69347090478340dd8b8e01f406e44038806268c15693c69347268c874478f8fca1d443c749b19efe3aec0bb8fca935f1ebc1e649ada3063f441599136935309b435792aa9347100c15390ce932f113c228851500190aae1558090932b274c98347938c121e4a4c7c62520ed200e8a088031ff20aa48b04803857e0a9c7e347fd8ffa38b46a882b31c011ff63fe8e0b057e35323fec2a9054e3572155c7fd0556263c1548802931f0aac8ae82bf1f850aae16082c305563ee24c5c5672825262629a845509d1144e28985b686ef16942d18376930b13341fe498185f6040c07b871a92ff429484e84952141009e01388a692ef01e459f49718d822f424b7c7f914e925ae69385eb8bfe17ac9c949698a8a14e4535495f90162faa4abc95717c21ffc986800517d1255e9258005261a20145f1495587520e9c052495195f6057c98943e3a7ee2d5c1f18b60928b195c56b838d07022bf2433d18d259a488a24fc5c711b22184433849e91bb1a0401c845a8caf195c56d8ad715c1195e32b8ba507162f1a32bc38315ae2eb2322c697059e2efc2798644821f16cc08781130bf2349a322c2cf24ba48fc13d84c6821f16cc32b81130bf2179408a810f11ba159c6c4864492530abc1598dd08caf044c08a85b3125236f2181c6570605088e1268222925316cc49481150bea179427d810f0982) (ReplayFast.packedGroup 6 0x46dc1818c630e16157c9de86e70dca03a40f0861f095204bc3004547802214ac02d869703fe3a4c2a387379cc63d8c2048c268a8f49a48db823d0486151c8db8bfd20fd097e12f8f088d3f09fc57445d99f063fbc2b98ff88487090c784911904b644322a3c2f308722d820a0cc0d1e463f3407f91848023004418a814085f32cc459641418022050408a89970a56016c34b81ff236e0b8c7b1414180b6004418a89d70a562e94167869703fe46dc6138c1709f21ef493283130b3a16b48558785043a48fc0c78e630df213540098047098a316c19b855b05f20d1c1d6817510fa4784830814123550be66a58737126d004602d801104f60c442958ba5059e1a5c0ff91b7184e4bdc3d4926505c616742d687850f12275c487920909aa2f342ec8a771542476c39891de802314ac02d82cf174a1a5c0ff821d063e005c023843505f20b8c7b181ad087a2f146968d4b0dbe02b46a8852b059e0b8c18f84350d2e087402380170022003c5d281ff1bce4b9c494922301da0d043b7850512c248242a3869f0dae254c3ee892f125a24ac44188b905420f048898f2f122a46b24b0c091047a03046d58b1b0e6201dc7a542f985f210dc6a4492983ae06b20e3c899038d243e95b8c02851f1024179423d851e08f2012d2dd02e6009443348998e6e1d2c8c541c78e72477a02dc7d700b60c4c02d8311038e0b8c44c88c3a5ee309a44cc05b062246da43ec7450e6e47921b7c0311252356a0e3c2f900b60c2c04883110a5646dc20e8c270f5249942d68789038e0dec0f9861f0fa21a4c1b785d909de13cc28e92010ac1176638586e7109d0dbe2ec90ac80b7016c1b784348fc343ac7f982af22b51a3e8729155055e3fb221acd5924d10dbe1b787d6882f10a436b84bd26f90deea0d8f9086df016c4af805b1a6a394418681c701210db64089216851f1ffc6b6423da71e2afa11dc23b221a437c8c3405b80b60b4402d87ca830f1c044f7405b847a016c4098c2b13e9016e0c3805a847b016c614818785c64bdc8db405b8a56063c02d8d8d203e362c80e8d11047a09047699035207a1b5c21491b7097a4df460b81870759063e1bd8813102e2f82082c7e1102e20045f2405b80b6331c0c78104838f274439b8b64831f20344098817181e33fa02dc2f9031e14ac18f810505f2275c34581c7051e42cc1b6805b01ea1cdc7fb436d8d1642cc43e428f87c20bec53c837f086a230c91a880d102e303c1058db9182e10746448c61168e0a3a0e3c80d102e2004560896113de2b0a082c2f9020a1a3c612818f986e1a3c664818d03e6105c1d6410585f214ac3458105031e344c89390ef1fee42cc11e80f500b6470484c818d1b05063e295810501de0c7c34582f90e6e2264859887d00b703bc69f8e7d1cf6063c1b785b32126016ca0e818706da071c00981729133211444c823f01e23e7a44cc52b108a1a9468582a305f23c5464086df113223044878a9b0a0a1c643ec91b6953703bc2af8cab0e0a0354105841d16d9243e077880b0ffe24bc28280d50abe1c14105841d16e121f654f84bb09de332a422c8451f590416295868b13ae243c08290ef22be21f47fb41058a56275c345890f061e024439b89d1020a3412487c31f12b62a5c405890f13de2a6a6d2d025203a0abc7b94d8389764b8a5fccbf9230e45e41308f2284a309448658f2304b2461a6bdcd831dd9342e6bd8d0a948709846c1843d148640d25a4c2d71691368e2d8936a9b3310246a84d9381e6405a190d15906423fc26c4c7a92729360e7c880f1202d35ee6bd8d7d9fe203c481d4d7b81fe03e47b940f781ee40da4a5c05b12951cbe3978247048a3d2a121cd7b048a090c79a4d7b9e4609248bc4d7180a6020a6acc40912ad093612690709a97449c8e082491e9d352621d907127de4212698c3c30fa534b67d68fe504923b02665c51d0ac12c7e6658fac96372c7c3ff8b1a878717a41e14d05823a34c2663c68f184b045c6644bc5a206452c1248f14849b42541268eec92bf30dc21e8cc88fc3436c5e246e98dd21ac43f08726926f44848dd824b23b51fb62b093c50ac51d06868895f17c914ae155852b05b235c46ac452b9a5a0aac18a8d2d05560c4416c87411aa234b4155830d0812024465489570fda3094682852b049635223f6cd4b0fda1e2448947419a5a0aac4e98c07260e301421d843d0e82255c61b8937198d35c635789129abf1a448fe4d5d9e2a3d3415b8ec0926f29e42218189186e29e405284bb126d35661708d4a9aa335449208d010fe633fa6a8c7f9102220146814d4d9bda396c1ad8e489a9735148f1872b23c935268df873d23793516398873d23d134fe9f591ba9a6b29e421e8d31a0e23bb411f906a9a2b34544088805158134569e08abe998f0aac54f806d24fe34523a0ccc70e821aa418893ca9a5b46dc8478c279856309c4fa8cba984f204c61346358a8618d253ccd2d14f24462696cd2d047e4fb486e4d2d9df608f479a4d159a261cac8769125047e3d32689d12721de08fc7a747418e82477439e91da8e831d043a291e2998f331c8ef872b23b9331e39b874123d130de61b8cc7237a08f48754d11a03a08fc80f4d0b9e923b0407a8ed2990332047a74d05a3c633768ad82b71fe5336e66d91d509363d1a66dc495092e3d2a66ccc35199603d481e82412039)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9417482ed0136004401282e9127500960128011010e0b8416e809b918646da012c011010e0b84012852b174a0c3404881250135009607280870622004417089d705ba049401282010a5610d468a8d511af63d8c21e869704a903962d58087062200441708125004a10d411e8c6914861cc47a7409b8fc21cc45b24087810e309c012808704fe2d24128805b802214ac8db80e50d2e207c37d809b00b5021e12880250022021c6a882890812017422084451ae609a460c4087802209442d58025047a2d2413487d702d60174295869700860bdc6ef8185043a100425c80870e0a09f474a426980ba0bac5ac87d708820e944a44251802209a41288289804a2d2468a4251802209a40128251004a16ac5a4823c84fb17d4427426984d61f5a092c1250a560b4c0084251969209fa092c01104da09c43eb40e58c5e00442d587a9138603941b58c1724ca063c607859d04a2017474a40e58f5216ac008852b0dc60bac04d87e900da063c3c58b6304a102f60928ec0804b02f4008802501ca0c5416e88c281cb46dc18a80258a56004405e826904fa1f5c34b8c17004a016c072427da36e09a660987d681cb1f5c10e800f27a2039205ec01105c2004429580bd0fae1a5c371809b236d00961898024849b093476042538066148a012c0250fae004413680e4817b0044175939881371ad41008725179d009601280110d6a14ac39282eb04f900963eb91b7002209a45744011817a309c01287a9013602f4008852b04a60a24147831f031e1c9473182e70e0a157c13f8cd914810a3e2958011004a02f404d87a904a60a246078cc7031d0a2637182cf215621e204dc0bd184e094c01287a9017a004429587250e420c4c17382e5061609fc3f4809b012216742d6878b0f0a1a3c144828f13a2342c61a8283172e10ac1ae8545188d0a3e006855f0ac213cc90484c504060a0c4ee8b9706b2276a144c52b01361a3c371868b050a16dc5cb842b141a204450442818c3e067c300427f84fe2044695427f952e204c55f425380220094129852a84fb026c3eb42538e4a003439086e3082e1f5a097cb090716311a05ec0250a5600442d584090e4a1c8404d80bd06220c34247895f1ab102f62958011004a10243928721013624ec140409b8dc607fc34b85b6804b00948db812f04a60042012d1b7098204bc282809b04fa111c01280bd023209fa05ec12f0136084c260823d02d646dc0978505013609f4008852b0d2e00942108239012224cc26c84f30602443481591791f9a44d48c3918303f21a8c0558055017a48e43cd844b0cf6220444288cb103a22d422f839b072e04e4617833f20a9026e8db812f098234f4012c505098235448db812f0a560044371868b0d520a241d18727215a110404d808f097a12ac25d8407051e145c2fa84a10f1e0092282c4c1236e2d24611823c898346dc188812e85e3476c7a4849923a509fe13f874b0e8a461a13fd1850e8e476a12fc9bd137d093678a82af1df508ee7d68ff31d8213ac7f741c7a2b60abc875412f8a5600446b49269049a08ec8db8c130a5600446b49269049a08ec0978043236e08f448c91b7002230847e682f1098210e40e3424da36e0c5493491b71ad208f412682cf12bd093604882e704be2e9496d824d087a09fc6508845203d09fe7a580f12079097e61b8b1f087a506a0b5c25f02d609fa260cc33230d12a61548ff088a3187489744178d2e07fc43342f3833a1832147c44f08a229f212fc25f1ee50a064ab8429047509fe81580f52309097e7e680fb1fe1090e1a3834516a5072600c9366838f364c83f416b820203cc81d4141828205ac8c28c1d1e9105ae07f81011e4505067e68c1d1d8104be39781412219016e61392650f121e1434b81ff0df6178a008c01100b603960e381c880b7039402d852b050210a436b8e51096a04bc731871113ce4d02097c0e500b60a0441f80870a56010c00891b705ea304c71b8185254a06240f7841681cb0044097828f01ca004409781c90282309c0c787a90c3e05aa0e4d18b0e62461a097c0e5002246dc097814126ae49a20e3c7390e8e47920a0c72f04bd04be8db910d0e5e49a41798c3105250396008805b01ca04bc0a081c90d3e14ac21486d71cc638fc2aa81c68393016c00880e5025e090c0a081ff0a56309c0c787a904fe1c4491581c90a9e00340c380910e72457c1548ff6848714ac34b81ff0472090c21486d71d26398c71f8f63184e10e49d24141825e039407780110a56016c34b81ff221a44d48c58f231f9a02b40a082390b2a44441518887106a35c424690ad0cc21aac9328f0a82833a4c39b412f80b600448db8c1301cb0044072828f01ca1f6402d854704fe08e4008852b0d2e07fc61387a924ca1c443c281410e72178c8af8ff7238204bc36d80ad055210cc44f41c9a4ca1e142d6859d0f5207fc4cb84c124122f320a0d10d226a462c79186a522221b7c44c85e31112461437c88c10abe141438c40e5847a039439c812f98123fda092c2a91e29039602d8011047a151c17a814104fe46dc22084470392354411c852b0d2e07fc7168e2b221a44d48c58f231f9a07e402980ad222200b42ca888707460a8c09786f909e6460c2258825024a0394332866f0bc503960ff80e50d9a1dbc59f40e583fe158407280e9042a00a2097c2a31aa2) (ReplayFast.packedGroup 6 0x2bea134c6450fb907060af8527038245dc42e858b030106f61ce8c3d032f057c6bc8197037905fe4088b0481d703ac9f380eb03ae3544205888c81d70e740bf839b04d205fc13780eb280e317a137c17f280e09a49538605075209a421b938102fe0dfc1688cff191a2b147b28b47026e21ac91a886112124aa457d826e85a318141d48269086e4e040bf837f088a2d1c43588610a762afc9548ccf08c20fd418682d08a772d1c2e186070c2a4f02222c263190d10de4868b3284d305fc134839b82b237c2134c17f280e1cbc0bf940710224bc41d3881104d21814402816115823864644437382b206b2134c3a910222014597417f82fe06c618d93b51be105fe0bf8633074e0ea4302837f04d206c45f38b8f191a2b1467c887d166509a61d3860506fe2a1462f8afd18ba30fc5d68b5701460f8455d41b182fe18cc1d483a70c0a0dfc9c0819503d2184c31f864103762ffc2ce84b703622d045688a5d073609a436c83051e963ca43e084371ed61fa42ff8ad483630e9c0f486130c8218fc25b85b517fe06ec302837f03620dcc186838f8a961da21b9c10526fe0dca106c20d15290dce5a68c7a83632c141f781b0841b2abc5528683101d06c65708a55060a255408286d7100e2c4a0cacabf165a33d45f08c8710fa2e220bfc805032a0ea46f883451a4a0c6c0a481371306122c0f283a706fe11140d886131ac2280c2848641041a147c9d38409023e0fac0358373071e05fc43188db0a8e1fe406e8cd4836322640cac633074e0ea40ca853b03d2184c31f864103762ffc40284b715de314c5d788ed15fd065631983a9074e06544028b8b14be2d0c56981e90c2618fc3208bff00ee0c1436184b70f8506563c0863307520e9c302837f02ca065440285bb075218cc3c08165032a20143fd81370362349c0cc837f0b92251c1f0888d861a11123fdc3a90c661e040b28195074e18141bf8805035a16ee0f48c89158233dc43e8be283630ea4319878102ca06541d381b117c629cc309863f0c8206ec5ff84b715de4aec5e841b1875218cc3c08165032a18141bf86c30b7606c467b45bb874e184c31f864103762ffc25b8c431c8e2ac44e38aa68363211443e8ac0832b0e9c0d88137100a2cbc52b8ae3165206540f486130c8206ec36185650b76152428f8b151b9e2c8a0d8c3eb074e20145978a5715c607a4309863f0c8206ec5ff83050d8606c42ce84b7162a17fc3f4807b0ff518ce1d486050c6620444468899863607946868d50911b4efc319849304c603ac68a8615168e4c8a30ad2351212151430a487d87de028a43cc941190d211664388051911201e3628f570ff710dc79447f5911a218a3eed2d5190d1eee29a8cce85f30db417c47b98ff2296216dc73f068e0b6a0cac1e914ae2c745998195129e2c547448b288f1f25bc538473794c21fe452e460587f64eb49e783c48af316f42bc453b8e5e317a1fbc15f0c0a14ec1fb472f81d64a421d1cc1f19c10dce1b983a28e331ffc5a240a180360282184c3fb06111b8618293508dab4c1440387fa8d5716b4932469f84064b12075c80b01d5191631992d50c8a3232341ca6927e119863ff8b5e8c8b1fd4647450d8c121432288c5210a21041e2928106870b0a8c510412f870a04ba22fc52108bd0a261c682888c6b03bc31a42818ada0a02306c02d16f91776135894886c70adc1b145b78c8a3002075c81118c9038e075800d01c5157e3dc83ca8aab1c14721454fa0ba46642b991a087f30fe449e800c8a8f2f7c4b892c717a114de5a38c5e880b1e5425141078602030406a84cd020e101442385dd17d914ae4098ac48a470f94341451188aa16e423c8af888bf1154304845e8a0b49941728b988983104c9d944bd899a11e429088fb11be139a017c02f17dd12e60cd88e88957127c435448f95ce2c2a22fc4791285105e4098416886b01e429b4417900a1fe466243eb87d62ccc3f98b34880f32743fc8c9887f3106444e430b861620143f98cc286170c2c66243e78e4a032212ac3e704a90fae40287f9166d0e9656387f315890e8e5c7839b8fe62e421c7c8050ff233ca1b9c7f9100a2e4a18fcb0b100a2c32185c7f919810bde1b984fa8397017c91241c9933648dc17840cd9b3e359406641af833a072400f81ae839306740d781c9001e007402c81ca85e314cc37042d38a7a150c649428f8c16066c2a0428982ea0e3c1c38c48836f19640db427d9dd627947c7425584aa442462641c3833614440e1425587f20952134cb7500f2297212ac3eb16a109463b089b88417198433187ba82cf14f437a8166830b03ec0808eb2824b03fc7b8410d871e195a082c10500ee01ec5894105954a01f452a40e5928a2f4a043c0871ef603fc822408781f203c4804405b80b63efc07c8f6e80b703c407f9026804b123436a40118022009416f8011004a041407282e905da016c461820a80b7021c0828011004a016c072c2e900c60394220810d01621f5a082c011004a0bb40828c17024a46da082c52b004a00443eb869705d2049404382012556199444e820b004a00443eb80870a561a5c03193d12556199410082e9113a090c092808717f20412092c1250022009404382ed040214ac17487d70d2e354460b889d0cca4aaa092c011004a0ba43eb82430881039617484448137336c17840878022)) (q (ReplayFast.packedGroup 6 0x3ad476183b906b200ee01d83da8c6718cc2ecc5d9057e0a9c75c46338c6a0afc15986328c6b26c41538fb702ee3df2319d13302ee413230bcfd5056644ea2ecc5d91d75185636b920f1b5517661598f0e8b1f01f439f8697043a011c5a9454fa37e1e5c8f143f787ee153c15f82c1200640442b98f868517200c1458d9d0bb20aa4828857322ad153e2a782cb0b1d0a36907870a85170a2c146858e800f49cc00343f79b3a1764161906523ae15cc8f5400d801a0fda303c00d1be9033600680cc8c0b00344874603801a3d8a2f5c00d15c9178e00687788b87003451445bb801a285a0c3c00d030d16d6006886681cf003407345a9801a22722c5c00d231905a6006816889f3003427c4555801a48722a5c00d1fb5024e00680928a8f00346e4412b801a04aa29fc00d0d9914ee00693348a630034966414b801a052a297c00d256d12de00692508957003490d4493801a1eda230c00d0ea9113e006921e889b00349044445801a481221fc00d0ce500a600680288817197c93b42c988160b22075c00d01d5102e20582c705963e92219c21106f110c66ea8b2e882b431c1628fc4881743fc16290068797126411143c984c621121e3cab5078e14bc2998aac878f2ad4555854519ad0ef689d8fc1057e456a1c7c7b5241509462f5809083e307fc4c187ca829b057c9db83a510d610cc96840998c2607649cd401f858a430a00bc00d17ea06b40a6921a801b0034335866f0ce2199432e89cd0bc50036006880d001a007c4e5400d803e0264508807d001a180c00f866b0cba0f2a006c099003e005c4b3800d142201f4048866f0cba1dec335870f144e03044e79010802f10fc301400d8c0600342848099003e259c508807d0122291430180170cd619743848415139e289c06082d9191608743ca82771fd502661c783bd100a01f404886f30cd6197400f87090c060034226866504a2154404c81f10d9e25fc50f42518c061054128807d0122259406087c11fe90ef61c785a9141d0e3e1de83c7071e2014512438f871e180a1e3c603003e19ac32e83c9078e01f41e5c70908290f1e1e38a2487930f2450743bd877a201450743bd8cba007c26c866b0e0e19bc3bd807d012227048f583d30cba007c26c866b0e0e180c21f807d012219bc32e801f0ef6005c80882d901820874959895884a3094451243a9833a07645fa438f801a19bc338844f0cba23cc51a437b8c2242da00fc37b0cca19c4337865d0cd6178c0068611216e005c227801f0a1204d404f838f075228d42a48725077a287c4b28a8b12f90ef63fc881314290ea6512881313fd0e3e006866b0cba01f40f492fd0a921c2c4e98bf486f70034335866f0ce2199432e84d90bc6184485b86cf0a1204d41c7837b00fa07a43858994871f1994338866f0cba19ac2f1800d0c2242dc09a8017003e142404f8675089a204c4008a1f12ca27cc4be8a39149a14d422a807916763d1c4c9842f095634a21bdc017003e027c2268a0f140e27ec4ba895d0d8211542984335892a3d5a18dc43100210c5e6388c6b08aa31b2186c0e1023d074e0ce81d3255d0c2630b8ea885b715744b642b995ea3d7c1de8efe851b0a9c7be85731f790a2e15f82b3209a15cc89b42139f2e3edc12b8fc0841b465c82d8573233d06f67c68f9105723e22051d41b27920dea03ec0a3063601f457441b18bce49e2070c0e114c5065e3d88334832b18d429f8acb1545028e1c780a2820b269445040a3861201f45da81b101ca04140f082f902be0c3493884930c5208f430f8197037a01f4210840b032a0c5c9ed82130aaa260c1f083a90ede1dd472186fb014634046438a3d19ea337c98887830f460f2c14589a50aca18244388839045e33ac1378477051a132c5b4937881471ffc051419585f2039411e9269070e08340ca4197871e065c0d8830901c9065e1c781b1037a0c3403e823d24e204140f0881105f2124c4a0815f03362ed461e877f26ee065c450838b24d221ac4a3821305b5065e0cb819b128110de3408b86841b01d4106440b8cc2317a1fbc6171d450f2e96693ae87534a5c4db43a5a4664eda1cec15b19c10c361c7830c87370354475438f83d204121a6c7ff19c90c360d88d50861301f418693e485b704dc45792b1069909be3148b9d114106f603e8308836301f44c641a7a71a0e92082c30d020906062a186e0820b01f422340eb8f6a069c1e5407d836201f40eb940d01d5028e0518c8e80fb0e9c03e40e58e322e32051cb3519c609bc633407d87360ea407582db00fa028c0f4894f114e4c042e884b717fe39bc36c873712ee3d6c5bb87f91435028e03e839b171a0e6c38c807d85b60e6c1d480eb00fa028c0f4894f114e4c042e884b717fe041418680e5071e2b82072c7690ff20392082c0eb1cde0604082830d0ed1060636187f91c8e2cac7408b1681470e6c93483a9073601f430282d1073a03ac1bf81bd1a022cb41f9815f262201dc051886b19ea21840c085b50b0906f61d4839b00fa1814168839d033606f417c439d85b60dfc934820d90221ffc59a83f719c501f61cd83a901d6102c0f4894f114e4c041ce8a950ba212dc5ff8e6f0f1e08343c786830f721fe45598aa900fa203a106c1050419102e1cd823c85b703ac382839d087a0b6a1cec96b01d50e6e2d580ea85a3365c43c426f97f6) (ReplayFast.packedGroup 6 0x187c20a864505660aa4715926f035641fa322c07d0db200141b387d70d2e4d0c30f87fd0c8a353c93781ab1f19191603e80050fae0d9c34b84150db24d0c30f87fd054e356c93781ab1f21105603e86d9000a0d9c3eb86972686187c3fe803124de06ac7c580050fae0d9c03e86d90c3e1a5c9a187fd006249bc0d59073057e41d21dec3bd05660aa48c34367a5ce01f491186d884272c944088b26800b01f400281ad04260d2c68e86d88427001443e418f8d1e0acc4574005882a07a4008843b087a01f418886d90076001432288af04260d9c0c7421380fa1b6401d88af0c8a001418186590da2063e168818f0766084a20ac1e9002210f403e82b306221b64181803b103e1e443718415085201f43cac731003d1e4621d807d05660b1485f86d90c8a00140f281d703d20d9c3c882d1047a03941f980c119c50e5e4d682a9057e455a1cac7d700fa0afc159839702fe44fc88086a507290e5e15f82b322650e5603e85d908420d6c8668885116a0e541cb86330f2a0d2c40148cf935a0a9c7de48c191823f12407cfc1101e3fca460cfd9054e3fda457c68f1f760ab47d048a7887a1f5a254d1590952461244fc07d074e087244ecb65082b105415982ad1f55226678082ad1e3922365f183d3177121f6051807c8d3f1a7c7f248798936125c800486fa37e0adc7f248679ece3d2c15a8f1c8e37126c38d91c4826704cc19b485192d22f5c29e8a6e81d31224074851690931a5c423c2c704392116735824b1bf120fe8df824b22490b1e02381ac80d316942d0856d00d10ac616382b09073478c7a68261237d20be80382b322dd20b60d68d27008212aa414c697008e0872403c8071f820b2c8b84807856a0acc80547e1a29e46f41598fe8803f1f8400f82b3100d207e85d8fb7058a452a403c2ad1f4d1e4603e82c505662e02250c6d90dce12843499342869f20bc3c8834e8c2f201c15f82b30c2e1e6c8994807900e3f2c1538fb6900f201c3cd880f854e3f52403c79b1f811a7e7db82ad1f39195e3c190ac8c4b4c8436b401f803e3f02163c2c7056a0ab487b42c7a17e0b1c8b3457b871a20a22b4c42f0021063e4ab818e89d314844c2401783c6005a25ec03f2459080e1018753087d0dee2558600869f189425e41c387e6070a15dc69f069d0a2603c87ce821b043446e865705122c2a034c0690051061624a849b1e320ab477e41259bf237ec3e28dec820717dc2fa837b0ad239fa050d2130142135a07dc1030992061407d8ece82070494081415582aa052401441bd89d206f415f82ba89d306f483f82c520d1002e92d882d06520cac0058651053d100e2798fd0870b1b7c05782a0830b06144c084c886f73a9c7528600830b26040c242f78d261cbc7e68fd9054a1cc41a58fd50e020d1c31941cb8c1e12340778175099e152454582f700b2072a064c07902be03bc1c2857b100203246788a2f0b7503262a1848d01de05d42a480c916222a2c2cd922505ce4cc40218402821703bc0af817506f632640848cad0216329426780c9162215242cd8a8b0a2e4cc417380430fad042e2a1807906021bd4060810b1092212c4708861131213a40c8912d19690dee1bd920f195a041c652457b85e2211c91a92b90af51ec68b78fbf09ca45a238dc499092a3cea07dc0fb01ea3aea092c0f90f61040e38d810302491fee29a8c968fbb13d476b451385de144a3e5ce850ac51f0e2978f308f73204c4fb47b78f5e36ca3d8c9810e3603c47e947a38d2e19ca3c7c5570c1e1342366c697035104c6340813089a313f427d869709a219ca30acee50d99177e2a58b9485470a8c2ef428d85460a32205c2a30c2906a615181a886130a8c205409186120242006c00d012101f603e80908f070a8c94547819b1202423bfc2a31a5d196e151865a8bd717ac0484779946602423b4ca310121170e2e180908eab0a8c53d4187830e024239bd39501210c0e151830282f70a8c0bd436785460d9a397c2a312651c661518bbe8e1f0a8c97f434f85460d3a386c2a31c651c2e60580908e1335540484705854637aa381c2a31b55151e2a380908e030a8c41f46fd854648fa222c44501211bee37e80908dc31bec04842cf859e024210ec2a304390c3e18780908db30a8c38646cd85461c3a341c703012119d638080908ce70a8c3844671919e0242337c705012119ae7e787731a0d19969fc8bb08cc30fec6d9465d862200ea322c1a324aa468c1a189ae8c6b0f94437888e8bbf4954432869312660dac2ef458fa72e02421b6d04d05663dfa1accb0507a62cca17eccff07a6321a160c03b00fa1f2a0fec5ab24d101be7c682c11f2900ee03e858f06820d2c04881ad138a07a4008803b00de0d640bfc17f1f920a9c7da417f857e0acc898406f80fa163c1a581ad0d36087424591a3138a07a401d817f103e00440158243012207f41dc83590bb20db44bc8adf14a601bc17e9133209a3ecc0178127017221421b6c58f0696271401d85ab06d90d6621d800505f105fe0bf8b02807701f42c7869b103e0d2c0d681e90022468c1a082430f7a0244319843b000a00ec1ac82b30c6a05dc7f383b305a118d603e809105663e041dc82d086b318d40bb904f06b2414a31ad14d22860d661d882d0807701f404884210c6a0acc7898edd1e223c5c1ac83b1007518d675e8eb91d7e))) (q (q (ReplayFast.packedGroup 6 0x16942f28597019a002c37e80f70b6e1b4413387d51cd6394c2b88379034a37e207bc081019a0d9c005c567180217e42fb807d0ce203dc7138e2b1c4600c41e683b918ee0f740e888b7177a0e0400540f78ace30042fb86710bf216842cb85b71d06394c2948031079a15c41dc8c8c819b159c0408c010bee17d42f286ef0faa03dc72d818b00fa03320c5c2cb1aad03de2fb85e50dde1f542b3808118021a742d085a30b4a165c07b86fd03161b4438c8267098e0de42a9821f0596004210fcd751aa635ac40f8d46834b0d6c632418b8dde13b207bc07d0bee179437787d50102159c60085f5019b1da4613408b994e2f6c1c6814f1639020e10f8d3881031a7c1ca808301021bbc4f640838d3e07bc19f83450f7a00c40418e5b1c8a355c1dc80ad07ba22dc92d8298810707bc19f869f03a20d1404185a30b4a0de403e84ba810717dc0f7869f069617943ea81ff0ad6111402385a10b2e1abc35d40818062168c2d281ef068a0cfc040837906ae0e5434f81d10696011c0ff80cd0116396c7388e6b1c8a1d3c1dc80830656222c4548e6d112a0692066ce411c56388c1dc800b2321022e0f7833f0b4616941a2808106f21a7c0e8834b008e12340ff85a10b2e03dc74180cd098a12fc045818b0bb903362d185a506f20ddc2fc85f50ada222c17480b7019a088207bc35700fa011c0ff8567085a096c72b8e5301ee393c12e83b481ef168c2d2837906ee17e42fa856d1116395417486df016e033407b425b885a0ee4005928e810300c41ca869f03a207bc19f834b068a011c0ff85a10b4616942cb89ed067602046ab8e271cc202b401c8083111626a473683d91b0d020e2d08597098a12fc045805d1ae636c2040c1ff058a07bc023834506960cfc34f81d1072a0cec4f6821b091a16842cb80810106131471f9288810717dc2fc83cd00fa07fc2b5888b0d5e26a49e88275087e013c36d8221085a03dc1dc80831766096c69c40f79a36361412d80f6844339e46ad8d231d0e362c01c80ad04b634246488220810717d42d0851d03f60a6c4498895106622f41c38d5b1a460b5c12d8082870f01f42b3842d07ba31bc6388bb313c61d8c3af825b122e1c5469b408183fe07bc023834506960cfc34f81d1072a0cec4f6848d1c8238c47158e231a9e1d3c01c83b90ec2222c4d493d104ea38f46c0804f1a2e03c41c28893083620cc1958083070e02023b0c39503de0cfc1a581ff008e0d1434f81d1067616842cb86bb898a12fc045814f0bb90cee03e833b048e12ee0a7810c848f17dc2fc83cd0ace396c7138e711cce39146f483b9048e2edc5de876117750cee4f6888b048a17e42f282f5029e0b5616a81b2848b12ec19d8e2b1ab637b469182451d0d12ee6ab8e271bd2347c7368245815a09142ca433b80fa12ec19d8d52897717dc2fc83cd07721aec2168de109751aee5d98c391bc20d6c12d8d0e8677388c68d8de51caa03f4216833a89772e8c61c838d029e2bca1cac69f043607440f7833f06960d14162848d03fe17e42fb85a30b4a17941678031079a1f5435d839506f20d8c7418e6b1ca635bc6fc83b906b630ec5d18491049212ec69943958d5e0b84376436386c639e41ca8d5a86c7168c2d2837910aa21f43e288dd06c6354c4578d4691bb39346f988af87720d6c620487d9d3e0d8c6ba48559aae0d8c73046bb83de0d2c2fb85e50d3e0b3c3ea85f9067e0f3401881d1068a0b14246887d10aa1aea43ec5a10b2e13140f785f9008e07fc2fa856d00ba00a416f80b690ab1e4442283631aea354c6ab8d6b02220ee43cb8c8c908b168c2d283791d3e39847268df31d361f1440fc35b0f2e31923c8ce791d16396c73f8d5b1bda13943cb824b17b11a7e0f7833f06960d142d0859706ce1b442628ba50cb31a7c32c82b70061196632c8e828da31a4415d46bb83de0d14735833f1ca637e41ad85a30b4a0de41a585a10b2e13142b88ea504f221145d6469f9ab619660188645856a0acc6b744ed9c5638e41658d4e86c700e4272836309d9189692d9282886f1aec3764415860a0c1c5e143db822213941e3ce9f0f8a39e2088cd5b0f8a35d2045c5f90bea15b40458111016e00a21cac0ad086d0b162fc85e5036a17d42f28501067e0d14162834b0b42165c34b8395098a0aec1b34395858a2e941b3c03106ce356c1538d4e86cf0acc1548e2a858b0b142a985f50bca01f4280866f184d0b162fa85e509f5063e0c781e91cd2110c16283110c490b1603e801f05ca1cc444e418f8b56063a160c69f0566207a0cac2ad1a85063e03e82a525020c5418880050c3a4eec03e84210022039417c82d1047a49a4051843b00ea00f41d983f3103e0e4c680403d831e42fc16288ae800b001403e81950fae00f47d986970e5e1ce4460419587b600f400287d706ce01f41a58341035a07940f4869703e20afc36c93430e5e187c16086e704720e9c2208195109e105425b82e900860e520cad139032a4b2c1e344158472158c427808f00c60e521edc0050fae0d9c1a581ad05ef07a4008403d800a1f5c1b3807d069606b40f4803d054e004201ec415000a1f5c1b3807d06964b9c1a084211f9a3dfc7e483b90db21ef45e683db135a22ec01e885505ee04f220ac07d000a1f5c1b3834b035a07a4159801086cf00143eb869700fa1ff41b386d92686) (ReplayFast.packedGroup 6 0x66490a8c7885af46dc20b861110261fe416b875b05e61f7c37a83a916e60c5c54e80c10a7a041c65890b7080e26ac6e08cb8862f46dc40987f903ce358428491a7035a101c6588cb9026e13a2179c813236e483c20387f9026a0ea460d8b0f16e62a740e5810919610b5e8db88130ff2105c179920f080e04d41d48b5318362c3c5b98137153a008c16b42f3a36e25343d6873f268601b434b801e85af072c65842d5861e0c3201ec03d0d1d0b160a78dd2858307fc15e429b8dc614ba13ac6071c3e00a2130c397119d0976309891084b716b43b542559926149c64a424b83e6028a123c2f30369091620981a30abe1f0a11ad25503460cf44d742339d7e0acc78942318c3a4dba110c2c1172d087e0418a9c8413092c1308ef6834f069c10482b70596452a104cfb7056a21ba0d3d1511fd60acc8df41a58cf619e433b91f8824b04941f18b6f07de3122092c3e318e904460888125068a3042092c2d903d2001403e81a5172a183c31f859d024a1a5c05141a5822201f434981a5129e16ac38641a580fa2bac21c818b861206a430141319ee23dcc1538f6e824b19cc0d487b30fcd044620481e90885043e03b81c882070f4429140f7901a14aa073c159133102de52a80b7100a295a05bca55016e204c52840b7810616ac52c408b826e4b9a041c07f10021fe454c407f8fb2069c3ec823d03d201f45fa8c1117620d2c051406986961f32016c02d0b2e2d3c2fc85f70b461794073843b0fd206d41a587d11aa100b62fc85e5036a020c2b3800b24ba00b403f85f50bca14044dc80810b2e01a413c811b014a062431f4069808e159c005925d005a01fc2fa85e50a0226e404081ff0ada039c08e855d0c0e17d403f85e50ace002c92e8501005a26e4040855d03fe168428e82e100d1020e2d285970b42168c2f6800b0ace497403f802d0bea179428089b90102158c087855b0a3a002c2b3925d010217d42f285010ab607fc2fb856b236e309c6d0853a810312446b18d6f09ba359a03fc5a30b4a01fc16781ef1052099c19f8379008e2e940ff85f7010200c403482e305ce020c3f7808a805b07bc01682cf069617dc2f280b70dc61f443d140e78bf217940d940b783fe00b45d28047059e20a4133806905c6168c01682cf1052099c2d281ff008e0204018807f067e0de42fb87ef01060c44045c5f90ada16940738254810716842d185a50b2e188473a40698bf217d40344081867e17e42fb83cc805b062c0164069816e01a2016c02d00623a0c729807f1cd6159c005925d1d3a17d42f285010bf217dc12e83b9079a01f42178316805b17d42f285670016497428085f90bee00b401883cd04ba07bc1a587d5010202b404186dd1cf239341e3922e8107099c1a5807d006201fc01c84e50262396c04587bf1d1502062b3800b24ba020a016c20903de17d42f285670016497428085f90bee020401883cd06961f5401680839ac6356c6a98111077231f2016c5f70bf20f3401885a30b4a01fc1bc85f50bca159c005925d0a021f5401680831cf2237473040838b4616941bc803909ca04c46a68c54805b17dc2fc83cd0ace002c92e807f006217943ea8363015a0f6c0928083005a0f1c09880f70462396a07bc02d0bca17e4018800b093204c40818e8704f6357a040c20903de168c2d2807f06f217d42f285670016497428085f90bee020407b81a506960d6c3ea821f059639e469184e5189e315424c86d10205087e2b3800b24ba358c0888c5508aa314a104c1ef0b46169403f83790bea17942b3800b24ba14042fb827906961f541108701034a1e4410482cb0f8a087a110c07f04f208841a58567001649742fc85f700fa00c41e6836308ae115411981311aa604441dc8c7e8467168c2d283790016396c7248ded06b62e9c622838d029e2bda098c0ad248a20ec421925b10562b2409883b90f8a395a110c34b00d604dc2d185a506f2159c005925d1ac639e47268e9f1be6398416588450f8a0d6c03e86bd0116314c2708876834b355c1658e5a81ef39241658d52810337b41658d468017069400587bd0102012c2b38c0103fe168c2d285e504b61bf403e823301ee13cc0188245096a08d41a5833f04ea091c1bc8221021909d62fc856d0bca0174014939d05aa1794110c1890441091612d808101ee00c42b38c0103fe1bf42b585c309e608cc2fc85a10b2e131c44586af1332168c2d2833f06f2091207bc08104b61bf403e800b0f7a159c07b8c00846b02042b38c010bf22662119c0810096159c600869d03fe17e42b685a10b2e16dc1198529096209d417082df0dda4e7411a42758bf209d4173939d00d109d62d085a3086d096e04085670b42165c12d85b70cb2074212ec6451d060adc6ad425b86ce0742104cd7505963aba005c209034a002a119c567180217d42d085e50b2e16dc27f4221a40e309a0d2c0810ace30042fc83451331002e005818b867e07ba066cc4b07162c32005c5670102300400582fb019a062c27981a5044208cc73387491cc908ce06681a500fa0744086814f06a108860188567010230040ff856b0b861bec4d9888b0a7e1abc1228350834b159c0408c01019a062c0ff856b0b86168c2d2823306f1062e2b38081180217dc066867100fa03de2fa85e509fe154c61340cd80160bec1b3400b810217dc2b385a10b46)) (q (ReplayFast.packedGroup 6 0x5dc1cc407fa12e0bdc0008379002218dc0468f4d00fe299c0418a751c2a29c44048a72811b0b6484b82f706f22dec7fa80ad0dbe000404691250d4a4a4c684903f1126016417188830162474442c835d237d023616c801106f2078c2ee407fa12e0bdc1bc8b7b1fea005c078912505be40fa02ec00106f2004403f811114e9005e0008595015a3fd2000d097049240fc11c837905560d7c1cb8b7b1fea4574000801723b9000640d8897108202ac28380f5018600049ec401784720de4155835f072e2dec124903f05b2457440d8893119a3fd402181ff0e26005c02e808d014a360c24684b123c6475c41f80390cf6070e0e7845c811b04d404687ec802f027425580171ae6070c0da435fa2ba0b641558249207e0d7c7a68ff51036225c420860c86bf08e41bc8b7b05ee32a442386911071092615583bd1e9a08e416f9125049246fc1bc82d919522dec7a682df224a014c1da8ff505c645748e886df015a0a74449888304520d7c19c91ae877b08e416c8379008638dc09a8010876b1a9416f9124873f0e5c1438d4523c50e6e00881e9212d0e5e1bc8bff002102860508a6c872b125c26f883721a5035e02a80d68717015440a43878d1a080a1bcd09706ef079c00841cf868e0d140e791ea86c749d40084361891a126423891d686a31ed4308894d1c2a1a4c27c433d86961f5a19dc3b713150cd62d382810e9907f65f0880b03fa2f9a195cc270eea0cec19a86691976309c8db87a9211e1b8c8fd87e7065632d219dca0d0bc646da19ad1b7141a14bc61391b70f521f9c506854a86572dbc50687a90c3e1f4484786930c5e168c3c4878b0a5e1134624926f15e232940b28199024a14e45434209991626e20f6c209133a07b44d18ef883db09640f643219e7e3ce42728ebe862f04742b1430ba30a27a48c542c18cbe19b438382c085e71674985404d809a12aa16bca8f17250b2e03c81c885870c8441782cb056a3efa144d0f91dfd09ce1398f5523da12648f8427384e63d4c24d91ee84e7125c19a42658eda1dcc21f425787723eca098c13120460acc8154247a2720acc7e94235877a203a037c06f212e420c15f8f9480df08d4165806e846b41fc1618f9084272a54109815b13bd087e24986b30be108264ce82570411070e2f3861d109d070629c87fa837700e434084e5124d06be136827282eb45ec8bf84991e41053634985a90a5e41ea085c7f504c903263ca889c811746dc0e0808b026a123a045d1b70382022c064830b198632949078c1b080e020c1d48b6f021604243858cac8193022c8db81c1100217cc06483a9172103260e091b718362b5c400920f19a61b1c06481090e162b62045d1b70382136404588010d8e292430881af15ae14f4183817519a6174485b8abd15b22e44266810701aa057c0dd8cfb0c120534647819b039214b42878bed0a8201ac5f4872b11be1e7c27387d3129a114c3b785ea829b33ec2de85d1157a2e440af86111492068c432925527421dbc95f81c308560e340a68be900d617aa0e1c6110eb6068c98a8822837707048db8dc10d8d05d60e091b70d8e20040ba8dc119f505d60e091b7035e2b5c03c848d060e14f4363861109b205d42b784551cde06ec0e19183232a3c94217842725c61d648bd918f073e04dc12341c3900205d40d78ad7060e01e426c86c7091a15bc73781bb03b22e4422a853d148e292c0e18f47085e127c79c886b1a5208d464741c388aa12340ba80a5050e08e41418279038610ac21791d523961cc417291d88387057c22a8079060e14f43ac91c71cbe438409c813b0d7e206459c41bb88aa123484087cf212202942178283210d06be40081e71ac214248d38cd315b233ec88783fe811746dc30981c1198605d40e1808301162dbc0ec894f037632d420381af0511070e8db86130382330c18581e71ac214248d38407195a32d438b81b3149e117a045d1b70c260704661830b0a7a070c65690b7080e087c2ed82d7196a1154179875b129a495463a931110d6022c5a542f380f2057c3c9847b11e204dc91a91a3262231d210fd1b70c2607041858cc3038632b485b84070a7a189c10f82f310ca1f4c63a879f262221a46ca82d719690bce0e091b70616330c29e8613038632b485b8407043e189c37782d7196a159422a860909ce237c91a85e10fb64b4a16bd1b71b820c2a10fc6130332066c63a88650dde06d409b83fd1b8232d20e1c53d02be1c5c1cd84cd01aa23bc28781c310e2066463a93b707c248520e0c4170ff2204c8db861103821cc43a2879b0d821e6464e85d1216e483c6a08cb10fbe2a742668135157a2c3c5b9815f0a164c5c28741c185ae46dc20b81c10e6e19bc128920f13321cfc19983c2838346dc40987f9082e1f7c0e0821f03ce4c1c527831683831fe440991b703820ea45b941c18ff21f7c409832b197246dc09a8b0f0a7a0b5c20b861102be070485b840700f21154202850c83831f7c29e8cb90c12159409a8b0f1426184465884cd06c232742e8833b0dc219d42da866303820e4c1c58bcb189a1b2c38441c1997215943ef86090a7a32c4266833b06c232742e48a13038201ac03b8bcb0bd6378c179433b90ca1f4c63c879f09710cae8db8dc1082d0bce26685c912222d4c0da8c790eb606644dd8bed0b224e0a0e0ccb101aa070492f942d07c2) (q (ReplayFast.packedGroup 6 0x1e40ae8b5518ae037c54140c58076187c03a803b063639bc062856301a2412482b81191dbe12640b6905a81a31ea419e87d0818b1ea43e88569063645f41a4905880fb1c7c2da4075800a46da034c55b0bfa1f2c28e403b984e001601d807d014600ec453800500ea01a443280d680eb07a40ca8005807601d400280c50fae01f43c18111241e0c447b0801f01921d1437187270a922742062c0050076023203ac06900ea0fec221407580d2001430e81a3036a01d43d79255067a10ec1a1926280eb01a4002803b0fae03440d18db30876349a01dc0c503d201d401d806901af37646a840d18f6a3542062c07500fa212483740b1856644fa050c6010f921d5203ac93b07f6060c034c0a1062202c403486970142035c06880c5174a00446f380050c3a01f442393bb0876062c03a8431111a01dc13483d31716340c1f98f1705663b0a03ac61d2776108403a86d481af01f4245831d0439034668a80c58142197405840a1802202c4068824308820f8401d927100d2001434b81ff01ae111c0eb81e503c201f40628401045e0be411e82d101ca056c0cd92d310da0c04426812505ea04c439180d5014104961b387fd019e049438086cb0c66175c0948e8c824b0c0411a82930e8a1ada080c7a30dca1b9c3fe83670c01034603480b10d2e001426c807d0022366422083a706720d1c1a2889f0dfa00ac130817f10060a2c3a787c1126102c63eb831100fa028c0088069000a02c403e843d03c20344218888d07920f4c03e8783085233fc1c986c30fc103464058069000a02c400881d703ca078417d807d102207f41ac8ac5171e01dc0c7839c80d30404034807d250203441d38125057a0d1c1a286fd0b0e06b449483f703ca2a541098208824b034403e843d19521f32068c125062a0494940810100d2098c18882fb002201f421083d301a24bec3ab874100ee063c0ca81d702ee1b520cad06f00f9063e57d80c1118d0346008807d07a61024221930d1a2a075c42f881103360d640ad807719c207244a880d119dd05de03a834c824b2ba4220844703ae0f84940810100d2108420486d504d21d5c97d881100ea228445983a2805f00bc1b89424820301f406cc73f0fe23012034c07d01b2040415580d900fa1cfc84780b1190e340466f86f500d210ec0eb8dad17120d041f982b080d3274c39f807d00d24ab2080ccff05fa1bcc00040d985560b64188803b03fe01f465481a70f3600446a8880708121a442d440d78c3614c406b876f0fa1035e298844d2545031601d8215042e07fc30d87a91c2a503c3e886f90ede0d2c297843f0fce1c4429d86b5052606d425b85fd011e2862058c65d0119028667587f919d9023600e87d705b202840c7808d087a1992050c7af0cc1027e8ed916d055a43f200ec01d0b1e1f5c051811d13a2027c3a2801e813f00743eb8c1b236e0c4c731401d803a163c3eb8b7b236e1ea42dd809f049622fc20e85b10fd60b9c7ef409f87560b1200ec08b0b1e00c416c80b109de036453281350a921f5c5bd83a9241e186c3d48b9502da19242dd87dd0502007c00e8201002a027c0b98291069206b431c840f01921f9401e80a1024902c63eb896d0b3a141404540a190261b044fc403180620dbc1598194811b349c21e818e80ff306c0da84b708a2239c23585d680e314cc5764051834649bc3e140358a42133423c85650c1211541a740179f5a0adc881400186f2000400880170c2638540888c2d0022005c3098e1500020de407b40178736022a003c03725f10006155839b000247a400b80511fea001c892800123d20de407a80f123ba425c7a682d904f22e0c8ae91e305ca00d441f8667068e123425881a523ae00e40e188c924b64dc419c8dac806b474400091e91706478c351915d015601540fc94012526089445889350c8e194c3288881110e22e49b88dad067e0d0483291eb006a20940388339237d01c61ae87970ece04e41cc405186f22dec0288f4d00bb09e416c40519fea00048f480f1002f0b9c81f400780020b848f4400186f20b64000800700a2005c133839b16f50146003800105b20de4046826700a1001e03f91dd224a001c0624017a31201fc8ee81011fe9001e0008379002e001c028c05d16f5001e03f91dd000e3d3416c827b23c6126c00b82231fe9005e0038f4d00fe477407f8ff4800f000416c871306f20e7c13c8b7a800301fc8ee800105b20de47fa8051000e040407f91891e9a425c1da805901620b8c8ae91bf23a21b7c056829d05be224c892888321e9001e028800701424492003c2d9002e3d3402180511fea01fc8ee800106f2023413c915d1c6e001c41d800300e21364428401781ae449400b915c81af0144050c0a105be4622050c2fb055501467fa807f23ba000416c871306f240fc055850701ea035c89280a11e9a01449ec915c818b1cec8c440a183fe010c13580a080ff01fc046c739231101fe00082d922ba01fc13b827904f6099c8df8f4d23c644945f980532222221c44488351202023406291d70cf6126436494250a9e41941a591ea818b000416c804b0d3a0d84a12906506961bac8f5408d85b2457403f82791e9a099c89280012222220445c827b04ee1b7c26c8ff5015a0a8404682e3018a40fa046c0012222221445a91bf05b247446d6835d06820cfc8f590650a9e) (ReplayFast.packedGroup 6 0xb7419583291fc50cae8058fc11ffa3fcc1dc832b1126225420d88bd07ba1f14807834706963fa49b98f84865733f486c900d05da3de2194c3151fe63f04167900b0682403c3e282dd1ffa0ecc1ee88b724b633f4170900c84ff0c547e082cf201609fc07bc895117a224c20d8ff307ba1f148078341068e0d2c7f18fe91f0a049c07b427f9fe60ecc13f43238dba3fcc482892307663de413fc2e31ff903de1ad8328816f12640684005800a09fa041c1d1031d0016041808b000a02dc409832a816f02dc14d400581ee0012169c08f01a10b4616784fc858b120406842b18ba2034205bc3e1010610642098371172a1d6c19287a9026a02dc15882d305a2152c2dd8dc10fce0b1454a859d0b5a2284434886b2432240c4308793236a1e7434c80d108a60c8a1b8c81301050b5697980d08107020c56383790832020c563837112c60b5414d8a2a86f30b545158a8506f2020c563837112c6151a1bcc371026a02dc16a838305fe0de454683cf0a460ea452e437986e2020c563896305aa20341a88ac486e32afc40b82d486df0b9c3eb43618e36472214dcacf172a1a4c5cc829b25ed02060058080800b0014616433b800a0cea1afc00508290c7e002831e84ff001413f410d800a04321acc005091d0d3e0028b7e869b00141db4337800a2802195c00512b50c760028986863700144d04317800a283218ac00516f507ce00281f2862300144b942fd800a312a17cc00513a90bde0028c9e85b700144fe42d5800a2a62169c00515010b460028a88858b001454942b1800a296a151c00519590a560028cb0852300145e0428b800a31ba140c00518e109a60028cb484c700145024257800a32ba12ac0051979092e0028cb6849300146604243800a329a11ec005167908be0028bc6844b00145e44213800a2f2a104c005161507f60028b0c83d7001456d41e9800a31d20f2c0051765078e0028c3883c3001463641df800a2c020ebc00518e5074e00289e0839f001466241c3800a2dba0e0c00516d5069e0028b5c834b00145b84195800a2b320c7c0050759062e002841e83070014661417d800a31220bbc00518ed05762ec849904c1056e2ec8f230e763d3a099c00515723302005c56700164972098c4c301a104be96c80d08253483c0684125800a21d208cc1d1052904464798217136d01b63d4806d230103460688103875200ea068c0d10c620344081808b0076204c4068aa5143a33440f3812882070344081803b026a204c58941038076057c068830701160444092811918f6314450e8383020618d466883cf0a8d0496068881301160e3c097835119a1022e002808a8223044409280d11026334a097c80d01a10496068880d174203444098cd08233204c06841119002034601d800507522d9c09a8b070222324c08c80d1025e2a4412a815f099a03540988c9b024a1ea4994859d05b504c60028805193104be0028c9913f2079c4028125193604a62ef802682330464092c005080d0466002811119260ea45b38c990a122a4416988051936423c5ca869313f236e439285a918d649940c383e1033616b40608301094207ac28e4111822200141f3808a822300141d48b6718362a4430989f901a2035406f8c9d02220c0408c8e150dfe1be42978b9924ca0b941778130823300149188c988223001406f8c9d19321e0491840e5a5ce155206fc0050fb2022a06bc3d300010346666800510263252066c005019903160b089d880fb46147918497230501d60d1813280d33f0480685951f61015e0f382d480a3057c954403b800a00ec61391b7003b16ec00281ff003900ee002805100ae204c01d808b0f52187c84787d10d2601d43b7806880eb00140288057011618bc409803b00220a8c1e78c8680d328ec479818680af205c028c0050076187c03a87a90fa20144408832a80a300148db803b00a2001430f87a90fa228242a54051800a328c02b8cab099a01a45b68cbb0076187c3d487d1211e1a4c3178a090022230c1b587e700a244140c380c507c21df46398c47033249c465985650c1201f40ef8b09025e0594976826f10d60eec935407d800a041c13f4057800a00ec30f87a90fa2423c349862f1946282402b8011090201f4461836b0fce01448828187018a1e142978c73033e2d6c26a833704fe0b8c0bf80c10602095a03ec0050c3e1ea43e8908f0d262824371807c818b18bc1b587e724de14ba034c005141200ec30f87a90fa2423c34985e280af001402b803b00ea1ea430f87d1065620440028057197600ec03a87a90c3e05b403491fb196501a6002908f0f52187c3e8875b0dde325c36085c519460704317856f0c1211540e687931cde47d474d8cab11ea236c471849d09ce11dc26586010e4a01a202bc817007601d43d48813018a47ec02b40c58f76337a02bc813007601d43d4801100ae04dc062908f0c3e1bbc3e8875b0d26337c67a8a3b01ae18243c988f52346238c64384e7079e13340c3876f0a7633aa062c813199d015e4098ccf007639bc409856900ea031402b80d101af337c22a8cf481a3471418b908680af00ec3d4861f0fa21d6c4098cf500ae337c3c988f1246a074c94f83a10f7214dc64340578076204c66f85b90f52187c3e8875b102615a43c983ff11f2209c59692c301a2015c3dc40d18b721d640be92c326b6))))) (q (q (q (ReplayFast.packedGroup 6 0x184017809b02820ca40a2811501c10516030802f000a01ec03c80b90182054c8ea903d22b60b9c171832b0dbe444444088b90542208419f834120c605148f3415380c200bc24c903905ce1cc4195414182820c5413b83150472001406080b902a6447c80f9123223219ec17382e3156e449c881911d1192234435086df24b6248415086c907821e5c88983412251054e18a8239000a02e40298153207a46f48ad82e705c6479436f91111102221c45c883505425094410833f20c5054e02983150472001406080b9122a13ac4408887207246e445c883522ae0b9c171942523b2472c82f86df067e0a841e091a8828303bc08a9039207a0f2c80f412b8166044c030802f01e20014095809b023a050483880f10446246a0a0c02f000a01840a0809a814300bc34b827b014e0284179414384f600462058010828304741b8412b805e09ec18a806100df004413d86d7122615642e88ef0802f00bc00b827b062a1a44037811d108d01be017801704f60c5403080b3000204ac161849700de034200bc061000204ac08980170166508c66e412b9fde0adc8ab4113805e099c18a812b022604745cd412b805e099c414831504fe044e030812a81670184017824d0166044c7848eed023a04ae0d7809a822702cc78a81fb1aba093434b80611e8e112c760802f02823cbc0898f510d0a1d3c0958ee310520d1415d82391e6a026c7a581150d463b4c91c888124a623fc14b88a482573d443a780611e8e1a1434b844b0072049c095857309b2050c397885b1e9e1b7c1c8411382823cbc0598ec11e2a02b40fd824d00c23d1c2258039005e0d2c1a38ee31e6a049c1ad815300aa3b4c0898eec82a7209444388ab065a08a20a0c24d0682093419f8ee301663c540308f471d8200bc09584df04fe3d22095c0611e8e3d4407780ad00722eac91d40b39d823c54056824d00c23d1c0178005062a030411c827b04ce09dc7a58f091e6a1a8c0958ed305ce0b8c7a78f450dbe0d7442c88811172232c15080b3121504ae017824d062a09ec7a582671e121a8c0308f470cf609dc79a82391d8200140608f15015a07ec2258039247201544409253119620740958f4f05ca0504797890b114a049c7a8834b1dc5050603080b31e8d04ae46588b903f601847a3844b0dbe0e1447f83271e5e02ce19f83411dc648ec7a84061805e018418a80b3000204ac16c827b0e7a3fca095c0610166000415b802f062a0b6413d873d22b503b66be8f4880c30184024837703590186076806f00c211ba076c37706e502ce07686d909e60d8c05940eda4e202ce34a80b324ba11b427984f709e203b206dc5431e92036c2a1903a81db03444e8808d049a126c0bd81b7003d02f688182af1f5902ce34a80b309e612bc600872f019102ce05e84f70165036e07c80f11fe102f636c825b01674bcc008407f91a221ec107407d8602150c8c2406f9ac20042017c01100fa00bc0f3806e80fb1f5c03e80b30b3202cc068807f046a0ce41548499017902ce03e80a7005d01fe03e802f00fe029e2ac801080ff00bc03e87d70d2e06dc059407d805e0484053812b00fa03b432b80db0fae49740a984f703e216142be807e81db01f409584f701da00ba03ec12b005e1f5c03e878f002101f6017812b00fa0504068412b82561b6203ec4a900fa0aa424b80bc8257029c3bf84a902560a94068807d02b6125c154cfef0552455a179c3030da50a9601780ed04b71844008414b8c3e0dea095c7d7016b498498e8c00814f00bc09087d70d2e0d9c3fe81f10136012c12d926118020bcc2e68475014e0a941c08c150256052c05a833a8703096c36c42a58bd21b94298861484b7026c3eb802f09ee0044076927524b9089e6918e79093239fa0e2c7b503461f720a0c61b01db350400840b3a68602862ab801080c3306c008402f800a2d241c08227055600bc0a084f509de004431585530a921f5c42b863904b61a5c05080b3038a03b4030800f00c608741a38e8d0525096e0028011028200bc15584f30aa603441c18657172a022a017c2ab0fae00141c08227005e1b62113ce2b01fa356a017c697000a4d0c37283030ffa0e045a48011179a18444a6926f067a0d04059834704b6089c36781af047212341528053060241548b9802f22f1096e00887fd000a2d240a083a9035a18e41c180d11146096c262438386020ce21c0c0bd1e450de685b80d086e33bb484a849921210ce67918339230d0a96784910d01fa3eb213ec04b24c230041f882f30b9a05641a680a7096d047e2e88c8281c340f424c903880370014052801b001e07c4070405780ae00ea052c11f115a001202bc7d700ae06b45fa82a50696086c0f882c7095604d443f85d1014a306c5d882ab136a4f0a02bc1ad058e2fd4152834503e212ac19f819f00ae001413e88ad00c604d4309863f1c960432152c1ad054a20a415542418d4609047d143398932460a195cf4f23b212648f243299e12447c24c91228137130c04d80d0864707f41e981de84ff04740d640f79fe603dc37e8807174a3b241919005098609fa191c0f7062a04747c9427f90f2034207bc0f71f620c3c19440f7861e3f04167900b1fe60c8c449889501ee09fc44188bd07660ee47bc8ffd1fc601541728341067240348078fe90d4a35dc3e2822907020f7a194c315059e) (ReplayFast.packedGroup 6 0x184c01d40fb80321d5207cc01902f503960ac8469032e039207ac61f003219bc698920f13320ccc39f40d9890e40ba051c7af24160d42049c0190a8d023e00c81871c290216449923d097901b606885590009017e2a980d080b3016476180f51da9016607c80ff1ee901368208ffb01e23d52006c019001900f607d8121000900ce93a803a803303640368033009a001401e81c50fae08d4021801900de00ec31d92750ba2174c068933124ba1254130816a8033006401e87d70d2e00cc021821d06ce1ff40f8804d038a1f441a5803b096e06b402f8059011e18e44a580850dc60792042c03d006607c42c586b12785006600c803d0fae1a5c0198043043a09ac1b387fd03e207142ff853100764c1c050863900b2252c35882f4803300f43eb8697006601340e28019010a17fc3d6803b036a04d41469324810b006401e87d70066010c0f881c50fa20d2c25b407f89a60282037c4a9048e0afc1538fbe80db00f401987010fad013e09a803a806700f43eb806d007a00ec019804b008e0aac34b8011038a4d0c39787ad0fa20d1c0378633042a17443818617032613143558358806700f41558697002217640ff81c5043a08e4036934309421eb43e88bcd067a0d041a3826102fe18cc019806f091a00f400885d906ce1ff402680050296013c18080851062214c09e836c80df024c037406d807a00ec00885d905561be490780d100fe028c1308499046a01b4045407f8076483c93a925d00fd032678d849509363c62046d16d22d6125c78e40618986034404680c900c23c9a064c49509363c92046c4c3011a0342051c69509e64d0a049c01101a249840ae408da3363ca424b9196809b075401e81f1009a015c98382c7033e024c186406f8d2e4d0c0db8234809b06f401ec03b00de00f44e880a3011a0b642508113062a18ac3828031038a022c3d4829b0c020b8c17282dd0356499406485b1050e05b42578d9b0099028e03780a28227044c037c06f035a071c18a81d583ce00ea0e3cc07038a01bc97381ff0fa2071c37c814d0115071e01d806f25ce07140da85fd03420c4c0e381d50b3625b40ff855d042a122405041d583fe085419a41c7807609ec6038ba500de4b9c0e385d1241e2f3426241c780de4b9c0e287d1062609ec6038ba50d2e07fc01e80d103aa071c04585a9029a0b8c17281e58df228fa037c1e500dd0886279932a841f130c0e380d083f30cfc08e41e58f52022a04fc011013e130c0688f1b055a0a220e3c01101c202dc1598f1a81c3476c80282b322d902f61198010807b071c068803d0a86001201ec0e1017a071c068803d0d161a540c2811701450616008818503ca125c87d82ad22d5079644c8010830b0614008403d807a02f439780e126861b9c0e3851f1c0e097c089c1e70145038618980bd007a1a5c9a186e70e5e071c28f8e0704be079c42440bd807a071c06882d924c2038436b81130179038613d8279017b004405e886701c2125c15a916a83af0f3c00841d58eee49720e3c03b0a3e4bd20e2c611007506be08d8279062902de7ff8ec7200a130c05b415b8a9a03420a9c1d5033a2fd401d4141831e35fa095c141025505162ea80d0828707a41e9824882830f3c1ea8c88825709541e981d6820b07940f58291047a0414109411f8d5a1aa428d411d83460f32089c11720dd03867b3849723ed02f624d84951eba0ad478c40b984e604c2059c62f0389029e3c684328143055425b407f88a2279c30e84d100df0d2c9114061a32a12648cd403d983600ea017d1791fca03f479a4017823e0342008c0610166005c050806f007a029c80e80f1015601fc04d89d10d1600bc85880e1113a0e2c11c8010805f018403f80a101364a84017407f814e005c03780b3007a4074078800500fe00ba053c06f0142005c059802f014e096411f81c7254202f2053c06f016600f400b8da501e20014157806122ae1a24224802f072a274403fc11d283500f603780b300c2005c224802f05be0dbc171889d007a01fc08a8005062a08e405382af017a455c88886891a31029e11c80c10172112487390bd21621b7c02984eb2222071c4408885110e0a1445c88cb116a20d411082a106ba0f0486a80a700f24a72053c45b284a1a14825834321e101fe00b80a1005e01bc05980610136274407f80a7000901be017806f1ee60b7c05980171f3e3eb411f805300de3dcc0308fef0d1211241b78ff70d4a507a037c0611fde005c7cf8689014202cc224802f00de03bc18a823900fe034424c8ff30d1628b47d6899f1fee0386397808d035101fe017806f01de0c5411c80b300c23fbc00b8f9f0d120284224848d01c209c47d6807f08b613643bf899f1fed0386017806f01de0c5411c80b300c23fbc00b8f9f0d121124107802f0166005c7f9887324e624547d682e1019101be017800500de001403080a1005e026c053c3130021028600b82d880df04747c84017802e0184017806f0142050c04d406f805e0bec10280170dde01bc166889b11ee02cc0898fad00a607e40308fef0066112c34b8315047209ec13b8ff31fca08ec48a84990d4619ec26c8881110e22249a188cb106a240436d8253010a509436488ff0c121d742bc40a1802e01bc05980611fde02847f98499014e0342037c02f00c202cc089812b01c209ec037831481c3)) (q (ReplayFast.packedGroup 6 0xb3c79f8f131d7e02b43128924800f3cd40018f431df21a1c05e802b1e263afc01b893910e6496c0038ed1011a0b949b883b31e6d001e05e8f131df2000c7a186871d7e00dc49c887324b602b405e802b05ce0a7436f8f4080073c4c00182d9000600e479c8321000d00e601c80031e7e3cd475f869b0dba012c2818ee10b7e0d047964039868213640038f390096000c79f8f351d7e1a6c36e8112800f000c79f8f35056a3afc0568039248a20ec92d8341013a2b22001c02b000602f416740039e263be434980071e6a0ab475f8037015a000c79683b9065e049c770803d11ca136438385030db63ce4042829e807b20f441d923d24b6170449c400380563cd477c82ad1d7e02b405a8f3d01721bec37186e50dce3d0401e82dd1e0e34243b28002807b3cd40ef8f3680071d4c0568f35055a000c69086a51a12224c44b88831082239429e8f3b00aa01d4311864f007901560158f3506ae0cc4114801d00aa0ecc76882e31e6d02e679a8ef9055a3afc0568693000e02e43838f4109b2239492b8d08816b3be479a82ad1d7e00dc34980070cfa24e477c8ebf10f6210447284d9136a1cc47a0400780561ef400c80b51e7a03cc167869304763c4c77c8ebf0e6200dc7a0811504061ad478381ed000e21cc17394011da1045677c8f351e5a0ee448f864a82270d2c79685bf1dc103ce79f80b501931cf479e40c38f5208b205ac0190056022c4f58e62805700ac79e87471e41000e0018f1280573c8401587391e8100f625e8f38800702f4146800300561f5c75f82ab01860464056802b1e423cd4176803d1da202d479c8d911076496c14c83b305d63cda061c28d000600ac149817700ad000e7a080031e76030c3968f3f059e0322061c0031e763d0439d8f2080073d040798f211d7e1f5c0568d09112e210406180030072136479c8ba90e6a3cf2079cf41022a3b440468ebf015e225c42080c3000600dc01c84d91df23ce41678ba91e7e1ca479e40c99e6a3be4156828d0fad02e679a8ef91e260ab4354802b01920e1c7a180b91da20b9479b83b326e2224c91e8425006e3afa064cf1300563cd479683b9003a0b941e240b985ce00aa04ec3b91e5900ae790802b0e863cfa015c02b01723b42015c09d1e423afc07982a91e423cd475f82bf005603cc001883b24b620f446688830156027434586a91e261f5c5d4829d1e72191c326803908b6009411c826d21ae3c1a015c09d0d5207c434586e3087e13644da80b91da23c8475f84d9005620ec92d87ab1e6a3c4c48383b91e5a1d4c91140b98d16027437181f10d52144a015cf35057e364493d8f3900560df204ecf210e963cea046ced11e26206c7a0403d807a023204dccbf0a2900f634e800b0096080401e809b00c609f414081450956039c0f281e081370aac34b803d00c60804046804b07e212dc0ac833f068a071c089809c811b00f406492e705d204c4046809b0172077e6d981de81930cfc17483c505360072046c0c901190276031823705d2493c71d80d08083010404e827913d6094c16442f586d203b402682f38766016a16bc30b23b61cd48ef42cd85ce27ac15dc89d003e1ccc4e8429b826202e404d83b3076203248a3428ba06603c47f042818562172c0e34145828a173c0e3427380be00ea116c711134d081e69d82bc83d3081c00e40eb882603aa02cc1290075013602c804c830b454c1dc91a4819b0334099409f813e061409841138226034205ac69709e602d44da41bd8b3e16bc0de41e38d5200920f0c2b10075077e1d9801c83a7075415841cda5fa00ea0d3c3c5003905de0f3803a82c3184c0f3822c803b0074409801d007627c4045880d0126323200ec08b03d200745d0880502ed00760f181df02c207a40e9808b0076184c00e82b1100a18fc14b8abd0c7605dc0f381e1034e147c0ad829b0f52023c14587e51bf90076360861303a620140bb8b95003a023c3ad81e10e4a1c841458273039a0a0215bc1e725f90ace30c88d4855f133c150422d856208b2139c66b0019077e02781df10262c1208cc27302310aa6144803a80370a3400d418b83161f9404740298082022401442a7858a146a116c06d0c7905a60b48029024208b2152c2b115790a861628516852f0ac402f863a851f1e8414740ef81de190a148c0ef17ed0876077821c813b03bc04e40c781de031a0f9c0ef03e5048e0778314800b048c002428d861e0012144c557000909fe2a88004822b04540024117822e001208dc11b0009079e0f3800484e70c64002408981120012138c3130009054e0a9800484d70d8409840358b7200d2080c0190201099e16b81ce84c30adc9fa414d847605320a1c0190285094600c8322848b0e3c12240eba58203aa0c3c019030d03d612880f482570064095425f80321b320d4c0190351096e00c834e846708cc48e425980321c3a12ac0190889094600c825084a7006436c424d80320c22048c0190121091e00c8782847b006432d423b80321b82119c0190cdd088e00c8674843b12342b041e5891a175a0eac48d08d9071e2468472838b123436b40d1898e03420dec4bf01a106de23380d0832f12bc0684193896203420bfc46501a105ee25980d082db129c068416b894a034204ac09501a1057623180d0829712b4068413d8b9a0342090c48501a1044e24180d081ff) (ReplayFast.packedGroup 6 0x19403180a78c0a022a034c0b300461a0c1a2803b008618e4315805f004a0cfc27781ab03fe04d42a4861d001e00140aa80a901b2084405381dd021a01a40ba40d98d06076c2e1878708c100969be80248167008c0e840af8076001402f8023001e02bc3a387391db63da4078900c815f00145a4803b008618ac3ee80230d0618e40ff854900be187400780af016603c47948f0f1e3e1cc41dc8f2b003a1ba410f40698e8e01a439c8f6880d303f403440b39d76100c24c8fd4815f3b3c81684992061010e011800f28060b3c0e880568047008c155861d0046001401d805f0a921f5c09a83a9060207c4080825f0342068c018804327860282018c011003200740eb83d3034a09441658256804700c40d7801103fe001409182fb003202bc00e81d707a60854011819d034a09cc0598549026a095c16581fc816700741e98019034204ac10e87ff01b21c940e74023800a048c01881af042e08541a68011003a0f4c0eb861d005a07fc00c8d27036a0acc07d8137029e05240fe80b307864cb41ba8257004607cc10e80e302d1008e002805f0752008c0d240b3838e09ca057c61d0062001409181a3276206d402380b3042e0cfc0a782b3023a0f141e18411038e02ba059c1ff0d2e091c19f844e80630b6401d808b006202cc09a83a90a92017c17d8019000a007407380d703ae204c0358b8f1666072467740e7901a201418f81c305960a8a06bc257034a04240fe40b18de6035a057c05f03e500161548004815b235c00e409f800e0b4201ec0b11181002e01e84fc800b1874057809f000a0a3413882470d160094005409f800a09c4146861d01ce02b40d4825f0dc61a5404f80f8815b1874002828d04e203b405684fa81db1bf415d40e789fa1bf416c40af89fe02b60bb81b0813f06c408b809e801700ec0f3812e800b05dc0f88057000a002c4164045929603ba019cce91652043c5c24013807601140098129000e02b401981c6815b003c93a40458026001c022803317e10116022803a8137165405780ad1eed012681080f11f5d0116158800f190500ce34a82d88027039c4f5828d001e0114024801305be0b74026803b013600cc072c25d0039026e02485430a7a14cc0bf81b7054e26e40828bd48067002417980ec802700ec01980e713d6003c0098611038a026a009c033008a039c4f5828d001e001c00980e502fe150c53540e5800e003c073828d13d600cc0098049197e03942a1853d02da06dc4dc8515020903963098045001201ec04d4013809201140098113026a184c085809b82f618ea019c049008a004c07389eb051a003c003809b197e00cc0bf82330a86002401d813502260392019c00f0066012407389eb000e003c146809b008a004c01d8613022a3f3c0e9863a822b184c09a811302160b52089c25d026a4b9c88281408217150c07280088137012402282b90a8614f40bf81b713720414162809a820b1514299853d05ee335c12e83a9026a00745bc852d163103ce93a81f281cf001c1eb40bd84164882044cc17031d01d63f9821280db20044068bea801f01b434a804f011200ec02f862b02d6052c003861301ce0ea405e8de3044206d412e800f002a004c04585a907f205cc2d98785031601d47128352817b001c04481930076017c0db86130d2a1f5c6e082b30e0e03cc2ff81a10cda028405e808a81cf1a5407340f782a2378a079c6951369039e2b3858903dd03662fe819f04e90226044803a801b003438f808e8113001c036869509e607545f8801502ae079c3098049036a17f4073829101b21a545f88015000e1f5c171808881b31a543098bf1009206d42fe81d5002a036428e800d0b5a15fc04540e786de26d414880d90019039603c894515c61fdc0f540898c06022a036c00705b100f600382bc805f0b5c18587490e764792015c15b0075002e0448004800f00ec09a802b000e300434e804b17e204f400583f1007a2ea4469815928161dc41a083f503a20d340ff806d267e4b9c017808b11e602f62d487e705c60b746d1402f803a02f492c808b0f1623cc08680e5005d02f65a4808b02e2022c00e810d017a368c38e80e5830a1ce4398917e817b23cc3f3406d83fe12da01ec03d0d3a012c1f8800718022fc409e863a807b001c600802b007a0674159403d800e30040f983728057001c600869d00962fc401d806d24e9001e025869d0076183c1408007005600f2003c03b0c1e001c14b408d80ee0c140e181c90545015603b830507261b0c0858d78800f07440e2869d009600ec140860f00aa1a7402581c7011a1ddc1a0803b009e001c00e81d1018e150c03980b9017a01ec064c07915c2201457140bd803a07fc00184c91e663d2c794810d085a15241d8830502de039408240b98d8a1b045f3880d045d01ce06384d905f60b3c50580b5075201cc3608bdd15c20b2c5a04073818e03dc04e8f4b0002456c0398260813b031c04e807915c60f440f5409d813a3cca05ac6c500f63ccc7a5809d87723c72046c69d0096071c2c0803a80ab0a2431d403d838e0a5a003c007007307e4987402b868e0d147ac4007800e17a414b803a800f17fc34e804b01ce071a001c0bd0056001c75f82cf1e7e3c4c36e80031e863cd43e280ad03763ce434e804b0cfe00e437b84d909c22fc479d8197019100e601580bd000e))) (q (q (ReplayFast.packedGroup 6 0x704192824a806b04d40ca832503f9009600886c10a6a363c28681370eb602645ca81a48043054c0f3827f2602069200ec0730022007401a803b00ba01f4010808b0c2604d4402831f0c7e057c0f380250496159430480550332066c051405580221334292850f11d21c4c88a40258022184c31d863f03ce041c0078582803b008401d80630116017409a81c304920a8c104801d012a00940ac8268803b0044147801c8043018c01d81350042172c158803503860a8c10482690212009201ac06300ba0154008803b00ba01f415885cb026a201418f824b02be1444395803480fb201412b407380c601740e18055900a0692021c011099a057c6fb4025802202540b0813707fd0086021806300ba00ec3098135063e18fc0f3802100aa0094033807d011a01dc402825703920692012c04b00490156025805d040a01540e88066804300ec309863f03ce18ec09a805d0086018c15582d9040a015403389eb04f201cc0104055807604d402e831f00c60234402805502be0692021c0430115018e01d81d902a6184c32080630549017601d83250076022c04e931b0d724c0401382e505620bbc03181f100b90276008803b01162e543ad8069174204d40f3853d013a133404f831d06220be418b819b02be2fb4287893f0e621e7204fc0930115027601d808b066e024a02bc011099a14f40cd850f0b2637ba01ec16700210086008804b007a0304765401784fe0732008c03b0116008400b80570126004202ec029014900860108057901a0172014c1e702362fd40d680570342067c014407f80fe0d1c3eb82d9009627aa04ac1e7035901fe01d8135031e0d2404592e70c9101f6182806680e7012c00c80b103ae06940fe8011020e01e40ad8256805b184c0f3809c804300ec0458021102600b2010c8130042024a002c00501ed01be0028bf080c700141484041800a0102030c00503a90176002812480b30014160404b800a094a01ec00504b500e60028de2806f00149ff4031800a26d2017c0050a0500b60028ce0804300145114017800a0b6a008c0050485002e01d85430a3e005a002c03b026a00440058021000a00b4003809f00b2150c01784c900c203f405b402f80b200b40088037000900b600887d713d600ec30780630042001414b8543018e002403d8066803f0b9c0094011805e0014091802d04f200844e88021002200140178123005a09e400582cd055e00c411e824d048e0b4c04a8283003e1ccc44e81a904b2431434a80c9037a08ac0594031800a00bc091805d005b00b40088021001604c40ae803105b206a400f8733113900b60108011001604c40bf834d005e00b40ff815d0076183c15880d1024200e403f84fe807307fc25580fa802300bc01e86c1000a048c01c82790022150c00580210586083c34b804b038e01cc1e780bc807b00142a1800b0042038201cc0050a8600c601089d0805f0014180800b00420aac03787d7046a097c399803d005d002e002800b0196002c03e82d880171874018803900760a5c0e28285001501f60188021000e0d142284039848e00ec345861d134e0a5a001c38d00ee000a018c03b0072187414b8021038a0a1c31d859b000a272409a82fb014201f41719225006227aa03ec0050a86018c0108369238601e418f40398c3a02840318021000a00ec14b81351392002c03e83d3079e02e40e580d680170084005868b0c3a0a5c4d386a90026279c01c40cb85b20aac13d81228143008401d80a1011500c61d78030803b36dc00e40c981d6007205ec3af028502e61d7825081670ebc08840af848a0072055cdb3003902a63db801c814f130400e40a39bae0072050c24f003902769d8801c8113231400e407592220072039d33f003901b66dc801c80d3028c00e4065879a007202fc1a30039010e209801c804727ac0e882068043008c01d805f000a04d401080c713d61f5c011803b00be001409a8021006f0744063402180c600ec09a854900be147c0028021008600dc03680c906de04d4034806480db0ea41b780cf026a01ec36280690302212c46c88610b1a0fac2bd80dd01ae1fcc14a4069982e02240868002806f018c02180210076017c011800f000a13640e2806700f61b1476c8ec9006e3c02033c067101a204c5f34067844a2014117406580da01d41124037815600dc065883d107648f492d84bd1272191c14e8f1880c703d401d404380461de2012c9eb0fad008601181d100460094987801d001e08c4167868300760e240f78021008603d431c81ff026a017c315861d000a071405c821901424da403183410ef602743a892591691018e9b4806300f207ac56e83070419018e7948f5b1ed63b9c2b9835e804b00ec02f804301ea0094011800f059e0f0c03181ab03a2008c09a805f000a0cfc1e680730039018e13d81c48073269c388808a804b0aac02181ab007603d409a854900be18ac30e80230d0602cc1a2833f004a078c01c87dd00c61ed404540638c56001400e80bd017202d43f1809d104100e6011868300be078c0ff8135001e00142b585f7044e170c01c86b5003a077405c809c804b02cc0a480230d061bec031802506d6022a031c03b03fe04d41d4805f038a018c0b983f90115018e2d78067014d009601d862b008606ac059833f00461a0c37d863903fe017c0128069015e) (ReplayFast.packedGroup 6 0x941b8400f800603fc000804510d621840af800702120644954805f026e0dfc6e9808f17421c9462c400d80da022a004c003007215e2001c103009e000c0038ad0800700ec0008135000e022c567897b044608ec0c3852f0e26000c004800d03ce025415b894f026e09fc59380471641003600087130f52015c3928b2080130004034808a800700040458acf026a001c4bd81870e2608ec111852f0f5206e40b0802300162c8401e80d52652015c9c081e915f90006004800d009600840008031005600ec00180250752004c016801f00a24af4008400d807604d4001800d006a001c004807901160ea40368013008a0724435801d10c224f402e8050801b00ec30981e7036600341468059003612ac16387d6801b079c0e680058052046c0f8400380a6004c0048005001a000c06f801880070024006803b02c2000c03580350016037c06a81c9074a0f84056805a801b00ec003800300d6058401a800500da072400e4003802e00cc4f580090006019a004c03b026a001c00a400380760584001807f002e002c03b8009001e341c01b8053006a04d4309800501be004c0af806102f2015409b85bd001a01d2030c03b02c200d4002885d10c648d4426804505e201b400c4013800e004a029c2a5007500ce3eb8053002e074401940538076005c09a8083011607fc10d83f8806700ec0b08135000e019c0018014802f00ec0b080170246007c0258021000200947f5827705b1005e0258052801b005c01940038006003202fc0c50019017600b813280b7005c133405594fe0032008c4350021014e6458010809b263c008404993760042023c57700210116694800c80831164008403f8176004201ec4cd002100e63048010806f0e340064035860e0032018c3cf001900ae17f800c804f0f940064025885e0032010c6f50021007e0608010803b005c6774019802e33ca00ac0171665004e00b8b8e800b00ac002803b002600540e68007132200644b68b95159e48a43b7871f04a900660068801172100564e4803a802700ec4e48017000a001c5c74005800a05dc0e6400790260032002c00d00220c1c29e8005002a059c00380130022003400280150a7a073400c8167000e02043d8801d00420f9419f81a6803b011c0d581ff05c600942fd801d00ca04b417284d6803b004402381ff0a7a18b417282a70a36135c2cd85ad028e04b402284c901b60ee414540198022003400a80050a7a006400e8007197e007c1f2802105c6009617285188043004401091ec80330034008853d060e467437a80070027004c7e94015801a0044002853d060e18a402582cf000e461471a91951fa644e422580bb017e138c26d81fb002a416465f801f07ca066c1df801911fa09bc06780d310d20a84447845502c604fa00fc0e5007500660068629033606fc1df90c8802b001400680110a7a012c1678307230a0d14217917c800b07340dc801905b2005400280f30071005600c82d90d2a32fc00f85190542145c371803100de01842cd8487002a0994926401f8fae007400f80198fae0044012853d003a006416c89eb004e002402d803505ca0b741538087009201ec04d40358022003400b853d001206e417a804d00be01b405481a707da108c044803704ce2fac13583650571009e008800d0a7a073400e89eb05b2009c17282e1006a0f9405585fb25ce03a40c48040806b004429e904121e647b489580d3007e09046b491f0804f0a9c28c80c7031232fa012c011001a14f400e801905b2474c874903b22b200fc069802507ca473416e9121173e090411c91db023e10a2012c0110a7a45648e9801d010a4dc2011c61306f100868f984e51ff50076025803c80330034008853d05c6033c183862900320f940cd81bf23da3a448e6910710d2138c26d88fd077e458a00cc011001a14f4171801d23a643a48e683e900323d2416f9121047e014c2f781f680330034008853d039a0b8c0dc80192385007600b8011001a14f417183dd117622dc91e925b003a12f421391ec803b004429e8fa5002214f405d8299218100669f4818d01ca07ca00bc80d0019004e0088dc72339003600e800d014e022a006c00d002600ec567808a8027004400980170d8214d4006804f003a006401d808b172a02543ad802100460c446e080790a1a098a011c14d1729008630f81f10e4a023a00cc00d0116088c01d8b950042006400e89eb0c3e07c4047876f0a7500860068017009e00740e2803b01162e541a583430042079c06387d7029a02d418d40218e4a009a00bc00d0c3e00741bc803a801b007401d861306f2005c027800d0026201406682fd190a0c7c01d8021012e079a010c0110026003400e803b100a0c7c64280cd25fa253c13f824b08aa128a00bc01d127a022a009c01301be060c49e801c8027007401d861306f204d4104800d02fa059406f8183062e005c39280a7011e2d1c434886b243222444308191026e004c3ad85810041004e008801d01be060c053803b0c260c5c392808f04921e8430586f106f21f1c3c980bd04d2004c2c1401783ce005a010c01d01be060c1248095001a1c942e3840d00a208bc1bf83550046085c02580b1015d003601d808b0c26007401085cb157a070c18e8805034a1ea4048800c8043007401083a9038500863098379100a008401a8079004a)) (q (ReplayFast.packedGroup 2 0x2b3c11d82230f52066c0138035001601240218071009a11fc23e852f007e1e943d381f50ca9003e001800100762b3c11d82230f5200140b0800b0046001c00780430a5e370451b400f800200ec0038dc119cd0016000803b0006171c0458b95159e088c061800d004e003c04a81e7056e04dc01780050d4e) (q (ReplayFast.packedGroup 1 0x26440494003801a022c01d8001000a05840118007001e000c5178092800700ec0008003008a21a490c85bd172a1d6c01c85750082112c00481390276) (ReplayFast.packedGroup 0 0x103011600ec0008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31596 : (runProg 6 (evenMask 217) (s31596,get4 s31596 0) p31596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h85 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u56 Z3273 56) 64),(R Z7017 u70 70),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4562,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1603 87),Z5466,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2328 109),(R Z6404 u85 85),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z163,Z3500,(R Z7336 u16 16),Z163⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨(R u107 Z1815 107),Z5733,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z6584 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3724,(R Z7489 u85 85),Z369⟩,⟨(R u56 Z1217 56),Z5002,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1994 u70 70),(R Z5867 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2778,Z6788,Z2778,Z2778⟩⟩,⟨⟨(R Z590 u16 16),Z4192,(R Z7652 u94 94),(R Z590 u16 16)⟩,⟨Z1418,Z5297,Z1418,Z1418⟩,⟨Z2202,Z6122,Z2202,Z2202⟩,⟨(R u43 Z3009 43),(R Z6906 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,Z7089,(R u65 Z29 65)⟩,⟨(R Z957 u23 23),Z4616,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1625,Z5492,Z1625,Z1625⟩,⟨Z2382,(R Z6442 u85 85),Z2382,Z2382⟩⟩,⟨⟨Z190,Z3547,(R Z7384 u16 16),Z190⟩,⟨(R Z1068 u23 23),Z4869,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1862,Z5762,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3799,(R Z7533 u94 94),(R Z402 u70 70)⟩,⟨Z1254,(R Z5039 u124 124),Z1254,Z1254⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨(R u87 Z2831 87),Z6819,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4274,Z7683,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1442 90),Z5326,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2232 107),Z6216,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),(R Z6938 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,Z7146,(R u65 Z63 65)⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨(R (R Z1673 u94 94) u128 128),Z5661,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),Z6486,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z263,Z3613,(R Z7417 u85 85),Z263⟩,⟨Z1110,Z4896,Z1110,Z1110⟩,⟨Z1885,(R Z5786 u124 124),Z1885,Z1885⟩,⟨(R u56 Z2645 56),(R (R Z6722 u70 70) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z483 u26 26),Z3859,(R Z7576 u85 85),(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),(R Z5205 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2067,(R (R Z6040 u16 16) u70 70),Z2067,Z2067⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6845,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4340,(R Z7738 u94 94),(R Z749 u16 16)⟩,⟨Z1477,Z5375,Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R Z6276 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3171 64),(R (R Z6966 u70 70) u85 85),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R Z7259 u94 94),(R u65 Z125 65)⟩,⟨Z1009,Z4783,Z1009,Z1009⟩,⟨Z1768,Z5700,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6542,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3672,Z7446,(R u87 Z336 87)⟩,⟨(R u87 Z1181 87),(R Z4949 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1959,(R Z5835 u124 124),Z1959,Z1959⟩,⟨(R u49 Z2700 49),Z6754,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4030,(R (R Z7603 u85 85) u94 94),(R u43 Z522 43)⟩,⟨Z1383,(R Z5265 u124 124),Z1383,Z1383⟩,⟨(R Z2100 u120 120),(R Z6072 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2958,Z6870,Z2958,Z2958⟩⟩,⟨⟨(R u78 Z815 78),Z4514,(R Z7785 u94 94),(R u78 Z815 78)⟩,⟨Z1572,(R Z5409 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6354,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3248,(R Z6986 u70 70),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3277 64),(R Z7024 u70 70),(R u1 Z9 1)⟩,⟨(R Z904 u26 26),Z4570,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1607 87),Z5471,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R (R Z6414 u85 85) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z173,Z3506,(R Z7357 u16 16),Z173⟩,⟨Z1035,Z4849,Z1035,Z1035⟩,⟨(R u107 Z1828 107),Z5745,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z6592 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3758,(R Z7496 u85 85),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),Z5016,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2012,(R Z5956 u70 70),Z2012,Z2012⟩,⟨(R Z2782 u120 120),(R Z6797 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z602,Z4216,(R Z7656 u94 94),Z602⟩,⟨Z1422,(R Z5304 u124 124),Z1422,Z1422⟩,⟨(R u43 Z2211 43),Z6132,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3042 107),(R (R Z6917 u16 16) u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z7107,(R u65 Z34 65)⟩,⟨(R Z962 u23 23),Z4648,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1630,Z5497,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z194,Z3559,(R Z7390 u16 16),Z194⟩,⟨Z1098,Z4875,Z1098,Z1098⟩,⟨Z1869,Z5767,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R Z7537 u94 94),(R u65 Z434 65)⟩,⟨(R Z1275 u26 26),Z5045,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2054,Z6005,Z2054,Z2054⟩,⟨(R u56 Z2841 56),Z6824,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4296,(R Z7698 u94 94),(R u109 Z664 109)⟩,⟨(R u90 Z1451 90),Z5356,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2236 107),(R (R Z6242 u16 16) u85 85),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3134 109),(R Z6942 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R Z7176 u16 16),(R u65 Z70 65)⟩,⟨Z997,(R Z4726 u124 124),Z997,Z997⟩,⟨Z1678,(R Z5669 u124 124),Z1678,Z1678⟩,⟨(R u49 Z2492 49),(R Z6498 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3632,Z7423,(R Z271 u14 14)⟩,⟨Z1114,Z4903,Z1114,Z1114⟩,⟨Z1889,Z5791,Z1889,Z1889⟩,⟨Z2652,(R Z6726 u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3866,(R Z7584 u85 85),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R Z5219 u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2077,(R Z6048 u70 70),Z2077,Z2077⟩,⟨(R u56 Z2859 56),(R Z6850 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z758,(R Z4358 u124 124),Z7754,Z758⟩,⟨(R Z1515 u94 94),Z5380,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2252 43),Z6296,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3189,(R Z6971 u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R Z7295 u16 16),Z139⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨Z1774,Z5707,Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3682,(R Z7455 u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),Z4960,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1966,Z5841,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R Z6767 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4056,(R Z7612 u85 85),(R u107 Z551 107)⟩,⟨Z1390,Z5270,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6080 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2971 u26 26),Z6875,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),Z4524,(R Z7791 u94 94),(R u78 Z819 78)⟩,⟨Z1578,(R Z5416 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6362,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),(R Z6996 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u56 Z3281 56) 64),(R Z7032 u70 70),(R u65 Z20 65)⟩,⟨(R Z908 u26 26),Z4584,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u87 Z1612 87),Z5479,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2358 109),(R Z6422 u85 85),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z3519,(R (R Z7363 u16 16) u94 94),Z178⟩,⟨Z1039,Z4859,Z1039,Z1039⟩,⟨Z1841,Z5752,Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z6605,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3763,Z7512,Z386⟩,⟨(R u87 Z1232 87),Z5023,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2021,Z5976,Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R Z6807 u85 85),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z612,(R Z4242 u124 124),Z7662,Z612⟩,⟨Z1432,(R Z5311 u124 124),Z1432,Z1432⟩,⟨(R u43 Z2222 43),Z6152,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3057 64),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7113,(R u1 Z38 1)⟩,⟨(R u87 Z979 87),(R Z4664 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1640 64),Z5502,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6466,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z218,Z3581,(R Z7402 u94 94),Z218⟩,⟨Z1102,Z4881,Z1102,Z1102⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R Z7567 u85 85),(R u65 Z446 65)⟩,⟨(R u90 Z1281 90),Z5050,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2058,Z6012,Z2058,Z2058⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6833,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4312,Z7705,(R (R u78 Z720 78) u94 94)⟩,⟨Z1467,Z5362,Z1467,Z1467⟩,⟨(R u107 Z2240 107),(R Z6254 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),(R Z6954 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R (R Z7218 u85 85) u94 94),(R u1 Z89 1)⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5677 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z6516,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z302,Z3639,Z7429,Z302⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),(R Z4934 u124 124),(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R u109 Z1924 109),(R Z5814 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6738,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3881,(R Z7593 u85 85),(R u78 Z498 78)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5248,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2084,(R Z6056 u70 70),Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R Z6854 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,Z4470,(R Z7772 u94 94),Z776⟩,⟨Z1523,Z5388,Z1523,Z1523⟩,⟨(R u107 Z2273 107),(R Z6314 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6975 u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3467,(R (R Z7311 u16 16) u94 94),Z152⟩,⟨Z1022,(R Z4796 u124 124),Z1022,Z1022⟩,⟨Z1780,Z5711,Z1780,Z1780⟩,⟨(R u113 Z2520 113),Z6562,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z354,Z3707,(R Z7459 u94 94),Z354⟩,⟨(R u87 (R Z1195 u85 85) 87),Z4965,(R u87 (R Z1195 u85 85) 87),(R u87 (R Z1195 u85 85) 87)⟩,⟨Z1975,(R Z5851 u124 124),Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R Z6773 u16 16),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4080,(R Z7623 u85 85),(R u107 Z558 107)⟩,⟨Z1397,Z5275,Z1397,Z1397⟩,⟨Z2174,(R Z6088 u70 70),Z2174,Z2174⟩,⟨(R u90 Z2982 90),(R Z6889 u70 70),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z823,(R Z4542 u124 124),Z7803,Z823⟩,⟨Z1585,Z5452,Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6372,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3265 64),(R (R Z7003 u70 70) u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7060 u16 16),(R u65 Z24 65)⟩,⟨(R u90 Z926 90),Z4596,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1616 87),Z5486,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6432 u85 85),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z186,Z3525,(R (R Z7367 u16 16) u94 94),Z186⟩,⟨(R Z1063 u23 23),(R Z4865 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1853,(R Z5758 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6630,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z397,Z3773,(R Z7522 u94 94),Z397⟩,⟨Z1239,Z5029,Z1239,Z1239⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R Z2813 u23 23),(R Z6811 u85 85),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z618,Z4266,Z7669,Z618⟩,⟨(R Z1437 u26 26),Z5318,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2227 107),(R Z6182 u85 85),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3069 64),(R Z6934 u70 70),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3363,(R Z7138 u94 94),(R u1 Z42 1)⟩,⟨Z989,(R Z4684 u124 124),Z989,Z989⟩,⟨Z1657,Z5653,Z1657,Z1657⟩,⟨Z2479,Z6478,Z2479,Z2479⟩⟩,⟨⟨Z250,Z3599,(R Z7412 u85 85),Z250⟩,⟨Z1106,(R Z4891 u124 124),Z1106,Z1106⟩,⟨Z1881,Z5778,Z1881,Z1881⟩,⟨(R u113 Z2617 113),(R (R Z6718 u70 70) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z463,Z3847,(R Z7572 u85 85),Z463⟩,⟨(R u90 Z1335 90),Z5196,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u56 Z2063 56),Z6022,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6841,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z724,Z4329,(R Z7734 u94 94),Z724⟩,⟨Z1471,Z5368,Z1471,Z1471⟩,⟨(R u43 Z2244 43),(R Z6264 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3151 109),(R (R (R Z6962 u70 70) u85 85) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,Z7232,(R u65 Z115 65)⟩,⟨Z1005,Z4750,Z1005,Z1005⟩,⟨Z1748,(R Z5690 u124 124),Z1748,Z1748⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3654,Z7438,(R u87 Z329 87)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z4941,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨Z1943,(R Z5825 u124 124),Z1943,Z1943⟩,⟨(R (R Z2680 u120 120) u124 124),Z6743,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4008,(R (R Z7599 u85 85) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1361,Z5256,Z1361,Z1361⟩,⟨Z2093,(R Z6064 u70 70),Z2093,Z2093⟩,⟨Z2942,Z6863,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z807 78),Z4488,(R Z7779 u94 94),(R u78 Z807 78)⟩,⟨(R Z1541 u26 26),(R Z5394 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2297 45),Z6336,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,(R Z6979 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R (R Z7327 u16 16) u85 85),Z159⟩,⟨Z1027,Z4804,Z1027,Z1027⟩,⟨(R u43 Z1789 43),Z5716,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R Z6574 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z360,Z3715,Z7468,Z360⟩,⟨(R u87 (R Z1200 u85 85) 87),Z4994,(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨Z1990,(R Z5860 u124 124),Z1990,Z1990⟩,⟨Z2768,Z6783,Z2768,Z2768⟩⟩,⟨⟨(R Z586 u16 16),Z4103,(R Z7643 u94 94),(R Z586 u16 16)⟩,⟨Z1410,Z5285,Z1410,Z1410⟩,⟨Z2178,(R Z6108 u16 16),Z2178,Z2178⟩,⟨(R u90 Z2992 90),(R Z6896 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4554,Z7828,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,(R Z5461 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (R Z7007 u70 70) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3274 64),(R Z7018 u70 70),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4564,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5467,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R Z6406 u85 85),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z164,Z3501,(R Z7339 u16 16),Z164⟩,⟨Z1032,Z4844,Z1032,Z1032⟩,⟨(R u107 Z1818 107),Z5737,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z6586 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z372,Z3733,(R (R Z7492 u85 85) u94 94),Z372⟩,⟨(R u56 Z1219 56),Z5007,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1995 u70 70),Z5868,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2779,Z6794,Z2779,Z2779⟩⟩,⟨⟨(R Z591 u16 16),Z4194,(R Z7653 u94 94),(R Z591 u16 16)⟩,⟨Z1419,(R Z5300 u124 124),Z1419,Z1419⟩,⟨Z2203,Z6124,Z2203,Z2203⟩,⟨(R u43 Z3018 43),(R (R Z6908 u70 70) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R Z7095 u85 85),(R u65 Z30 65)⟩,⟨(R Z958 u23 23),(R Z4638 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1626,Z5493,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6450,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z191,Z3553,(R Z7385 u16 16),Z191⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨Z1863,Z5763,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3800,(R Z7534 u94 94),(R Z405 u70 70)⟩,⟨Z1266,Z5040,Z1266,Z1266⟩,⟨Z2051,(R Z5994 u94 94),Z2051,Z2051⟩,⟨(R u87 Z2832 87),(R Z6820 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4280,Z7689,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1444,Z5352,Z1444,Z1444⟩,⟨(R u107 Z2233 107),(R Z6236 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),(R Z6939 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,Z7155,(R u65 Z64 65)⟩,⟨Z994,(R Z4722 u124 124),Z994,Z994⟩,⟨(R (R Z1674 u94 94) u128 128),Z5662,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),Z6488,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z268 u14 14),Z3614,(R Z7418 u85 85),(R Z268 u14 14)⟩,⟨Z1111,Z4897,Z1111,Z1111⟩,⟨Z1886,(R Z5787 u124 124),Z1886,Z1886⟩,⟨(R u56 Z2646 56),(R Z6723 u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3860,(R Z7578 u85 85),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),Z5206,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2068 56),(R Z6042 u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6846,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z750,Z4350,Z7742,Z750⟩,⟨Z1484,Z5376,Z1484,Z1484⟩,⟨(R u43 Z2249 43),(R Z6278 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3173 64),(R (R Z6967 u70 70) u85 85),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R Z7260 u94 94),(R u65 Z126 65)⟩,⟨Z1012,Z4784,Z1012,Z1012⟩,⟨Z1769,Z5701,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6544,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3675,Z7448,(R u87 Z340 87)⟩,⟨(R u87 Z1182 87),Z4950,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1961,(R Z5836 u124 124),Z1961,Z1961⟩,⟨(R u113 Z2708 113),(R Z6755 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4038 u124 124),(R Z7606 u85 85),(R u43 Z525 43)⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨(R Z2101 u120 120),(R Z6074 u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2963,Z6871,Z2963,Z2963⟩⟩,⟨⟨(R u78 Z816 78),Z4515,(R Z7787 u94 94),(R u78 Z816 78)⟩,⟨Z1573,Z5410,Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6356,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3252,(R Z6987 u70 70),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u56 Z3278 56) 64),(R Z7027 u70 70),(R u1 Z12 1)⟩,⟨(R Z905 u26 26),Z4572,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1608,Z5472,Z1608,Z1608⟩,⟨(R u45 Z2337 45),(R (R Z6416 u85 85) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z174,Z3510,(R Z7358 u16 16),Z174⟩,⟨Z1036,Z4854,Z1036,Z1036⟩,⟨Z1833,Z5746,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6594 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3759,Z7502,(R Z379 u16 16)⟩,⟨(R u87 Z1228 87),(R Z5018 u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2017,(R Z5966 u16 16),Z2017,Z2017⟩,⟨(R Z2783 u120 120),Z6800,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,Z4220,(R Z7657 u94 94),Z605⟩,⟨Z1423,Z5305,Z1423,Z1423⟩,⟨(R u43 Z2212 43),(R Z6134 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z6919 u16 16) u70 70) u85 85),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R Z7109 u94 94),Z35⟩,⟨(R u87 Z967 87),Z4652,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u64 Z1632 64),Z5498,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6458 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3560,(R Z7398 u85 85),(R u1 Z195 1)⟩,⟨Z1099,Z4876,Z1099,Z1099⟩,⟨Z1873,Z5769,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6682,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3820,Z7540,(R u65 Z437 65)⟩,⟨(R Z1276 u26 26),Z5046,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u56 Z2055 56),Z6006,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6826,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4302 u124 124),(R Z7699 u94 94),(R u78 Z698 78)⟩,⟨(R u90 Z1453 90),Z5358,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2237 107),(R (R Z6244 u16 16) u85 85),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3137 109),(R Z6943 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,(R Z7193 u94 94),(R u65 Z71 65)⟩,⟨Z998,(R Z4727 u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5670,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2494 49),Z6504,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3633,(R Z7425 u94 94),(R Z272 u14 14)⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨Z1890,Z5797,Z1890,Z1890⟩,⟨Z2664,(R Z6727 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z492 78),Z3868,(R (R Z7588 u85 85) u94 94),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),Z5220,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2079,(R (R Z6050 u70 70) u85 85),Z2079,Z2079⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6851 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z772,(R Z4359 u124 124),(R Z7769 u94 94),Z772⟩,⟨(R (R Z1516 u85 85) u94 94),Z5381,(R (R Z1516 u85 85) u94 94),(R (R Z1516 u85 85) u94 94)⟩,⟨(R u107 Z2269 107),(R Z6298 u85 85),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3201,(R Z6972 u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R (R Z7298 u16 16) u94 94),Z141⟩,⟨Z1018,Z4791,Z1018,Z1018⟩,⟨Z1775,Z5708,Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3683,(R Z7456 u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),Z4961,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1967,(R Z5844 u124 124),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z6769 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4058,(R Z7613 u85 85),(R u107 Z554 107)⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6082 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2972 u26 26),Z6876,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z820,Z4528,(R Z7792 u94 94),Z820⟩,⟨Z1579,Z5417,Z1579,Z1579⟩,⟨(R u109 Z2317 109),Z6364,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),(R Z6997 u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u56 Z3282 56) 64),(R Z7056 u16 16),(R u65 Z21 65)⟩,⟨(R u90 Z920 90),Z4586,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u87 Z1613 87),Z5480,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6426 u85 85),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z179,Z3521,(R (R Z7364 u16 16) u94 94),Z179⟩,⟨Z1040,Z4860,Z1040,Z1040⟩,⟨Z1847,Z5753,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z387,Z3764,(R Z7513 u94 94),Z387⟩,⟨(R u87 Z1233 87),(R Z5026 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2032,(R Z5978 u85 85),Z2032,Z2032⟩,⟨Z2787,(R Z6808 u85 85),Z2787,Z2787⟩⟩,⟨⟨Z615,(R Z4244 u124 124),Z7663,Z615⟩,⟨Z1433,Z5312,Z1433,Z1433⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3063 64),(R (R Z6927 u16 16) u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z7122,(R u1 Z39 1)⟩,⟨(R u87 Z980 87),Z4668,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1643 64),(R Z5506 u124 124),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2435,Z6468,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z231 65),Z3582,Z7405,(R u65 Z231 65)⟩,⟨Z1103,Z4882,Z1103,Z1103⟩,⟨Z1877,Z5774,Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R Z6713 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R Z7568 u85 85),(R u65 Z449 65)⟩,⟨(R u90 Z1283 90),(R Z5054 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2059 56),Z6014,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2846 56),Z6834,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4322,Z7707,(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1468,Z5363,Z1468,Z1468⟩,⟨(R u107 Z2241 107),(R Z6256 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3145 109),(R (R Z6959 u70 70) u85 85),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R Z7219 u85 85),(R u1 Z91 1)⟩,⟨Z1002,Z4746,Z1002,Z1002⟩,⟨Z1731,Z5678,Z1731,Z1731⟩,⟨(R u49 Z2500 49),Z6518,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z305,Z3641,Z7430,Z305⟩,⟨(R (R Z1143 u85 85) u94 94),Z4935,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u109 Z1925 109),(R Z5815 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),(R Z6739 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3886,(R Z7594 u85 85),(R u90 Z501 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5251,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,(R Z6058 u70 70),Z2086,Z2086⟩,⟨(R u113 Z2928 113),Z6856,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z804 78),Z4472,(R Z7776 u94 94),(R u78 Z804 78)⟩,⟨Z1528,Z5389,Z1528,Z1528⟩,⟨(R u107 Z2275 107),(R Z6316 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6976 u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z154,Z3488,(R (R Z7320 u16 16) u85 85),Z154⟩,⟨Z1024,Z4797,Z1024,Z1024⟩,⟨Z1781,Z5712,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z356,Z3708,Z7462,Z356⟩,⟨(R u87 (R Z1196 u85 85) 87),Z4991,(R u87 (R Z1196 u85 85) 87),(R u87 (R Z1196 u85 85) 87)⟩,⟨Z1981,Z5852,Z1981,Z1981⟩,⟨(R u56 Z2749 56),(R Z6774 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z559,Z4082,(R Z7634 u94 94),Z559⟩,⟨Z1407,Z5276,Z1407,Z1407⟩,⟨Z2175,(R Z6092 u70 70),Z2175,Z2175⟩,⟨Z2989,(R (R Z6892 u70 70) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z828,(R Z4544 u124 124),Z7804,Z828⟩,⟨Z1588,Z5453,Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z6374,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (R Z7004 u70 70) u94 94),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R Z7063 u16 16),(R u65 Z25 65)⟩,⟨(R u90 Z927 90),Z4600,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,Z5487,Z1617,Z1617⟩,⟨(R u109 Z2363 109),(R Z6434 u85 85),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z187,Z3533,(R Z7378 u16 16),Z187⟩,⟨(R Z1064 u23 23),Z4866,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1856,Z5759,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6634,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z398,Z3774,Z7526,Z398⟩,⟨Z1241,Z5031,Z1241,Z1241⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨Z2827,(R Z6812 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z634 45),Z4268,Z7673,(R u45 Z634 45)⟩,⟨(R Z1439 u26 26),Z5322,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2228 107),Z6188,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3070 64),(R Z6935 u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R Z7139 u94 94),(R u1 Z43 1)⟩,⟨Z990,(R Z4698 u124 124),Z990,Z990⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨(R Z2482 u128 128),Z6480,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z251,Z3601,(R Z7413 u85 85),Z251⟩,⟨Z1107,Z4892,Z1107,Z1107⟩,⟨Z1882,(R Z5780 u124 124),Z1882,Z1882⟩,⟨Z2626,(R Z6719 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z474,Z3848,(R Z7573 u85 85),Z474⟩,⟨(R u90 Z1336 90),Z5197,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2064,(R Z6032 u70 70),Z2064,Z2064⟩,⟨(R u56 Z2850 56),Z6842,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4331,(R Z7735 u94 94),(R Z746 u16 16)⟩,⟨Z1473,(R Z5370 u124 124),Z1473,Z1473⟩,⟨(R u43 Z2245 43),(R Z6266 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3153,(R (R Z6963 u70 70) u85 85),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,Z7233,(R u65 Z116 65)⟩,⟨Z1006,Z4774,Z1006,Z1006⟩,⟨Z1754,Z5692,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6534 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3656,Z7439,(R u87 Z332 87)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4942,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1950,Z5826,Z1950,Z1950⟩,⟨Z2681,Z6745,Z2681,Z2681⟩⟩,⟨⟨(R u90 Z505 90),Z4010,(R (R Z7600 u85 85) u94 94),(R u90 Z505 90)⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R Z2096 u120 120),(R (R Z6066 u70 70) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,Z6864,Z2946,Z2946⟩⟩,⟨⟨Z810,Z4494,(R Z7782 u94 94),Z810⟩,⟨(R (R Z1542 u14 14) u26 26),Z5395,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2299 45),Z6344,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3215 64),(R Z6980 u70 70),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨Z160,Z3495,(R (R Z7328 u16 16) u85 85),Z160⟩,⟨Z1028,(R Z4810 u124 124),Z1028,Z1028⟩,⟨(R u43 Z1792 43),(R Z5722 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),(R Z6578 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z363,Z3716,Z7469,Z363⟩,⟨Z1201,Z4997,Z1201,Z1201⟩,⟨(R Z1991 u70 70),(R Z5861 u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2769,(R Z6784 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R Z587 u16 16),(R Z4110 u124 124),Z7645,(R Z587 u16 16)⟩,⟨Z1411,(R Z5289 u124 124),Z1411,Z1411⟩,⟨Z2179,Z6116,Z2179,Z2179⟩,⟨(R Z2993 u124 124),(R Z6898 u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4556,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5463,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3270 64),(R Z7010 u70 70),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u56 Z3275 56) 64),(R Z7022 u70 70),(R u1 Z5 1)⟩,⟨Z883,Z4566,Z883,Z883⟩,⟨Z1605,Z5468,Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R Z6410 u85 85),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z165,Z3503,(R (R Z7353 u16 16) u94 94),Z165⟩,⟨Z1033,(R Z4846 u124 124),Z1033,Z1033⟩,⟨(R u107 Z1819 107),Z5741,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z6588 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3735,(R Z7493 u85 85),(R Z375 u16 16)⟩,⟨(R u56 Z1220 56),(R Z5009 u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1996,(R Z5872 u124 124),Z1996,Z1996⟩,⟨Z2780,Z6795,Z2780,Z2780⟩⟩,⟨⟨Z596,Z4212,(R Z7654 u94 94),Z596⟩,⟨Z1420,Z5301,Z1420,Z1420⟩,⟨Z2204,Z6126,Z2204,Z2204⟩,⟨(R u107 Z3037 107),(R Z6912 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R (R Z7098 u85 85) u94 94),(R u65 Z31 65)⟩,⟨(R Z959 u23 23),(R Z4640 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1627,Z5494,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6452,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z192,Z3555,(R Z7388 u16 16),Z192⟩,⟨Z1096,(R Z4873 u124 124),Z1096,Z1096⟩,⟨Z1864,(R Z5765 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z6674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3810,(R Z7535 u94 94),Z406⟩,⟨Z1267,Z5042,Z1267,Z1267⟩,⟨(R u56 Z2052 56),(R Z5996 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2833 87),Z6822,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4288,Z7694,(R u109 Z660 109)⟩,⟨Z1445,Z5353,Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R Z6238 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3124 45),(R Z6940 u70 70),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,Z7160,(R u65 Z65 65)⟩,⟨Z995,(R Z4724 u124 124),Z995,Z995⟩,⟨(R (R Z1675 u94 94) u128 128),Z5664,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3618,(R Z7419 u85 85),(R Z269 u14 14)⟩,⟨Z1112,(R Z4901 u124 124),Z1112,Z1112⟩,⟨Z1887,Z5788,Z1887,Z1887⟩,⟨(R u56 Z2647 56),(R Z6724 u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3861,(R (R Z7579 u85 85) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),Z5207,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u56 Z2069 56),(R Z6044 u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6848 u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z752,Z4352,Z7748,Z752⟩,⟨(R (R Z1513 u85 85) u94 94),Z5377,(R (R Z1513 u85 85) u94 94),(R (R Z1513 u85 85) u94 94)⟩,⟨(R u43 Z2250 43),(R Z6284 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3176,(R (R Z6968 u70 70) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R Z7261 u94 94),(R u65 Z127 65)⟩,⟨Z1015,Z4788,Z1015,Z1015⟩,⟨Z1770,(R Z5705 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3679,(R Z7453 u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1183 87),Z4951,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z6758,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4040 u124 124),(R Z7607 u85 85),(R u43 Z531 43)⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6076 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2968 u26 26),Z6872,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z817 78),Z4516,(R Z7788 u94 94),(R u78 Z817 78)⟩,⟨Z1575,Z5411,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z6358,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,(R (R Z6992 u70 70) u94 94),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3279 56) 64),(R Z7028 u70 70),(R u1 Z18 1)⟩,⟨Z906,(R Z4578 u124 124),Z906,Z906⟩,⟨(R u87 Z1609 87),Z5473,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2356 109),(R Z6418 u85 85),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z3512,(R Z7360 u16 16),Z176⟩,⟨Z1037,(R Z4856 u124 124),Z1037,Z1037⟩,⟨Z1837,(R Z5750 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6596 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z384,Z3760,(R Z7503 u94 94),Z384⟩,⟨(R u87 Z1229 87),Z5019,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,Z5972,Z2018,Z2018⟩,⟨(R Z2784 u120 120),Z6801,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z608,Z4228,(R Z7658 u94 94),Z608⟩,⟨Z1430,Z5306,Z1430,Z1430⟩,⟨(R u43 Z2214 43),(R Z6136 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),(R (R Z6920 u16 16) u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7111,(R u1 Z36 1)⟩,⟨(R u87 Z968 87),Z4656,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1636,(R Z5500 u124 124),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6460 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3574,Z7400,(R u1 Z200 1)⟩,⟨Z1100,Z4878,Z1100,Z1100⟩,⟨Z1874,(R Z5771 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z6684,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,Z7547,(R u65 Z440 65)⟩,⟨(R Z1278 u26 26),(R Z5048 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2056,Z6007,Z2056,Z2056⟩,⟨(R u56 Z2843 56),Z6829,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z4304 u124 124),(R Z7700 u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R Z1464 u124 124),(R Z5360 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2238 107),(R Z6248 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3139 109),(R (R Z6950 u70 70) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3395,(R Z7215 u85 85),(R Z87 u70 70)⟩,⟨Z999,(R Z4728 u124 124),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6506,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3635,Z7426,(R Z273 u14 14)⟩,⟨Z1121,Z4927,Z1121,Z1121⟩,⟨(R u45 Z1892 45),(R Z5799 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R Z6732 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z496 78),Z3874,(R Z7589 u85 85),(R u78 Z496 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5221,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2080,(R (R Z6052 u70 70) u85 85),Z2080,Z2080⟩,⟨Z2893,(R Z6852 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z773,(R Z4360 u124 124),(R Z7770 u94 94),Z773⟩,⟨(R (R Z1517 u85 85) u94 94),Z5382,(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3205 u128 128),(R (R Z6973 u70 70) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3464,(R Z7299 u16 16),Z146⟩,⟨Z1019,Z4792,Z1019,Z1019⟩,⟨Z1778,Z5709,Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6558,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z348,Z3684,(R Z7457 u94 94),Z348⟩,⟨(R u87 Z1193 87),(R Z4963 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨(R Z2731 u85 85),(R (R Z6770 u16 16) u94 94),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R u107 Z556 107),Z4062,(R Z7618 u85 85),(R u107 Z556 107)⟩,⟨Z1392,Z5272,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6084 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,(R (R Z6885 u16 16) u70 70),Z2978,Z2978⟩⟩,⟨⟨Z821,Z4532,Z7797,Z821⟩,⟨Z1582,Z5444,Z1582,Z1582⟩,⟨(R u109 Z2318 109),(R Z6366 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3262 u128 128),(R (R Z7001 u70 70) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3283 64),(R Z7058 u16 16),(R u65 Z22 65)⟩,⟨(R u90 Z923 90),Z4588,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1614,Z5482,Z1614,Z1614⟩,⟨(R u109 Z2360 109),(R Z6428 u85 85),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z183,Z3522,(R (R Z7365 u16 16) u94 94),Z183⟩,⟨Z1041,Z4862,Z1041,Z1041⟩,⟨Z1849,Z5754,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3767,Z7516,Z389⟩,⟨(R u87 Z1235 87),Z5027,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2043,(R Z5980 u85 85),Z2043,Z2043⟩,⟨(R u56 Z2793 56),(R (R Z6809 u85 85) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z616,Z4248,Z7667,Z616⟩,⟨(R Z1434 u26 26),Z5316,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2225 43),(R Z6172 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3065 64),(R (R Z6928 u16 16) u70 70),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z7128 u94 94),(R u1 Z40 1)⟩,⟨(R u87 Z981 87),Z4672,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1646 u16 16),(R Z5507 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2457 u16 16),Z6469,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,Z7406,(R u65 Z233 65)⟩,⟨Z1104,Z4884,Z1104,Z1104⟩,⟨Z1879,(R Z5776 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R Z6714 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3842,(R (R Z7569 u85 85) u94 94),Z455⟩,⟨(R u90 Z1284 90),(R Z5055 u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u56 Z2061 56),Z6016,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2847 56),(R Z6839 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4326,Z7708,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1469,Z5366,Z1469,Z1469⟩,⟨Z2242,(R (R Z6258 u16 16) u94 94),Z2242,Z2242⟩,⟨(R u109 Z3147 109),(R (R Z6960 u70 70) u85 85),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,(R Z7229 u94 94),(R u1 Z100 1)⟩,⟨Z1003,(R Z4748 u124 124),Z1003,Z1003⟩,⟨Z1742,Z5685,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6522,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,Z3652,(R Z7435 u94 94),Z309⟩,⟨(R (R Z1144 u70 70) u85 85),Z4937,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u109 Z1930 109),Z5816,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),Z6740,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z3962 u124 124),(R (R Z7597 u85 85) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5253,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2088,(R Z6060 u70 70),Z2088,Z2088⟩,⟨(R u113 Z2930 113),Z6857,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z805 78),Z4474,(R Z7777 u94 94),(R u78 Z805 78)⟩,⟨Z1534,Z5390,Z1534,Z1534⟩,⟨(R u107 Z2277 107),Z6320,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3209 u94 94),(R Z6977 u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z156,Z3489,(R (R (R Z7323 u16 16) u85 85) u94 94),Z156⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨Z1782,(R Z5714 u124 124),Z1782,Z1782⟩,⟨Z2522,(R Z6570 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z357,Z3712,Z7463,Z357⟩,⟨(R u87 (R Z1197 u85 85) 87),Z4992,(R u87 (R Z1197 u85 85) 87),(R u87 (R Z1197 u85 85) 87)⟩,⟨Z1983,(R Z5854 u124 124),Z1983,Z1983⟩,⟨(R u56 Z2750 56),(R Z6776 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,Z4084,Z7635,Z565⟩,⟨Z1408,(R Z5282 u124 124),Z1408,Z1408⟩,⟨Z2176,(R Z6094 u70 70),Z2176,Z2176⟩,⟨(R u90 Z2990 90),(R Z6893 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z830,Z4548,Z7818,Z830⟩,⟨Z1591,Z5454,Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6376,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3267 64),(R (R Z7005 u70 70) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7073 u94 94),(R u65 Z26 65)⟩,⟨Z932,(R Z4610 u124 124),Z932,Z932⟩,⟨(R u87 Z1618 87),Z5489,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6438 u85 85),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z188,Z3545,(R Z7379 u16 16),Z188⟩,⟨(R Z1065 u23 23),Z4867,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6638,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z399,Z3793,(R Z7531 u94 94),Z399⟩,⟨Z1244,Z5034,Z1244,Z1244⟩,⟨Z2048,Z5988,Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R Z6813 u85 85),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4270,Z7674,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1440 90),(R Z5324 u124 124),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2229 107),Z6196,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3076,(R Z6936 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z7140 u94 94),(R u1 Z44 1)⟩,⟨Z991,(R Z4700 u124 124),Z991,Z991⟩,⟨Z1668,Z5658,Z1668,Z1668⟩,⟨Z2483,Z6482,Z2483,Z2483⟩⟩,⟨⟨Z259,Z3602,(R (R Z7414 u85 85) u94 94),Z259⟩,⟨Z1108,Z4893,Z1108,Z1108⟩,⟨Z1883,Z5781,Z1883,Z1883⟩,⟨Z2628,(R Z6720 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3854,(R Z7574 u85 85),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),Z5198,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u56 Z2065 56),(R Z6036 u70 70),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6843,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4334,(R Z7736 u94 94),(R Z747 u16 16)⟩,⟨Z1474,Z5371,Z1474,Z1474⟩,⟨(R u43 Z2246 43),(R Z6270 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3158,(R (R Z6964 u70 70) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z7234,(R u65 Z117 65)⟩,⟨Z1007,(R Z4781 u124 124),Z1007,Z1007⟩,⟨Z1755,(R Z5695 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6536 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3660,(R Z7444 u94 94),(R u87 Z334 87)⟩,⟨(R u87 Z1179 87),Z4946,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1955,Z5827,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z6751 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z4012,(R (R Z7601 u85 85) u94 94),Z512⟩,⟨Z1365,Z5258,Z1365,Z1365⟩,⟨(R Z2098 u120 120),(R (R Z6068 u70 70) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2949,Z6865,Z2949,Z2949⟩⟩,⟨⟨Z813,(R Z4502 u124 124),(R Z7783 u94 94),Z813⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5400 u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),(R Z6350 u85 85),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3220 64),(R (R Z6983 u70 70) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z161,Z3496,(R Z7333 u16 16),Z161⟩,⟨Z1029,Z4811,Z1029,Z1029⟩,⟨(R u43 Z1801 43),Z5723,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),(R Z6580 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3719,Z7474,Z365⟩,⟨Z1213,(R Z4999 u124 124),Z1213,Z1213⟩,⟨(R Z1992 u70 70),Z5862,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,Z6786,Z2770,Z2770⟩⟩,⟨⟨(R Z588 u16 16),(R Z4112 u124 124),Z7646,(R Z588 u16 16)⟩,⟨Z1412,Z5291,Z1412,Z1412⟩,⟨Z2196,(R Z6118 u85 85),Z2196,Z2196⟩,⟨Z2999,(R (R Z6904 u70 70) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4558,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z5464,Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6396,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3271 64),(R Z7011 u70 70),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3276 64),(R Z7023 u70 70),(R u1 Z8 1)⟩,⟨Z899,Z4568,Z899,Z899⟩,⟨(R u87 Z1606 87),(R Z5470 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2332 45),(R Z6412 u85 85),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3505,(R Z7355 u16 16),Z172⟩,⟨Z1034,Z4848,Z1034,Z1034⟩,⟨(R u107 Z1827 107),(R Z5744 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z6590 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3756,(R Z7494 u85 85),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),Z5012,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,(R Z5902 u85 85),Z2006,Z2006⟩,⟨(R Z2781 u120 120),Z6796,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z599,Z4214,(R Z7655 u94 94),Z599⟩,⟨Z1421,Z5302,Z1421,Z1421⟩,⟨Z2206,Z6130,Z2206,Z2206⟩,⟨(R u107 Z3041 107),(R Z6913 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R Z7101 u85 85),(R u65 Z32 65)⟩,⟨Z960,Z4644,Z960,Z960⟩,⟨(R u64 Z1629 64),(R Z5496 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6454,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z193,Z3557,(R Z7389 u16 16),Z193⟩,⟨Z1097,Z4874,Z1097,Z1097⟩,⟨Z1866,Z5766,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6676,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R Z7536 u94 94),(R u1 Z414 1)⟩,⟨Z1273,(R Z5044 u124 124),Z1273,Z1273⟩,⟨Z2053,Z6000,Z2053,Z2053⟩,⟨(R Z2834 u120 120),Z6823,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4294,(R Z7697 u94 94),(R u109 Z663 109)⟩,⟨(R u90 Z1450 90),Z5355,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2235 107),(R Z6240 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3125 45),(R Z6941 u70 70),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7164,(R u65 Z69 65)⟩,⟨Z996,(R Z4725 u124 124),Z996,Z996⟩,⟨(R (R Z1677 u94 94) u128 128),Z5667,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2491 49),Z6496,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3620,(R Z7420 u85 85),Z270⟩,⟨Z1113,(R Z4902 u124 124),Z1113,Z1113⟩,⟨Z1888,Z5789,Z1888,Z1888⟩,⟨Z2648,(R Z6725 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),Z3864,(R Z7583 u85 85),(R u78 Z486 78)⟩,⟨(R u90 Z1348 90),Z5212,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2076,(R Z6046 u70 70),Z2076,Z2076⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6849 u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z756,(R Z4357 u124 124),Z7749,Z756⟩,⟨(R (R Z1514 u85 85) u94 94),(R Z5379 u124 124),(R (R Z1514 u85 85) u94 94),(R (R Z1514 u85 85) u94 94)⟩,⟨(R u43 Z2251 43),(R Z6288 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3183,(R (R Z6969 u70 70) u85 85),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R (R Z7294 u16 16) u85 85),(R u65 Z128 65)⟩,⟨Z1016,Z4789,Z1016,Z1016⟩,⟨Z1772,(R Z5706 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3680,(R Z7454 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1184 87),Z4956,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1964,(R Z5840 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6759,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4044,(R Z7608 u85 85),(R u107 Z545 107)⟩,⟨Z1389,Z5268,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6078 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2970 u26 26),Z6874,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z818 78),Z4520,(R Z7789 u94 94),(R u78 Z818 78)⟩,⟨Z1576,(R Z5415 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z6360,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),(R Z6993 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3280 64),(R Z7029 u70 70),(R u65 Z19 65)⟩,⟨(R Z907 u26 26),(R Z4580 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1611,(R Z5478 u124 124),Z1611,Z1611⟩,⟨(R u109 Z2357 109),(R Z6420 u85 85),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z177,Z3517,(R (R Z7362 u16 16) u94 94),Z177⟩,⟨Z1038,Z4858,Z1038,Z1038⟩,⟨Z1840,(R Z5751 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6604,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z385,Z3761,Z7507,Z385⟩,⟨(R u87 Z1230 87),Z5020,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,Z5974,Z2020,Z2020⟩,⟨Z2785,(R Z6806 u85 85),Z2785,Z2785⟩⟩,⟨⟨Z611,Z4236,Z7660,Z611⟩,⟨Z1431,(R Z5310 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2216 43),Z6140,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3047 u124 124),(R (R Z6922 u16 16) u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7112,(R u1 Z37 1)⟩,⟨(R u87 Z969 87),(R Z4662 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1638 64),Z5501,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6464,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,Z7401,(R u1 Z206 1)⟩,⟨Z1101,(R Z4880 u124 124),Z1101,Z1101⟩,⟨Z1875,Z5772,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3823,Z7552,(R u65 Z443 65)⟩,⟨(R Z1279 u26 26),Z5049,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u56 Z2057 56),Z6008,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),(R Z6830 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4308,(R Z7701 u94 94),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1466,Z5361,Z1466,Z1466⟩,⟨(R u107 Z2239 107),(R Z6252 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3141 109),(R Z6953 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z88,Z3399,(R Z7216 u85 85),Z88⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5672,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6514,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3637,Z7428,Z300⟩,⟨Z1134,Z4928,Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z5808 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6736,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3875,(R Z7592 u85 85),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5247,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2082,(R Z6054 u70 70),Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R Z6853 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z774,Z4364,(R Z7771 u94 94),Z774⟩,⟨Z1521,(R Z5387 u124 124),Z1521,Z1521⟩,⟨(R u107 Z2272 107),Z6312,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6974 u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z147,Z3465,(R Z7303 u16 16),Z147⟩,⟨Z1020,Z4794,Z1020,Z1020⟩,⟨Z1779,Z5710,Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3688,(R Z7458 u94 94),Z353⟩,⟨(R u87 Z1194 87),Z4964,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1972,(R Z5850 u124 124),Z1972,Z1972⟩,⟨Z2734,(R Z6772 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z4064,(R Z7619 u85 85),(R u107 Z557 107)⟩,⟨Z1393,(R Z5274 u124 124),Z1393,Z1393⟩,⟨Z2155,(R Z6086 u70 70),Z2155,Z2155⟩,⟨(R u90 Z2979 90),(R (R Z6888 u70 70) u85 85),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z822,Z4536,Z7798,Z822⟩,⟨Z1584,(R Z5451 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R Z6368 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R (R Z7002 u70 70) u94 94),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u56 Z3284 56) 64),(R (R Z7059 u16 16) u94 94),(R u65 Z23 65)⟩,⟨(R u90 Z924 90),Z4590,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1615 87),(R Z5485 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2361 109),(R Z6430 u85 85),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z184,Z3524,(R (R Z7366 u16 16) u94 94),Z184⟩,⟨Z1051,Z4863,Z1051,Z1051⟩,⟨Z1850,Z5756,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z396,Z3769,Z7517,Z396⟩,⟨Z1238,Z5028,Z1238,Z1238⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨(R u56 Z2795 56),(R Z6810 u85 85),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z617,Z4252,Z7668,Z617⟩,⟨(R Z1435 u26 26),Z5317,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2226 107),Z6180,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3067,(R (R Z6933 u70 70) u85 85),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R Z7137 u94 94),(R u1 Z41 1)⟩,⟨Z986,(R Z4682 u124 124),Z986,Z986⟩,⟨Z1656,Z5508,Z1656,Z1656⟩,⟨Z2476,Z6476,Z2476,Z2476⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3598,(R Z7411 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1105,(R Z4886 u124 124),Z1105,Z1105⟩,⟨Z1880,Z5777,Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3845,(R Z7571 u85 85),Z459⟩,⟨Z1306,Z5056,Z1306,Z1306⟩,⟨Z2062,Z6018,Z2062,Z2062⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6840,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4328,Z7718,(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1470,Z5367,Z1470,Z1470⟩,⟨(R u43 Z2243 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3150 109),(R (R Z6961 u70 70) u85 85),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,Z7231,(R u1 Z102 1)⟩,⟨Z1004,Z4749,Z1004,Z1004⟩,⟨Z1746,Z5688,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6526,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3653,Z7436,(R Z323 u23 23)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z4940,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R u109 Z1931 109),Z5818,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6742,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z3976,(R (R Z7598 u85 85) u94 94),(R u78 Z503 78)⟩,⟨Z1360,(R Z5255 u124 124),Z1360,Z1360⟩,⟨Z2090,(R Z6062 u70 70),Z2090,Z2090⟩,⟨(R u113 Z2934 113),Z6858,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z806 78),Z4476,(R Z7778 u94 94),(R u78 Z806 78)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5392,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R Z2294 u124 124),Z6332,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6978 u70 70),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3491,(R (R Z7324 u16 16) u85 85),Z158⟩,⟨Z1026,Z4803,Z1026,Z1026⟩,⟨Z1784,Z5715,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z6572 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z359,Z3713,Z7464,Z359⟩,⟨(R u87 (R Z1198 u85 85) 87),Z4993,(R u87 (R Z1198 u85 85) 87),(R u87 (R Z1198 u85 85) 87)⟩,⟨Z1986,Z5855,Z1986,Z1986⟩,⟨Z2759,Z6779,Z2759,Z2759⟩⟩,⟨⟨Z579,Z4096,Z7638,Z579⟩,⟨Z1409,Z5284,Z1409,Z1409⟩,⟨Z2177,(R Z6096 u70 70),Z2177,Z2177⟩,⟨(R u90 Z2991 90),(R Z6895 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4552,Z7823,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1594 u23 23),Z5459,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2323 109),Z6384,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3268 64),(R (R Z7006 u70 70) u94 94),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R Z7086 u94 94),(R u65 Z27 65)⟩,⟨Z936,(R Z4612 u124 124),Z936,Z936⟩,⟨Z1621,(R Z5491 u124 124),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6440 u85 85),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z189,Z3546,(R Z7380 u16 16),Z189⟩,⟨Z1067,Z4868,Z1067,Z1067⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨Z2575,Z6646,Z2575,Z2575⟩⟩,⟨⟨(R Z400 u70 70),Z3794,(R Z7532 u94 94),(R Z400 u70 70)⟩,⟨(R Z1253 u120 120),Z5035,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨Z2830,Z6818,Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4272,Z7680,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1441 90),Z5325,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2230 107),Z6204,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R (R Z6937 u70 70) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R Z7141 u94 94),(R u1 Z45 1)⟩,⟨Z992,Z4704,Z992,Z992⟩,⟨(R Z1672 u94 94),(R Z5660 u124 124),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2484 u128 128),Z6484,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z260,Z3606,(R Z7415 u85 85),Z260⟩,⟨Z1109,(R Z4895 u124 124),Z1109,Z1109⟩,⟨Z1884,Z5782,Z1884,Z1884⟩,⟨(R u56 Z2640 56),(R Z6721 u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z481 u14 14),Z3858,(R Z7575 u85 85),(R Z481 u14 14)⟩,⟨(R u90 Z1341 90),Z5199,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2066 56),(R (R Z6038 u16 16) u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2853 56),Z6844,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z748 u16 16),Z4338,(R Z7737 u94 94),(R Z748 u16 16)⟩,⟨Z1475,Z5372,Z1475,Z1475⟩,⟨(R u43 Z2247 43),(R Z6274 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3169 64),(R (R Z6965 u70 70) u85 85),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R Z7258 u94 94),(R u65 Z118 65)⟩,⟨Z1008,Z4782,Z1008,Z1008⟩,⟨Z1756,(R Z5699 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6540,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z335,Z3671,Z7445,Z335⟩,⟨(R u87 Z1180 87),Z4947,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1956,(R Z5829 u124 124),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6752,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4016,(R (R Z7602 u85 85) u94 94),(R u43 Z519 43)⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,⟨(R Z2099 u120 120),(R Z6070 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2952,Z6869,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z814 78),(R Z4504 u124 124),(R Z7784 u94 94),(R u78 Z814 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5401,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),(R Z6352 u85 85),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,(R Z6984 u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z162,Z3498,(R (R Z7334 u16 16) u94 94),Z162⟩,⟨Z1030,Z4812,Z1030,Z1030⟩,⟨(R u43 Z1802 43),Z5730,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R Z6582 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z366,Z3721,Z7475,Z366⟩,⟨(R u56 Z1216 56),Z5000,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1993 u70 70),(R Z5866 u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2777,Z6787,Z2777,Z2777⟩⟩,⟨⟨Z589,Z4116,Z7647,Z589⟩,⟨Z1413,Z5293,Z1413,Z1413⟩,⟨Z2201,(R Z6120 u85 85),Z2201,Z2201⟩,⟨(R u43 Z3005 43),(R Z6905 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4560,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1602,Z5465,Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R Z6402 u85 85),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7016 u70 70),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31596 ok31596)
