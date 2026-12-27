import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s41860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 7010555472807673069606) (lf 57349)) (node (lf 61027123585063) (lf 900827140340645946) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802504260) (lf 900822184887795752) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 138554573168874) (lf 116009483075620) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 96217938911367) (lf 3293511) (lf 9445588743135569625130) (lf 96217938911367)) (node (lf 16443138213) (lf 711652306961285144) (lf 16443138213) (lf 16443138213)) (node (lf 680007) (lf 1135009369000722476) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 6494001586253917896712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684850667668) (lf 3482023) (lf 1062950674377441336) (lf 972878684850667668)) (node (lf 94905178124558541550600218) (lf 1008911879848591384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 8264979114614571089974) (lf 1843421) (lf 1843421)) (node (lf 113643749955258445950812216) (lf 6272631653468280750094) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1035927981061849222) (lf 1080953531370700830) (lf 9445795929609149972560) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 8264961087021922041886) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 1117005970171428942) (lf 7047274535) (lf 7047274535)) (node (lf 16577847487) (lf 7674593222366639472676) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 855775192826740774) (lf 2483200005)) (node (lf 131403384971431) (lf 116561320345684) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 1080973869248479272) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 1098994318964588586) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 3539279) (lf 7010564485504485965872) (lf 3422724115)) (node (lf 65424767508519) (lf 954846689523728408) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 113254932774956) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 8781415865796572561416) (lf 7852679219) (lf 7852679219))) (node (node (lf 4228112411) (lf 3375485) (lf 9445831945212029468728) (lf 4228112411)) (node (lf 1423205656064114732) (lf 8855364980474223640600) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140752589619408) (lf 8265096208204882935862) (lf 140752589619408) (lf 140752589619408)) (node (lf 136904835801273) (lf 8560081961807954444302) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57728185999397) (lf 123156241842216) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 1116998271308333086) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 1117002666804346952) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018081) (lf 792723698397610020) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 9445669805729839185958) (lf 11208417415)) (node (lf 62125695688749) (lf 1080973874818842696) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 1080987063388209192) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 129749620613180) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14295408787) (lf 3490139) (lf 8560145030894435418160) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 1134990677302935576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1117024657037197356) (lf 16711950553) (lf 16711950553)) (node (lf 16980549875) (lf 8707691939896383438856) (lf 16980549875) (lf 16980549875))) (node (node (lf 352291) (lf 837759151089598488) (lf 1062977062656868412) (lf 352291)) (node (lf 12953575607) (lf 900806791724859422) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 7600959380553625829434) (lf 1892515) (lf 1892515)) (node (lf 16980598971) (lf 8707800029585975410702) (lf 16980598971) (lf 16980598971))) (node (node (lf 102266259726498) (lf 109964249595948) (lf 102266259726498) (lf 102266259726498)) (node (lf 99135754527527676485877768) (lf 8855392005370522796062) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 1117009263874179148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162371) (lf 855774093315112996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885804043) (lf 3244349) (lf 828755793951522858) (lf 2885804043)) (node (lf 63225878470707) (lf 1135020368882270286) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 1135002771930857516) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991999184976) (lf 8781289765007005958152) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282159239) (lf 3309929) (lf 9445804919216218685488) (lf 12282159239)) (node (lf 12953526425) (lf 8264961083723387158552) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 1135012670891589678) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 8560172030501967134728) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239724216359) (lf 89620801224734) (lf 9003074061943710777406) (lf 30239724216359)) (node (lf 141300197744817) (lf 1008893184392396830) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 109964048302152) (lf 7852564549) (lf 7852564549)) (node (lf 141304224768237) (lf 828743699323617300) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1433647) (lf 107215270035502) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 131948911886376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 9298276022413756923988) (lf 16040943819) (lf 16040943819)) (node (lf 3260681) (lf 9445669804630327558180) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 8707655927592038826022) (lf 155655)) (node (lf 97318524510375) (lf 1008913531397734458) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 1116994970222805032) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856929871) (lf 950352991003951142) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171593) (lf 3457353) (lf 8560226092389193351210) (lf 1171593)) (node (lf 16443187349) (lf 7379409281792660979736) (lf 16443187349) (lf 16443187349)) (node (lf 103367511432038938879508502) (lf 116561118134316) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 7674593206973476683784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959676955) (lf 3277173) (lf 9445588750832151019576) (lf 3959676955)) (node (lf 138001528610987) (lf 900803493458673688) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 927847088569040950) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 8560027918612425900046) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 22542605918217) (lf 1134996726899245086) (lf 9003074085033454960744) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 7379535385880762466334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1117009268706312276) (lf 16577798375) (lf 16577798375)) (node (lf 140753999085758) (lf 6494019616045590200356) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 1062940778772791334) (lf 1006706695)) (node (lf 105015105872015) (lf 123158390112352) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 123151745384488) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191861423) (lf 1044951123838697520) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12013756563) (lf 3375445) (lf 828759092486406192) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1134990677302902808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 136347495530540) (lf 5973385241) (lf 5973385241)) (node (lf 2007157) (lf 7010555456314998652936) (lf 2007157) (lf 2007157))) (node (node (lf 87421510402190) (lf 3473789) (lf 1071961172301299772) (lf 87421510402190)) (node (lf 34638576148511) (lf 9150539907251877609496) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 9298167919530025418806) (lf 876647) (lf 876647)) (node (lf 9187586568371679461560) (lf 8560117990604973473806) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727649128457) (lf 136350381572136) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 9150485867354883948574) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820840) (lf 8265096218100487585864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17248821441) (lf 8560081973902582349860) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 9003074048749571244070) (lf 40134926082057)) (node (lf 11216124826914795126824) (lf 116559171977292) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178595529) (lf 1135039055815114792) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202545) (lf 1153025966802100286) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1745045) (lf 3440993) (lf 8560172052492199690288) (lf 1745045)) (node (lf 31339772715033) (lf 783709903146827800) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 864791195690647598) (lf 16711884953) (lf 16711884953)) (node (lf 16980582645) (lf 882780298319200264) (lf 16980582645) (lf 16980582645))) (node (node (lf 1400995) (lf 89620398833688) (lf 1071986461069115452) (lf 1400995)) (node (lf 105015911309487) (lf 1008893184392364062) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990851) (lf 9298059835337991585850) (lf 1990851) (lf 1990851)) (node (lf 16846315707) (lf 9445795893325266255886) (lf 16846315707) (lf 16846315707))) (node (node (lf 1053944579064422562) (lf 116561319460908) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 128106595147913) (lf 9150666011339979096094) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465800) (lf 1135030259721961548) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3285391) (lf 1062939679261163556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43432789794823) (lf 3244351) (lf 9002839863767970807850) (lf 43432789794823)) (node (lf 11289920815357025861650) (lf 1117009268907638868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 100060658843692) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279994892218925104) (lf 8707529810309797806088) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677893641) (lf 3244397) (lf 1062947375842558002) (lf 1677893641)) (node (lf 1116998273120780440) (lf 7379535382582227583000) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1663131) (lf 1008901980485681198) (lf 1663131) (lf 1663131)) (node (lf 2023655) (lf 8707800026287440527368) (lf 2023655) (lf 2023655))) (node (node (lf 88858040197222780681601030) (lf 878301993499017246) (lf 8781587035567761784900) (lf 88858040197222780681601030)) (node (lf 140750441922744) (lf 864786796570329118) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 1080973874617516104) (lf 16443580645) (lf 16443580645)) (node (lf 141304224653533) (lf 1062930883168141332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 61026184060971) (lf 878304194132918326) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 95662612267048) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 9298276037806919712880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162383) (lf 8781713118765142343716) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 7010564480006927826982) (lf 1335431)) (node (lf 105015240155303) (lf 109964049014856) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 116561118134312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 950357389318963242) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026924169) (lf 3440973) (lf 8707908131370195288106) (lf 14026924169)) (node (lf 134152768077972) (lf 8855148807692109463576) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777815) (lf 138551351017516) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 6494019600652427411464) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579283) (lf 3408249) (lf 8707800052675719594040) (lf 10671579283)) (node (lf 1126004372998078634) (lf 9150485864056349065240) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321745) (lf 1116998272918945846) (lf 6510321745) (lf 6510321745)) (node (lf 141303956283625) (lf 7674593210272011567118) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727649128487) (lf 107214866432040) (lf 9445804952201567518828) (lf 57727649128487)) (node (lf 1026937276696404162) (lf 8855274911780210950174) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 1135030264285593696) (lf 16040911015) (lf 16040911015)) (node (lf 70926889590881) (lf 7231889378995314442276) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 9445588740936546369574) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 136352529645688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 1008919572671741992) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 1062965522885083192) (lf 16040911023) (lf 16040911023))) (node (node (lf 46730922074117) (lf 3490133) (lf 855780690384879664) (lf 46730922074117)) (node (lf 101717107859607) (lf 105563317174296) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1080977167783411756) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 8707655911099364409352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 855771350710796430) (lf 123158389325859) (lf 1062957271447273532) (lf 855771350710796430)) (node (lf 1432179320012849198) (lf 9298167903037351002136) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892581) (lf 900825491073204282) (lf 1892581) (lf 1892581)) (node (lf 8389615731) (lf 1044913185855340558) (lf 8389615731) (lf 8389615731))) (node (node (lf 32438613270539) (lf 107214061027372) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535120437257) (lf 1008893184392658974) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 9298167929425630068808) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224686305) (lf 9445525689442251440164) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 7231916403891613597738) (lf 79791760605869319544422404)) (node (lf 1369155862660481064) (lf 131954482479180) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16174948559) (lf 105564793585708) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1153051261139943532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 3162467) (lf 8781587024572645507120) (lf 10268893331)) (node (lf 1405189058262908968) (lf 8855220865286147522584) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 679963) (lf 8264979110216524578862) (lf 679963) (lf 679963)) (node (lf 16980549861) (lf 1071931485487333384) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528357437477) (lf 1008895936929988632) (lf 1153055653616320572) (lf 55528357437477)) (node (lf 12819325087) (lf 783713199668428830) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8855364999165921312826) (lf 1876069) (lf 1876069)) (node (lf 70926889558077) (lf 747678906030800916) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33538124898341) (lf 131954482479148) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 100059182366760) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8855392031758801862734) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 8707718976887310499876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9961593105864873598986) (lf 3547567) (lf 936842186350624810) (lf 9961593105864873598986)) (node (lf 12550824083) (lf 1117015865977405536) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 1116992771199516716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 6789140484234552836104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825410057) (lf 3244399) (lf 8707746006181656166450) (lf 3825410057)) (node (lf 34638710399003) (lf 8264979098121896673304) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 8855446057362144362542) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 8707908112678497615880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811120685952352403462) (lf 900827138461597726) (lf 9445777908613570691140) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 8855220868584682405918) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 116561118134348) (lf 15906676933) (lf 15906676933)) (node (lf 1153060609606910172) (lf 8707908119275567382548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 61026184060943) (lf 1008906383028650038) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 1135002771930857512) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 936823495659749384) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178773) (lf 765703200144965670) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 106663500726406) (lf 3326245) (lf 8560118003799113007142) (lf 106663500726406)) (node (lf 131404458762415) (lf 113262583898190) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 138551351017512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 950373881993625642) (lf 16175194347) (lf 16175194347))) (node (node (lf 1712305) (lf 3408207) (lf 9003074050948594499626) (lf 1712305)) (node (lf 34638441930803) (lf 783709901133512728) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 1008916274136809516) (lf 2023623) (lf 2023623)) (node (lf 9445818464107209818288) (lf 7231889363602151653384) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1810581) (lf 3506553) (lf 8781713129760258621496) (lf 1810581)) (node (lf 9224227823600260169882) (lf 1008889885857775640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214430691536) (lf 1008906378532192310) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 136905641107641) (lf 7674611224670521081870) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31339370061861) (lf 13086851112) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 927847086958428190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 927851479636213832) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 8781415881189735350308) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 9445615762534310641702) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 927851487487967304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1008922871206674472) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 116012436029500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678253408260) (lf 3490135) (lf 1062946276330930224) (lf 1243039678253408260)) (node (lf 105015642742935) (lf 954846689523761176) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 1135023662652096556) (lf 14564368585) (lf 14564368585)) (node (lf 13724936103172250566740) (lf 828737102253850632) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 19328139288) (lf 107212584615960) (lf 1062963868517138492) (lf 19328139288)) (node (lf 106115691405471) (lf 86864371712030) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876131) (lf 1008911882130292794) (lf 1876131) (lf 1876131)) (node (lf 8255266875) (lf 7674728318260832927758) (lf 8255266875) (lf 8255266875))) (node (node (lf 90068884478223274941366282) (lf 107214866432044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 7822347315643144585246) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 1008919572671742028) (lf 136905372803301) (lf 136905372803301)) (node (lf 141303956250817) (lf 7674674287159932289060) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13490004103) (lf 3391803) (lf 9002803834970951778346) (lf 13490004103)) (node (lf 16174817457) (lf 1008919579315667022) (lf 16174817457) (lf 16174817457)) (node (lf 16175079633) (lf 954858784151683116) (lf 16175079633) (lf 16175079633)) (node (lf 70926084153425) (lf 7231763262812585050120) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546515) (lf 3342691) (lf 9445777897618454413360) (lf 10671546515)) (node (lf 16711622839) (lf 7379517368183718068248) (lf 16711622839) (lf 16711622839)) (node (lf 1810643) (lf 954868685796442158) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 7674701293364533772296) (lf 2023543) (lf 2023543))) (node (node (lf 10773348921001831055364) (lf 1116999920173121560) (lf 9445615775728450175038) (lf 10773348921001831055364)) (node (lf 12819226783) (lf 900806791724892190) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9298167921729048674362) (lf 7047258149) (lf 7047258149)) (node (lf 114852675792889672658419772) (lf 8707628896098669903892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 59926672416805) (lf 138551552344108) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769540) (lf 5100634152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 8855446078252865290324) (lf 16846266603) (lf 16846266603)) (node (lf 3383707) (lf 8560226089090658467876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13892706439) (lf 3260741) (lf 1098971775351881770) (lf 13892706439)) (node (lf 12416606373) (lf 1135039058432458864) (lf 12416606373) (lf 12416606373)) (node (lf 8117540287063797563540) (lf 927843783054671916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 8560027915313891016712) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094446217) (lf 3375473) (lf 9445831941913494585394) (lf 101715094446217)) (node (lf 33539064422427) (lf 900825488791502872) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369941) (lf 9298239972726016966702) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 9003074032256896827400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 954870333990141982) (lf 8781695128555888640080) (lf 127005875298439)) (node (lf 1630403) (lf 7379517371482252951582) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 138551351017548) (lf 15369543845) (lf 15369543845)) (node (lf 17249001711) (lf 6494001601647080685604) (lf 17249001711) (lf 17249001711))) (node (node (lf 34637770743823) (lf 1116999922186387510) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249052440094493458500) (lf 1008906378532012072) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091621) (lf 116008006680590) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375385) (lf 8707628905994274553894) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 7231916401692590342182) (lf 155653)) (node (lf 61026049777679) (lf 107214866579514) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 102259682132008) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 950373881590972452) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 113811198697607) (lf 3375433) (lf 7674728333653995716650) (lf 113811198697607)) (node (lf 16443138197) (lf 6420178589958019465240) (lf 16443138197) (lf 16443138197)) (node (lf 974931) (lf 109964048269356) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 6789149491433807593480) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878684850667656) (lf 3506545) (lf 1098979471933276216) (lf 972878684850667656)) (node (lf 105015911276715) (lf 1080969473886650392) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353237) (lf 8855274924974350483510) (lf 16980353237) (lf 16980353237)) (node (lf 113643491687329514818043960) (lf 6493992582353198022670) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8486322024707295297670) (lf 1080950779504255006) (lf 9445804936808404729936) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 8855256897381701435422) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1135020368680943694) (lf 7449927719) (lf 7449927719)) (node (lf 140754267586798) (lf 8560036937906308562980) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 882796790993616934) (lf 4630683653)) (node (lf 105015105904783) (lf 123158187999267) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656582) (lf 1117002666804314152) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192058031) (lf 1153037514493132842) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 3244369) (lf 8560090987698906873904) (lf 10134659219)) (node (lf 34638307680295) (lf 1008889885857480728) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 116553870311468) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 9445498652451324379144) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563215) (lf 3391869) (lf 936853181466918972) (lf 2080563215)) (node (lf 173731159187500) (lf 9298086838244058185752) (lf 173731159187500) (lf 173731159187500)) (node (lf 843877) (lf 8855392018564662329398) (lf 843877) (lf 843877)) (node (lf 9445854497302812360920) (lf 8707655914397899292686) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112224777) (lf 123158389325864) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1135012669817847838) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 1135017065582264392) (lf 62129453998121) (lf 62129453998121)) (node (lf 17249018049) (lf 7010555471708161441828) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 8707908129171172032550) (lf 13356032135)) (node (lf 62125695688745) (lf 1117002671837872200) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226540220488) (lf 1117015860944044072) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913489) (lf 140746078969916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253525) (lf 3318163) (lf 8707718983484380266544) (lf 1253525)) (node (lf 9076653869361651826838) (lf 6862972505321892069400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 1135039055815114796) (lf 15101272217) (lf 15101272217)) (node (lf 16443662549) (lf 9002839845076273135624) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 878304192119652376) (lf 1071984262045827132) (lf 417827)) (node (lf 106115691307167) (lf 86866519195678) (lf 106115691307167) (lf 106115691307167)) (node (lf 1990891) (lf 7822320309438543102010) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 8707908115977032499214) (lf 2056435) (lf 2056435))) (node (node (lf 1053944579064422562) (lf 13086851116) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485861384) (lf 9298113863140357341214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621465828) (lf 1135023662652096588) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3187075) (lf 882795691481989156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9814001136677396004875) (lf 3309885) (lf 7010591503803715354666) (lf 9814001136677396004875)) (node (lf 11289668611578869858322) (lf 1008922877850550356) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990867) (lf 837769590141796396) (lf 1990867) (lf 1990867)) (node (lf 111225344864161882050265136) (lf 6272559592575707807752) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6715326495144419672198) (lf 3342697) (lf 8707691962986127622194) (lf 6715326495144419672198)) (node (lf 16711688377) (lf 8855256894083166552088) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 7600959373956556062766) (lf 2056403) (lf 2056403)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743))) (node (node (lf 30239321546759) (lf 107212987269150) (lf 9445795919713545322558) (lf 30239321546759)) (node (lf 141300197695665) (lf 1080950779504066590) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 927851487286640712) (lf 7852564517) (lf 7852564517)) (node (lf 139105067245805) (lf 8560117993903508357140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26941189349415) (lf 1008901984982138926) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 136347495268392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 9150666047623862812768) (lf 16040943787) (lf 16040943787)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 8781442903887011250214) (lf 548883)) (node (lf 105015240155307) (lf 1080971125435793466) (lf 105015240155307) (lf 105015240155307)) (node (lf 61028331806735) (lf 109964048269352) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856929839) (lf 950356289538883622) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1450127) (lf 3490121) (lf 8707800044979138199594) (lf 1450127)) (node (lf 16443023509) (lf 711652309108768792) (lf 16443023509) (lf 16443023509)) (node (lf 1777875) (lf 123158187999276) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 8560036922513145774088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302683) (lf 3309941) (lf 8560172056890246201400) (lf 1302683)) (node (lf 102816351084699) (lf 7822320290746845429784) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 954868686333313078) (lf 778319) (lf 778319)) (node (lf 141303956300009) (lf 8707601871202370748430) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112241189) (lf 1135014319085289502) (lf 9445795942803289505896) (lf 57727112241189)) (node (lf 1026937276696404162) (lf 7600896314765679738910) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 1135023667215827028) (lf 15638257863) (lf 15638257863)) (node (lf 137455464202430) (lf 6789167521225479897124) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 1071947978161750054) (lf 2617319431)) (node (lf 131404458746023) (lf 131954281570416) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071970524325265550) (lf 131948912148520) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943823) (lf 1062946276331118640) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 8560118009296671146032) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 783709901133545496) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 138546787221548) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867123) (lf 7231916385199915925512) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 104464276209814) (lf 3506557) (lf 1153025966801928252) (lf 104464276209814)) (node (lf 34638576082975) (lf 9298113859841822457880) (lf 34638576082975) (lf 34638576082975)) (node (lf 942183) (lf 9150666024534118629430) (lf 942183) (lf 942183)) (node (lf 9445854497302006923448) (lf 8707691943194918322190) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57728185999369) (lf 136352529055784) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 9298059819944828796958) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 8855392028460266979400) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224751857) (lf 8707655926492527198244) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 6789194546121779052586) (lf 9740061028098481635332)) (node (lf 11216124826914795126824) (lf 116561319460940) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027448521) (lf 1135043453861691432) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 1062965523690389572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 3473761) (lf 8707746005082144538672) (lf 2080579607)) (node (lf 66524279136297) (lf 7600842268271616311320) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187708924056) (lf 8264961095818015064110) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114405) (lf 936823494652952584) (lf 16712114405) (lf 16712114405))) (node (node (lf 1466531) (lf 107212584878104) (lf 1099008059235991612) (lf 1466531)) (node (lf 12819325111) (lf 1080950779504033822) (lf 12819325111) (lf 12819325111)) (node (lf 1990819) (lf 954865381221695546) (lf 1990819) (lf 1990819)) (node (lf 16846250171) (lf 6272631656766815633428) (lf 16846250171) (lf 16846250171))) (node (node (lf 26941055131685) (lf 123156241842220) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 9298239963929923944478) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 1117024657037197388) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293443) (lf 1071946878650122276) (lf 3293443) (lf 3293443)))) (node (node (node (lf 43433863667727) (lf 3277119) (lf 9445561721537805353002) (lf 43433863667727)) (node (lf 12550856883) (lf 1135023667417153620) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 954863182198259756) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 6125057697579801018376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410069) (lf 3342701) (lf 1153019369732145202) (lf 3825410069)) (node (lf 1531963) (lf 837753098675372056) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 8265069182209072152622) (lf 2056347) (lf 2056347)) (node (lf 2023607) (lf 8781587002582412951560) (lf 2023607) (lf 2023607))) (node (node (lf 88859811120685952419553314) (lf 878304192522305566) (lf 8707908145663846449220) (lf 88859811120685952419553314)) (node (lf 140750441922736) (lf 7379481342685233922078) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241477) (lf 1117002671636545608) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131228) (lf 1153002877057728532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34637904994343) (lf 105565331415094) (lf 34637904994343) (lf 34637904994343)) (node (lf 128656686538946) (lf 1008901980485435432) (lf 128656686538946) (lf 128656686538946)) (node (lf 1941613) (lf 950352988990685192) (lf 1941613) (lf 1941613)) (node (lf 3244303) (lf 9003074047650059616292) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 828753594928267302) (lf 1597575)) (node (lf 97318524477583) (lf 109964250579016) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 123158187999272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666798638) (lf 950360687853895722) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14027202703) (lf 3457357) (lf 9003056036550084984874) (lf 14027202703)) (node (lf 134152365310100) (lf 9150296712871999160344) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728711) (lf 109956263641132) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 6789167505832317108232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550660251) (lf 3424633) (lf 9445669815625443835960) (lf 12550660251)) (node (lf 1126004372998078618) (lf 9298059816646293913624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 1135012671428460598) (lf 8657838161) (lf 8657838161)) (node (lf 141303956283577) (lf 8707610878401625505806) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31338833174537) (lf 12886237224) (lf 9445831973799331790956) (lf 31338833174537)) (node (lf 125358554259650) (lf 9297996769550045495326) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577781927) (lf 1117024661869101168) (lf 16577781927) (lf 16577781927)) (node (lf 70926889525345) (lf 7674611236765148987428) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 7674728331454972461094) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 138551351337084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 1080977167783411752) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 1153022668267216952) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243006692703223812) (lf 3359063) (lf 882802288551755824) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 900803493190008856) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 1008922871206674476) (lf 5973286937) (lf 5973286937)) (node (lf 13724936103172250681444) (lf 9445525674049088651272) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6509813785) (lf 123156241842243) (lf 1098986069003108412) (lf 6509813785)) (node (lf 1432179320012783646) (lf 9150666008041444212760) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1925349) (lf 105565599137850) (lf 1925349) (lf 1925349)) (node (lf 8389615723) (lf 1062927584633257998) (lf 8389615723) (lf 8389615723))) (node (node (lf 58827831877675) (lf 100066497314860) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 1080950779504328734) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 9298239987019668127816) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224686273) (lf 7674647265562168016932) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740205152083657170950) (lf 3211577) (lf 7674638261661448142890) (lf 9740205152083657170950)) (node (lf 12953460911) (lf 136352529055820) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353737) (lf 900815587817930796) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 6272532570977943535624) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671562903) (lf 3228003) (lf 9445669811227397324848) (lf 10671562903)) (node (lf 1405189058262908952) (lf 9297942723055982067736) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1007691) (lf 900825490267897902) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 1098953083654209544) (lf 16980549845) (lf 16980549845))) (node (node (lf 10773096719422698307588) (lf 1008913529116033048) (lf 7674728344649111994430) (lf 10773096719422698307588)) (node (lf 105015642808479) (lf 819741997224263710) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315726437) (lf 8265096210403906191418) (lf 7315726437) (lf 7315726437)) (node (lf 70926889492541) (lf 6494019607249497178132) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 59926403964965) (lf 136350381572140) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 102258474057768) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 8855446074954330406990) (lf 7449960491) (lf 7449960491)) (node (lf 3449251) (lf 7674728330355460833316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9961593105864873598982) (lf 3178821) (lf 1044928579018129450) (lf 9961593105864873598982)) (node (lf 16308986035) (lf 1135030262339436640) (lf 16308986035) (lf 16308986035)) (node (lf 119311307415701) (lf 1135007169977434156) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 738665109706276872) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 8707800049377184710706) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 8855274908481676066840) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 9150593962542034059310) (lf 6510321741) (lf 6510321741)) (node (lf 70926621139049) (lf 8781695088973470040072) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 100617059360903) (lf 107212987531294) (lf 9003074065242245660740) (lf 100617059360903)) (node (lf 565315) (lf 9297942726354516951070) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 123158187999308) (lf 15906676901) (lf 15906676901)) (node (lf 1139548161054703836) (lf 9003074038853966594068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34637770743847) (lf 1008913531129298998) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 105565330522152) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 765690007548936206) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195157) (lf 7010528451209908797478) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1409359877) (lf 3162407) (lf 8707691956389057855526) (lf 1409359877)) (node (lf 131403519221903) (lf 113262583201859) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 109956263641128) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 1044951123436044330) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202697) (lf 3440975) (lf 9445795908718429044778) (lf 14027202697)) (node (lf 31339772796967) (lf 105563317141528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 1080973869248479276) (lf 1630359) (lf 1630359)) (node (lf 9445818464106941382832) (lf 7674611221371986198536) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14765211796) (lf 3539321) (lf 9003074058645175894072) (lf 14765211796)) (node (lf 68723570860077) (lf 1080947480969445400) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709823844560) (lf 1080963973643862070) (lf 123709823844560) (lf 123709823844560)) (node (lf 141303956185305) (lf 8707628892800135020558) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 26940786647049) (lf 113260637044776) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 954868684722700318) (lf 13893181639) (lf 13893181639)) (node (lf 66527500754985) (lf 954873077803089992) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249050849) (lf 9445498667844487168036) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8560226090190170095654) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 954873085252239432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1080980466318344232) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202605) (lf 127557509644348) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268876947) (lf 3359067) (lf 1071953475719888944) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 1008889885857513496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1080987063388209196) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028083) (lf 7010591485112017682440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 878297595049787416) (lf 1071971067906097212) (lf 1335331)) (node (lf 12953575611) (lf 783713199668396062) (lf 12953575611) (lf 12953575611)) (node (lf 1925351) (lf 1080969476168351802) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 8560172033800502018062) (lf 2072827) (lf 2072827))) (node (node (lf 90068884532266470469812234) (lf 12886237228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877828) (lf 8855364983772758523934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 1080977167783411788) (lf 132506789388489) (lf 132506789388489)) (node (lf 141303956119745) (lf 8560118002699601379364) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110511187370119) (lf 3506491) (lf 9445525692740786323498) (lf 110511187370119)) (node (lf 131954281685166) (lf 1080977171206242382) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898670280) (lf 1008901980485435436) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084153393) (lf 7674485120582419595272) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12282159251) (lf 3178857) (lf 8781713125362212110384) (lf 12282159251)) (node (lf 106115288719513) (lf 819738700165857304) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1008911881324986414) (lf 1810635) (lf 1810635)) (node (lf 8121147447) (lf 8560145008904202862600) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348923200854310916) (lf 1134996726496591896) (lf 8560226103384309628990) (lf 10773348923200854310916)) (node (lf 7084410014100092207262) (lf 86866519228446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852630117) (lf 9150666026733141884986) (lf 7852630117) (lf 7852630117)) (node (lf 114852675792889672658288700) (lf 792714902304587796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 59927477755949) (lf 878304193596047406) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 113254932512808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 9150593983432754987092) (lf 15906726091) (lf 15906726091)) (node (lf 3178761) (lf 8707800041680603316260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11745353871) (lf 3293509) (lf 1153014971685634090) (lf 11745353871)) (node (lf 12416606357) (lf 1135039060579942512) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406036) (lf 1008908577555300396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363505) (lf 8707601867903835865096) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119309428007049) (lf 3408241) (lf 855785088431390776) (lf 119309428007049)) (node (lf 67624059232299) (lf 105563317436440) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369933) (lf 9298276001523035996206) (lf 8389369933) (lf 8389369933)) (node (lf 70926621024313) (lf 9445795890026731372552) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 819750800901554310) (lf 1008895937332641822) (lf 9445777915210640457808) (lf 819750800901554310)) (node (lf 1663171) (lf 819741998700740638) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 954876383585796174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249001663) (lf 6789149506826970382372) (lf 17249001663) (lf 17249001663))) (node (node (lf 61027123585067) (lf 1135014320695902262) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249124497688531386436) (lf 1080963973643681832) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135039063399416036) (lf 950352989795991572) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424537) (lf 6567833615037838524454) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 7674638259462424887334) (lf 548869)) (node (lf 61027123585039) (lf 954870335869190202) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139655) (lf 954865381221548072) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168868) (lf 1062965521542905892) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 113811198828687) (lf 3408201) (lf 8560172049193664806954) (lf 113811198828687)) (node (lf 12416491669) (lf 6862900447727854010392) (lf 12416491669) (lf 12416491669)) (node (lf 974919) (lf 12885524524) (lf 974919) (lf 974919)) (node (lf 141303419347153) (lf 747672308961034248) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972878684850651272) (lf 3178869) (lf 1153022668267028536) (lf 972878684850651272)) (node (lf 138001528610995) (lf 1116998270905679896) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810645) (lf 900825490804768822) (lf 1810645) (lf 1810645)) (node (lf 113643749955258445145505848) (lf 738668408241160206) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786663461) (lf 1080971123556745246) (lf 9445831958406169002064) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 9297978755151535980574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1008922877649223764) (lf 6912794663) (lf 6912794663)) (node (lf 140754267586750) (lf 8707610890496253411364) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 936839987327369254) (lf 4630814725)) (node (lf 131404458746027) (lf 123158188548192) (lf 131404458746027) (lf 131404458746027)) (node (lf 936862535504150670) (lf 1135017065582231592) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 116010288382000) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3293521) (lf 8707664940288851722288) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1080947480969150488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 123151745384492) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 6567833598545164107784) (lf 16577880243) (lf 16577880243))) (node (node (lf 4228112399) (lf 3416479) (lf 1044939574134423612) (lf 4228112399)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 8855446061760190873654) (lf 876645) (lf 876645)) (node (lf 9445854497302812360888) (lf 828740400788733966) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31339370061833) (lf 131952334995496) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 900806791993557022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 8265069196502723313736) (lf 66527500509225) (lf 66527500509225)) (node (lf 17248952545) (lf 7231916400593078714404) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 9445777892120896274470) (lf 7305658333200028598407)) (node (lf 62125695672361) (lf 1135017070347386952) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078771784) (lf 1135030259721961512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913457) (lf 140751649374268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295441557) (lf 3375457) (lf 9002866888664269963312) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 864786796167675928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1135043453861691436) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028069) (lf 9445561702846107680776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351843) (lf 105564056256536) (lf 1099005860212703292) (lf 1351843)) (node (lf 12953575599) (lf 927828389891735582) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 8265042167208377647162) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 8781713106670514438158) (lf 2056427) (lf 2056427))) (node (node (lf 128654538793122) (lf 113260637044780) (lf 128654538793122) (lf 128654538793122)) (node (lf 114912455614661) (lf 8855446048566051340318) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1080987063388209228) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3219847) (lf 936838887815741476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171471) (lf 3162431) (lf 8560118005998136262698) (lf 1171471)) (node (lf 11289920815357227327522) (lf 1080980469741125716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728659) (lf 105565330522156) (lf 1728659) (lf 1728659)) (node (lf 111225898279995991998988336) (lf 666607515668217864) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 3178861) (lf 9445561725935851864114) (lf 1253401)) (node (lf 16711622809) (lf 9297978751853001097240) (lf 16711622809) (lf 16711622809)) (node (lf 1728667) (lf 9298059828740921819182) (lf 1728667) (lf 1728667)) (node (lf 2023667) (lf 8781532959386884407304) (lf 2023667) (lf 2023667))) (node (node (lf 30239724199943) (lf 878297595452440606) (lf 8560226106682844512324) (lf 30239724199943)) (node (lf 106115624272048) (lf 1116979577059901470) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 954873085050912840) (lf 6778560549) (lf 6778560549)) (node (lf 141304224719085) (lf 8707691946493453205524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34637904994347) (lf 1008913530592428078) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 138546786959400) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9298240000213807661152) (lf 16846250155) (lf 16846250155)) (node (lf 3326217) (lf 8781695104366632828964) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293473) (lf 9445525690541763067942) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 1116999922454822970) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 12885524520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 116009617293350) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1712271) (lf 3375437) (lf 8781587021274110623786) (lf 1712271)) (node (lf 101167016476820) (lf 7822131139562495524888) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777863) (lf 131954281152556) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 8707610875103090622472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269907) (lf 3252619) (lf 8707746009480191049784) (lf 1269907)) (node (lf 138001260109995) (lf 8265042148516679974936) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 1008911881861857334) (lf 778271) (lf 778271)) (node (lf 141303956299961) (lf 6494001589552452780046) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 31339370061863) (lf 10939105320) (lf 9445804950002544263272) (lf 31339370061863)) (node (lf 116561655931074) (lf 7822257243650597011486) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638257831) (lf 1080987068757049440) (lf 15638257831) (lf 15638257831)) (node (lf 2105473) (lf 765702100633337892) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 1098969576328626214) (lf 2617368583)) (node (lf 131403384938639) (lf 131954483134576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 136347495530536) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1062965522348212272) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 3424597) (lf 8707691961886615994416) (lf 1220629)) (node (lf 101717107957927) (lf 819738698689380376) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 954876376337989676) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 7674638242969750470664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 104464276209806) (lf 3539325) (lf 936856480001851452) (lf 104464276209806)) (node (lf 34638307647519) (lf 8855446045267516456984) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 9298239977124063477814) (lf 942187) (lf 942187)) (node (lf 9445854496202495295672) (lf 855761998687207438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1400875) (lf 138551552344104) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 927828389892030494) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 8855446071655795523656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224751841) (lf 8781442902787499622436) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 792726996932493354) (lf 9740205143286557491204)) (node (lf 1369155862660497452) (lf 123156241842252) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353743) (lf 819750793317302316) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186217) (lf 1062965524495695952) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3691192343) (lf 3490145) (lf 8560226095687728234544) (lf 3691192343)) (node (lf 66524279136281) (lf 7822203197156533583896) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 864793394713935918) (lf 761931) (lf 761931)) (node (lf 16712114389) (lf 1044909887320457224) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351717) (lf 927848735823216664) (lf 1153051255569743932) (lf 1351717)) (node (lf 105015911243935) (lf 1116979577059868702) (lf 105015911243935) (lf 105015911243935)) (node (lf 1597603) (lf 1008908577555447866) (lf 1597603) (lf 1597603)) (node (lf 2072701) (lf 6493992585651732906004) (lf 2072701) (lf 2072701))) (node (node (lf 33538393350187) (lf 123158389325868) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 9298275992726942973982) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1135043453861691468) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 1098968476816998436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961448981879698046982) (lf 3309887) (lf 855777391849996330) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 1080987066810892384) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1008906378532012076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 6272631650169745866760) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972893717) (lf 3162479) (lf 8707718984583891894322) (lf 5972893717)) (node (lf 34638710399027) (lf 7600896311467144855576) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126020867216195738) (lf 8265096203806836424750) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 2039929) (lf 9002947931467330224136) (lf 2039929) (lf 2039929))) (node (node (lf 88859811084653856798556166) (lf 105564056305694) (lf 8781695121958818873412) (lf 88859811084653856798556166)) (node (lf 1153027620231119024) (lf 7822203200455068467230) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 1135017070146060360) (lf 15638241445) (lf 15638241445)) (node (lf 1153060609606975724) (lf 8707745989688981749780) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 26941189316623) (lf 107215270101046) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1080959575597105192) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 936823494854443016) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293455) (lf 9445795905419894161444) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 7010591501604692099110) (lf 1335443)) (node (lf 131403519221927) (lf 12886237260) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 131954281152552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143398363182) (lf 116009885728810) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1450121) (lf 3490125) (lf 9445777894319919530026) (lf 1450121)) (node (lf 134152767963284) (lf 9297870665461944008728) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023635) (lf 927851479636181036) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014896) (lf 765686707470549000) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12550627475) (lf 3449251) (lf 8707908139066776682552) (lf 12550627475)) (node (lf 1126004372998013082) (lf 927825091357147160) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106390194929471084095537232) (lf 8265042165009354391606) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 136905641238745) (lf 6494019603950962294798) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57728185999399) (lf 13087801384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 900825489194156062) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1135039060378615920) (lf 15503777959) (lf 15503777959)) (node (lf 70926621089889) (lf 8560054952304818077732) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 138551552901244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1117005965339246632) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 1153037515432656952) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981044251920580612) (lf 3408215) (lf 936845484885508144) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 83567984345112) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 1080980466318344236) (lf 8120901657) (lf 8120901657)) (node (lf 13724918087124272316500) (lf 801715504489578504) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 19327598616) (lf 878288798956634136) (lf 1153029265336860732) (lf 19327598616)) (node (lf 106115691405495) (lf 9298239960631389061144) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990885) (lf 927847088837476410) (lf 1990885) (lf 1990885)) (node (lf 8389615675) (lf 1071934784022216718) (lf 8389615675) (lf 8389615675))) (node (node (lf 90067113590792198824411146) (lf 107214597963820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 1116979577060163614) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 9298276015816687157320) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224555201) (lf 828752495416639524) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205152083657170948) (lf 3309881) (lf 8560081977201117233194) (lf 9740205152083657170948)) (node (lf 132504104607919) (lf 138551552344140) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206729) (lf 95662612267052) (lf 15101206729) (lf 15101206729)) (node (lf 70926084186161) (lf 639585917903945736) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893319) (lf 3260771) (lf 8707908134668730171440) (lf 10268893319)) (node (lf 12953526455) (lf 6863008534118911098904) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 105564793831470) (lf 614427) (lf 614427)) (node (lf 16443547861) (lf 1152996279987961864) (lf 16443547861) (lf 16443547861))) (node (node (lf 10773348923201055662114) (lf 1080953530968047640) (lf 8560172060188781084734) (lf 10773348923201055662114)) (node (lf 12819292335) (lf 837756396002181150) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 8855446063959214129210) (lf 7852597349) (lf 7852597349)) (node (lf 68727329366077) (lf 6789167512429386874900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59927477723179) (lf 136352529055788) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 12885262376) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 9298167932724164952142) (lf 7181262891) (lf 7181262891)) (node (lf 3482023) (lf 8560172045895129923620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10671480967) (lf 3195205) (lf 1062942977796046890) (lf 10671480967)) (node (lf 133603213631667) (lf 1135030264486920288) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 105565598990380) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 7231862342004387381256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84122774184073) (lf 3309935) (lf 9445669812326908952626) (lf 84122774184073)) (node (lf 33539064487963) (lf 9150422813661565763608) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402717) (lf 9298167915131978907694) (lf 8389402717) (lf 8389402717)) (node (lf 70926621122665) (lf 9003056017858387312648) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 127005875364007) (lf 927831144039825438) (lf 9445795923012080205892) (lf 127005875364007)) (node (lf 581699) (lf 6863008537417445982238) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 131954281152588) (lf 16443547845) (lf 16443547845)) (node (lf 1153060609204256988) (lf 9445795896623801139220) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 25841409253391) (lf 1080963977066709046) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468997) (lf 900819985864507432) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630956) (lf 950352989393338382) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277077) (lf 7231889380094826070054) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 2483101701) (lf 3211559) (lf 9002839861568947552294) (lf 2483101701)) (node (lf 105015105904807) (lf 113262785462350) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 927851479636181032) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090799) (lf 1062965521945559082) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114361021612168) (lf 3457359) (lf 9445831937515448074282) (lf 114361021612168)) (node (lf 34638441930791) (lf 900803493189976088) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 1117002666804314156) (lf 2023575) (lf 2023575)) (node (lf 9445818463007429755056) (lf 8560054936911655288840) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 3187075) (lf 9445795916415010439224) (lf 1302559)) (node (lf 173726931304492) (lf 1134990677303197720) (lf 173726931304492) (lf 173726931304492)) (node (lf 140752589652184) (lf 8265069186607118663734) (lf 140752589652184) (lf 140752589652184)) (node (lf 141303956185273) (lf 792711603769704462) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727649128485) (lf 113262784528424) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 1008911880251244574) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 1008916274136842312) (lf 66527500738601) (lf 66527500738601)) (node (lf 17249050817) (lf 6567833613938326896676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 8707800042780114944038) (lf 11208351879)) (node (lf 1450033) (lf 1008916280780783688) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1117009263874179112) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 129749620514876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876947) (lf 3391835) (lf 1098975073886765104) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1080947480969183256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1117015860944044076) (lf 14564368537) (lf 14564368537)) (node (lf 16712114419) (lf 7674674271766769500168) (lf 16712114419) (lf 16712114419))) (node (node (lf 303139) (lf 819744752580083736) (lf 1098992666072973372) (lf 303139)) (node (lf 106115691372719) (lf 837756396002148382) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990887) (lf 1116998273187381306) (lf 1990887) (lf 1990887)) (node (lf 16980599027) (lf 8707745986390446866446) (lf 16980599027) (lf 16980599027))) (node (node (lf 90068884532267569981440010) (lf 13087801388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135164195684672269221896) (lf 9298086841542593069086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 1008922871206674508) (lf 136904835899593) (lf 136904835899593)) (node (lf 141303419248833) (lf 8707691955289546227748) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13490135177) (lf 3522875) (lf 8707664936990316838954) (lf 13490135177)) (node (lf 1466419) (lf 1080977173353726030) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 1080959575597105196) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 8559928836122088685576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546503) (lf 3211625) (lf 9003074054247129382960) (lf 10671546503)) (node (lf 136902151184567) (lf 7600878297068635340824) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 1080969475363045422) (lf 2056413) (lf 2056413)) (node (lf 16712130803) (lf 8781505937789120135176) (lf 16712130803) (lf 16712130803))) (node (node (lf 15302172834) (lf 1135014318682636312) (lf 8707800055974254477374) (lf 15302172834)) (node (lf 106115691389105) (lf 927828389891768350) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693637) (lf 9298239979323086733370) (lf 7315693637) (lf 7315693637)) (node (lf 114852675792889672121417788) (lf 8707655917696434176020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 59927477723173) (lf 105564794544174) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560226109437932765320) (lf 116553870049320) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 9298167936022699835476) (lf 15906726059) (lf 15906726059)) (node (lf 3211529) (lf 8781587017975575740452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13892837519) (lf 3342661) (lf 8560145027595900534826) (lf 13892837519)) (node (lf 16443187379) (lf 1135043458626453624) (lf 16443187379) (lf 16443187379)) (node (lf 9003002017000365523092) (lf 1080966172666970156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 9445471630853560107016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 828746454143238280) (lf 3441009) (lf 936849882932019256) (lf 828746454143238280)) (node (lf 34638576115755) (lf 927847086555775000) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 864793395250806838) (lf 15101305045) (lf 15101305045)) (node (lf 113643749955258445950943320) (lf 9445831918823750402056) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1035927981531652258) (lf 1008913529518686238) (lf 8781713142954398154832) (lf 1035927981531652258)) (node (lf 1613893) (lf 7600878300367170224158) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1008919579114340430) (lf 1892455) (lf 1892455)) (node (lf 17248936127) (lf 747687702123823140) (lf 17248936127) (lf 17248936127))) (node (node (lf 61026049810447) (lf 105565599850554) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802504266) (lf 1116992771199516712) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135039063399416036) (lf 950352990869733412) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490073) (lf 6789194543922755797030) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 8560081975002093977638) (lf 90119)) (node (lf 91277957943850287122137102) (lf 1008908582051905594) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806791) (lf 1008908577555300392) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1153037514090479652) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310790) (lf 3424585) (lf 8707746001783609655338) (lf 927837191354310790)) (node (lf 16443187365) (lf 864778000074522648) (lf 16443187365) (lf 16443187365)) (node (lf 581655) (lf 113262583201836) (lf 581655) (lf 581655)) (node (lf 141303419347121) (lf 7010510420318724866056) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 3195253) (lf 8707718987882426777656) (lf 1269787)) (node (lf 105015911211163) (lf 1135012669415194648) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072797) (lf 105565330702390) (lf 2072797) (lf 2072797)) (node (lf 113643749955257345633878072) (lf 7674584203072756809742) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31338833174565) (lf 1116999920575774750) (lf 8781713156148537688168) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 864793393640194078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1080980471687282772) (lf 16040927463) (lf 16040927463)) (node (lf 140754267521214) (lf 9445480653445977653284) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1044926379994873894) (lf 1105927)) (node (lf 131403384971407) (lf 123158187999299) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074416656526) (lf 116553870311464) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194287) (lf 950373882396278832) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3342673) (lf 9002812845468741419056) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 1116976278524985368) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 131948912148524) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 792708305234821128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572064459407374) (lf 3441021) (lf 1062953972912341052) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 8855392002071987912728) (lf 34638576148527) (lf 34638576148527)) (node (lf 942181) (lf 9150593966940080570422) (lf 942181) (lf 942181)) (node (lf 9445854497302812229816) (lf 7674674275065304383502) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57728186064937) (lf 131954482479144) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 8855337962174994251806) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 8855365006862502707272) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17248952513) (lf 7674638258362913259556) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3277107) (lf 8781713119864653971494) (lf 1122313)) (node (lf 1369121227842879528) (lf 113262784528460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123709085573321) (lf 1117024657037197352) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202577) (lf 1062953972912513086) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14295441557) (lf 3408225) (lf 7674728336952530599984) (lf 14295441557)) (node (lf 1515577) (lf 7379481339386699038744) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 6863008546213539004462) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028053) (lf 855758700152324104) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368227) (lf 107215269855256) (lf 1153049056546455612) (lf 1368227)) (node (lf 12953575583) (lf 954849988058611742) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 8855337977568157040698) (lf 1925283) (lf 1925283)) (node (lf 2056379) (lf 9003074035555431710734) (lf 2056379) (lf 2056379))) (node (node (lf 128655344099490) (lf 116559171977260) (lf 128655344099490) (lf 128655344099490)) (node (lf 128106595147973) (lf 9298167906335885885470) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 1117015860944044108) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 1044925280483246116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43432789794827) (lf 3211583) (lf 8707691958588081111082) (lf 43432789794827)) (node (lf 11289920813158002606098) (lf 1080980471888609364) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 900819985864507436) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 7674512142180183867400) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1677910025) (lf 3195245) (lf 1044932977064640562) (lf 1677910025)) (node (lf 136902151184537) (lf 864793393237540888) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056395) (lf 954858784151928878) (lf 2056395) (lf 2056395)) (node (lf 16577880247) (lf 8560226073697495678984) (lf 16577880247) (lf 16577880247))) (node (node (lf 56628540203047) (lf 819744752982736926) (lf 8707800059272789360708) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 1134993975837818910) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 1008916280579457096) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719069) (lf 1044916484390223892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 26941189349391) (lf 1116999921649516590) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 105564793585704) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 9298276029010826690656) (lf 15772246187) (lf 15772246187)) (node (lf 3457291) (lf 9445777891021384646692) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 801731997163995174) (lf 1204359)) (node (lf 131403519221931) (lf 1135014320964337722) (lf 131403519221931) (lf 131403519221931)) (node (lf 100948774286038799349235726) (lf 113262583201832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995246) (lf 950356289807319082) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11879440521) (lf 3391821) (lf 9445669807928862441514) (lf 11879440521)) (node (lf 134152768077988) (lf 8264852997332330070040) (lf 134152768077988) (lf 134152768077988)) (node (lf 2023641) (lf 136352327729196) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 9445480638052814864392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1532059) (lf 3375481) (lf 8560226100085774745656) (lf 1532059)) (node (lf 855786745484361882) (lf 8855337958876459368472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1080969475899916342) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 747675607495917582) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786663433) (lf 13086588968) (lf 9445831971600308535400) (lf 26940786663433)) (node (lf 125357748953282) (lf 8264979101420431556638) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911047) (lf 1117015865776078944) (lf 16040911047) (lf 16040911047)) (node (lf 70926889590897) (lf 7010528450110397169700) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 1153012772662378534) (lf 2617434119)) (node (lf 131404458745999) (lf 136352328081528) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 138546787221544) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 116010825252920) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074131) (lf 3473749) (lf 9445561724836340236336) (lf 46730922074131)) (node (lf 105015777091751) (lf 837753097467297816) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 1008919572671741996) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 8560081958509419560968) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 104464276177038) (lf 3383707) (lf 1044942872669356092) (lf 104464276177038)) (node (lf 11732412989545260630046) (lf 9150593950447406153752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 106994141370981130044981282) (lf 9298276005921082507318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056315) (lf 882783596854083598) (lf 2056315) (lf 2056315))) (node (node (lf 32438747504683) (lf 95668450738220) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 954849988058906654) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 9150593976835685220424) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304224751809) (lf 9002803831672416895012) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9740205152082650513412) (lf 3473719) (lf 7010555475006696325162) (lf 9740205152082650513412)) (node (lf 1369155862660497448) (lf 123158389325900) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 15101206735) (lf 837765192095219756) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695761) (lf 1153051255569743955) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 3514795) (lf 8707800048277673082928) (lf 3691241495)) (node (lf 66524279021593) (lf 8264925054926368129048) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 7822257252446690033710) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 1062924286098374664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 24741763391493) (lf 954870333587488792) (lf 1153052355081388092) (lf 24741763391493)) (node (lf 12819325103) (lf 1134993975837786142) (lf 12819325103) (lf 12819325103)) (node (lf 8929278100447367282850) (lf 8265069188806141919290) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70926889558125) (lf 738671706776043540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 59926672416811) (lf 131952334995500) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 95660598984744) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 8265096221399022469198) (lf 7449976939) (lf 7449976939)) (node (lf 3326211) (lf 1153011673150750756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9961593105863866925062) (lf 3350935) (lf 882798990016872490) (lf 9961593105863866925062)) (node (lf 16308953267) (lf 1080987068958376032) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1080963973643681836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 6493992579054663139336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 3211631) (lf 9445588747533616136242) (lf 31337759285257)) (node (lf 34638710399019) (lf 7822257240352062128152) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 9298113871936450363438) (lf 1810525) (lf 1810525)) (node (lf 70926621139061) (lf 9445669789237164769288) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 88859811120682653817520134) (lf 107215269904414) (lf 9003056050843736145988) (lf 88859811120682653817520134)) (node (lf 140750441873584) (lf 8264925058224903012382) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443613413) (lf 113262583201868) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606975708) (lf 8707800032884510294036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 61026184060967) (lf 927848737836482614) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162635) (lf 1116988373152940072) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 950373879711924232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326223) (lf 6494019617145101828134) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 7674674288259443916838) (lf 1597587)) (node (lf 105015240155279) (lf 13087801420) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967755) (lf 136352327729192) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503516619794991923246) (lf 950367284923760682) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1712265) (lf 3359055) (lf 8781713122063677227050) (lf 1712265)) (node (lf 1499191) (lf 83565836828696) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 954873077803057196) (lf 1728663) (lf 1728663)) (node (lf 8892402629997261095088) (lf 7010528434717234380808) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269909) (lf 3473785) (lf 9445777902016500924472) (lf 1269909)) (node (lf 1126002723126591642) (lf 954846689524023320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345441489) (lf 8855337975369133785142) (lf 141302345441489) (lf 141302345441489)) (node (lf 136905641238713) (lf 765690006005432334) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112241161) (lf 109964249595944) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 105563720089630) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1135043458425127032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 8707628904894762926116) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 8707745999584586399782) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 109964249628744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 1135020364117164072) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 116011630624828) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678052057092) (lf 3424599) (lf 1044931877553012784) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 927825091356885016) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 1117009263874179116) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101522781798484) (lf 7674647250169005228040) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 19328139294) (lf 89620398571544) (lf 1044949469739221052) (lf 19328139294)) (node (lf 106115691405487) (lf 9298275989428408090648) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876163) (lf 954868686601748538) (lf 1876163) (lf 1876163)) (node (lf 8255332411) (lf 1152999578522845198) (lf 8255332411) (lf 8255332411))) (node (node (lf 90068884532267570048622626) (lf 102265520603180) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 1134993975838081054) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 954876376337989708) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956250849) (lf 7010591500505180471332) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10268778631) (lf 3359035) (lf 8707655929791062081578) (lf 10268778631)) (node (lf 16174686383) (lf 954876383787122766) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 927837185984806956) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 7010402333927667777544) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282175639) (lf 3309923) (lf 8781695110963702595632) (lf 12282175639)) (node (lf 12416639129) (lf 864791194214252568) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 927847088032170030) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 7231979435594699227144) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274378863047984037892) (lf 1080971123154092056) (lf 8707746012778725933118) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 105563719827486) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 9150593969139103825978) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792889672658419804) (lf 765693304540315668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33538393350181) (lf 138549404860460) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 109955994976296) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9298239990318203011150) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8707745998485074772004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11745222791) (lf 3227973) (lf 1071950177185005610) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1117024662070427760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 900822184887795756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 7674584199774221926408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 3342703) (lf 9003074055346641010738) (lf 101715094462601)) (node (lf 67624059232307) (lf 9297996766251510611992) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820749) (lf 9150666020136072118318) (lf 6241820749) (lf 6241820749)) (node (lf 70926621122617) (lf 9445777875628221857800) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 127005338427527) (lf 927848736225869854) (lf 8707908152260916215888) (lf 127005338427527)) (node (lf 1614019) (lf 864791194616905758) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 136352327729228) (lf 16443547813) (lf 16443547813)) (node (lf 17249034479) (lf 6272640672762163413028) (lf 17249034479) (lf 17249034479))) (node (node (lf 61026049810471) (lf 1080971125167358006) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 954863182198259752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 792711605313208334) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293461) (lf 7674611237864660615206) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 4630585349) (lf 3227943) (lf 9445561719338782097446) (lf 4630585349)) (node (lf 96218744414351) (lf 116561118781524) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 1008916274136809512) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1071972721200316458) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3490127) (lf 801737494722134064) (lf 1204243)) (node (lf 31339772698647) (lf 83567984312344) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004269683425430) (lf 1135017065582231596) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1990771) (lf 8707628889501600137224) (lf 1990771) (lf 1990771))) (node (node (lf 2080595983) (lf 3219847) (lf 9445804923614265196600) (lf 2080595983)) (node (lf 1423205656064114732) (lf 8265069170114444247064) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140752589652176) (lf 8855364996966898057270) (lf 140752589652176) (lf 140752589652176)) (node (lf 141303956054201) (lf 7674638246268285353998) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31338833158153) (lf 116561319460904) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 1080969474289303582) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 1080973869248512072) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249018097) (lf 6789194542823244169252) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 9002947947960004640806) (lf 13355835527)) (node (lf 26941189365801) (lf 1080973872671359048) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 1135023662652096552) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 129756532932668) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220755) (lf 3440987) (lf 1153018270220517424) (lf 1220755)) (node (lf 9076653869361651925142) (lf 1116976278525018136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1135030259721961516) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576213) (lf 8560117987306438590472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 878301993096364056) (lf 1153035862406725692) (lf 319523)) (node (lf 106115691372703) (lf 105563719794718) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 1135012671696896058) (lf 1892547) (lf 1892547)) (node (lf 16980599019) (lf 8560226076996030562318) (lf 16980599019) (lf 16980599019))) (node (node (lf 129205167055019) (lf 109962102112300) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527523827993837576) (lf 8265096195010743402526) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803273) (lf 1080980466318344268) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482761497348356702400) (lf 9445561718239270469668) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 109961364447366) (lf 3178813) (lf 9445534699940041080874) (lf 109961364447366)) (node (lf 32439284424723) (lf 1117005970372755534) (lf 32439284424723) (lf 32439284424723)) (node (lf 1745107) (lf 1116988373152940076) (lf 1745107) (lf 1745107)) (node (lf 70926083956785) (lf 8707502788712033533960) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12282224791) (lf 3228009) (lf 9445795912016963928112) (lf 12282224791)) (node (lf 136901614297241) (lf 7822239225953552613400) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810587) (lf 1116998272382074926) (lf 1810587) (lf 1810587)) (node (lf 2040055) (lf 7674728314962298044424) (lf 2040055) (lf 2040055))) (node (node (lf 1368103) (lf 107212987236382) (lf 8707908142365311565886) (lf 1368103)) (node (lf 141300197744825) (lf 954849988058644510) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 9298276008120105762874) (lf 7315693605) (lf 7315693605)) (node (lf 114852675792886373586534460) (lf 9445525680646158417940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11068532859376786292772) (lf 105564793757742) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8560262138234951729288) (lf 123151745122344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 9298239993616737894484) (lf 16846282987) (lf 16846282987)) (node (lf 3227913) (lf 9002947946860493013028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13892968591) (lf 3211591) (lf 8707718980185845383210) (lf 13892968591)) (node (lf 12013838485) (lf 711652306692849688) (lf 12013838485) (lf 12013838485)) (node (lf 974937) (lf 1116994970222805036) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 6272640657369000624136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972861642219094152) (lf 3457393) (lf 1044936275599523896) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 954868684320047128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 7822257256844736544822) (lf 16980386013) (lf 16980386013)) (node (lf 113643749955258445950943288) (lf 6125057700878335901710) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1035923583015338118) (lf 1080950779503992862) (lf 9003074071839315427408) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 7822239229252087496734) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1080977173152399438) (lf 7449944167) (lf 7449944167)) (node (lf 16846282943) (lf 7010510435711887654948) (lf 16846282943) (lf 16846282943))) (node (node (lf 34637770711055) (lf 107215270133818) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 1135007169977434152) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302051044) (lf 950356289404665892) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359007) (lf 792724797909237798) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p41860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156e8f78ebd0ab61f0e13c8eb68ab7485c1508eed1d963ba43aa855b242a399c05a8ead0286028442a87c3108209a41768ed9053e15b42bc8ee71dbe19441b988e524111f3635b80b70f9a242a42ac2a11dda3b2c90b8ee90eaa156c90a8e67120a215435b5217828a47f2472c5cf0afe17d429788e5123a234290ad1ef050a3af2909c22b1db11db63b684dd0ee948462c681810b860104021871b0e16127a907c37707254836021849ea40f1d0c35352038b0e1712900c5870b8521e643c91f791e62422473c5f50492466c47351ef816a3ab476582a11dda05140ae856d0ae63b9c7748651034e1d545f08bd517ca1ecc34e51d9807a05fa8cdc91f10713b960be853b0391241e48e881a91b3161c38885c28f8f1f1c40f47d18a5e1f4446c480b91e6202a439c5d1036d1f663be8eee8f9317ec3e2c5d90bb613b23e0c81b123a20da1c4c81d05a7247c41440b5816a0b4c76c8211028a1f040ae42d3816a0e243ec82d28f8347dc73385771dda02d48f6856d07ba481c8f78ebd1dce1be42a8853110a63a6c1c48edf00460dcc0a2817d02fe009c01e8e5b00c221cc3e48ed9056a3adc05086a1001a1ad43e287c090e702d41c482d290a70514104815d0a6607121c4c1450282050c74d8eb704120574298853302fa09ac1c447d9828a0bac3e48e9b0fa708240e047c985de3b2a1c4c20903850b4e8fb91ed1dbe0a8477691ef1d7a05140ae856d0ae63b9c77486f907120b4c76547c5923a2412169ce6708d6158475e87550d72241c3e2885323360b4a1c4c5731dd214c41508eed016a051414b818102fa00f40f082091cb63a6c765806103aa1d541c4831e876707cc1d98e9a8c2f1f2442343f5821e0c4a1d9c1e1040247621c4c1b523fe217a05ac0b51dda0a862bb829f828a057205ace89028a02d414f92031dcd0a7e8f78ebd1d9604fc2c08195053e1d343aa87511dd23bbc2b986870bfa17342eb85dd1dd63a6c0fb808b1cb60184761881d0f8a20a40de831b03710a7e8f78ebd032a160437c855523ee399c43985ad074e481c35c89050f86206c8f78ebd0df215548fb8e67032a160443985ad074e481c35c89090f9221e42d482a1053e0eac1c48ede87570ddc2bc838e871347dc73383a7240e47bc75e81950df215543548df11bda37bc1b9837d00460ecc1d58389091222cc45b87d90fa6231444d9201241a185c77483f50be2193428a8cb91dde1eb4659461791da18dc2c08df10ae617fc2e685d70bba3bac74d8ee51d86185c1f3840ea41b47bc75e81951879482e77792098efa3baa903c46708d63b7c1bb8579072121ce8f78ebd0df215548fb8e6711ba1f1448386b910ab119c2358edf0fef0ddc2bc839285a317740e340b59d1247dc73391ef1d7a47b476f83730ac2008c23592051dce1be42c08195240e1ae43a680b510361f0c43988db071216a431b85ed0c023ba205acebd032a04fc1f180091cce3af4168919b10aa02d43e6c7cd0fed481e0ca89070f8a214c1685205828a480e2b6815ca403141423e51ff923a209a8fbc14523ee3ba48fec57302b947e640e891f108547de8f78ebd028a09fc1458ecb1d6e3bb43aa81430d42156c0ae85310a6615b477386f90d6624143e1881b108247dc74491f904ca0bac17991fb838e3a6a8fcc297053205f41088ed8a3ef050c0ca829b07c6002413351f5897247ce282847a90ef243443b51f1841607028f7d1ed1dbe05140ae828504f20a1c29985510ae6399c75b8eed1d963ba4050846b02861a843aa86b7120a1f0c420826905d60bcc1768e9b1db2082c0e151ed828a15e40ae51eb921a204a8f4c55f0042056a8f3c5e7038d47667758edd8bc60712302c4fd096e146a300c6010a661812761c141005a07d40b647ff925e1ffa750c5870b810e2e2ba838a9d2f0b2c1678ad69d0f10f42cf91769ca71bd47294e61805616040b64e5797c6168c64e4c3b9892311c3588c3a9ca719343a78de897532ea473f8e9103d63a5a5d4cba91d0e07947404ba983e6078c754488991123b1437a8ec291131bec37c8efc8ffb1ff44448e6103f23a82444c20503f6394a3fece971cae07f476e47d7a3b22d045d485a1174d1f5648b89190faa1f5c44487fd0782121c07951e588be11ec23c86a906fa1c1c1e191e3922e47864808888a3bf3a2475681e31d35477625f84550a35476e03a91d49dcb476c0fb8eeb075e3b928edce9b075e3a628ecd1d9169a167c5a551d98b4616945e445cb8d1617262e585310b91475e0c881851cf147560858128a3a708848e751d1879e0f1c24f51cf8bc618d28e6c5e50389400e80181f503da4142801d00303ce3fd28e5c31723931d2c3a4854e87c716040b743dd87c612341ee51c786ee11d42ba8392a38b17842ef84eca387043400c51c1898e040a8dfc8c70b63249445545af8b62148c2d751bd924a231a8ddc3e707f1227e3eb889ea3730e6c21451b78e8e1e1a8dac7410ee546ce2f181c8a3630b7c188c4c9020504160e081c5021e17942f384ec81fb041424880fc861f0c44275830ea35f17442fa51ad8afe174c30851ab845a060a8d4c5690b81469e29d85310bfd4696089812aa34712d41668700a343190c31e9140a33f2e846c7813316094676085812aa337399c0758ebca3333bac774863f1d59465e0a081fb05de06da8cac13d02ad) (q (ReplayFast.packedGroup 6 0x484e0a58211056a05f20ddc5cd016a39dc09e81bb03720bbc0f08ed9056a1752905c4fd08f547ee05a8e770412082c7448ed9030e21528d7c5010a3d465e2b78ded8a0e1dba430c0b51cee074409e8ded036a3bac030821b1cb511a62948170865f022c72d809f824a0cba017c0b51cee00bc774809f063f0774765409f816a39dc234802f1dd202d473b827d1dda158c04f82eb027a056c409890d10c20c7a6f8c5d10376242603088e98116396a1c9d1ff101d00be04f802f021e0e4a017c09f005e02d473b813d061a1d041828ecb1d363b6413d827d03a2399c77680210ac6056c407891d104e37b477586710c011ade10681c48727052c1c985dd038a027c2ee8303005e02d473b813d03c20824107820d1d123bac72d8583005a1adc2ff85510ae2159c76f8ee7004a062c0ac816d0feb241c40746b78d0e46da2fac35d0422096a234c02104f6399a1d9c13d02b50e4e74d809f005e3b2c18a835d0116396c1c986010a0e09ec08d4393816a39dc0e8867104ae3bac0fe8c508643062c74440b7816a39dc0ee80b6813f052c05a8e771d96027c05cc1d103ba3a6c05bc2d11dd1027e05a8e7704fa3bb42b1827b1cce0084765802f029604f40ad880f123a206c41380b9013e09dc14b82ab055a3b6474480b71d36071c0e083b30bc608347758e5b0b060c760168170816f07cc17781b7036a14a40038170813f02d473b813d0ac600840ad881511e61fd40a5809f016e005c233846b1dbe0c8418e8e9a8643071c2998392863b11ac76f80b51cee04f42b1802102b6204c486886111d211a42b585711dce3ba43aa91af06420c7432682ef241511a62358edf08ce005c1c9431d8c7217d205cc02f04f6399c765827d1dda11a4376826f016a39dc09e85630042056c409890d11d220544798909063a3b9c37a8eef06c60ba4072869f0a9214d43fa80b90d6e119c23583931dbd21ee1cf8018817302d473b80210d6202e2234c69f0a8614d405a8e77027a158c010815b102a23cc48486b30e9a1d443aa8eef1dd21a1c2fd431d8d3e14f429a80b51cee158c18e85c30dda1c7435987511ddd0c7605a8e770ac618dc33b86831dd63ba43aa85f4805f052c05a8e77027a37bc756802f030a06747448ee7055a16340c0800f0086010418e827704f609f429a85430d4a399c77691fb093e00842b1815b0e42205c2e388c3074e474443d8edf070f0dcc2358386863b3ab405a8e77005e061474482ad02960674773858d030200f472d801302fa078409e82eb04e609ec13e8e671d963bb40108563063a075c74d815b037e204c2a7890d0ace218491c8ee8863b04f40e58061036a20ac486881302b500be756802f1d9611a4409890d10c20c723ecc06124690c7605a8e7703ae0c720f5c82b121a204c0aa402f805e0ab40a581eb0fb214f40be47d982960ab413b800f02f517560a5853b0a86060c23ac00f04ed07ae756802f055a07ac0a58def232e37c40078043008200f413b8e5b0a6a150c3528ecb23f6127c234880f123a209c23a8e9b0fb21c8491885d4a32f3ab401782ad03d6052c29d85910b1a47ec7758ee70c8a1754765447580c211d26f8c02f055a052c0c04ded8ba6465a3eccee71d5a00bc15681eb016a39dc1108eeb0c8a3b2c0eb85d588d2156e408919b049111d605a8e7703ae04f40dc92350ba60bbc9098eea83d707840a581eb0306003c01e82771cb6150c0f3923283d7078429d859103923bac0f48e9a805f3ab40a58e89005e07848ef81ef03d63bac76c85e306060722017cead005e24744078ecb08d302d473b81d705f209f477642fb8ade02d473b802500423b7c733837708ea0e4a17cc13d0ac60552017ce891d5a0b1c12e814b016a39dc09e881b104e09ec13e8e671d963bb401081d702a6204c48688e9247a486c74d923b05f60bbc17c8ed90fb200bc3a88eef0efa3bac2c185d3244900be05a8e77027a00840a9881511e624242b18df11bda156c0dc85290a5a17540b5816d0d661adc01786db08d20a9426b884b124a22f22adc0b51cee158c09e800702da14ac2c086b71dce159c2ad47d9816a39dc2b18ead03ae3ba43aa91af247e19543ec521b816a39dc09e8ead1d96075c0108153102624344748563038e178c2ee921b247f3ba477591990beb173c2fa523d816a39dc09e8ead03ae399c010815310262434430831ca477209c40d81b7036a14a4003816c863b0bac18e523985d60c7e7658755063d47ee05a8e77039647ea91bc813121a218418e5235827a072c0da523383923a6a918c6370b8548be25c849ea45b1c5c75e522b8cd61712396c04303011c96392848f0e5948a641d88df921a237a913c115003148960a0881b104e05b4911c0070371482e9058ed8a4433bac1178e5aa43f24bc487521d8ba63baa90dc7551dd1486610f803d038a14ec0c1521585d60c747655209822a0c4a482c1e110aa00b476c890502d947be2838772921704fc0f0816b02da0a8c0168ed90446396a482c583044a3baa472c74d0c0521560f0813f053a05ac0b48583005a3bac1138e5a90831f04127455b88ce11ac9078ede816b05140ae855b016a3ab42b98ee903b63b2a3f8c7f10f872474420455b9d960a8477680b51d5a051490b8ee90eaa156c777876d0caa05742b6869d1985156e1508eed23de3af42ad86a10f85) (ReplayFast.packedGroup 6 0x6ec77480b51cee07ac75e8ecb039200841448e6683d7001476c81e1005e3adc05a8e77027a47ec0d08e9b05fa074c0f5887282b304f40ac4249903e2434478860e8393001476c802f1d6e02d473b813d036a074474d820d0412396c744802d0546062c1f187f502b106ee17d80051db207840178eb7016a39dc09e8ecb05da06d40e88e9b041a082472d8e89005a0a8c0b8832f103d06d60178eb7016a39dc0028ed905da078409e815b101e247440d8827036e1f4c74d8e89041a0a8c18e8e5a813f05c400381bc800b02d473b809f1d3600140e88eca813f027c05a8e770416087475681851d11001604f80b51cee04f4002890d105606ec75681851d1208ac1148888800b027c0178eb7016a39dc09e881311a606d40e4821104323a2477581870ba6160c75e80051dda0be41248ee8800b04f4350800502b50be605a8e77027a17520e4c1b5108a204c04f80b51cee04f47568199030a3af4744822b04523bac72d8815106221bc47581c91dd248fc17c8eed0bab0a248f48e6685f31d5476541c9805e3adc05a8e77027a0be477686a102b6000c0e442f9816a39dc09e824985f6056a0dac845005e3adc05a8e77027a149c0da8e670142072613482f31d9506d605a8e770ac63bb42b291c71dbd027e05a8e77027a027c7448211043a08ac1148ead1d363bac72d81cb102a20ac486881302a502de09e8813103e055c0008168813f3b2c04f8e9b016a39dc0e8809f1d3602d473b815305f2203c72d891d045e47dc7754005800a14ba04fc02f1d6e02d473b820b044a3ab477585831216206c48e880f03ca054a017c0b51cee04f40178ebd013e3ab40cc8249016e203c48e881b036a3a240e485d51db21a7c74d8223120a396a34fc5d51db207240da8e89049202dc407891d005e3af405a8e77013e3ab40cc91f705f248822eac1c903c206d47448249016e203c48e8827103600bc75e80b51cee027c7568199027a0a7442a816b02d23a6c2949222839306d4124802f1d7a02d473b809f1d5a066447491df179d06d634f8249016e203c48e8827029602d473b813d036a3b6415a8bd30baa24240e48e5b1d362054775859102f92f4e0da8ed9049202dc407891d104e02d473b813d043a08ac11488891d35242601e817a8493027c75680b51cee07960eb8eca836b00bc75e809f1d5a1a7c05a8e770332052c09e81e503c206d474d822105a23ba48cc855f03b209244348154836b07940f0802f1d7a027c0da8eac83cb027c75688e91d3607940178ebd036b02d473b81cb033206d2474c69f02960702434d19b10211a7e05a8e77013e3ab41758ecb03ae48dc05b43058b1a48ea0dac0b71022247c41c8246817315bc30140b7805e3af405a8e77013e3ab40cc8152813f052c05b809f01723b2a04fc14b013e02dc8f88e9b1d960c140a9880f123a209c04f81b50377086490e869e836b022c0da8ee9060a02dc0a9880f123a209c04f814b016a39dc09e8e5b00c20be474482b50376205477585910ce2060c00782770a6a17fa0dac30502a6203c48e8827013e17440da869f816a39dc09e81e1042e06e40308e5a836b23a42e88305016e054c407891d104e027c0a580b51cee04f403082f903723a240fe82b524363bac77385910306003c34f40b7860a027c05a8e77027a0bac1818e9b1d9607440a9880f123a209c05b8df11dd102de04f83031d3602d473b8ecb03a20bac1828153101e2474413813d016e24240da4305813e00bc75e80b51cee061c0d08e8924363b9a05bc09f060a0c0c74d808b1cb607f405b85d71dd502de0fe8eeb0ce218042ff877d232d027e0a580b51cee02dc04f81e11d9607740e88ee91d36217e2ee81c4813f027c05b82eb1db200bc75e814b016a39dc76581dd03a23ba474d85dd038a08248fd8e89103e0a74197c90d10d20cba3e9c1e10412218474d40b7813e09ac04f82eb016e3b2c91b8152816f0bac0178ebd029602d473b818703423a24773858d02fa082474d80b7104e247442f92148d4b131424f44758dbe127a05bc02f1d7a052c05a8e77027a061c0d08e891dce16341c9817d1cb6078403081b4813f318c76c802f1d7a052c05a8e77027a02dc0c381a10fa63a247738e9b0726396c0fc80611d9602e41778aaf036a0b24414891f10ce027a15bc14b0d4a0adc23a8180816f3b640a580b71d363b2c05c82ef17a502de0a59225016e3b2a631ced902963b2c05c8c631d3648943e9c02f1d7a052c05a8e77030e1f4c7444c63829602e40178ebd016a39dc09e8def05de2f4c0c381a11d123b9c2c683931cb607e403081b51052247c4338c63052e027a631cbd30296318c0c082cb001e010c0208c7f04ee1324352849ea47700f40c1522582a6203c48e881b244902e605a80b91ced48e634185670b1a170a919c6df0e5148960178ebd029647ec0e0521b82960ad42c6821102f947de2e9921a91133bac72d88158ba607f403081b88d3f00bc05a814b04ee1a8c3be82951dde222434f4393842616348ec4153816a39dc09e815285f300b40fa813d05f205b4291852902aa0e4c91242f9827a206c40e891d123e203c41481550a4a48920a9c15505f2054c2af8eed05f63ba2359c03b093d1a7e053814b016a39dc13b869f0d463bb4765856305f21d4440a91f70d65489603081f50371486e0fb85832449))) (q (ReplayFast.packedGroup 6 0x14cc2e2484d922a213236ec6e10dba153a8dec0c10031466e28391998e821dba8cbc62508453bb61a3878509d604aa775c34723393af63a287430a9d3ade23192069d13159c2e24e6783fa42ea6f8c74706a21e2a6f7c07d0849318e22f847a97a7159c2fe447788be11da5e7c8cf1199242e283876a9213031423d49058bae19ac0da48f186b223be313878891d70e7c24f42f98b720be2474c5870ace48aa469c0ad018a2f7422e84a308e122b631686310a9d222635e86cb0a9d207e40f86bb17bd21ce35e86cb108d207e40f8b3917aa1e8c1a382e306d1207e40f8bd490cf141c3b8486184d60c4a42ac783108f186430f854e908b1324080433f867e210e06f812a90271324409483180ae470a416c4c904c920ae06e91da9053140408d4827898a16fc395481f931a263c0998a971037132417388138186201e08087d981a2035400c45278982149a15fc26b057d1f4e061811a8f77031408d472d837e153a05dc0bb00311aee280869f89821e8428e460f8a0214722eac39b07c1165649289228a5b22b43ad8915124d149e28087bb0a3914961e1846991560f8e492888487132454456432f8e8e1b7c3d1833b0f09086e260821a863f161c3c142fba37a248a17cc6df0b66153c3a282998c321e0a132c0d70201098e35d86c50a9d09364678806843713fc3d6851c841b2334467891883d7035c37582be83cb1b7c36684bb0e4d055e0128156839312e42828478838f088476e41bb809e06de40d891d0fb505c62ca8593093d056e3a380b78dd61e12005c5550dea16a2002c1470b2a1cb2001c0b51cee002c75681e502e2002c75680051db207840178eb7016a39dc09e81c71d7a000c72d80b71d1208b410f8eeb1d36174c0db8829123e20e4123824d033a18dc32491991dce072477740b785460614123883b121a06ec05b400380163ab40028ed903c200bc75b80b51cee04f40018e890546061401682470f8205a2001c1c71d7a056c77781eb121a000a0f5c1c71d7a056c777817100163ab40f080b51cee20ac41d87d9048e093474d819d0c6e088477391990393163438e81538ace170a001c17100163ab40178eb7016a39dc09e8813108a054c0ce8ee70b1a000c38e85690b8619fc17c8ee8838f002c75681e1016a39dc0cc824710d2054a0adc17100163ab40f0802f1d6e02d473b813d03923bac1108e9b00c248d44158829121a247c40988451072071c001ceed0ac61a840ad800304d1072609e8649049a20ec41b890d123a204c42288ed0392056c00182690a5a14ac30741c98a46149430741c780163ab40f080b51cee091c1268185033a18dc3248e891dce3bac2c887170ad2170a0dac5670bfd05c60028ed9005e0bec75b409f8292071a005c0051db200bc75b82fb005e3adc0da8eed0d4202d473b8563000a3b640f0813d1bde05c474d809f1d12051c10a821303d63bac72d8061037a20ac4868813108a234c1328269052e0a64001800b1d7a056c29781d30afa15fc77481811dce48e402180410e1e1c8424f409f82e23a6c0178eb7036a3bb435080b51cee001476c81e1027a0a8c132884711e6208441681c91cb6086c77585d30b06027a0e4c061005a11a40de4171805e3adc0da8eed0d4202d473b80051db2078409e820d0412083c72d8e891dd60a8c016858304ca47e40b841b5816a39dc13181b50aa2157c2ac8ee91dce1a0c0e4831d8bba17fa0e4c263036a001476c802f1d6e02d473b8e9b05fa072472d82131d120c74151882b121a06ea18ec0051db200bc75b82fd03c20c720ddc527027a06ea0e4c0051db200bc75b8e9b05fa0c7c05a8e7704c606d42ac8ee70abe3ba40f0813d00ca018411d81bd247220ac4148717121a247c75e881f10ce072218fc263036a148c0028ed903c200bc75b80b51cee04f4107821504363a6c7448e5b05fa0a8c016806102e20e240de4263800a3b640f0802f1d6e02d473b813d0a5207ac74482a304c63bac107821b1d36396c17e802d02e2207448f8829063b218476542638b9a174c74d814904c60bac0e3426383c202d473b813d03d63a24294802f1d6e001476c82a30ba63a6c1068e5b005a05c440e891f108614b413241eb8412085490e8e9a836b001476c81e1005e3adc05a8e77027a06d40f582a305323a2475e8209042a084c74d8eeb1cb60bf42bf80611dce06f438b882b24722434774881303a60be20f5c57d000a3b640f0802f1d6e02d473b813d03d63bac107821504363a6c7448e5b05fa160401680611dce06f42b486771056243440f8169030e48b42e141eb8a56001476c81e1005e3adc05a8e77027a160c744820904263a6c72d82fd00c206f4415890d0377211413241b583763ba40f581b51dd507ae0028ed903c200bc75b80b51cee04f4107821504363a6c7448e5b03d60a8c016882b0f8e05c20dac1bb1dd2001476c81e1005e3adc05a8e77036a247c4088829108607ac74d826305f70bb47654263816a39dc18f802f1d6e001476c82091d120a8c05a8e77027a098c001815a83d704f417e81d310e507260028ed903c200bc75b829923f63a6c17e8330836b06ec77481e111de06d4777863b0c1d06d640e81c91dce1c44346856903763ba40028ed903c200bc75b80b51cee04f42e1858d1d120a8c0b88001005a396c1068e9b03a606d476541c9903a) (q (ReplayFast.packedGroup 6 0x11a41dd52dd88a614821c5cc851912323c4038c8d0b4226f464185c906fe46241c5916aa5b7115c02e80ff09360f82491c4ad0f22248a96cc2cb0db61c0296bc2bd0eb5248e491875aa5ab0b5c5ee52d38d921c9a968c5a50e091cfe39f873d0a9d4b3e26f92cd89d61dca946c915110d480e364928ca3b74b041dd500589fe48ea713c0d300ba03fa705c73b06b24a5a2c7c4ff0f62147220cc76b0e46159c9014305900e31946288161191a090c12d89bb190611042d18e27060a127c2c78419000a18d48ed9006860b13947148e0b060a04a2713ce27200a001424f52cb8c4a1e0c3c384990dd60d6c03f91fa9bdf0e6c2258deea593090c62852c785964b1636d870480eb32344dd8807025604a41ab83590efa01d403e8c6518a2096c0bd8c87048618340b0900a921312f448440b786ae02da961c62500fa1e0c24c91faa583225c44152bf8876321295ec45d08dd4aee10c825aa573175c92e52b78b42169464d52b586fe45c2959c397078120d64808835040d47f68fe828ea56319a4957c913122a23f2946c2e525194ab60a2828ea5571e5c954c6df0e4d4a363d5928ca54f10fc642415d82ba0a3a3e5c00d11861f2a0f5c34b03d54a863a092a092131b4c48452a384ae4a8a952c05d2547115c04e52a1869e4a5a94fc39b232d4a7624d80fe9163233c458529b8986147244bc92f112d217e0a4885e975301245d45299898a326294bc7990c4e1e1a47fc90111fd4a56248849d0e4d07ae13581eaa5271b443b952918f2e4a3e36f8784a51b1db494687269213117c2818908a51b17e42fb86dca51719ac391528982c20aa293bc901106907ae16b81ea92471c0415ec2bd124549564188700a4a7140c3b952518c4e1efa8fcc295055a0a4a5f2c45f0a0a032492842bd924a244215dc2bb093a0af25f1c7a706d12f868fc86fc97bf1bac5ec4bdd818a035c25e810097b31e749224bd789ba137c1894bd588ba1ac42384b398da611ea0adc34b02b52a5e261898f81ae0b5c90548d384d60b5c148484389be210a40fc05d2381201e40f8be324ee2ce44698807152e04cc25a8bdf23ba2f5c4c784b717ba11749298be509f21ac45ea8925115611b41bf8bd897ab207c5f192771672201c54b813317be234c8ee8bd717aa4a1c5f0859f131e12dc5ee925317ca1ac492a84b51222221437e8707090a03c41e087a9085a147a943c7bd247549e61bf838d22e1263e93b8b39100e2a5c0998bdf11a649e45ea498d812e03fa418c5b11221201e5ea880705b6234c4c6898f018620c408d528580ae0062941c7b3250309641b7527d8dd60d043c248d3a4ee2ce4286881f17c613bc28085050a0e2f7c5ee8be517b212b4099845d0f221ac454b88d3098e2f5c1bf843b08da46fc28a48d3a4ee2ce42808bdf17aa201c0998a9705b6035c40f8be30a0a2f742838be50d621e442568bd909de1434080810311a601744558bd7124a10ec4638514a4eb042c8fac0df06ae04aa5edc10b025220ac04880bb01fd2f4622f91f485ff0a9417f884b10b3249442c4807900e2f7c280925317ca49545ea881f17c62f4436d927d152e12d48ee8bd717b6139493a91a31222249445587a90a3a12dc5ec8bdd09f649fe22e837f08d949d6280925317ca207c5f186a90d6249d45ee84b708f52f6e4038bdf0a0249f454b91dd17ae494c5f2925517aa207c5f18bd10db6046c93a8bd9234613ec4888925111e1ea428f851d085a113c25b8bdb17ba0dfc8dd527d900e2f7c2808bd5243f130c93c48b3a43e0a92424c92f1091201e93b8b3902662a5c0618bd5131a263c93f9277167204cc54b881f17c612b45e880cf0a1a1b6c26d850517ba117493e892f116612241ca8bd5131a263c06182e1100e03f42638089012e2f5c212839717b549f640f8be324a62f942828bdd0d6211745ec84f5095a49545e886db131a263c48788a90e0249f423682c706fe201c2638bd6a4ff49a408d527da4a62f9427a927511a549ee28092798f52147293bcbd51dd6036406e898d131e006293ad25317ca207c5f186b101922f723ddc5050f7549ce316925ca4e3141c087919924df0a2408d525397aa141c3ce873b0ede1dc42b7925317be147c91b848f0f0619bc936c5d70bfd494e5ea879d0e76494c59c813324d62a5a90fd21f109149ae06182e1247e025407e526985c220c641880fca4cf030c932c10f2491498e05f8018a4c30e5c92fc92f1166122292ec6e50dd2153a92ac78d103e2f8c92a8bdf0a02147c92e8be50f1e11645f0525da4aa2f7c3c6925b8a021474247851f08b21cec92cc7830ede1dc42eb92578ade17fa92ac78d17aa207c5f187910f2a2f945f0873b24a62ce40998a9704b248fa929ceeb068e12743c251f388be47ca928c4bd08f5493e25f8518a49b02b408d524b81864926283811a913b240444e52478a0248ea922c73b0f09490e36985030edd490617080fca47f0b841b7523d8b3e462a91dc4590a3d48de3da922ca34b0d448d252358f3648b627f851ca45712c4912c59f0e0909d68e48274a4470cd41b2433f82160cfa910c0c301f9487625584410a291cb623184ec84eb0d24189831504ea1cb290dc057017548562648727093a482e0618100a40f130430751fb88a210a28fcc485078147de24e91e9867246928efc45f241520264388808a3b7) (ReplayFast.packedGroup 6 0x22ae28091dd0a3a147c641848f096e10b422780490f0632246438c850c0e0dfc285839707ce103496083c2910f0e2c421c78d240d0e2e237838a8dc3140425f84530a3511be28084590f4a147a1c5c6bb0716323c4038c8d0b4214044de851d23ba12dc64185c9191249e4642438b8d76323c4038c8d0b4214048ee85c9071612dc28b850123ba320c9768c89190626f4642837f071a45921c5cab1100e14048ee8c8300921aec2e48c8f191a168425a82cf25da321491a8c910c0217b4719838b222a462414491e480eb2ac44038c8b108611bc0998b5700ea1b84289927518ca0b2440388ab1906012441589bb18ca221c24891d500f631440bd8161202e024474148878f1a26ec4de86df25c11b8603a8ab1191604cc5ab8807119a20ac55888070f3e1b844138c830092221a370c82b100e26ec24e86e30dc24754632818100f6407c0b08c5080eb322c646903f1562322c0998b57100e01d4466c2c9264501d6558880700ea320c02488cc910f017c7624075910e201c03a88cd991604cc5ab930719163234953810b0e9a321430085ed22223b0404d8091215a04b4121835918a101d6645813316ae323495384af0a1232142798515118e233449288cf111e240c03a8797192101d66458047190a13cc2628c8d254e042c40389bb0e9a17b43008e3124ea01d424d93110b3216f4908874d191a321430085ed0cd2063c80d511f8e8a1d0c30f82f911121c921a9c10b01be0d4c098503f8f1a1e4c9848c9091571e3426285bf0dbe1caa23dc4bb08f5221e64684c5100e26ec4de86df0e4e1cac2b485b711123af43c18785257618b496490ae88f7141422f80c908f521ce88d846b221911be4218c8b1562201c4dd89bd223e3244980846f0f1a1e4c64686df0266144c5ab810b11e220ac93a8c5102f631940b088730e2e16cc2dc8ebd0f0619ac33a9025207a1d5481f48738dbe1c8c43982890ff7137408d446f9916210c55889bb137a04cc5ab930f191211bc64192bf100e2ac4163911f192213d44de89bb261e32249938c8d009212bc28485151192245444387fb265a22ac3cf85990e2e0f0c1e09185090e11ac079532d88a2321c642839706fe0ef2993c049095e142422085a3243a232448a888726334c2c1e1446f99162ac40998b572602447c4dd89bd263216fc22b846f11564ca4642931f264d4ca6415808926430064777c0d923a922ae980911f192213d455884af0a12145446389250f3e3bbc4dd89bd11561374439c6df0e4621cc3c148ab88ba042c99086a901121c8c24e91d488df11745588c9109ea12bc284804701d24c7c1ee8c8706fa11bc4558925118e14542188c84a6332ac46459301223e3234953931926524cb46468c91190a18042f6809723014cb66468c91190a18042f68efaa653322c0998b571056042c4dd89bd265e01d298ccc8b095e142464884f502662d5c64692a70a2a231c492888f1056042c4dd89bd008e03a498c9263191a324464286010bda3dd298ccc8b192213d498c5325887e17b48c05311a63e321c1ef837d2622321298fc39b08960f8298ccc8d0e3a01d424d83e107be10b4225837d190a321c988c5ed07ce0fda23dc6cd08f54c065588807098a320c02492bf098a320c25d8c890e3e124424784af0a1226ec4de813316ae042c094806500fa321c980839709ba1e0c642860706fe104c96083bca613141c3649318a22716fc391434d80f6044c1a6812c9087322c558884305d204cc93a8b569c671ac4644845f263d210e4038ab1191e0b3c6458e330922210c641804902662d5c8ce882b00be201c4dd835706b231940bd8c5102c23a0a421c8071562323c1678c8b0972322422e8843223e32443c8932d02664c945ab932908ae444a421c4b91912323c6458ab1100e1e3488f884319214c06085882b24c6046a719c8071562323c64589bb137a4c24719878d26023244421931119114cbe06c8018908713d416784af0a1211743588133264a2d5c9948515119a233c48c87010db631941ab8842a603322c88fd301156138ce4038c8f059e12bc2849301192213d43c88e351c6632342d09117265a4c7c89087070ad2244c2e189150a76161c46485fd223e145431e911ca65b323c4038c8d0b42445c6488c890d624484995c5690dae14f42e14e33900e0b3c3c88e33137626f40998b57021620ac22b911326524c949868c88a653136c6f78c85264f10c464353258d6204cc5ab810b0f2213d42579321124a244438086db264749d4632532191564934238531f8a0a1aa4064847aa63b0334154431f8dd20c7a367c6cf0d7e211a98dc161202d4c6639d876ea62f1cec28393158eea4c143b853138d82211a984cc8b2612322455889bb137a4c460998b57261f042c415930d8a0a46f408d4b398a0a117c0648b38a6132ac44038c83191e1694167930909e2117425787910d621c1c4888925115611b4985c37f19094c265589307a6023242982c5f724b94c0e2c485c68eeb17e43688774a60326ec4de813316ae4bfe08592fd90564bee9319248a5f3127408052f78736127a97ac10101fa127402387290b320f0a979c1971ef94bc61e4849ea5df24ac44ac8cf11294bb621e8c84a5d722c449552e9872e46ec1de83e387c6223a973c56d0b894b960b0902ea5c71b7c17292e18e4e1cac35e82f8a5bf)))) (q (q (ReplayFast.packedGroup 6 0x322c27884a30876145446385b108da1aa4486830500ea13243d5873b0dbe1e0c945890a84cf00f413352cda59a4922628c07505ae201c6328be18b4a4b1a486c30526c2320c6458c8909e2128c6488c8508760dfc28a88c70b6211b403a89bb137a1ac4647890189920b9420c46638b4a201a20cc6df12010c169aa8c8b19124d846418c8d060a323c20c84f10f2a474c464928d0b3e110425180750cc603f220cc4f10f2a474c46488c109460b1c20c93768cc7011c98c441985ae01d2182cc8b17c21e34486936119120c140568c8d0f1a320c22084f10946141c39d86df0f06181c03a84c9191a320c4dd89bd100e10642d186a926b611c462888af048623fc33185eb0ee10c1639d86df0f062f7c03a84c9191626ec4de82df26f2034c1ac8304a6f30b7c39d86df0f062f7c264850725220d6c9ad841897c32434645936117c2320a9acc7970e764c2e36f878297c301d46468c8909e2474c46385b10992128c642837f08da1aa49ac490d99164d846418c8d0882322427884a300ea32443c991d3119223044868c8f0b3e1ac493c8be10e0e02b402382c701f924366468c8b191213c49b08c8319221e4c8e988c9251a231c2d8844109464c2c03a92bd08da02b435482e512194dde90886db18c94dd61bf916697c34a344608be0a6e7136408d5371893a040a9b7c89d11954db61ed83e126d715ac907536981864d4a9b3c3df26cb166437e5363892a13b29b0c075098e26ec4de805d26aa4d7e07f935d81aa0e2a5edc0d317b54d6e318862d04c54d663cb873b0dbe242c391878326af159c9365355818601d29a9c2e501f914961bf84f70a4a4af29a8d25508e14d3e0648478a5d74bac3ab534d911e10029a5c8c9251a0f0a9a4c49d02554d1e1fe84d30ead4d1637583570f154d0e087874126754d061a8933f8e8e1e12980c10f0e8e4c0299ec89d100923ae01d88eaa6771dc43b784ed0ade176c2ff53398bd61002373c4990e5509be373826f0d4d247625b891ca66f0c342765335878609b6234846c81b7036c13651c5a4ba1e0a210d1c508420faa962c2cd25894cce1cd8424a66315d4907532d872e103a5f0c6b10b3e2f82993c56f0bf91ede26087b70a414c8e28091dc922b038448a51bfa37e11b2988c37f257a0fdc983c893115d4c063c1841709d94bd695e85b125db231c28a52db90564b6a96fc4f706fe4b7c95e52e3896e48d2206c40d0cc2227c48152e181921b5a1f1c3bb07c60fda96dc08d26414b2e24891d49247248c1ef52c98b321ca2136c26d01554b0e28292c188f2318c95fc575071d1f563ea8704a57720c423652a789fe1e6c28f529f89824a5e280851a90d346544348250a523043c08d527989e21e443588515237e11c2912c0d90155487623e83ab05290bde17b88b4a4331cec3c352118f2a48928f3c7cb117100be01780b5051d0e661cc88b8a3af1e6c8eb51ab8ad60e3a772d1ab0df93b764608edd1dca0df4354847ca3cb178c04f51d98f221ac480251d78dd649128d5c48507753b962cf87950e0d3b7694688c10b3e1e541dd84850e09398639d87828d9f1b3c3c1492f87ce1032492c26b0575248e24c8728923f15ac1c840398072127a48ec4fd0a31245606d801892270fdc20688971119243626492f492031e7c97048f789924b8a479c4f5124523b696192ca8fab12cc3ea410582920412471c4c725b50be63cf82f891af112494f41578aca055a46ac1491dc923460a49218919f052476e48c3831e475a438c1971cc105a609f816884cf051c8d541438286099a134c14304d105b609f816c82d704fc0b541b9828206e20dec14103790e161b9838482ab04f40aa440f8a16103a238c45d08e111b622e846c8a2b142428a41278a1a049a20ac50b0829104e2858412881b142c20644118a16104242ec87110b922de46788b690ff233c43f488b919e222a3efc90d0fbd21d648f88748fe7247c3f94811923e2042031c90100c5224e48088928913245424448c1922a244a440c9251101223e492888e916b24bc45a4857925e215a437c86f11ed22fe43788e2914f21bc453487d90de21f21ccc8c30731229646188a4901b230c40647ed91861fb23f1c8c30fc521ae479886a9177247445d48bd923a23b2432c91d10c91fa648e87e88a5f235429748bb91a214ba45cc8d70a5d135e45f84d6916f230426b48b59176135a440c8bd09ad122645b848890ff22e424447e7916a12221ccc88107311f3e43f839880c71f9c031400d8f9e00320b7c13f02dd474e284921ca39b042c8d1c0d30255401636d91a29c4f1ec4802482d898e389a2c9c73b252d0b7e16f882c8393117c0e442b78b260ada40ac14110291ade0a486b6a367051c8ec41c78292071a8d8c59123a546160a491cca07f05248d9439186ee0e42353c4630d4d02ae23280aa8303051c0c04183828e060a0e0c149038105fe0a3817e82fb051c0be417b828e05ea23ec45f08f911e622f847887d70dec1f5438d86ee0e321c7c377071d0e961bc83a4838705240e141c58292071273bc0b51ced09de0a582769d6f035c8d84bdf8e764a42558c34117bd22ae3728eb685a305241684393828e0e4a443c14923cd0e2e00c80bb01a203fa03ac07507161e349238ab1110e323c25a838b0f1a201c646878f0b42324439d88aa9c671404466c4bf0a39) (q (ReplayFast.packedGroup 6 0x3ea40e890549caf201c95b8e571981526e2128634a9330a54a4bc0a704ed525609287d6a927022c04c8424a8f312b421f9478a92309641b5548f831606447d0548d8cd6054aa45c79d29131cec433548785e631f2a42c13312ad520e5528133169552068278fa303a242c2a3fd47f29023f440ed8fc0a903075c0ec9126a8ff3e8c86181dd216151f6a3e947f148210fc51b547f888210ec528547d94de28f421b8a58a8f726144c394798f2a4f1aa3bd3a70b8551d64f9879513ed51ce107903ea8e30904827546fa78a1c12a36c161203d51ae0cb8f7884cf1644133546989fa12dc28e46cf8d9e1dc2a33c7870f121ba475e546589e61452a31c34728715186279843f0a29517e279843b0a29517629f85450c69516e2998634a8b30c6ca2bc1af20e951562828476a8a71894228869aa8a3137426f8314a89f176c1f5544d89720f82a25c1c50bc6177434c54498a761702a23c7a7068e0daaa22c8c10e09510e74880e91ea51b3e39d88f70d9d4c368e1930ca8835094a1d812ea87f49743c4543d80ee0062a1dc0dd003150e64159425003150de75e92738f0a49cc3c354358892189434d5433a65202728ddc07b207d24b61bf839709e224b48dd8891111e4a3446383bb0dea14529ddc50727761dbaa18c33902260c4aa17c113025950b6248849b07bd50ae1d1942980f21092a13caf3087e2baaa12c11101b204aa3f3c7e7070948960889224a8471c0415e875ea843141ca0fc10b023550762d5941b809e50663f188e0a82f1d1c8fb878488230f9c208532f81ba4cbaa0ac07b0259504e227851ea823129c2588b0aa81b1ea4a06540f868601ec097540da6921474a05c48f09223bb29bed37d0e094d2626f84dd068e4d24a04c3470f09501e3038782a4c3142c93054058c4e1a52a01c7350bda1d7296ec4bf25b950062a185fea7ff04349fec3eb09d94fee03593a1a742049a641c4f706fe320a9fcc8b712554fde36d93bea7eb070404f82270e8a1e2a9f9c5f30eb94fc65c98af7026635629f7c1cb03b2075c83a53ed83a2074c85c53eb8146038a9f0c4ad27c14fa603f809ca7cf13dc1f392df0c9a4c429f2c90f0e054f8e0998adea7c3129c25a8b24a7bf13dc23853dd89e211c29edd3db27b212b425a84b116194f6e25184a9094a2c329eccb29095e376a9ebc13317914f565b28133157d4e9e2b493a6a7a705040e58156a7a307440eb905aa79f13dc9a853cd86fe4af29e5c4f909f637029e4cbcf0a294f1e38093c5841a14529e1c6b126a14f06226851e979b04cc5e653bf894e1ac427c9350a77b0dfc9a653bb89d6046a3fdc4eb0ff500363e8803100190b4e1698838a7730e6c22483e0a76f043c9aa53b58da21db29d9c6b10e014ec626285bf07b1447e36f8785223e1e229d7c2e30e494eb62529310a75721f400653a98d921c929d3c5670ed94e9639d86df274749b43c153a1a67a104a9cfc76d0d061c9242ac8f710a92f669c585070f3a1cec3b8856f021e0cec8db831517b2175c0a4849524ba4e761bd84eca73715dc36b539986764e5e31391b6a72b0dfc89653938e561e143c486cb2723161c75e538f82e600629c6cebd0f0532263ca8c88857f12442478335057d2186087874110c14ae69c5873b0f3a141c3b8856f17b24ae43c3538b8f3a4e2639d8deca70f175c2a753858f464aa215dc2bb051e214c1875381821e4dfe13593558e8e0c4a648c2cf0b421c1a647c1bf062932363c78cbe99131e4c66243b387661f9e43e8818860b1e343074075860a1f9c3c68075190f130c3074bdb8c5e18ac2a74b578ae20e3a3f3c0750fce03143f3830500ea13f4261847918c626f62ba838f09fa47721d2c3a5093d1f9e03a83050986183c3f38075060a26ee26192348fcf01d43f38b57060a130c4dd89bd0a022f6c28d47e7a6aa1f9a642c9210ead1f9e3f38c90990711b49838400925b13dc8dd930708d91f9e6448c85060a1f9c25387a1191d1f9e03a83050986140428d84f7125a321c223844d190632341bf87e7090a4dfc64786b10b3e31d62368c6590621bf23f3c075060a130c280851b125a321c2268c8d0bda2a5c63280cf0a1a13dc22e937f2702323c26986b10db61d5c2ca87e6925b0f9c28684f708ba01d418284c30a0224b428d842d27020e5c6418453191a17b408d810f18ea0ff439a88b511194e0e39a88b4a7030c1403a8a9718ca033c26185010a3610b428684f708ba4dfc64787a50db6323492f85ed111a0ff29bfc7a106094df643f8918925b041c08d485d90ba24b248dc80912350c169be830500ea4b0e06284bd25854df603a805d060a01d425e80c5137626f49af537b8e8e1e2a9bcc49907c14dde1cd8422a6c323049468ee4a60b089c8e752f5808e03f2645c05d01f923de2fc93048cc70f9c45a43058cc60c149b08c8b25ea23da98bc48f093a03fa97ac78d1906322427884a3137626f4642843b06fe1cec9bb846d1152225c97a93170f054dde28386a90edd4c662ba839091ef198c3c68305191601d44dd89bd19221e4447b8c8ea5eb181c3128c8725170e5c4974663a6aa198a628c4f1094610ec1bf92f4921701e400c408181020062331d3611906322c64484f1094601d4642843b06fe145446488c1251a242c6478c5101fa011c33183c2921b141c966490b99124d846418c8506fe) (ReplayFast.packedGroup 6 0x491cab7853f0a6e004c16a8345030655ac14f859b0da6019c4cc89ab132e267c4ce93db12591c0e27994788b3b115cab8459b9d0251d44618f8303363a2a204c37706f2131c1ef437188c20de438c8709093d03cea428a6e80d31a0404b8e812939019e4a9958112fa032c28686d314c611743648a71096a1aa44e6850706f6005c1bc8013149e13dc941836b058e0b54143926f24e20c944d189f30302041c2758a092a721b6c3b885eb0e06200c448812700ca01a4337866b084a527452c806707ce1fe41fe840924bd01a603282352ac62792033c065134613dc4a980cb0a1a117425a893106e20dec1bc859b0b3a3a04023956b01e6109405780b114b20f9c033806909ae1f2c39b873911711c0e36d88c1109a1c0c15482a503160644a4782f31f115606a10828906dd55fe2758dec860f0c1c276557daaa60daaabdc7410ee155e6283837b08c255de087874109d955d6aba8431087628e2abaca47086a28daa55c4bd295555ce39d837b08c2141c08584ec9127224c465557186ee0de402e84c707b555b62289196a72b10bc9ca54c1898e53028cbc37b06f2465aab5c01308ae017aa3ace811d5e3ea40c49006a7630ddc1bc93b0a6131e342a78a3d28ea1e4cab5956d261228c2ab6c54f2ada55be364938aaadb4ae41a38987026649ac4ac556b94fa28d436f956b092213244ae81331dda262aab5c2e30dbe118400b83790026127cab482e306d20d04a5480e301860a7c1465569868e0da2ab3c13312b95596099896ea963554c18b54758a9e51d451452ab8d92132417292aaa8eb153ca3a8a3d14e20b8c3c6801706d252a6197834104ed51d62a78a3d14e20cbc2a78a3d14e251d41a2854f141228f453882e313ca070c4e681af29521b240ae54a98c6e29d42fe831b0bde41d2a3ac2e30f1a0da2801c24120ad28f63c6837b06f21e543c78a2914ea4ae41a38345067625f40e189e5147a558ca5494750c1a2964215842301260dba51ec79514521e3c53a92b9068a004c55881830c6e1bb43c6837b06f2181ca2e947500ca10942258a4f0b8228f4801835d2961400e95c834513ca1cec1bb900306fe490c53154758f2a28a43c78a7525720cec504834712fa042431b8ab128ea033c1a289e5064a1e34093880524ee55941b794a98f2a1e3c53a8a2925720d1c4be8637156251d4067833b1412042419281271006213436d834513ca1bb416382a902c252a2ab2c23d040e05844d1556386f60de4032806b08562962ab0ca1706fe2882aafc79f26155326a6485fb0bb21e0a819d0c7206606149028fd2aabb128c28a52eb89f24bac238475f89fa11e23acc34f267d133e3ac84cf0ebd556e2f78664a4f312b493c55598bc65352aabc78d06dd555625a86db019a4b14166890f10920a9aaa9c85f066e0b42aa8c5690e22171aaa7c571241d5536311861d0a9d552ea8e896eaa93305c60886b11831551e6c89545974604cc5835543967e304caa0c133153554fe0cf80f1153521c60a58149062d04fe09f8870aa7b14ec0e2553b850a046aa9cc149013e151400c55378a660a7aa9ad52b02b154ce15795318b1a05f2a97c6a104d154b6258892caa571f8c40b55298b8a549e29d85feaa4b00dca91c5910301548633f8152aa3f0cf41b2551d8266251a0bbc53f02ee0062a8dc58d030154665cd837f1729205640791ff1029545e2c685d1806e06020dcc5d1037154562c8817caa2700f40bd5511850e0dbaa87c03702fd543601b817aaa1716340bf55099692541e0358c30aa0b00a40274a9996762fac0998a98a5a70b8c9695503874e116a3fac7f529f10bde17a82f6aa0312ac6b254f3805653caa7fc59102fd53f632294fb8afe16aaa7cc02d040653caa7bc0f1009553d616b8102a9e7160c0b654d780c2535aa78c637299153be1798c06a9db304c6078431181953ae0b694e98b56539e45f8824a4170b8490554e58b2246caa71c5a104860b2c85554e189921caa9f5c4c50992017a07ac0f527d5537e10f81c4a9bb072ca6dc01d23295366021803d08491ade2ee86b6a9af174c0f4824b05a606e23e0c02d0f81535611381c48f8316040f6824b0f8205b243ec04f10fa1f92a69c34328294b4e3d792d2a9a304cc57f54cf9496292400c54cd84a60d9215cc49d0f061e142c8822b0572060a6ddcda71b3e10d46dd4d99887e3662a65c433086e36726ccc439088236626d3c4310876369aa64c5d70bf5531e211809108554c963c99324a98b12ec28186c708ed530e31083a108450f461e8891e9247131449154c180ba238c07f85bb093652fe90783da9907129464154bd8ace15bc39140a5814a0062a5dc4ab297313d428a54b78db61694381535f818a141425e847918c615d41c7805d26bd52d62b583d1071d52ce2d0859f183d4ae63ce873b2572219aa58ca6f14e227cc4d189e5295f168416581612031528610781c4a573528495c85450a6e1e7439d878706d652b633885fea957031423c54a993561e544d154a7a94e3eec7c181931cf1529ea538187033e3a2aa53cebf03124062a52c8ff1195528e281920ea943527c2a385390f3a1cec28385ff0ee1527e3ce9490a8d715c42ba876c925b10ec4964e819d0206740c881a91cd53a06a3581a303163a02a35d46b1cdd527695b90731f8e072c85b52b7a56e07340eb8f94a56f))) (q (ReplayFast.packedGroup 6 0x4e2c39d87710d5215bc802890f12222464424925f0b622f3c2ff82a9054a11b4a3285cd02ce0594130838108620e62b04c3452571581e1cf936cac0749fc2838ab12c0625544ab8b2d15c612b436d80cf17b22bcc08483290f3a4e2c39d92b90ee21aa42b7834515a25814380890f12321ffc5e7812728ca0194035842d164246e43608bdaac0b0b2c55256039562032c0998d250db60b345ec8d5506524e2c95c86a9068a4014678890f10920aa4b00c161188157fe8e192faabfb12e459c55fb835e0c02afcc05907c149fe93f8a91178a2e9c25a84f30876145446488c115622e0c80295f78d524e2a95dc3b5080149fe558927f096a04cc6d68d250f3a4e2c39d92430d52376480284f706fe4aea93fcb2d161e13cc256843b0a2a231c2d8879d27161cec92186a924fe2c9aafac047015a14929a6c43d0b3e4d3424292deab8b1ac4ae255f38c1a1042958d2b10e093dbe8bf8f6f08d6459a492c3491249475e1aa91d6ab5756ac5e585f116cd49163cd9244abe30af43ab55ef82920062af6cfab27b2415a871d10120ce0bcc87155eba132452c0e88feaabd30c6ca014f0b9e663c2c0e88f1aa0bb417483f90ed05e6449a82ed5e920ea0bb482e55e985fa0bbc87455e7a0ce1be484c55e586f2118424f53ff88ca4ffaaf1c4f323a545961c6809922c9570e25395c2aa4f054c2b39526abc30854108878aa6bb12449ae55df80ee05cca3c55dd84e25762819d1652a2e40caaedc5330a76171aaecc0d10155575e8598fa503ba432a97cc48f25f157560bb8180aba70234ac155d181aa0112ae7c409098e01741c585390a82483c2e1942cab9b095c22893e8a2e30dfc2d29170ab97052c0a382c0ab9342cc85e95c788d63d6a94ec48d253951e61cf804488130174a3c8408a4a30d3c3ac925126f543d639d86270f321e0a30bd08f21ea0bcc89f452f821a052c13b8549238509b622e84f71101015625884fb06fe1ac413683ba80a7185c297400180a6000402a54f581ae53d237fc6ff08fe1c1a292c43d0b3e1492ae2c4f7094e167c1bf95c3a5761c1a9c1c1092705230e25388c2ab830a5414686a304ed56fe4b38969003156f606a805b01fd56ee08787d2ab73130c28080970a3556de06291f2a6734ce448655ad887a56b2adac4fb095a145446395b38b2a223c35893daab63141408795af8192046a999c44b2665048e28683e7072e0eec441889724be048c20755ad89ee0dfc95ec4b52456167c48889170b62478495e80e90785568e21983e70bda167cad1524da49a4efaad5c5ed0be62d8aad4c4fb06fe4952ad3c059073e0f741ef844b09164ff29a6c4f724560dfc9a6891090c30d2443055a58d525672ad1c4b109f61ac41bf936111220fdaacec5012b395686227959f091a146aacfc07f0c6610a28f1cc630ebe1aa41be870723c60eeaacec4b70192318a9e6c4f72799028e06e80a3003153762d0859f153952de16594b68f8306443e0540389f6500a648c4b51921484625592108a4b129429252df894a4b7a0bbc14702ed36ee6cc8dbaa99710e4a6548d98ad223626d3c43f1b4d505e0cd94dca7db0d44a0b53d983964fb29bfd3e127b14b161a5937e8f9f12d4962437586ea1f3aacdc50128255576278955ca91b161ca4642b980820ae207ac03501e952862f194a0a82312d4a0842bf85aa0afa9c0c34b2701055e09e8156a3e305248f8475f896e1d7aaccc4c3246d565e13988aaab2b10a41d18018ab27474c22088cb11fe19a2ac8c7a706cd1b9637486e51d7a211c3c3522f88be48ba92ac6b124aa11b2210c42109d9244e1f38912ab1f0a5414686a30dad5636069928502054d3e1bb8505269d562e51a8791146111d62308379099211d2a0ac10b2829562608594d2ab0f24e4ac2c13312c5560e215845aab031ebcab7c6c90ed9558e39d9562aad7422c86781cd2271558e94187390a0e55463ce8770a95752aca67c79d24d552ae1bb8e8b0a9214fc29b80c301fa322c04a829f06de0a54aa889990dad295612c87b906dd294652889d914aa17c453d54858b424622a3cc53f0a6e171c2ce85c2a7934f24495452d894613e435887910a5a11c2a3ac06712c54f6e27d9346a6ab12eca2a4a5194a217b42f989d094a329442f789c2a59b043c19d9354a47b0b841b242df81860b7a8b7c6b123253a2e28294aa94d7167c3d4918e9347149c49680670f52268a531c377148b12dc27e934e94770ddc1bc853f0a6e12fc22a85c307b1268e1bb85490a7e14dca348e330dae17044cf89a314fa29ac52a8a450b3e0dfc8b585f113b1268e00b80131346294ca678a370f1e167c358918e934717b44d18a631476290c358878f2325298e2f6837f14d21e3c91e49a386ee45d48b5878f1486168c4d5499f8a6e14fc2e085490dae0ddc53b8a51148229ec533837f0d6245bc2d289a693330b9c36f87a329c1265e88790cd031a40ea498c377295524b629b854500ce17f2461c6b125d522e617384c927091fe628380c90da64b32033c79d00cd1f2e8bb90cd0c7e45e2033d26b0e76019c28387710e73151429b85fe8e3313ac3b840678e76141c3b7871904b20dac923853f06760d14ab680670026047404380172a7204cc49c894b129a250c49d843100d606bc78c4719a716141c38c86810e6f1cec3b8471988a2115c12c836b2506) (q (ReplayFast.packedGroup 6 0x4cc5a94a798c4a1cec98a878292d317cc1fe49678f4e259c4b48a651709299e3d3893d127e2b94532c50727161cec3ba882d8d8221543b841658f66466a06ec16501ba29046c680c3239a13cc41683571a1e12b428a88c91182042c9258d952b6e587a416c43b105a35a2520c0d31dd503760b2810b01ba2c0c93a8d0f0db60b344158a6702ca03746c68a411ad210ec5168a2b02161bb492480750f7e365430085f325b64602520c16501ba3634581810b14ca343c36d82cd148220ac533c0ad145a28ac06492fb1b0e4efc6ca4a41821649246ca8a671482361a533c2cd0db612b408591d912322f3ca3284311afe493426d8dee94cb49d40b24a3f886235fa06ec33f01ba28fc5968d251b5a12d41668a65015a0cfc69286db0192584c6ec8de509ee57dc9a84a65867e349436d810b28423794ad48dd91483141408d4a3f948228fc0648a64948328fc085811b0a0a299251fc33f0216299c0568c51161e345c51f8a41059a1b6c9df92fd1b65299e233845d095a13cc284833f2842299c36d8da70876397c1bf85150d6223144648b3514f629e446082cd019a1c1492f838d075a4b6c9948ede9b4f28fc520946294cf119c25684f32b561ac469640dd81ba255e5368a6f28c503764ab8da712ae03743548bd114cb2994533946292af037435886a912ae02fc9c58a7b14f2296a051c0a32339255e06e86b1284229ec53c946281bb0cfc06e89571ba14aee03e91d49ba3042c08d8da7819202fc5328a6714b720ac00c4957895a136c2828b271a46401448c8bcf28ca10c46f78dd081bb12b427980dd284202b423885b11222231ca3284312842042c05f8a5b200a25544ab92fc81bb12b4279833f0216037459a8d2d059a1b6c8029351123202b45e79465023610c426d8def1bad037625684f301ba02b45ea92790b6210c448880bf14b640144aa895728c5296e19f89f513ee347c03e943b23a90376256810b0236136c06e9465086237bc52e8a5b28c5037619f88c91dd6230406e80d91b4e27d44fb80189b4f40144aa8957003105960b28d8d1b4e4aecb0d86a92c4605946c68da72c3a365495d9338ac472f946c353399ad2588c35484ad09e610ec28a88c7111e0dfc62880ad2671588e25684f31cbe24246c3562180ca10aab0fd2d9182958760b28da72b6e363495d961aab6f1ac4adb84bd1b0d586e25684f31ad2397c9618d86ab6f1aa435895b71b0d4aee6d38165145a28ac9af80c30dda49fa6d3c16517bb36345cf813316052f06279843b25752e46afe954f07b92606247933e82cb059427d8b911b4e2f14256961b13022e0c16d8bdd17821ac472f8ba7131f131c4c7561b895a24645e7946508762e9cb0cc05d2c2f030c9204981895a26144c0935f17821ac496c8b4aac2b0fb445a561186820b6ca2b80fcab57348c72f8d169b4f030c17080fd1b4e0d04a2bc09506c9369e286960f1b4e29bc5368d251aaa042439a935f1bb2129c358942912224b6462054298b2a16c427d84a70d6211b41f8826c9b4f583c06182e101fa13ec3a686ed095a52ac645809501122dc404b860106de0d9408d83450efa136c0e084271b4e145446488c1237e31bc72b92c7100d46fe2f9956a9cbf10ec1bf91bf0a292eee1a283649723397c5488bbb1706059416a874d27022e445a58b630c0256ac167831b22012eee5e28a9102ca0b3436d84b5130a260427d874d0dda2eec5c8873528522f04064930d16c61804ad5831b1ed21d74074892716963b3c46092c700b21f5aa14c7350d6223cc18d8b629777033416686db0a1212d44c28981021e1d1c19d95b106262f04138845d23b24efc4878919015a497c5e79291072a519426d842d08620064a148bba9cbf515c59681651cbe0b540b38cf1270235541958c41059e584272fcb2d02ca349416696151cbe3552b0ac3292c21584e05680c9277e3762b08c74d0c0232ec2f9831b2c1b44048a6835f224d397e16686db019612d45368a6f09f61d340878747067656c41898dd904ba09c435895a926a240146d680e9121e21243008cbb054a00642f9832d024a016467880771cbd58162f99192a8af515c0b2813305aa059c568874d0c022af42f9834127022bcc195831b224d318eb068c6287e30fc43ab545782662b8c36d813302ca515c05680c9164e58149df5457826605943a68601157a17ccb088b272b622bcc194831b224e0d1456881c128ad58460b28133157a17cc3a686012b6a10b421d8431161e2c841cd8abd2b3e2b44b088af303825162b08d2910676136ca2888cf26ed583625c921ca21f13ec2f9934682cb05946f28bcb09e612b4b068b35221e0b6c06b8bdd1bbe207c6d9843b18a20dfc28a80ad119203f49468047189216941e1510f9a5a29e453d86ed01860b84b0580fd189236cc2e48097059610ec2d2910eac1f0cec0878747062a030c17092f906ca52849bd560d82663792934c50512ff0eac23e416582ca2ac4934897eac1701742639603ab7a0e2aae7d28501f949fe263805d2b7a573c07f526980ce141c06195bb24960b8407e8b71821a030c02b92850a5e260e0a2828c92ff26144c080c324d2492a0b2cab102c90e6614a92171219059e19e94cc82cb580c93f8a91178a2f645c88b83059a033436d84f30a1212d44c1897f074e141cafe8bc108ba58245b883270f3a) (ReplayFast.packedGroup 6 0x1144213497f8f4e0ceca4845858a0a09a65e8897e80c715bc36b4053854a0aa4134858500a500360678325024a0c4c18a825d035a0a9c0318585001920b65c2882d12a625445328b30905b20b46ac8a09140e29963d98a6497730b3436d88c1109a401415286a904ba0a42416cbb9068a1e9c084832904b20704884910f19ea278c4f285070eea1fec4169590a21f1e9c16680cf0db6058415488511092093448781270f9e401403585a50d524e2c53a8a731baa36c42ddc6250b7544266228beb100e141c3ba81af053e369e83d905b03ae3e6a5c2cb8515e20ca408487a71b4e2aea7afc2cb1545369e39a84fb063650ec8958921068a215cafd8ace9a3b0e8c2154b85970a31ec3d38bb9068a334414b8259180e08fc0b08f5f201a03a40bd80371d652ee63d3949097172f441c7847c970b1e9ca4883450e6a042419482cd019e143436d825903822de418d8c5b100e0584154884b109250a44878cb30f9e40142d286a917a232625bccf6b217e41ec0748ed501123cdc0f38c5b0be6072c8a692171f9d29fe2828bd108fa09741d582928d9f141c3d986cf2715250601880dd12822e0453f833504d62f5c9484a7f951e0b5453f4b6b8a0a13b253fca7f059e2d224a0c03112822b8459ecb7d01b92bb6314807f084d250601880dd12822bb45be8d291a2a4a0c3fd9591058e56ac3548bf91a422bbe2d284f706fe570a576cb7d09f612d42868d1504b231b499c82c726522fe468085a50092042439a943b124224ac493888b11821c142428483078258541df4acd8d62320a4a0c03101ba25045be89f313e234a43d985070eea115c3fd959124921dc436091c30bee01642a785b51721250601880dd04b2250454ac2d527c52a2618d81af20c1250627d850d18da4ca468081090e6a50ec18d892b0f4e250472188b694ff0d043d386eb27c644243c4910528e619c4835911d05de075463d494187ca0f9c46b8d1c8107020c00c48e586760daa018c8e50db612b427980dd0062250453f8a890876145446388c9111e16544608acd25062a54540910f0d521ac4546850524392b3616392d0950714d413b4a7f895a13cc3d3825906d60cec1a281c116d610ec28a88c71192165446087cf200a16943548b3d100e4e2ca1d8b4e928304cc06786db095a1e9c12c836b06de0c9419d8345058e070453f89410d521c04487891910922f3c154946508762b1c0b08a9c94ff12b42798a7f28ca10ec5748ab3158e0c6c4584a7f8db6231446388c91092165446082a50e02097435486b1052649a41ba48558a0a11f2018c8e501ba00c442a825915021e9c1b5833b068a29fc5428a8303822e122ddc8d7286a139c1f485bb238925d619d91b690ab2b3422b8259095a1e9c1b5832515de51942188aed0a0e1dd43fd959124921dc436084e911ae25d44bb885495db2bb45de4aef819a0b3436d88c51192212446082a50f9e401412e85990d520a4c90b869c959b115c12c84ad09e61d349948acd0d521ac45e88b8d16be50ec4958bcf28ca10c45768bb8959b1d3425684f3200a244448c8595179e51942188acd15db1e9c31288d71b4e50d2566cb8b28762d721c1c271003100c6099825907064ca401886a912831e9c9c5836b15822bdc1a28aa903822e1456940318706096409980cf074e1b6c25684f30a121e9c1b7836b058e0c941a28701121e244448c88490b622f3c15282a928ca10c401887f32bfa2aa40b08ad28fe72a840b08acc870704cc067932904b21e9c1b7836b058e0c941a283830d521ac45e88aef15722a84566831b16f10e0e1d386db095a13cc2848701121e244448c88490b6216545e782a505525194218803106ea141425c934f023613a44a0943b15d90dd6577943b157100c622e93df08da497c05083830062161405987f306e956463d993baa5a34b4453f4b6b97122dac5ac8b41170b06bc11f905a96f308fc85f48b1835e41ea1f6c3ed116211b249ec39d0b2d23ae3d3815a8d9f1cec36748e5927a03744728505095a23ac948811b09d656ac5be84f316f22d4c5ba93c917094f8e1a0959091d72394282845f09722f440e495fd269e1aa436a86c304b24a4422b811b021a4f8c4754dd1a8760c6c0d78dd091d712b42798b8516a62dd4adf88eb287524f606e88e50a0a12b4948811b09d624f409995ab16fa2b662798ad915aa2ab457293c988764f24a1d55ab8f66490aa1dc73514f524f6282929104b22f44afe84570d5204cc5be893c95db24dca1d8ab692832504576943ba61a01e4999493d89724d3c22f84ad09e62b5449e8ae5155a1cd49868a7b11d701641cf8927013a0f8446088eb0b321b6437e5421821a036a9f1c2d506821e9c8f6828d0296211c372878891cb4f8c4728b7d16fd23969f188e516fa12b42798b791cbe1ac44b353e3a8422df49f1542191ca4fcc16a84ad09e604cc53390d315b14fce12c93398f4e0dba994d29125fb13743d3833b0f0e51448e6c627119d434e3588e5e9dbf1e9c19d836891cb2df44724dd9abce42426e8c85d06012df616a8add86822f8a53dc31b27e5239653d843108ae096456e813316fa1e9c4b394350c4a239446b4da78b761a641f4860295bb2b743d394350c4a235c53388e58b761a641f488e494f7115c12c8a7a961f17ccada4a7b8f4e44fc1b590d3068a512c84781cd155a))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c56f49899a462624637499f964e2af44c4c5f31185254622783ea87ff26244a883ff0bda14043a686ed0c021ea446685c91b9d0ffe4a8850107fe26243a686ed1e86046c27582d50f52147c28e88cd133e123424784910b921e143c1835d068a54540868c85028a470c04b808d00893d7e3d4927c9e8725442808b2b1c5702643d4851e9b9f147c466918b1eea537407480971df536a63d4836a9a2b14cc2a186d6990b0dac1a289a5aa2a025c046859b008a269400c4bc3894e12d45934bbd81d603c47344b2b8f520dba4a8c4fb13120ffc08e81650bda2544595874d0c022f0c7ba91930d622c946598c3901d209145de4bc393121d3430084fb07fe04740b285ed12a22cac16393e10a1a0d8c1af82d517861ac45928cb31872348406585a1048a1b6c9588e2b21864df42168433065a0e546e7959f19d92f0e7b990dd22c204947a380891df203a455d824515452cae9f0874d0dda1aa458f932b05aa0a1c13e8b2b1eea45348c58fed0b422a8c40380e903ae2ef677d809521bd2cae163836306be4edc54286db135a1cd463d8c070b42091486a4b1f967a018a4a8c11d02ca17b41ff89890e9a1bb43008951223a3dd40758b250d62464c551932b0b42462a4a8c74d07fe1bb44a8929106765144a6681c50a66150c14f86d7052925463a689890c0204740b285ed07fe2c7c14a8b2b013202541b0920523da0f744a84b1f8dda1d343008b2b013202541b0932b12a24cc41ee4951a966254458f914096570d945958345151a2c7c55d8acf048242e25d5c7a928d1246e25a80cb0e02246c0934b9389f61004977875684d31414143826896ff1bac3c44b7d8e6a1fcc6424b73910e13b4591c745013d2b865918f5f15c12db62b7857108f92cf629a85430bf52c8e16682cf17f12a567b280e91d810ffe1ff89bdab3a26f452243ff93121d3430085052522047437681650bda0ffc7ba914d163e03a454a8efa963f2aec45ac31b15e10ffe08e81650bda26243a686010a0a4a4445a82c705aa0d8c1af8a8507fe2aec5788aa30652091486143ff8db617b427d84b512a22f440e486a906fa40144d6891109a6223c1ff4a859a0231b45fc831b048a42e24a8c6ed0b9252cc7b8915f01d2049477880891e8522d63a68989023a05942f68505023613a40838601252213ec2868c630daa1b0c542895312a22aec578930d2bd20c6c39a89211c7a22d41f38b1f17b601e468e4a858e9a17b4282811b09d218049488a85059a0b3c59181c916560d94a66808b038247b44038beb1e164ccca834b2b86820d146808c6d038251646654b238e9a18042f686ed150a0b3c166838f08f2123459180990b923a1c60f4b238e9a18041b283410efa0d1468a8c6d2ba6070421e91be952b025404b90df230219748c594b503921722546c2cd150b3d940748ec1012a025c1b290ad22221df432591189313047431b89678062256e28092868fe714349c14487894e12c46d443efab964a12018c0dd0062059424383ef0fe625fc0648b3d015a2f0c6288bab08ae2e4c4c5898904b20a5c3d385bb06de52445de827b068a10c430b8b4f16e623540b0904091d70e7c1f047f396fa259a296c35d22090fbe1f7897f015a14b4542873501922a3446185f3150114b636d80ad059a4efc06684f304b203245c687a706d60c941a28b6d168e0584154884b0b2a14b2367c5dd03850fbe4bf83ee8a5b50ec5af43ef8192142405682590f4e2a541b78b7516fe0a2413d87350d6214b41f782f521f1121e0568a8f096a121c36d82cd0fe62f1c4be897b27161b3c35493cf177d1fce16686db015a4efc0648bbe890f2e042438ab1178d121e5c088eb015a2e3c39a80c9177e230c2f98b6082cb0374018848702ca1fcc09984ad019e1b6c0648259015a1e9ca48836f064a0d14163828927162aa44ae895b16562b4c0b08c5105522c4c42885bb179e2c8c884c43128c91fce4bf87f295ab1e9c2dd47f3815a032412c813309e6033c36d87a729220dbc1928345058e4efc3f982a9109620b62ca837482cb121c01880dd105a2b5459887b30a0e442408781650e821dc414194b10625442606780ad15e20ca408485070f6625444a986cf27164ae453c834527c22c943548b1f159e4f7c03588a90ffe049a59ed10925052b5606e897f01ba121c018882d04b21e9ca48836f064a0d14144938b188a356467a8109221d20b6416897f015a2bc439a80c9164a230c2f98aba905b25fc4164a678f4e4e62416c6db015a0b349df80cf0192354c194882d05521e9ca488c39068a0584676482d89f620b44254487806203742438133167a299c099897f0a1a02b456a81090e6a0fbc0648ade87df12b427983eea43b01e404e49adabe21c021f7c45d24f22f5446183ef0712135a4a0c14917e226b49c744878a1a03744a08ae10f4e23ac1a086eb15622bc447787890f0a2cc40848acf0c0e189439784fb06562c7c72483e700d622044008899024e121c20a4941806203744bf8940a38b1ecc9389282928325043d38259152a0dbc694910985124e2a532c2d52505250625a80c9015a096454a8d011a421cd435892eb0be631b2416c595287632ca018c0dd006220b4547897f12fa25ec4a08a65178d2de6989878292831e9c5c7825929222d841a2831b03822de2416c941006203744bf882c970b) (q (ReplayFast.packedGroup 6 0x17245428e8713120b2c60f4401a9564a1215dc50d02121cd4a1440318062100415d89a50a0238aa4d2c9a50c6e140456792370f6a123c9c5873b0da24e8c3b84acfa64618dc37685c9071a1ea41b58acf187e30942d090d904860d146724c3f8b3e4ad2567c6ed0c6e172461f85a1068a43641218cee8a4b03ac0788524934b269456785010f6a377604c851e9bab0e348854db18cde1e0a4d2cb2b0a021bb494393230b922b3c91b87b5091a123c248851f2b360dac558938b0e760d14143926f0f060434a2e89a499db51ac1c84acf8dda140494393230b92377c6248db3071a1ea48b842f78f6a0dba15dc031023a059415d82f716624ae41ae8ced2c122b3a676caa30b4218dc37682430f3a1cec86c8617863e51da17bc2bb05ee0d741b1811d02ca00c495c8cec85ef00c415d82f7177a04740b28c4514e629d408786370c2e0cec3a383130c0232fc13c827128fe17c41228125003201dc7914bbd821e141c932827b1779185e6228cf50b420cec3a3831305aa097469481612aa90bde30b96090196100415d82c7023a0594018850d1bba31146ac845d09ee1684084834505aa34a436d83290f9e56b448789171b621ffc42488ff024e0aa4152806502be08e430386331baa0f9c21982f70cce4494891818f07aa3b1a30bc11d02ca18dc3768f650a0e185c6688c070f3a4e2c39d95510b42090c2b790d9063e170a30bc2bb023a05947b28f7125720d7c0848507058e18dc3768ab127161cec354827d2aa20a1c368926f1a42549c36785ff021a14ec2a285d702fa1e0c00c849d09321b6448d8065008a025c02c8617296610f4a4e8c98a00714cc29d85c29ee30c9495c4f65857604740b28031188a356467a8243065618dc3008cbf0be2437c1af90c29b9f17c433442bb8576373c5588ae09b9f0aec5ec8dcf04a60aec283811d02ca18dc376879d15621cec71a91052aa24cec3678a8d2a4e0434835911704ee1684a7790e49e8707048314dcf85761e741b74d5388964fa2642c1af0be2400a15dc031023a05945988c850d520aea6a1d499051d0aee31b8d4304a6180465f8c4519ea17c4167911d06c2441c195832d1ab20aec6944d4395e20d9469482cd068a33d431b8601197e17c412090ac990b10040188b31023a059431b86ed0c0232fc62285f10b420b3c88d932b2229100620086a92b3a32143fc84010d52032415ec5050579348629c85470bfd33b631b82530c0232fc67a85f122c60cb41958d2902b63562642d5b1190a00c45398a7508021aa4282930d001e032413482d5052611f45e882770a6a0e3a642c4010d52318e28280c918c510065d5840098df0e8c24f4c3982f605f4020817097ef04942074bd5a2962f5486e475f81921d7a5eac1d71fd50f361e6838e9787045c276475f896e477c95f875e880303242004bbd8e820c5c189955306be1dc25c5c39f245d2a3629a94009063075c7f644cda20242b40eb8fbc88031414948811d02ca18dc0188831058e0b542008b311ab234a462284b501961b6c19492d9121e212415481610c0232fc67a85f1048a094c1a290c288031b4c9c543fb87f613342004831823a0594282803110622cc45c58cbf0be22a5404a8af106de2a346944a95977a2a525c5c50510622db631b860092cf1e7439b48318da6318a1ffd2430a0a1d9415ecb6d171500c61ff883112ce0af4280803113031ea419d89810a392c9663782cf059a2fda018cf430d6200c42f686370dda4c8c2e487a9229a462c2cf8d430636325a15ec96710621ac435483ff006217b431b874d057a2f0c300904105762c7c88e8d2104a60d84676832d220d2c7e19d8364857b20c44b386b127c20ffc01885ed0c6e13ec6a98c39178616846e78b1f05aa348465992c7057a50ea58fd101063632ca578c34106c90f2e1e591aa858b05cc162483187fe259c4188af10a0200c431b8c8495e3140401885ed0c6e1d343768b1f26560a243d488cd06d244748c594dd0682167c2d082cd17e9267e2538bd49063259c1ff80310bda02b427d899f1ee22c9439a88311eca464c1af8af0a0830cec578c27b276d20c69f08d5315e2301c5ea883119212c964618757164a30e449388c119213dce39a88c29ee3267c4b393e107fe00c42f680ad09f63d9488d8ae117864e045ea88c30b621cd44888af11922301a7b2c3ff1e8700c431b8dcf8e9a18026d5c10f0e8e0c525e1cb25059e30e24cfc96707fe00c42f686370e9a1bb458f932b1a2a0a0c1448bc306820cec1a28ae1133e070c8714bc387fe00c42f686ed0e9a259c31b8b1f26560a241418d15276e267c04f905c933f2bc460385a1059e44524c4d0ad2232192c888496781920ffa3eac5710bb617ea018c0ad0e9a047437680310a0203244c482c712ce2f0c4cf86b118760b545938d230db61ea428f88cd085a1f546d5499f823a00c44cf89670a02321637687a9119a17248c7874d0c02581472b47d58b4a01243ea49898192267c08e8031015a1d344b386010f520da41a0833b131232143588cb5164e17cc166911c990b1d34300912123260b342f98abc85770cd4911826b0575259e08e8966933f047401880ad0e9a1bb40648d1505060a243d4836906820d1419d895b163e070c6428989059a2bcc39a899e9313262439a8d02990b447488290e520d617cca434c6f9542) (ReplayFast.packedGroup 6 0x48d4763848f280e10325dcc8f90f36566a442c6eb06aa22125c9c46d115e16c48f089111dc92e2e3a3831516f3179c1f548fba51a0eea44fc501113d23e62c98b0709f614049918af908de2c0c2f688f9158a568457e95a315fe225447d95b115cd23ee39a95a50ead22561f3843d125622541fe48f98b264c8c57c846f160610f42cf8b070bda13ec03a82410cd223e447d889720822bf42278605277a2bfa53fc4950f0529ee2988634944f0d3c9cb487b86f221ea2c9d3230b2526964478595268d215e1be83fa8f9f0b345f94593944e164c9c0810f0ebe140408d8075015a1f3c1668d0b0a4a34123e7c4b512521f3c6b68d651a0a13ec4d247cf8be212d4280859f087a4d346c58d0b09f61b6c3e792b1122209044478cd910ae0ff2513c59327021d7c25a846f1ad2361c68786db059a56a44948d9494471cec6bf8a19143a02ba2c9c59312531e6c92d48fd8dd60d543c548b78dd60d5447748858f4a23ba2c9c593096a14049918d6d137a362c27b837f08de365421e85250b3e4af424283bb110a4a3444788fd00ea17c433483f704820f9c67095a11b05227e3d293c091172f6c3c148618dd61e0a2c9c9bd0b261404991846f00ea03c407584b50be6218446187351a76149469848618be634dc6b28d87024210f42cf892b1252222c47f92b30cd235ec12095a119b1164e4de8501264611bc2c946af889e50aa2c9c6af096a01d409089271182164c6b28d690d62324460545938d5e048449488ff124e2304490831b0be613ec2c986b11b0e10f42cf922b0cd2120c12087f319b2215e1f395a11af5164e2f984cf0dfe56842cf85928fa324543758b8a8e671cd42f68b928d5f34dc69d95c51a61133e27d9423099e120c49388c10e0e1abc1f38b7d1a76167c69846af9afe167c6b146ab83963f3a2c9cd3b19ba04241958dd089a7159c2e043ff8d5229fa006c00d00622c02090c4fb287502be28387990ee223dc0d94053852a15bcac7400d806200341678c12801b00340298741021e00c42838a29144a12d493295b1015a361497d84f7015e218468686db26a21aa48da954f25420d3c06e83152b5a06fc6b385ff0ace569a057c0312b62361427b8a251452043c97d9265015a1d0428380cb096a336c9c08d0d0db60cb49a886a9236a466c42f8799062e037412e95ad054a359c428884900b2227c48790410e0a35f42cc844b1721014e09084b5001a02bc28380311452289406586ed0e76014c68686db070203741ff80ad0192361427b93510d521dcc1748a8d292e47f21ffcd0d0db6289451486ed249213a40868075003217c403b83ff1b0a134c44882e917710ffe1ff87f889a713dcad68d67266635f41f3843307f90e0639d8799262a43d2029c73b06aa418c375805301ba1e2c30386331afa0f9c2198ec71ec904860188121023a0d6c66d84b5001a02bc69c80750dda06bc1748f42824300c466d84b5001a02bc69c81091452289406586eb036603747b88d7d00ea289451486eb0366037439d8cdb1a72141c25a81af0382048412085f1070202b406480bf1b0a006427b80790746134c354876f0efa10a4215842d08960f949888d6689a713dc25a84710b6224446488c128703508492484e9003201e41d1842b29261df482d41b38e76141c3cc877516f237b2090c6eb0e761e143cc80dd04b651c2057c0311a72141c5148a25064a377c19485930e76343406e86eb0f16181c3198d7d07ce10cc0298f650bd61dcc36886c11159014e2c980dd0b42304a006c0311b2222dc686800d006206cc69c86db09f6289c51180cb096a1434ad88d8508ba1ac49df9255015e40141c0890f1092497c03a85f3135a1cc43998052801b00c46c888b71a1a06cc69c810f09f628a451286ed064a0cb466d8747276e494418a807504e61ba40df85f30a9e154400640b18daa47ca006c747021e1b6c5138a23019612d428681212b62361422e86b1277e02bc80289ad0162243c48b84d30e621ccc424800d24bd06ce36d84fb0062289c51180cb096a042439a832900ea0c6c2f9943b2846248449386a90d621abc35587ff1092215c4608d85024e0aa418087cf019216040d98bd10fa2359c41285a51d8522de9c080311b2243e401880750062364469c8a7b10021cd408484fb019612d428686ed063617cca1d89211256215c8878127060201940d686eb06aa442c45b8e491c8e1efc3368687046d443e0188d911a7229ec4888735021213ec28686ed064a1bac88588b708ba120c6c287010e0a03243548bd11ace1694609510b87ca0f9c6be863300fe1e245c287bea1f300c469c81091bbe336c03a8dd18e6a13ec6e84a7b8e6a13ec018859514f601d2872c44b2371418e1aa8592a08310cc03595f29ee310cc0358127267a57ca7b2c661081a23f424294449d8f17c403a4e87913a22ba715c6ff255e19825c2c6251709377e69c832b19b5262648a8b8a806300c44c48501243d33be2f693da99cb05c40c04c3f8a6e14fc2e14c258a6e14fc2e04b7186f602ea4c4c031299e2622567d61705c252ac5b84a858a7215042e14989806249ac018898901860b84b0b87a72c22037404a8d2906ca0d1467a8c4504860b2ca7181612a2e3ff24c4c03105c226224d2c6db2785262601880c32c2e1e9c06e960f2c2202541b2877d0c0217b43768c8b012e))) (q (ReplayFast.packedGroup 6 0x243c216925f072a0ea4584833b07b64edc02c8382854b059cad893e10162047427d83bf054a05949c0843f0bda56d438242a589f656c49f08aff0d62397c57c938115bd059e058816716320afc0588167054a49c4058816724450a9606491f30d522c64911926882cf02c415f811d09f60efc256816702ca10fc2f685152b6a231c4478595054a0dd2416c2d515e10a960648cef23e5059e1df84ad09f6059c57f8a890d62397c57c416795ce1cd41df84ad09f603248f986a900ea3d8c2f9943b135a24844958483179e1fcc28a83e507ce10fc57e88d701b902c606580b12b621b0c90f8133149a293c6de86b12702346457486db200a02b448792911092329497e833b1b8a18049db85ef04ba09c41528019065a33a4a66807704fa04947a340b1857e1b0c0b3813301622b62250c87b2bf102c60b380c90a0a4d3c8f980b108f21aa46b9811b071e041c68c8d4d149a329436d832923860c6c48d805924b6019422b825901390ffe2188d34857f123424783ff057e48ac416810f09422b6c58c8b1715f61b6c27a86b1277e1ec4056842d2522136c26e92fd06762c6c9bd83150872178ca6a8425162912861ff82bf245620b437684cb0942047427d83bf0e0a2b7c0b2843f0bda56d256fc6b109f62b5c36d93bf0f621c0c056843101ba4a4457e84db11ad1c161df811d15fe2b7c0b286db087e145446488c10e0a1684550482d905a2c64938cb170d6249a65758adb156a1cd4479c6db063623ca416c6ed105948ae15f86ed07fe132c248848f2456043c36181331ae629345278ae9015a4a4426e833b276e4dec18a82710bc653540e3801900b251e2915c2bf07fe1b0c0998ad895d334649fb8dbc95b334646a68dbd194a1cd427c86b106364b5c80242bfa7020afc91182bf0dda0ffc416c4cb0942047427d83bf1512059421f85ed0a2a56d441688c695130efc27d8ae715fe117435882bb118e557421f843100ea037457e85f311ae0f945be42bf95120afc361921e95131b0c0b3d21f05aa059c54446c382660efa1ffc4a12b62032428284b915d22b64361811b020e2c645758ab515b61cd418d86db019e0ca447983ff05fd1b0e25084b901922ba456c85052b62123c065922b0236041c0998a4f149a35346528d190e6a0c6c36d832905fe0974361925b994a18046e285ef2c191b0e28280c9023613ac36182590f4e0dbc3c18269108e1b54149522b894212e4574921f15b3141406495b1023a13ec1df813315b21b6c7b18165087e17b438185150d52231c23e888f10ad3d8e27d807515f24f245734a89838204cc6a68ca5151233a2574c4b92b6212845748f6324472bec5758ab506820b5418d816721f60cac5644f6389720324376921f06820b545f185c91d0e515c75f80e91ec5487e0998d7295d356c427d83bf02662ba421d8515118e165490f807502422b9a574caf915d22acc1a082d5063617cc5f186012201487e2ca888f023a0b540b28c63087e33be3548ceea3fb00cc00c51df894e4eca8c7c6b100612f862588be0a2e3003458c516583fa06f208ac1152bb9458ea9b81c48d871b0c353512386fa1664ae1426585ae0992890c5012521445e05693be8b970dfc2e5899ea21f12643c1499f885e4a2a47ec8ad11f911a613592c5061e052491343c18d6213e41cb84b1221e1bfc1638101020602b4023899f08d20f02887c4f90962244448b85b123c2267c95980ad008e03fa743ce871b3e16946154e878b42167c60d489589ea1ec625693c68e67189c47e42c58dd60b12370c4570d39119e22c87a50a4100c621e87b0801b00342338909001a0efc23380312586130c0628e8b0a02146c8ef8575079a03fc06a80fd0d520df41bb842d0dc256ec93791c313fa28ac3998a3288cf0efc00689bb0062119c00683bf0a0256ec69b84c30a36362c27d93231aca11646c385ed089e35ec03a88950241172e743910e899f0dfc887446788ce00341df84c30a02146c64380310dda1e6c3d28a97099e115403a86010b960e3488b85f11bae0dfc2cf916a9baf34141658c0a899f00341df85012b762a5c64387a50f36129c22e84c30a3610b40188455089e01d46eb84cf0d62344c6b68d830db60dfc2cf8122899f17c425387b11ada34c418d84ce9baf375c6b48aef1829375e35884a708ce1174376850d1a5a36cc36d80cf089e375c61d83970b4a4df288bcd0f059630523d8c4f706fe167c3d8510f894e13dc236510b8e7602ba5c5cb8b09d9234e06188d2a1f31ffc067810906521fcc09383e52c412e4e375834b26f51ec62588b92877f1ec41df50638186242402e926519164c5c16b88af24fd3d96745837726bd3d0e932873b121a37b43cc8a8d04ee3b9690b829291db1e6447648af8e761e6487a835b0f091ec600680310f62030c02e84c714522894b0147b1806200346b38a29144a1cec3768075121202bc1c68d85182603742e4837f0b4a10f412291652191121e0b08cf4877f00340188a25145236440618c132c16030c27d8d672586121c2d28d850d620dfc23687b12b8622bc24282c723c24bd41df4ec78736112c9b64e4988ae4db26efc2d72842573a648c87b07bd31d6061960297731b44360854e8f63129c63a440d8f624f02006c031001a23e42c9840d17722bf2206d32315f2389c581843d0b3e0f9c1cb873b0f36) (q (ReplayFast.packedGroup 6 0x24ae37682e9125644143cc892692573a5caa08ae0924f2c0c0998d8c836706cc1f7c0790a1e389c1f741b380f21bac4938133145228940d98d8c924f251c4a281b31605246e00e855f02b1134e18f84d323521daa36ac73b0a0e1e6c91a851f1bda1dc4247842d0d5217ac36a878291f321bc41248f3801a30a246bc37f0245230e3548f42822b02f408a485da94a199a416d235091e4912162c18f29e5038607082c48ebb46f45e8475b8736567a383c05901c2577a380c2af0f09036e3699252818f032436982bd0ff101e603c8c1900f21d6c3838d9501b635b42cf87011a261b6c06780c71b16129c22e850d17c20b2c487937d10920e541cb83cd1b063384227959e8eb701e43838d9501b635b43808d13018e362c6c884f123a623244608be118311c1e03c87011a26031c6c584a708ba036c6b68c190db6033c2868be105961694487937d10920e541cb83cd1b063384382c07f0c5247ea06dc0db00f22c1c263805d146628d463a470180f2031c6c580db160e1c042618d790e0a36544c78d6d29ea57d4132470181b601e458380c71b1636444c78d6d09e2129c06182d701fa30646bc80470b4a10ec1bf934b0a29031e06d8079018e2c1a1e0c4dd0f09031e5198f6480f3036c2868079018e1c0457d8d710986117435884a7264635843828d750b3e0f0468380cf0db61bf4487925f072e35bc2279296878335d42cf84c301ae4a5c261842d089e0f046b747058986119a22ac397085e0ef2063c07901b61c0457d860508aa35842278d6f072e12c422c8d750b3e10b427e84b725aa031c6068d070596478a380c0790a1e003236ac6071c551b0e1a791b68d6700f40c04469886635f2200c7832b2e211a1e6c0cf065a4a221dfc5710ade11da06dc0db0266364407288f91af1059e21b839700d6059a1c1c34b08d1036e0728079077e036c1c182cd08010e0e099807901ca0efc06d810f0a020f341c1924d0db610069c08400877f04cc1df83ef00f24c8c0068d610b3e0f341c186b1096a1cd436189110e0e03ac35988c28d871cd435884f90b2a1d6c18d8074879b01e4302844f08aa10b427e84b702660efc1f784b5001a35846b7859f072e1b0c09980790c0a0efc1f780eb01e2567452280c90d661b541e686011cd11b0e06491e28d6717bc03a440191f2341a1f7c00d1ae90fb625a82cd0db64df21dfc46f00f10e0e0068d7081b723e469940b182662bea03cc3ed00f20efc05883ef149e29340619617070632946148057080202546a6831b2386036caec836502121cd468c825d064a1b6c06782cb05fd0fbe1f682e101610fb603c83a9877e35ca1bac375088210d46a843759a8210e46a340798162030c03c83750162043c94884dd10e20e0e1709617022a10021bac0790162586403c80b106ea0afc30086ed05c2585c2e48057012e0254044882d06ca0dbc567811b0efa0d1426d8427038205ec6dd8383161e55ac74385ef132e30aa1c1c5c91cae265c40340c5a84203121bad2c309ea12b437682e12c2e011c04b8089012a0d941b787a72c221df41a28601159e070408d84db084e36ec28a88c9251a0dd48df956b0bde36fa1bace57192e4acc65642bf84b20b8499c40c585ae035c07e92f907dd01e605880c52b62043c27a84ad0dda14340619291022a01d426d84dd10e20dd415f80791a0e285c6b88c0d0db6033c16592d9250a4d7422e87b124aa243c07f925f098e0ea46b0407989ea12b437683831cbe2c3c216843100f2530493f40799ac6284c00c928500f20e8ca6c95d0870728846088d0b250a4d7436d82cb01fe1ec4263843b1ac90afe06182d7057d0dd6061810f25221374438811509ea12b435486b111a635c45108c111a164a149ae80ff098e359421d93c517c1031605880c509ea12b4061807506ea1ac41c18a15142e34cc606873506361d6c49388c125b2377c68343838d62030c03a84f5095a17cc72f83ed2b6a34c421684c700ba322c94e83db07c20b1c8914375818601d427a84ad1a6e35c4608943b1256249c5e788c10a2a10fc21d80dd1aca238c263859904ca4b1c68540c597ca1aa40628f6525864b544fe8c8b13d601d439a82c711e5059627a84ad023a05942f6843f0a2a269446342a58a8e17f20b3c32b0c1a4e82083c31b0eb902c605882a5020e059c9c08adb05962a7a0b3c1072b6202c408e83bf0706041c15280b127021c02083c2a502ce2c6405882a502ce2bec16384f5020d0c06265803f0d65041e08383750601041e0838375868a5332180caeb15922ad458b81090e6a0cac0d7831b0d620c02083c0c90a0a046c0838aeb1592318c55a8735065606bc354831b06030c0442e875a82cf0a9405882c7023a13ec1df84ad0d86059421f85ed0a2a56d4463888f0b2a059c1ba46c3877e2b9c1f68aff0d861c0674b8a9a87db12b427d845d0d620aec463955d00ea17cca1d8b7d07da24aa361cae7128e251425684fb08be0324a1080751ec650ec5e884b91256249c3548bcf1182145421f843101ba2bf448a801925ee016436c936527710e0e0b29381087e17b4ada8b24857f09acad8810f25220a4426e8bd71a2a0c5c1a481c4854b02c416786c3026630a20b3ccef18c502c628682bf0162059cad893e1054a2c644a48afb12962c5c27a938108ba1ac456d86db019e495438087b106fa) (ReplayFast.packedGroup 6 0x142460481090e6a4af461a92d10f1a49a412c8c2d07ce220426b8801249a019403592a517de308c1a288ef072e1b6424452d1a51630f4968955d086230b2968c735251630f422e88c51e8630b295ed29b18964ac45a681090222310c60b928b187a13d428492d125aa557446396172416025c95e52d5935626a43c692690c4a096422886990d362b542b393030b8e1e0c27394c2a417126c246920aa5a30444621929b18964ac45a68c1725a20e6c611843b18594b46216810909ea142495e8801249a01942148625185a10fc62352bd8e6a4a2c61e845d11020f9421280892c2d4ac64d589a928c6305a957c34725714a6ea678c16822326ec088412b86fe13e422e93ad07ee02b444692910fe63022088c50102222d34261851b085a312c8ee844f08b230b46118c35188e13ec1f385ed251630f422e837f07ee22343f995bb18110446085929b01a604ac088835f182d0446261851b135626a406981032b1a02440888128a543042c9255293935626a428395ff10562d340998c430f6a377417b43f9911e0fe2945c9a91ec902ce05080b2a5133b541da9134a4ff0fa4215527d8c8a19448c85271a4a634a2934d2690f2a1e446245269988e1e4c625525baa56055a92ac4ad28dd4876225921ca4a71e443c78d249ab71e4c6ad524180ba4902106c4ad0b3e474c10686fc814b040c080803301490fe61bf83f8a49b04240678329024d491639d8799016d21d62a98581076e193c2d5481d8aae04fc1c2887510392e2e3a38b8aa457044c3a38df12ab20c52911c10b243f1414ad7439598b6317c1ca8b50a3c71e3428386c90ede13ac92550e9a2020a6c874420782c2081a8edc4c10a4146fe2648726a24700b40f6816ca23f00dc02f4f9f9f3e3eec0c88f7aa15f042c09650638e7613fc3cd876e9ec717940e14f478a0e55ea7a1c50b09e6198a1e6c6db05960f32773c6eb0f153b7624d81289cd3159c2e34e3589a2049a62ec7470f05313e17394e08063317462a803118c21e6c4dd92350e7613fca348e332822123c28f8c5918a61e0c216844f0b3e0dfc3038c57133e0e5c8ed403198ba00c462c94690f5201d2018c78f18aa1ac4018932318a5313622c87b68fff179c0e24395872a04cc555439580ea38d41ca8c610f77492c9338ace872b01d44d889af01860b841ca8c59097a10163dd810101aa470a1cac0751c6a31347348c4f065204243c884f5019e1b6c256850908ba1ac440382cb25b21ec4487842d0ffe497c3f98127072a0f942028065084a315a734c0c3021e1eec62c86b10f2213d425689b1135e315472f960b18a52b6e56d82909c6b039471a4e49aafe492a71ac0c5155538ae670879319b916f668787931a2516de2de85b71d79041e27a8793020d14be087852e947b14dc51e4ddf896252da6e7c4a327b936c625293cc9aa3131cade48d98ce62362034c09900d1351e2588edc9a8310dc9f34cef8a0e4d0a645c79f223d31d6258936098cb129499a4c63885e4ba251ec53f14791b9e24686e6906b20d44024bff869e4dea5f2c6272abd2df62c88634964b168cac94b0f9b2e1e4c6c94af197ce01ac60743498b7e0f7213ac7b905c60d9a0bac34902ea09d2449c89307f51d6e225875a95d71d1c3994ae9865633f2570c747021e0c5408288cf092a4dea56fc46127392b6e9cd828c95b3452c83c81cf217928fe3428db09307052c4c141078e6a17bc083487190e20c549bd88ad119d288e882911d03aa41aa0bac175047126b643a88dc925702fca10491985aa318a396c54f23921cb2461c6eb06821e22457c257280922ae1d091fa857b1b4c06482bd0ed9220e1cd870485b716d41ee40c585b652ac06180c487df16841f7477597fe168469644719dce3f640c4903a8367319423840af836601e40578775137635ca3bac00d015f143c0574455887e28fa1e1d36f0a290ea6455884687330b5c91040af815e0ea20f5c48f26e1035e44d928d08a902be4d684b1036601e405782970db6035c02b81eb0876519446488c117c2264c4ca95fe83d7285c50a95fe81af242406183a701fa4c5c16380d70eea263c48c921081af047493388ae815f030c46183991212030c07e8057008e4be425883a701ae07acae580af0eea263c2cf83c3142e57fa1e1d46511924a341e195612bfd02be39d84b10c6e1e6447687830c0e288c21a839711060ef4ab080ae910710d4441928d112e23244cf892a9187242416382d71a16341c5f9924b15de04344614a898b424b1a4f5c0d1017a03fa4d6c9ad0eea1bb403c81b3023a418c6b08d671426030c925810d018a34147a18dd70db61aa438149ad80f206cc08e9267121226b4247849913d6017472449eb8e76284c50880ae935b1cec45780d705ae207cae58a13015d23b639d88ec8a4b1494ad646e58dca1e124c7c441087e35824a4d20f2a9e4a4a48cc919179e578c495d55d1ae1249e0998af88eeb03746ba46d5821e21c20d9c1b300f21dd4287800d181a2bec16786d48eeb0ea403c80c70266534454d84f115f616849f0843f0a2a232c47f87748dab4c8c31b8e870da90e66283926502360e643e7c10d0da21b0414f827705191dd621f807507df09146e741b383661f3c37682e907de01e449589270f3238d4283877500ea0a7c7df81d703a242bc835825702091f3e74b87cf1535)))) (q (q (ReplayFast.packedGroup 6 0x34b62eb94ac8d5f1cec27641bd80c207f420586af037934ae10a94fe90df16044374d258b02065c437c5ab29ce3b0a3f7c63d0b06102c037861110de1fba40ec1970b020ed400f855d103a04fc2f894e8870f008c1c3416f805616040cb816e9a47062c2c0802d29d5347e10a817e9a370284a9741b58d0606d23e6c5430c051a86235802301421a843e64cc7998e36c268bd1f509d64d121a9c07b06a5343e997849e9a07016400c47cf8186499c92587cf1c91331e4548897133d319636f933e97f70c2c99b4b838dbe4d02571c7b50a3d27d6129836c8f774d6c9ac41238246343a377c6c90e761e5c6f645e1819247ca267c5e107d5048e3dd8ae313ea2e0c09181331a49048e4fa8b830f762b8c28785270a0247746958d17096a133c69687b528d2566c28f8d1b1a46347c21684f7001a0dfc22e8bfb0b4a012409186ef18c9133e28091dd1a2e149c69589f5170626045d587a91a06348cacd845d09f21ac468d8d1f099e0f9c3f988a891170b8c26286df270a1cac36586bd0b6e222a4fbc4c50e5527d61a389f513ee50e23ddc7bb14822e0a3ddcd1b0f7627d44fb881a8f771eec6928c870a4e1e340068d2a8f7734ac28787bb1a5a494c06e8d1a8f7704cc57187bb1a1d318624c83da98b71d4c3a89098862b044c3a383510629315e839902703ea3cc25aecb5d1f02065c2384b5d829a068c238416d82da539c2d44b0f9e7e396c1da8f38952f420c1da8e9a93d70ed47e9413186b202143c584e709d610ac24d8130908b1e9c45b40bd81a202f4422498d8102088ca12496d961e1e443ca8d9492d32d7412c8ad48f4301d43c686c905c65604945836f273e4e9217ec37f07f501e603c8099257901e606184c3257a01e406a898c80f3321c3d280c30f42130c3d482fd0f1a48d42878075105225b44b48079048a364a4b4cc17001a303217ed5b901861404add84c301fe03544f5953905f91f6604f854304ed0bf6adc80c30a02321c17e8a970f5256ec26180ff01a60d6c3be80d513d64af404695d5046914be27d896885fb56e406185010236130c07f80d5152e321c3d487a50f4214bc3ec82fd0d520a4c0a2935d0a6e0a7a17eca970986030c07f80d50a02046c29780fd13d656ec4b68c5b050e315c17e8f9d21463a9485081a306522fca17ec2fd21623aa48608fa305e6068c82789952bdd0bf6280811b12da0ca417e82ed13da57bc8264c5793fa315a62dc0c3052642f486290a7028a0bb462bc9ff26b925b6085896f12da470a62ace870222372c2d18da0987f4b0c1c647d9987e2a143ec4c53828e052411a4a3f999a2da41948cc88b1f0bf40f982a3198d103604f82368063316c01887a5006210346268c5e881b51a462c8c5500624b74629840d18c21ac426788a9112e163c26e84590a42123c3c186070c4a267c62b458fa47600c2206c03125ba314ca348c5918aa13fc2c7840d0e76147c2478c570f0628fc303876b0d52172a018c6bb0062317a99dc15b1ec640fc3c146a58b8a170c37186a4a3434cec8d091370c7244e299dd13b2286193c8a45339811604a299ad33527de4f6482653359f423f240e78f8ca65312ec28191c0a62b19dc968529ba536034413b531381860a841465311a6221bec37b9144a623454437c9146a5f3067c0c98f7c8c2f1cec30b52f586821bac24f84e30f094bbe1bf8c64989f17e49da461b8c364dda45ccc4f0ad222e21d2c05700ba03dc1d244218e76141c08592350f36122c24784910f0610848ea52eb83c60aa2974c39727f54b8e247851ca34713fc39d90631cc2468caa886d124d9468e39d8a3f2aa1216642c8e349ddb0d1c08593490146046a052c34701a6468c0978eed091e029296cc4ab0876048496bc2fb28c9480e47b86711cc138d639a831b2bf522862649202901302dc27591f48913143444d88a10912202471a52d5808605fa968c2f90e86557a3d0c7a1190d4af62619296a563034c94dc0c3108b0b94422422f842e08bc34d51c18ede1c9439385890e7d016e06a805b23814a4e8a68fcf03a641ea945c6cb0ace1c927a1c43128ca3d0c4625287838a0cdc04f525b8c9a002a8acc6df0f11350610f858d23651ae62b086b899db0fcc1d8838490f3130c29046b988d60e1c43c86b88d6b11ac1c388790d69110e31e840b0885311e24882b1186930f61eb92f0986b00140c08041093d30b634181529813338466d879119bd1fd63fa815897fb192432f865522f901561cb8054912b1e4444a48d788ba235a5a6c2b32a2d26a639083d30b9120be00f925b009d1abe03787ed105d14262ac815889af061c0ac412b89d604c2088cc1709ae310c2809287188e04445538c2d0d5e14245fe833f05aa2d34095929318951abe0888aa709ae310c9918c2309661e34acd9469186a30f41cb84f706fe35040748c628a13044455380cd09ae310c2808c2d250e311c9918c230a122d340958c4b25261ed49718ced177a566c61e8c09186a0dfc08483291ee245641a28bee8257135c6218501250e311c9918c23135626a4616843d0bda4a2c27491c30d5e30d41f3812b0ebe30f2945c11b015a032461e837f1b624c1c1fd450989ae503462144d782222a9c4d589a90266305ca318b4c8223305c08880c517f9044660b960f0222310c94d8c4b25622d3460b80cf251630f4251845d09ea) (q (ReplayFast.packedGroup 6 0x2921cac133157102960528075072a0954941439584aa029403a839515621e343e7405b903e016c0688018872b0e5441a8795014a01d4957889b0f422d9244dc835014a0e543ca81330dde2afa41ac0a500ea4abc1ca8b63106a226c0998ea491370294a678074906b01d48f192af16c604cc55e40a5872a029403a89d713b209543c68ea91986322436f883516ce0d1ca059393255120d67548cc31912275c4ec82550266204c56045e991361bd447d4395814a32fc1ca92af00e90e560528cbf0dde029465f89cd1396442c3c680a5197e1cec2f48783197a095465d8075156258241ca8c6d100e545430b94ae8bd332f44e78c7b16c204240528cbf0e761e3424c86eb0dd231b4194883500ea582495c83950f0217a49c58b611976033c6528f71195e27344e58bb90bb610ac0328f7f024d17a64e689cb0eda1dc45dc84db038217a24e7c0a5197e2f6403a4835814a32fc4e689cb221502963a680a500ea323478640a584aa1e3436f88350f2601d47f980a519323a6ca04834722b219dc2c389cf13a23af42b4940b25513a6e4b08963262a2d8a64cc0750dbe09543c6872b281609645b140a59fe620d4052813300ea1e4c12c8abc992b004c00b80e32bc920d612a878d106a4aa42628c990dbe4a5439280a5157632540188807009201d4197940b18f62d841958e9b059231b475dc34106d13a6e4038c9504aa3a6c2c6817d02fe0d0401b8eba9d37325401882551d360584636834105853a6e80e875120252e1636f84c50b6e1caa41ac07504aa1e341b48807068231b441a853b192a0cbc0e18c7b014a2aec018874d04aa1e34164816106de096465d9327170a4c2c26e84eb0236329414185ed21c52e162c385912032193480d4835992a00c44e689cb0dbe1e3440386cb0d7a2e1475e8cbb26161e1403a82430c0e2f6c192834706820cbc6578b6118da31ec0358161106a493272dd019033a3ff25c2c6cb1d7a4c2c30c8888814b3a6c3c680a504aa1b7ca7089cb139a46fc2b48e5b00ea2e149894ffba5f23a127f9c0751f470954aab4b858d7a02f4a5440a58f1a325474d80310e9a323465d89cb04aa273403a80a516c22e1465e8be306820cec6368c7b249a3dfe401884d079a201a74dce9b00ea1e4c786d2531d5309543c692809d3709547548e9b1dff030c4c14ea980ea0954a554e9b84aa204a72dc6df22b24e443c24c9584aa1e3403a89f5868a27d2640cfff1e3a07d48264a79aa2a30e4271930a84ab29e412a4c7782c20c9c7f982f32041319e0ce8f7e98bf05848084a7985c601d24e9c22b2a292716335926c937f24dc4dac13312c1218e157951484ab01d4933825510c6201c4da8cbd0b4232ec7c08c6d00ea1e34018910f10c609544e689cb00ea1e34776425580ea218c12a923b255e51d212ac07510c6274c12a92af137e3a6c1708ea4937f317c03a8255255e3e044319609072a2f644da89d3100e16943c689c518ce26fc63b83cd10a20934926806b0a0e29e464a49c598be01d412a92b906ba4abc7c088632c120e543c692bd136a16644039435221600440a289b3138a021c0b0806b1e1a067477f4c5f80ea095495789d30f2a2d8c4b0910a84ab274c3c8807510c61e3492582551dda2d9a12ac9d30f2201d44318795198625fc640811d18be09541ca4c5f936a201c2d28791193e1e546618f8110c63e8c03a83cd10a204cc12691a3249a096403292a493a701d43c689d318be4b0c4e9910a98bf3e0463889d300ea26d4403878d1cae3304644865b0c82582495c92af17b24af462f835d16ca31fc0b0900b1ffe40fc0998fef157e0bcc9c5960b05063fea4dac0751d52396c7c09337136a26cc8855337a4ce218c75492af072a396c40382c728ea442c4b089cb13a612b436d83cd2716212435493e49d53218c3c6923b24964cdc65f8eed1d522d9a99bc863249648ec7c08fa31cb6499c403878d266e32f40188eed221f2d841e68851049a2e14926897f18f52e16032806b195e18945c291fb09ce443a99bc79110c61e3491d924b25873bb45b288631d5304cc17091a29cb7218c7548f8110c64b0c93388070f1a4ae4957835d072a185c95e8161200e090c72d8cbaa58731c4636879502454af60be95150dd2398272dc863255e0b847528e5b1d37218c3ca8e9aa4cf582412ac8630f1a32341a2926704aa330a933c863068a32343c6925304ab09541b5525399821e4465d524b9396274c3c889d6a47727344ec879113a948d6097812d093a13aca0451f382fa544c29f9440a0230c9c80851a395762b043c88abea1472ab40678a8090c71e3403a85010c1e147c431895b1352428a862cabd0f1e2b02851c78d28d232d428088cd214e395c28f8c870a1e201c1c690a323461e3c55f90c51951468e4038abd194e43160249082996b32dc65c878f1969429e64e8c9f0f1e326a851c323195542866388c730f1e048a631c37f18c5218e3c6850100ea183c24791a30a3d0c8e403837f225e0c8c431880d2106012409c508386fe025c7704fa398e231b43c88c729f030b5403a4f398f1a491a754cc8d198232ec3c88cc2991b32246468cbc9d4b2afc55d879515793a6e65d813316c5396e0998b649c93159c33585fc9b9700a41da804f283216ba4d6c1f5005a3b0c03685a78fda208a1c2c557075e190c1c289ad0b4d) (ReplayFast.packedGroup 6 0x28c421a8879146a562ca5d88c911822f8493a89ec90f314dc29f83a70b8e265451885a506ee004c9228e0b13da06044f08161059640d480c956112120ba202aca17098621e47199469245a10b422c8a13144228d4516859f00a926763c6840f8266491c514437189ea55cc51a41678212059a095d55d119223048ec8a352ae6037e057896e816f0d5c05b80df02550db62518e5e81c7151429f836d17c6094c31a40d3881e034c4ce801700262ac49c595632ae6038c1b8499d8a8a0bac4ce81c305c6151429b86030dbe1e8c06986bb0a92005c1b78c6906d209641a094a914a23254262947d08b6422c89c82f321e526763d188f1868a11d6129836a881f1bbc35d8a2901a6251cab286bb1452285c27985b108ea284c36f80d3128e0bac2a2853f002649d44ce879f11e227840e18183142e0ddc23d840f1441267651a8a170b62284c0698947145a317c23d8a2088eb034c4a386bb145212bc2d885450a92153429f8537098a25345169309087211d451a84f50a2a231c2ca810700e911d636f8bdf26b255cca2e83551929034e35d85b10e32034c9558a3481a7285c1f38a2908620ddc2a285490a9a14fc29b8e8b144227bc9848475145a034c2ce896f133a284a4f7c3771d162884251845d0e6a3d0c08492b112dd267627d845d06fe12943f9888d11520fdc236c74f08d925de0698474881f0f9c1cb842f06fe035c1fc8899081e07f41018ff481af0dfc2548cc7133e03a406b494d88ae4ec2498c7470a02043c56f45b18b622872488c11315bd16c62d88c7714c116c66318a5f147229643c889ef12620b1c4a68a570d6226744bb80ad1b9e4efc2d886d912220cec3a387850dfe1e9c2d08a5c92ef25344ce8c6314be295c358874d0a9214dc36b89ef021e151429f811b148e4bf452e85fb0b8617b4a42494d947229644f783771d164d3c4a68491026647a44bb493193de56c44f78edf13de28e452c8c6314be291c52b86b10e9a152429b86d70a8a297458f85fb087e17b404c917e89fb13f449849ef98ee29846318a5f18e627bc36d80170a9209dc522894d059a31e463d89772446295c88b8ada98f7318c00b854918e609dc63b8a45129a28e40998a5898f331dc5308c6314be1e4451c8a5895b731dc63185490a6e1b5c639801704ee0a7c1494a4586ee15241708e8b01862b6a51ccc7714c2318c52f8377148a295c35885490a6e1b5c280853f002601e43d4894d119a28e44ce85c700be16940248ef498ef019c957897698e731dc4a68c7314b20cfc099897698ef0b54a554c7385aa0cfc4bb834106d21ef44d14c718a7e004c129817e98c70b8c631897718d31e8cab44c638a4e2964099894d0e330b9ca5546158bba537a309c4df0e3114a630985290c29084e10991b28fdf173c3f743878aaa0ed41c34c5f895217b427d83e708660e5c1dec37f275a0fdc448928d01d20ef25b3c78f231d0576956815c96cb0b8477f4ac19ce6063c7be49d185c64a024dbc2e306dd26c64d88f6101e239924d8c0eb01d23ae2206c82b26410c661a389b706320a5c4d8807b069a534ca07825313a21394248849d186a14ec2c8840c93a301ec1a68253137308c48f28238936326c4a1c49b786322904403829703c205841a391f3136e26e4560901506c6400412187a713a250e2560c9b9100e29041a389b7064e50343d392b90f462604857807d13ae029463d8c7d18fe31e427a86db11af168446b49d7a3ee48aa4dcc807068e0a5c18c81e123e605840529031064e4fb44dc9438936f0b1c16482cb157e26be3d1836886330d1c4eb89af100e05240a3814b063226dc63b8c5e863305240a581130e8e0c624ebc149028e01ec1a182530461235e21c92548a4b4bfc4c04323930210844c0821b1582143c052832316a631c41f6c00d18d10c8e4c0852507da26047138255074e086c27f850f00ea1ed4a34851f071a32dc65485c91cae0c8a1f6ce270436095427f850f014a02bc3da9599282651a428f842d13ae1b6c258859f07da2adc55c88d715690fb62cf80cf0a1a02945b28ca119460e5c1f64b65814a0032292c21b16ca1b6c7138b6304aa02944dd8a810f3651a45af852516b5134e39d84d295832604558807493af02944eb4a7b89ee318a4ecc1872155275e660800d194d26064c08ac1014a275c5b38133197e1aec662800d19550fb622e83ec93af27644eb946300e926064c08c73139f031403a498180ea260466282e713ae27644094981852e260464f807500f232fc4ec89d72c2e015c04b8095100e4c34655838d0b4a32e421d837f20652606b0c807491f714044c0489ba7f2500a12ac25500e91f3e1ac941484ab09543d0c4bf24f5095628780a50a4e3274a068b59001a324a052c075014a3ce447d87cf0f42029412a878d113633146608e3328d2180465490a7196a17b41bf838d2219226e3d087cf014a1e3471990a728d232d444d837f11f609542e48e571ba923ee052878d2b361e8447d80a5139e130c55f8ea91f4609543c68a7b16fb31c4164880694f712442478f5f06822dfc1618745042a2df24e7c305014923ee3e78ea90f421e3412a88fb1d76428247dc0a50f9e3aa43c682cd190e431244dccab0f1e329a421c48f0f0520d62eb8a7b24d9207e80c8f2903ea41923e7c73b014a13fc3c6860f248e123c92c47a19086))) (q (ReplayFast.packedGroup 6 0x28f402a896b06ee0bc4745897909e25574463888f2af225cc2fe83e707f90bc602a896b0b62038c4be89850872034c49a82f10dda005c0098b932af256fc4c583f98db60b344ce42f18b62038c4be8985087215140698a3d00aa25ac37680170026181c3be957912e6262c23f899d059a4edc13595be81c70154498896a81a7038c49880d301c6015429389fe81c7038c02a8a0901a60cbc51440e381a60fe41788055002625dc4a189ff068e1e8c8ac80e3246a46ec16e807b04ce26444ed945d129a0964500805f175111fe21884f308fe121428a936f125d0bc61a682f087f3034c42283f902661c621fcc0d3108a015424085370a8a034c1fc88990dbe16c4422832f095e17ec44d8bff0c0e2274a8e85ed0a92153429b850f0a8a14fc984843106ee01d47458a212aba232c47f8665048a265244ec32f1469226e257832f0b62004c043945d146a17b44f0806b0c1a3d1244cc05514160cbc51648818266253a422c055110225aa1fcc05501a60fe44224719942e1c644a54845900a21121fcc055108a0fe4440c32f12dd0fe61fc832f142d0fe64a684f30b620f9c303957506ee04cc1978a13128e267c745889907f22882422c96b090304cc2408942900b1b7c3cf8c5c8bfb25cc2f6898a896713141ef44af8a8a14fc36f879726b21d6431a44818e3227fa1dec6df0eb10bc636f80f328ba37c2079c6df0f3e4d02069c0d310f228c2069ca530b62015450680d301e629c2136c46b1ed103ce4ac8055141a04cc4c38a31067e0d344fc89e7135605844bf8055141a55e453e80130a7e0cfc0c189e70b62151453b85fd0c6a17b4306904681a7256452983e72af24c8c53e8a6313aa290c9e58a690be60e5c21784b307790156136805500ce03cc069898700aa4abc136c0f300aa034c13682f1122e261a178c0f301a601541758549002e0bc44ac82f5818a09dc52242f181a603cc240813314e109b607980d3090229c453e87350b620ddc2a285490a9a14fc29b8a772612294c1368109026625647458a6908ba128c7a1426d81e6034c53b8a7d0e6a120453885b114a60f9c2f685370a8a17ec2a4854d0a7e4c2402a82eb0a16005c4c3833f11360d1c775827712b21244257934f221229a4463859504da500c17882f521d9120602a80f301a612044ad8054890350344d18986882b0ddc3d3834717c64d24a058477051211e2083c1af13d903ce02a80f312b6259449d80f31136041c084805505d616c44a98a7501961cd412c8a4f07ce003427d878d108a10541a29490882b04742d8850b0a8a004c0e1808713ca01ac0938801100a220444e84811be637dc0f484149277041c02a8067095a226c08385b1026625744a587912212231c2ca8121127103ce44d810712be03cc4b8889b020e01542d889f313f6019c256878d0a8a14dc2fd81330212252c49f895d0652033c39a85ed1ee23d0c49d83451c8d27ee2d889f3087212b44b8878d1136041c084805500ce24b4099895d12960d0439a85ed07ce51847a188c50902391c44b8bf693e725c43c6895f13de041a4b8c95f1136041c2a280f3147a25c44f7c00d149d25c64af85450b620154083889b12ca03cc51e8109095a24b4099895d0e6a252c2f68e4f1e852596083806700a9257e08389a300a92116195832913ca21144f94855886225ca083c97106ee257c7458979094e041c02a88550b61257e4b8810700aa16c449a84b510ab11bc4be897309e621544c587912212231c2ca943b12c5215612c82eb0a8a14fc009874d1562582442a8183038625944b181af12be27b60b0823f1fdd25c60838055122f0964a2347a1a0e2414c0eb8f92820f0154083940d01a601540838a630a9214dc4c28979122e262c36b878f0d621e844b88c2514d5245e4c280d300aa041c28087b5119a309428087b5119a25c42cf851f2b3224d4531897906ee257c024908312e5041e02a85b1122e25f44c284ad0f2a10e44af81072aba14544bc84f5018e262a083c795095a005c00988c7119216544608a892b7e2ac44c5810712c526764c28795095a13d428a88c911820ddca3d921123be1aa44b884fd12f1245e02a95730bfa0d1c17580170a920cfc13b85452b12070c48b45fd8a8a14dc2fe491794a24172484c50724dd226e02a887985c252aa42ac017002656fcab989fa89fb12e4a2a440f88b645ea204c7350a160f9c44d43bba0f642fc0e7914c86e3032442a412baa2e08e202ac99501a628c42d8853f0a6e004c0958a2906e225bc1dd878d00aa251c16780cb0812284c2e3805f0b4a012475f82e9133a28b43c78167146a475c4f0440992de251c2078a3a877702bc5184371932a28c42d883710f1a1e945168a3b0812168450989ed09620e5c21b8be1122e478495983bb0092251c27e956086e3265451883770a7e14dc00980551c6651a44a38a130b8e017cab085a500923b82095c0d31462037e256850f132a16c42a2812b145a28f421c80df06e2145446488c1151227b4204c5450a7e0d4c31a8d1681bf28c40958a2d0a1e151451e80de825728c409584091426552c1bb8a171d1654b45104409825625bc204951c82572654518853f002621e4509840908ae251c167812b248a382c50b89ed03020ba44f08431263504ae5098a312b1604ac51084b9269d04ae93a8a1713da10c40954879932a) (q (ReplayFast.packedGroup 6 0x2cec5a2860d169504f63058deb033e00740aa813d0ab215fc0b4850902d6203a305c6090c0e05540048e0909c61254a87950d0b1a386c0d0878b268a0d8459f46098c0e14ae2718a7e89af0d843c5416b8afe181c271846308ca12543c584d719ae277c5b4860911760d5c18a8cc904ee05ac66644d78c0e1254271878b08c61194305860d14362e6445d8357062a342413b8d3502d7098470841698ab2117c6f5801d0a12206445f85a90b561be41d383b51c424c6470b41558012382427184952bc1050e02f80e3812e0f62028c3b51845002622f84d702aa205c3f180511c2e0094004829b1c22052c07189171bd600ac0a140e39c2a05540288e17004a37d40b480951c1e075c0f680e282d305540288e17004a37d401688170fc637ac0a1c18729ed00260aa80511c2e009440b87e3101e1f0c4838187001237ac015816902d637d40f68e0f0132050a0b5cdeb1c2e02340a1c04f07623862004c0951c1e00240f6892c801305ac0b4852b001200b40a18df51c22052c48b45ad83ae201a028c819117e205c3f1818708be16b470c89311c360f4448f8deb074e007401580f100a116b622f83cb1c364cc41c685811c420e9c37c85ac9263117caa78e1d0b02193c2d585a9074e1be498c8e2082ab061c22f815508be135e2b2855f1c2e553c70e415589ae05540128e172a9e24be47c8e14925b02246fa491788c211948fe491191f238140ea8dfc91f307740e88e1c9173122c27648a38312228a438c3f310e1228e2c194f911f2184244ec40b29f2208c3f6806e9137117c5b5489989321e04211488186fe378243cc86106b521de6b6837f1b150c26375835a860f0c2418348718aba0ec443b88a30885218e43190d70c9a436a431c63b0c82435242ac3b51dd1211634186008d73008c35c47e7893a311a3e3c79924051a861729214841b1e541064475818a11d20abc02502ad15862b086a08e330d1c91a46b58f664e62333c6eb267515762ae8cec8c371b7c45c45fd80b248722d8c65b24f90db6279836c8373073c0dc459d8456218a27ec5d71c910fa61f4861a81c30d5407044afa32e005a253d56d002d121610f91b30a76537a23fc74710e105d6629817488031d1c20044798882351a0d9c4a7036511d60878ace882b13dc9d64269819209a2208c667294a5572207c505241d055e2b287e702ad0fe601b8d2a8787553ca268b56845b08b4a7241b983ce01840dc43399f76065c7bd42f58ac21ad2178c2f505e23e7c0c681951f510bd617a8e5b0332068480342f59ef63de40d38f8285e306140c589d882cb157ca6d41318262411c0f88f12826307bc0f68f4481c70614123883b23d61f1c8ca85232245037e5d18b9b0d622e82069c6330261024639d87990f0d019e19b8474802f037c00b95b101a60244178887901c6019c0b295670d6222020b2d5670f220594099894a85e3038c00b809101a615142a4854d0a7e14dc4f7930912fe29ba06fc01701be24c451440e39262005a06fc0d30dda037a033d579002d01562478e60802f038c033809101a601543d4879d14120ce43768549002e0bd2071c0670f1a024405780d280cf01544ff80e300aa0bc4504809100ce28042ce83398266250a033c0d300aa0bc450484ad01220ddc09989430672019c5078e8b09ea280c8698a048673034c02a82f1141202443c88067141d0bc64ad80e38122268c06980551416038c500859f0b6210dc3768c250a8a28f420740e381c602b402a8a0b0122034c37685b106ee15142a485371c66282451e84ad0872280c88488c5112e41044ed9609141e4b8493c84fd1409038e02a8a0b01c628242a280d3147a024437683770a9214dc1788133125a250c7458a51140a1b5c8c9917508d63dd2178c0670121038e4d1809180aa0bc44ff80e300aa0244178940d14110bc607182f102270ce408989d702590bc64988a290123038c1e1887905e2034c02a85b101220fe44a18a0108220cfc4f486db059a4abc21a8a0f09ea49542cf8415141510462d8809100aa0fe45008435072e250c17880d3095a142c502845d2aba231420886db019a497a23bc477051611e21fcc339285e0fe4045836a87f30ce408994d323ee1e9c2a2853f0c6a4dea048c0d307f20ce4a1791e909220244376837706f214fc29b85c308ae02241ed409186ee0de41ec809107bd0fe617880d300aa16c44a183f9255e283c27a833f13d21b6c16687b10862280a208c33f13d10fe602a80d30822281435883f888231aa41bb84fc8787038c02a89ff02260bc428780d30dda0ddc1bc83510e8e24442779573234a04b4248849d00ca4d046f887bf0c0e19e433983d901a612b420895750785104e23f8df0882316c4aba841108260e5c51b42f180aa1e3417889ff09034d0423fc49d23490bc6069879100aa0bc41fcd2af141d0bc63c693ec81c70bc4071805512d625bc19d82e117c5038e06980e300aa25ac2d88017002625f449a957913160fe49c095be87f313d43c884ad10aa145446488c106ee476480289790d520dc2178c2f100aa55e44b542f188fe24d417885b101c625f44c2843901a601544b586ed002e004c4c5815b07f256fa23fc2f101c626142a280d3147a01544b589850dda0ddc2a285490a6e3a2cabc89790bf617f44c586d722dd0bc62d880e312fa261421c854501a6) (ReplayFast.packedGroup 6 0x527a4c5c3a7076e0ed41c790c6914b00ac2c0941c888b1ecc532873d04b25274028855913b617e43558637012e02241b7836b0d3616744c8858113161e8478a8513136a16ac69188e1101a2294222806b026d26d61d383af071e41424c5c55903a23c740a7886f074e0ebc1c790b280a309640c581a3132201444bccea703a23a4249bc259014a201c49b897921b2062c0d1900d00a23aca4bcc259033a066c0c28ef700a2411249bc2591fce3ec40d481911cfa3e1c028c097006e0dac028869a92673c147d081e71f1914f67ad81cb1ead0986246848f0b2d097e83b81f11e2d06c600f8dca82c70dec4bc413ba40a09643d9813b06dd05463d081cd1f4d053e83881cb216904ee29e89e10cd6277c12c873d0f661aac4f28a65248e471488581470276053c0e8898b03ae1e8428989a113e206244f68e9113c60224629414f8296053c7c48fa71f3a144c1798a06829f051c4ce81cd1f321e840f7851313c62684629818f011239b209dc14702763e844ce8fcb1f8a07bc28989e31342314c0c780891ce504ee0a3813b0f423fc48268513030a268209dc13b028e052c0e5909f216a42ec7ff85130ba6160c5038933134227c40d8825f04c2053c0a8816323cd1aae6d389370d5642fa49bd3d1039a3ec229ec9df13c219ac4f285f70f664e9c532874d064624dc4da853d128526d63d98a6513c21d3419189df0bee19ac49b89e5274e153c2c48e60926f26cc49b89cb063226d24f2c37906f6108c00b49e18f66242630989090ed9277e12c87b30d02184c3b6890906dd276e99a89db13be07340ed8f9693bf3eac0ea8f8893b74cd49f781dd2bd92766138920893570de41bd801708a226aa4ebc2d113ad1cf63d98507238a1cf44ebcb230ee11ad60e286b5013d26ae21195590c521ffc21249a385c64ea239ec7b304b255f235fc6cf1ec61dc2281c5030e7a1afc3b7499d9eee3de40e68f7c9323262c7f881cb1ffd262e0eb81d11fdd06f62e981bc92f30de44bc8016930f18a400b954c930b07b47f8497988a21092040c08128810bf621e82fc92ef13fc45c923692e725cc07480eb1d2525ce73180f11ea925c6256851485871b8c94a82c292df06947de496b8b66098a20ac3e708291ba631886e917fd210e36f89f680ab01549164101908630e2068c10101a257024b2c96518864ae49344965a57249a4622878f1881257e54f837f15412576273877f08551a9e13986a692b3131c98f49538e761e5c3b8494fac122f640e14327947e253c193832d170d253e5748b76929b41a483586f520c9252e26286df0f3e444a4a3c5072369250e5dc873f1bd924fe54d8bf3059a305a49dc78b0cf61e120dbc04b036e53ca497c92f19b524d67158cda9263098c6f6492f99ba1e5466f492d898a0f6a169c017286e18d2125c1cf03ce06e4169824a89534dfc9f084a309522cba3abc7930ead245e99a80a491f32c9c3c78b2891771d0c3a288ad287d211e1938b6e8f873b4c76a874f1d9d1dae3a18745108e50fa3abc43f25ae500a2bec57d1d09182e2f68d8c85f70bec3ab416d805a16040f6816c8afb15f4813426784ce40ba304c1f503fa40aa2d6cea7032e42da2bec1a31ef9158e11181c0843f087c0e0450983e2092a26bce01033238ba162c19108c1060e15782292a2501462c8822b030500260048dfd058a0a147098e1500a2383c90b8e1d03b6014470780091bfa481440381a71c3501460048dfd0542025471084d7001237f47108deb0926125424591ed050a0a7c70b8e130ada386c39483df0df206ac02844d7801237f426b92051c35135e6fd80091bfa47b470b846b012a125c24580ff0926122c04a859907be37ac70b83b508be03a458544618b02448a1c9c559031616042d542c589ca4dca0b4c5670d0217120aac1ef058904f62c3813c81272044284400982d237ac00e8009072605542b186a90126138c22f84d90ee6553c0ac8e17102e026404587e31c3237d41d8950482d3025404940098126002470d81a308c1002600481690126138c24a868d04b65784704818908c302546f5439388c23874497815507262602230c09300121a1c30043938eaa38520b5c1890fe900260b481550d52024c271849509b21e0c3c2821900121dac338825a8013138c24a87850f06024c10c816904b60024709809302aa138c24a87850f06388c354848b0ce219dc70e8e1b0e4616743a786f51896062c70441698126002470984e3092a0d741b1878482ab38840048e1309ca136493740939c1e055470d819d0125055670a81d702aa38240c2880682ab38540eb80091c26201c0cd8deb1f02545a09ec46308c2159c9c340098012383c0cc80938b5a3852004c49309c2524c0048e090126387c1fc8deb033e16440aa8e1509c6136409e8e2302d238743b887531832124c24b848b25ea54520b4c6710bae18d209ec0091c12024c70f83f91bd6067c2c881551c2a19ec31a85d711f2201a049c0091c1204f41c982131c3615f40d080931c32190c0478168827b05ac09e860702aa002470484e1092637d421584d71c361634a878deb033e2bc226bc49309c2181c2158df502d604f40aa81a115e105ae304860709c6125426b413d89261384303813d0856024c211413d8c1637ac0cf86090c0e05540048e0909c612543c58361027a386c3469531268a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x442a43ac9e52b2921c600f88708fcf125c3f34749832e21d2353c05111d9158e2b193f480ab1e6c02a461b8e921a9a2aec01f0ab911263d1861a87d311241f44a638c3e186431280170a9d298636393288fdf00b43f74a5f86ee016a445c7a3111526b603089ac94bb15646914a59808e2d724c6c1491319294e43d83e0891312241f38a528f8f1f1c34484ae917722ec9394a57835e32f252ac01708a22792529c42f2659293eacb8a4b915a2ffa524c39b1259070e0e18916948f048cb008cf0948b33a468c81611851290e21280168ccb17b43324a3f802e50f251ec37f2269198e2858662947744dc7e2818b204928e6248849d0e45040e06a8057020505c624f817125a928de9648668946b4af48174a31872e10bc96f493b8dd61d1c1a5893a81a715c41ee4085810a509400b8080810b0d640698085093a04ba514c58728b64802504c78914121e2a510cf1d1cce413250ec35904710e162bf838494370b643cf87250b6616e417c8ebd04dd22b631980171159285e75e930a886f116c81d437586ea35541ba8d4506ea10dc6a74a13898a1c8a332c43f0cc9283e273930a941b18cc5ff4a0b89ba4b8a504c73b0f7d281e1a7844f0c66567c24c937a940b06147e24a03898e01747634a018be226024ffc45115d927ee36f94bd299127e627384e9062527de26d84e70edd27ce1718a548ed7190c85b46e58ed61b924f8c2dd0f463aea4f7c2630edd1ca62b685770e5127a642f86aa93cf10ac00b49e185ce29524ddc6df0f1520b66c587931b0d206e6b889e11b8220b458b8a4b1492206a416c9bb175e20b40998dbc93c327846e1882d1b7a26ec5d78d7102662c5c4f387a71b7e20b46de879109ea030c9208ca3184e366c74385ef048a564a4f3c9bb175e20b46de8133162e49ac6b849e193762ebc6b8882d1b7a04cca678b16937735c45258a4928c520b64168b171376321a416cd71105a370c4f089e71b821e3c4ad8dbe93cf149c6b849e19ae227842938dc093c3309c6b889bb1c66366c02486ed0b4a256c28085c913c2147c04d8ef693c326ec7198d9b184e16943768dbf0b9243641228ca293771ea46b8482d9ae213fc3cd851f085a23346cd89bb162e0154303882d064a5034b048bd9175e339c6a580cb02124ba4acd8db692b301744ac49b389fe2b8a4afc95f1539262e2f88c2e9287062c741493796f20c1a455c3ab08ed1cb65bc872c8c4318844554933a5e639ca3d9ced51f9e068c8a347a1a0c207d4792473d863226ca222c62500fa114421391fb09d23b72028c7b304b248fc02843a5932206140c489788553137c18b422f8b4a054636d9254829f1e840a881d1029d05460a88fc4827703ec1d2406980ba131c1c58f652c0d01463d98051189e0a7a028c2590f6604ec532893700a2111411780690d360aa47818089045a166a154c2590e7a01442228fa10f66299409d8937045e01a40a8869b1f12276c2fb85f90d5601940b18e270a264714154861f12850aa60a58a0705e63e72034c2590e7a276c3d98a6500d2582495e422f8e7a096402884451f121ecc532813b126e276c2fc85eb293a18dc4998e6f045e10b422c845708a219bc046838f06de0dac7818fa5058e0c942ab83b510de0aa2117c44500a204ec3d98a65126e096439e8fa102a21ecca4e89db0bf224cc737898b1f121aac713836b013a08bc2898beb1546307c0d780e907ba301c7a694a3238e4662499c73d04b23e247d089db0bee17e43d986ab14ca025c0448e2706d61a6c0a881631e06144c4e989a1133a07d45f5862312851116028813b04b21cf43d98a65126e527431b84451266025c044836b0d363c044e9899d136b0644230c1ed08c124ce22282590e7a1ecc09d8a65126e52744ed85f900a226d435586371cda06a449989e103da3c04713808d1cda276c3d0851313422a8c60f80e907ba3d2caa783c3018221ea4f0c1a913cd24ce09d82590e7a1ecc5328937293a11140288e6d0352276c2fc89b5133a27842f58a6504b21ecc216845908ae1144337836f06d60b1c19282a8888b096439e87b30276299449b949d13b617e402889b50c6e07344998e73035227a44ce89ef08b2115c2228a9c93df09643d989e193c21a6a4f4c1a903c6279e420813e92670964a4e8637012e02241b7836b0d3624cc782859d133a523c230c84108c126d61d3838f136a07347e183af076a3f1404b8e72936b3e441d783b50f42025c73640518e7a09643d98a65027624dc4ed85f9293a01440eb81cb136a0e9c1c7906f075e0ed43d080971d2926d63d98a65027624dc02881cb03ae096439e949d0c6e26d422b869b13ce26444e9836a93cf06742ac839311b6241c2308f1701123a5400e88a4936b04ec12c873d0f66299449b949d00a206740e581d70ab2276c2fc8637071e2a748378025136a1a6c4f08991114a0e4c74a88db0112241c2308f1693c3274c95c49b584b21164222cc1f06d60d1c0998b4080a304ec12c873d0f66299449b949d0ab2276c2fc85eb0c6e01442228979003a26d4216845908ae1144337838f06de0dac163832513c20ed445282a893c342cc4efc1d120a10aa660f8c1d153a306c5fa83e709e603341fe888d10920aa436c8e60936b096439e87b314ca04ec49b844512f20074a4e80510ab2276c2fc86370d36262c452899113a6) (q (ReplayFast.packedGroup 6 0x91e04c808b227e3cdc01482468373059476a80d9217e06e40d49205228d06e685f81451daa45340dc83bb240a451c32885530766110c1d386e114a214241ee80690fee29f4064826915d23daa284d0bf011a3cdc284914f119e178c112809f06d61462284d4fd03e222fc41f824e888745348a38553217e19441dd8ed5075644d4944801f114a40bc0e386951b3e17cc6d943b38a0e09467a389d6848f0eac4909135003e21f42ae41b9a17e3b548a69205228e1944123913f0d3a06e41ee87f70972175465384311961091e8a691470aa642fc3288247074e023479b87c1049640bc83d81c7229e53f49148508848f42fc8a691470ca20eac944808d1e6e1f04125902f20f6071c34a8c9a83730eac490913507e6324a0b2ced507663f3c85f819b229a07640b288111072094440791ff048e41ec0dc808d1e6d091e85f81d90336059440888390abe007443482470c7e0784467914e84a342fc8a6913f0cae09421d9cfcf1daa453472283b303a641ec22187b30312067c81791050b1a0824a9981c1020a05f440bc2ad17ad110e8a68fcf0766074c83d8ed51032205c1d381d320f652848a7801d1c8a10b40458f37237200a4205804f0fb61f9448388a729f2110c81785f3041230dc28381049033206440b491b9022246a40cd4a1229e4534216863d1242206489a91ab0d26308240cc921229a0fcc60d43b38766205e04c913e8e9318e4a7d43b39f9e3b54722842d076644d43a487b30312067c8d5856b079e0f1c817910526da16343f3922f0e1e0acc2e1825718711d262af8ed5003a059440b88190fc622fc4d485310ad6451c1db864f0e9216ac027902f0afe009c68f914e93533b541c783a7009e00a40458f3687673f3c2af8ed5003a0ecc2ae497d917e53f48a7497b8b0e4b9a4a9c5ef1b4524861db83b1228e46ac89a44c18e1e30d206cc0d90a02321c92393230c1e147c248808d23aa26a4260480987e644d228cce4519de01d43008a772299099e3a38787267e105c247851881b3036424080d904ce28f4513880912a61b7c16c882708f60e344bd48099012254c402862519b635f403589211e6d254e4a9880982b625f44044a3d81b225fc133c26701b128d66098d8d0486336a4e8cd731b0a0dfc6b3497d96922dbc7228b8102c240bc4e98c39091e3172404cb9d18ca254a133ce4519de2bc206cc0d9248e099c3e7826701b220244be8921068e52424bec82b0e32336c6868c1302f64b92490cd0d19b6544c9728c12915f4a248a340d984ce134c06c466392560062269c10b0c1e1244094808d235d036613384d301b2198c6c688af227d22c6a658da5087a36e2457c4691ae5198e06c8267002e134c51292da81b3099c41592bb00fa126c06c88af0cc61092457c4db06f6139c00c8af11a421dc2331c26700fa042c096866325751cbe2d380728cc7127424d8e4512ba1e0c20b84ed0a0e2bc2269d2af15e1099e2698267248e274472186df115e22c45f290f50e5e139c4ff8d39021235cc6c88d7d00ea13ec3318921024122c659488b11a7125ee6b98a3d1acd22c6333907b19b606bc03a48af93a225f44bd88b10c4e4b4412b88af0d36485c04b87b3169122c65c78b2916de22c45b049d1973a254e0578d8e91e7115c03448d591e60442133c4d313a2134c92382668c170d141b5426784ce582458b8507163a1afc0068a6920f5099e269860b146a04244a98259292242fc192834504ce33cc6e38de71ba232f2133c00d19d2099c83d8a4511aa40ba4a9c3412921182e5a48259292242fc1a28b6f047e2d82269c60b164e134c5a5895296bb2bec0068b04969713fc39d87711683418c2b7926d00a928f651e8d8492a72cec283873b26b2254c3b785d70d8a17fa59dc52d173928d66a6800d1aad14b6057919e89a7182c2698b3a84cf078c0f381e904cd134e27f8ab12c124ae4719852709a6451c51a8c550fae00340888191032a14b485f4b3b8c162c9c58b86ef27161aa4283896725722ac4b048b411632371c6748d1916761b3c83d4b418a0e003458e4b178a0e259cb048b169677033419282cd200a1b6c882890f06ba212497590be96530c9c1ad912a964f2c9c30548b18cce22c2593c73b1c8a141c3b8876f0ade34842ff926d0a8a1f14730810d250a030c98b4b1d8d7e295c83d4a6994d2329252bcd5714ae33ca58bcb6f171e2d8436788b08c17182c6438af08c17182c4d48af18c0228048a64aed8b460442305caed1b22182c300914c95db38cc260d469071a130489a80af159d130671994690c1e0e3426091351ad635dc1bf8d8895d303bc88249a994fe42fc1b78e330a02183c293851f1352451c3eb8c55001a04440d481911daa447c8174a7f8a023772500ca7f1bca28046e4460b8c1635ca53fca7f197617b4652458fa13243dc8b0858f20912b8e69e80af170d2b7e6cb80af17452b6e0578a86959f54645cb4aa19a6e34f43588d3e953b46d43b98b2313b529fe2f785f31b8929d653b8a748f9b14d43e64a7d94fa2cd42f98b1a94fb17bc2f88b1c94ef29dc2f785f11af129de6ca85f31ae929d63008f6894e3136c2134a6f86be0d848544267a29e099c79b4a6b8b4a36b2534cce9035e35324cfc1af1a02058460345e98df242da2e5c5cb0bd2267a3f7c2030fdd2996170931285eb008c17a48edaaf2) (ReplayFast.packedGroup 6 0x2b040cd81851d09002e013800b00423a9c169d0b9122e0ecc04b8699079242d2010c0210d32009c1b9800b122e0924230815901120ecc1698fc91f8a0f2628991af14010b4e0ec82d3227207c4205824f106e22f42944249814a009a0dcc5131b1900962c1824929f100860058021012e3b42010c02706e6002c04680971caa39cc76781f103b2173c2af88e710d21d3c01280211da63b248e38e6482b339cc0ec8ece82630de44f340a1a3d60562005c027122e0284052800b234204c485a8fa1217242ec85b83b7003a157c3a488e10fc6229402782470052121478e4131a34211840988fc91f8e3f142e785530afe0edca7e88db120e22f40aa8247090a3c140f8840b0c2104c600e81d9227245041db8559037253f2005c00b1f4242e485d90b7003a157c0dc857f0e92496c1d383b5026242f20dcc09311b9002e0528695122e0dcc230800b1f923f1c2a9808d1e0a07c40cc8fc3076629dc127836b10764a1c46f85330e920e9c1c7400b814a07648a085590afe023479981f1033244c4127883b11be53f400583a7257e452a0ccc3b5037104c695f90b28143009c48b81310d32066405090b52172389485d863d0b9e0ecc1e481050a02110e2898a008143009c0988199014a00ac1b9846102aa208c3f180a122723f2400e804f043f0e9c1d891ab226106660138131122e02941238199008e02720ccc8d102b6087a098c19902623e8485c90bb003a157c0468442826306640138373011a04c2230d14903b23f2a221c7f51e390f262c181e1049253ca18ec14923922c8a098c15f063a3ccc0989149108253e218ec0a503b23f2c0aa81ef108102862e780a08333009c48b8199014a0c7485c90bb0c7630ac2f983b318910c760138373004e02941238199122e30ac18e83b31f9217cc6244247848e3df21b9c6550c9245221b3d3a70e7e219a0ccc027122e052405281991f423f247e58f7d090a3c140f88367043a51fc52a836b024a4b6c59f43678b1a54c40bf8be9001e17cc1d989408333009c0528637122e091c2c6848505a60c7485c8367043a51fc0cc87e7079106660a481990a6646dc04f43679c4a54c40e0836721520414a998816863b009c0528917090a0b4c2c6831d0fce0dcc10e947f07930dac0978387824a2cfa1b9d1852a6254cc0e082ad07e90d9e014801d01e2012c48d87dc863b00a400e80a503b244048a481f10283050412742d39e3a076479942479ffe0764814419986ce265445d414190761f7ca7b40d984560b4a050c1550b0607bc124402781b202840a08095004d050690b814082eb19742304141a17e009c2878fcf012e44fc0448f3702820e9c0ba8905228e19740ce831d0d56201a0bac0891e6e44fc7e790bf229e46e4325840b02ea451c34d819d186505d64f280591f9e42fc72283c907ae05d40cc8185220a40bc5a6951b028e245424f4141804e022479b8097227e3f3c85f850f16ae44d41238905228e19740ce83af063a41ec35581e702810c7642f81c703c22974817424781123cdc89f8fcf217e39148a7864b063a451c34d819d0c02091c67782d0863b27947e790bf02ea06640c29105205e051c01b95170032017c8e182ad01f257620bac567227e42fc8a7864b01123cdc12385dd02ea17fa123d0bf20f61aaca6b41758ace44fc0448f37229e102c85f81f113ca052442f85dd05a250cc30186b5021e466c932817512d6486ca8b852d205e53e4016872e8283156c9e94027a42e050476a8fcf003a091c89f8027228e1ecc1db855901163cdc01482b3aa6a013a013c247227e3b547e7801d028239143418567108a27140da8d21063a141c8a789e50bb61f1483d810d022e3dac074808b00323cdc2138027081607f40308dbb00de0e9c3f587df0099091e04c814084275294a304141a42e05020dcc01f0aae055ea82941929f9050685f8ed51c8a3f3c00e819b037244fc0a091470cba0edc2ac88a5205e051c0ab83dd06ee553c2b883c3081e126c1ce839f10f6470c8de875d0f8a02ac351854e82af05048a38ed51f9e00740dc913f076e42fc0cd85590cba22948178b57226a084c0ab8f370c2a1aaa0a0cfcf217e3b542b3824702821aac0a4885f0bba0b442ff8603021e16d44d588830a0e1cb2123c56703723f3c76a8e45235644d40ab86ab10be17741688603021e141c3a084ed27d22de20abc565227e248485f819b003a055c21f886883733b5485f8fcf033600740468f370372451c2ac82130ae22d5c1d384572a0a49b44be87e484273f3c2ac8ed5005242fc0cd801d226a4a24a82882f0fb61f943558907117e0b14a7e902f038e453a0dccfcf217e159c34083cb0bfe49b489a85dd229e159483d86ab102a505a0a0c19b100d0286050809502810596159849e828302848a690bf028205140b28097240a451c34e8191034e40bc8828037050e1db414f828514a214c413c801923861f9c0554165a17e453404b913f0cae481434e91ed101230aa0a0d0bf014239147e78141033206740c29105228e40bc01b9517169a0ac461e82d700bd05068a690bf1f9e076440340a19daa05940dc9205228e091c0cb81ab054247b414f902f220a454489a853110a609e41428373003e084c83d90eb1ed63cdc0a0806101420e1c01493aa848f48140a28ed5229a091c04c83dd06ee1fdc25c88eb2619))) (q (ReplayFast.packedGroup 6 0x1f0413342698ada1702110c12f189a002c09782690d3a11342298023216e009c3138e25217214040e183ab28d242cc1c290bd050e42a437d82210221070e48b81c30753043c49b8b8a870b1bd43a78373110237321b9c6f50e9e36d2134c00b04d204ba110c19503563ffc3318ea6825f08844db83a9025e009c00580230442158485c86230c5218741b9869d216e005c3768027070a42f4392874f012e47b41428ea721663d6c1da86b887ab06c4753412f844226dc09783a9804e008ca4490b914ee02921c8cd751af21e4c6b9412f804e002c011822106e61a7485b8561217218b409783912166189400b861f0c320e144088a1b2a290dce011800b0cea42d485c8221004e15842df839121660fcc3168373103619d425786190b72161c1c290bd075209fcae342218046009c005855d07aa08843ae83d5044242e4395873f216d0f56110891709820f522afc1891d4d0f563d98221a1721cb432690b70e5642e4396864d216e522432990b5122e3e842af863304423ffc22d83d51d4e062430a455d8016189c2ae80232172002c01387b329220dbc90286e10b3a42dc34e83ab216620467ff80971022029440e8ea69023233c0468c808abb002c31380230016009c2af8811216e1a742ae8c090c2a233c8268097011a3a9c78e8c81035607e4854859d21612046902855e901f36746d087911b4518b60a28149122d070e48b85e30385008ea4480228a13073c8304243848606140c88fc684873df40ce902681c3481414f82e30d961c92011c0e10d760384011800b004e090c30582430c66005c31686310ac21b7c1c291ed240a4d542848723098a116c6bf8d871aea4e546b44243936e28d47158243182a08fc05242438f26090c60c4561922e178c46783bd013d0386011800b004e203c0a2872b0a122044280860f2b3646bc246848f0922005c052829f012e02342b08279050a14c4299811b0c6a13ac8e18785008a03844e948118c22156c052836b047e0d14169480f922e178c4078917014a233c112836b12da304c122855a901f1f0446748098f1e36423e0c60f091e1d6404f42678a02245c2f18587239e070c08782670f0246bc28e848b2601099e3a3826726c64cfa3d9c9170bc623940e1472b8ada48022e0ce330b81142632a865b22810e462bc8390825f1b7c4a58287104d008e09789b7001604bc01385090d3a4814011455f919e245a284c625002e187c30c8023028a14243138023119e051433a8625002e1b7c30f86190c0e0dcc1c28723011a132450d951503c6335c66a8cd319b2035c56245099112252a1c2c145111104be2af8385240a1b841d5812e870b002c3138027248e3024052824b847e1852097d2050d3a0dbc00594910b3a18dc0138097011a0a1c052829f050a14cc13c838515b204bc296824b0a123b22097c12f0dea0442331c5912a1d078e2ea8f1703c63c3a2eac1e71309157e0058023004d1306112836a870b4a1ca4842f7876a5412134c675235d008e8e689168017009c00582690cc60bdc90390b92ade008c171836f004742ec31d930b145a30541c28023050e42f43a78d94804742dc98584e70dbe42ec854872b004606ac24694c71d4d0e1627381450ada16dc75e83ab0b1642cc1c28423011a10aa1c2c45b216a36ec1f98dc4804742dc3768145170a17541d5845b1eb642cc85a802307e60e1217bc66304d242e401390bb0c76002c2af90b70f661cbc26090a905ee1f02397ce53217a544439787c18df6364a3d9d0b9217618ec396873f0ebb13041b7473f9ca6544485e472f850e42a2396d4890ab51ad671985c88583245416046638016481434a4615982630643c88c16872311ec1c84611a4d231022eac28b0e4916d61aa8b7e8b071234247859727190dce25d8505115509a6013800b04d2157c04b869506e646bc14f85330aee1db42da836f06d60b8c94385828b6b156c985872509ba13aca9d4583868a02240ac82d399ee33c43c88cf884d3002c013855f04d1092e308824b03524512134c69506e60514052829f0a6214cc29b85770eda160c14282690b6a0b4c171836b250e2b6461d852d1d2a073c76742d38eda0dcc2ea82d30ab517563b69323190e17522dac3730d2a160c2da82d506d60d140be461184961d3c0d491408b6b1db405283730b6a0b943b68d95160629d4074824a8bab30546ca8b031ad2012412545b58ab61404643851f22420ba4046809f0492056466e4583848e0dbc60a456186de29dc6c991410df644022afd20500151576309876d051649222adc96d1b1914b60d4818f204d14a61258ed30a1339942b08eb489830a1c3b642d38ff64c2a12fc74f0ac1092e767874f1da509260b98662848f091c76681a521fd091e0d481a71d7107a62c687210981056612f81e903ce3cd2097d0732282092c798400b8016056416980268017009c0ac89171f42002c75381891ffe068c85b819f21520f242c687e71a82092478e90b1025e42e20acc00b004e09240ac8917012e0ecc34c91af088606142948509048d110e7e484431f8914a60ce851983b245020acc0270492245c005802108c205640cd81a51f6a0f242c687e7090a51fc7828fc9004e245c097c12f06d604945cb83b30be62e8a284d5170b1a543c10e8b7e88c3118473981a91f8d11860ce819b1d990f2610e95328043) (q (ReplayFast.packedGroup 6 0x110a329c6eb257900e6943836a806b00d401c41e383c63202305c60b0c2918a673086148b5b16b40c8818f1d99157e010855f1f410b4e31482d28c230a7c90285770e4918266bc8d730f2235da2dec8111455152660a8c130f2a305a1b3c367182911369ac821917bd110e02086a487f316f4686436798261e4c60c425f8ada1c92110c6df0c5904bea50897523e204ba098cb35165a1e44599412f92ea113205ac54906f622b4098400b801604bc05a822104be096c34f826985aa3aea12fc221016a04bc902800b004e0a8412d91ed053e1db4070808b0132025429985510eb6071430882d307f2097c3d08c57032a4092110c00b004e04bc11082150422094c8ac872c844304bc04c8027025e02d4902875b00160a8404a82530e5a088460a41019186040205ac12f013209a405a800b025e094c3298027025e002c05a826904a61b8405280950c120d9c22189f10cc654c40e1874f0c3a144c0d18c4086cf02d4134812f004e002c12986e1011631c404a8609014a141c3b687710d8e1b141d9836709ce483c0e1874f0c3a109c1ee8dbb076e36b2370c6e10ca71644116951502fe0d0437580430f0a139c2ef949a8c13002c013812f2912184446184af2a620d743974367828e16341b34269801604bc12d802700161cb405a812f03ff0854108915881eb2fac3c98bf0816b04bc04a8027014a205c097808b013202d437094a10046070c3a786090ca6144c7e49075031207d45f540b5825e02d404c8027014a205c07a800b03fe008c0e18513148e310416e880e83e7418488081d31f6903d60978099004e522413488170c5204bc37094a10eb602d400585c91452022c07a81f3014a49a41a0833b004628044cf907489831304765462987ae33cc3c98cfa87af1e543c78cf484d3002ca4480b5025e205c01382d301160254308880f06ba07cca50862883ff528413440f5873607fc38c81f3084a0d741a0878109b613a4407811b07ae03d497b4817816a094c09740b5801604bc05a825a8e5b1cb4a44880992da20246c74815a04a41c40fb913a902328943c98a32816b02d404c812e901f203c7fd9012901f203c0c492f91f69203e73981871d711f068158fcb03123b423adc75b2272193489b475b8ca619648a046e18dc244ec31d91388dc3191c3299148816b04bc013800b0dc202d40528023038602543a785132912110c3ad8189186230542198c288dc352841058787236e2c8a05ac00b004e04bc0528023038602543a785130dc202d48d5861d0aba196460a46e18762367460f83f30dc11cfe78281891e1d13067e2818920490e167e581d320ed088612f8724816b0884898400b8016096405a40b7816e0e121fcc3dd07f241bc81184c11e5e07d429443f9816e203c40a83f320ea3ccc8148d251d9d0e1689783b71d9107ce0f9873e816f0ebc1d88ecc816b02dc013800b070a522433b867d294220441fc82150d3e0a848f680b506e70b6439240b587ba056c3e09137016a44e4896913d076a0dca3e0c5131ae620543e0906f22661bd452b4815a2820fcc89747a18f42404a408c027016e002c1c294a1028a522433b867d05420a7c29b8627012a022c206881117ce18540f9872514361cfc13c835b0efe043c18b4811a3da0f7401384c104be1c946048c570f8202d40cb90248f83144c1d78d6684bf47b4142827904bd02de0058259004e002c05b83848ebb3cc40c58f048c3b18748a040b7a94219f431386250eba08b4a8a80b70f822f9c05281c30c12144ca8447c18eba189ca8a822d016e0fe4a5086770cfa1cbc2ce87c1014a182435c81250a262e723e0d1371f8a068c76547b3812a15723aec0950c4e5284a4486770cfa15745f3808b014a070c01186090a2607d46228c290be641d20ffc0091bf207d470641f383fe3c3c0f98f1683ff07fc0fc8ff08e9f39cc76781d31d291cfe796902103ea41b20e1c1c322710e16a4483848e5f1cbc7e38e7303563ed2397c72f033e0684766472fa1fe068c75c472ba28641cc0fe8f308dc306247e446b9a0da3f040e991268d3f05f433ac531053d188e06487f68afb123c6304385870a002c90286228a532fbc5f5879117e1097e26085290afa065c8a091451ece097c873457da05240b47a8825f201d15762ae857c8cc754f40be462d8f0631747b14629a36e3d8c3c34385804e002c1c2862381321a4a011c023205118767e381d320e515762ae818b032e39ca304cf330b833c140e98f168ac33a5476881fd1ca915767e38ecd0312409a260d12f1d92065c81142018982080481581f320ed1306836912903ee4082257c52b16fe1e242478c38840308040fd8ff0889b2c8c3c34385814a095c12c868f13ca022c1c2844d229244e483a8f330a2607f460489e325a111364f281c30a2611342df91ab04420fcc52692d0889b30246b9852b04ce0fcc0a395310442245437591d123550e1604a82570d1e27940a481c50ffe07048c285330a764b4408785c718ba226c2478499297d09a64ba81c084cf099c8158ff103fa3c3a133c2670c1207dc79a4267a0ee080c78b42219f86074c83741c3a0e2074c7e240239efa074c7f8400b825e002c27f8736801708840978023004e002c280869f2172099c85b864d0e5e245c2f185011c4a09a43e081c284d3245c31988ce84cf161c13489170bc6) (ReplayFast.packedGroup 6 0x84412b825303ed004e00592170026023c09e885f02b2036434d809708c2113206cc13d0042004c00586810b1a036209ec08f0026058c00592170042051c0a9813d0d36025c23081b90c1504f6009802100161a0445b813c82a70784047801302c618dc00592170042051c3768a2725a20b4434d8457012e2d5c23080a5293a098c1d2413daa2e0272047c013001600842c8866f011e0366a87809c811f189c009c00b242e008406c885f0026056429486e1011e0b4c46181530d49004e06c800b242e00842eb85912a2a18d4a87817f002604f423081690a920f544b241698bae05a42fd836705ba4a2a0b4c591028e05a42ce8bde827b175c2b3813d0abd054e2c685672a1654c42e2804105ba1b8c26284d681b3002c90b800b0c020084b04873b0572036429585b526b239842a48617091e118401b8ce481b31cecb0480210016175c11580d917be1e149d385490dd65494230413d8b22051ca4688e902a61f9c09e457f8a76180a080c52b04a6230c080852902fa137427585310f91156e7e58f0503fa3e32294c6531cc10be610a9515156218020a9c44b2666131429684db05f104f60a988e9027a1c3c39092f687ab0d044e9426384c622fc41f824f07aa3c72100c201087610c46b143a59f86156c85942638aae16bc2d483b50afe3b42121d28b142d03662c881470c6603620b4c2630e49008601081690c4e002c3358671074a485c42f80890486078c226cbe700a21c641b7852905ce2a621d2c02102d21894313800b0cde19ac338921710be11341d2872e889b113401081690c4e002c42f92170ce219ac1d286250cde0dac1a38087007e0f0c1ee80a5029e02dc2898c1e889b00840b4800b0ce219bc04e416982d211341b3800b0baa17e490b87b28bf305a422685f906cd1756010800b0abe11360b4800b242e113430b85490f66090a226c00b02d2113490b873b0042175c39f8243132618c43a1808d0baa269c28391a713dd18c60b4800b242e113412189930e7600842eb86330c62005c498474390be078c5f3444d889a096a39fc021120a002a2afc5d717a513066dd8dad1b8a10bc6e943d38a0e0434276416980161804005802111e205a490b85d72572253c1ae808b012a203c260948d0e7e0f4c3d044c180164ae41ae928b24d90f4e62b86fb022105a61e981690042002ca4685d504ce090c4b2834706de0b8432c43d382d2002c01085d7098224142ea824307a6266495786588983175c2b985fb13461b7c4bd84c525a5106e8378f5708d641e20b4c8f10016008441a800b004223c40b484c108361d0c121855f0e7d1d0e00580210ae649b239fcbef17da1e545f544c18b0e054a0b4c169001600842eb89a307a713042fd41698dbe002c01085d70ace161c0b483d325a617ea396c6df1425197e89b8ecb076a44b232cd483188117562ea865f0cb242da2fcc2670485175685a865b226d16b66cc88b08abf217c0f1455b839641ba296c37906f6290a010c00b004214b44ba82d08a5b156c00580210a5a03d436f8c5d05a1156e005802110be289c168452d85a217742ff856f23351306171928a8847141cabb43a58b5a3ffc2d6852d1d090e860c6819121fd0bfe211889907424e32010c02104cf485c00542338a262892100cd67085e35f20fbd159243203d6404855a813730244ee87c68043008407a82010136023c0f181f7011a099c40a409b81ea08cc04d42678cbe144c620420181ea008404d8a5500a208cc10089e122b20d1c54c81e3011a1a6c40a92d10a262682100c52903c608040fb85d512ea230c1a3808d064a20542898c4517f22d24603924d0212200442c80a484670d1411941b991ee398207ac02101360964129808f0116099a047cbeb17da03d43ca935917dd00860dc808f0042025c04483a503c608d417f85132176197c678408f813606e4129808f012a1f0426082ff8c8e144c678408f84ce0804047835d101d0be613191c08373026c0058051037200841218681074a02240f1823506d60dbc19283470a260b8c5b78cf513c60b1c005868113ca159c4ba88c319e6332c66886db0e6a033c08482ff04ba180c2ec95db0f06016424e80192386498c05541b984b2026e0dc809b06ce4d642a4409b813606e42af81e3046a1b820dcc09b0e5a06e452a85f917ce18540f1955f011a1d0c34d899305f117e60dc8a55001617dc2fc93591326497431441b98e5a026c005802104861a044f281b90e7e02240f141b98016026c121868113ca1cb40dc81e31cc2277447b41f79ffe41340fb90ba8e7f30244ee92d08e5b026c11a872d00fe0234397c0a529da053a396c09b046a157e0448020874b42d450290248487090c7ff948f216d00862af80211ffd06e605280890abe0e947be409b8116099c04d81b90dc324bc9ac893483732f9c00586890d061cb451d81b908161d7478741b980161a0c3448a3b0a26278c67587c7084e283c604409b84ae06e404d873f012a39520dcc367089a152204dc2570dc21574396809b1476191c0dc46e18dc202543e046e18016095c39786e10983026404a84c08dc3191c370472f8ace4394a94472da056450c0c58fca8dc3102c6bf46c58ada110e221953082b305645104247848e42dc85481ab1d4d1a96a86846188c23e8475381a3216d135e0b884d71c49110e2c6950b0086)))) (q (q (ReplayFast.packedGroup 6 0x2acc1bf8ab482cf201c01880a50dce210c1918133155e428c5568aab157a2acc8e986a502ce231430390f9156d0c8e40380a515022d4c5a88b5905920584024881c86331d1c08793b7062e0d3c08242fb867e25844b189892619095606484bd1d160b845b28377080905a625184f105f500c603a8319281a149c03c80a500622a0455f800d156900c618c87a904d2149c0188b7d059e201a018c3190f5238cc5d582290a4e00c4654838d12b60952018c3190f5209a4a0680a500620fb45a9403186320c8c5d582290d621ea4307848f0a02029480293f7121e02b4424811b09d61e14192834502d200c40b08806863301d422480a5197a0c645b0800d19490c6618c882b13962734931431993962734997882b06322aec4e589cd014a4674192852509620064495922518da097406682cd0db622cc80244b193962734358930f04510c664e589cd014a030c18c8ca501fa204c1328cbd001a2d82224c0a50f460b8c0688abb072a09a41a28c6d0062201c1648161103a407c024929914f1034619782e301861324224829f01a10e564d7807486330b8403a42e786ee1ebca358a60845f1aa43aa8a36845308bc6598075281a08a45af422f845e2d7c93a8c6b063201d2117c2e718d608bc03a42e7939e0e52114c0a51966149c1148cb6845f22045af8817195a0e54404881b014a12c450182c705ce325c65b8807087608ba440c9c9138e518a258c9c7139212c44098cb68963201c06189c71392016c64b85a50962206c05280fd2b7232cc21d94651192230496380c518d521f636d9210902f220462c89c9138e518c5af887d192e10d403581331572585c06282e1011254344038c6b012a025c4098f270596205a440c9c9138e518c5af8253068a48f41ca487da64632ccb0c8ab91392271c099946316bd195611e86550f9521a60ed81cf20e641e437c906090cf0eec0e681db21351fbe94987ef1fda07547cd47ef83a2077484d465f80c21fba321c643219a435431e90d68c87197c327864321b5197e32f90ce8f971f2c3258657230d1956322865d22f911c63248655230d0c8652c8471064239da42ec1d51e0121664b98a9503aa26c2429c83b046d211e0e089da908b15b475048418bde2c9241fc17d20351cae3958b32907701fc51f42b5856a0a3a41cc00d1a3120be2d18db4903b407ca868ec49033407c747819f1f0d205e7888f1f1e4e063408842fb8bda0beca3042bb895a518415d88c68e33193c85b434386861c623d9c7b3171e1ecc668832d1a0120560c38e7c902313cc3d8480989e613c440d480181ba2eca3f3cd57171e00346a647c7969e31140998aa88f83172c8a347b38f662e041958cca8f670ca442347a1a1de0bcc84047958ea63be23aecd550f1e355a38cc7191a4d1d6e19d8da88e972cbc8b88a8e8e932f1c6e4800d1bcd1d0e46a8b488e7f0374615472f89ea1e449e28a890e57037458d4719868649c205ac01700fe14dc05a470b898e1722382c43b29751c060a592ac8dc31c2c97846a5a3a611042d1885c8ccb19943c887951ab919966ad8d5e8687048c3c987951a5d02061a180808cbf18e486845f9829614e40a2854b0dae0a3a21cc439087e17e221ccb1b08722c52329c44b149118d622b8698840f08fc103417b86a205ea318d5152a621a52209d311220905ee209817b062918a627b92ee89f310bc27c41b98f3206e2296c52d265d0be621782f882d30b340b444c18b5a13021e9c46507a506660d481988aa7154c3a44265812e0224296840c81a309940684617832e2292034d57100d1080e10188a28c1b26444ce416d832205b2305c74b191d17e62188b208bab1e4c332400b801642fa2e5c78d001502463cc873b10f202422dac7052b9a0e8c02f45af9eba432c23590dc8b5309041228be68b3b128ca80457f8dbe292c35e8a4e8abf1e4c2af45618f3e0b643758a1b252a572a2afd55d294a556a208c4390c1a10422adc2c928d914fe084853e8a9304cc5d1453f865638d2204c4fb081109562e480a504aa395c95a45298f1e003227cc37f094a0e5c2e542f986fe13dc17c44d782c24022257c78f1ae9113698c891f0e490fde1bf8af887ab0f9c1cb842f24be22341fb43a5894a29ea17cc39712250b763c78d3a82c713e40b142b98bde17cc5d942b181ca3a5c1648d1084cf305c0578b3e84c72b6c5824229801a206a0fbc5332891060e6bb80af172d05eeaac942e8103509404041698db64c720b2cb331522003458d416389f6206a0acce97127d054e5ae8a86827b1404965851a820310a4213848d09b6146a013c02903790086013800b8042022c005402180160224010800b045a00f4080813d2a16054c133846106ce023434d41538042002c09e822d0a5104f6010800b045a16d4010800b0452051c35985310a7e22ea080c02100160dbc0c1836a81b31bac38040b7816e197a04dc5310afd023e1588164802715cc301400b8042051c00592170026026404a852d011e217c06c81010ce2096409e809b0ab61cac2b081a30c5223dc30a413d8026040412c800b0ce2008404c852d011e051c0dc84af100a4c2c27585d9027a0abc9458602827b05ec1ad80412671040600580210026023c12d82f9020103660a3858d0ace542ca9886830b8a48e4021825b125a0b74aa78a610c01023e0098021042a) (q (ReplayFast.packedGroup 6 0x17a485448d5a0b2412c37c905491a3075474848c3a2be41f40ea9124917b1cac45d80dd27ae378a45dcbb30266371245acb4302662a7a459c1d520a922c6283811b242e0a7c2bb92ce915b172c8a648ab82322f0a441d1391f8a076485a45b5910616d200bc0172c15229e00b8a5a914b005c9874083802e020a040c0170101158600b85609147005c4794243802e090a17fc01705fd06e600b81b88493005c1244583802e160a450c01728cd0c7600b831c8583005c1604899802e343a206c0170819222e00b8a168dbb005c36e46e5802e1b92444c0171175220600b8b8490cf005c4854847802e2ee2421c0171a0520be00b898c903b005c98a4819802e228240bc01725a1205600b8eec9027005c97f45b7802e16da403c01711f911fe00b847e9003005caff4383802e0e0a200c01708010e0600b83808fe7005c88545bb802e16ea051c01701451f4600b935c8f77005c8de47b1802e4bea3c2c01712291d7600b92268e7f005c986473d802e510239cc01719151cd600b92da8e5f005c3dd4729802e2f6a382c01712010e2e00b838a8833005c20c4703802e222237fc01725091bf600b925c8dcf005c75e46d5802e470a368c0172395153e00b854e8033005c00c4631911e0bf2261d4dd1622168c55342fb887a17c48bb425584aa37a42d28db284ab168441740bb802e02ea02dd4cf05c2030c07e8095002e095491e8b6506de204c17d87a700b50bee018829500a6345494389da80b718c402d9616857f07346ec4103a1aa0bec856405b802e1b4414f856d0ae6051402d810310260afc0188095012e02241b7811124161e34214873f0982468432181db2ad5040e00b84c3252e040c04b838a8da30a7c2999287299a0712318c631012a585a352c4990e5118c61b2877d06dd0a9629c82a48bf339b47bb81931f15061e0ee85f91d82061c74645f9833e062480d45d58e520a7a15fc2bf2c2d170e2e18fe303a242422e1c1dd03aa3e522adc55b0b4616846d742bf812a0afa2adca6b1bc50afe17082be8a33156c7e38519216d156e2ad81d703ba43522adcfe303b63ea219ac1cd1cd90afe018836f06ca0afc14f85330ae615b419a928707420cf42ad905503aa42da2adc0310ab607547ff819514dd156e82581951fdd0cf6856833d21a90e862ad818d074206440ed91148ab7156c82181a72035156e0ed81cf1fe115360ea9050867b06548044335857e0a7c29883352a1e585a19ac2bf053e0d94298833d0a990afe1b282bf0ab60fb494385330a7617542e182f1043a05f419a84bc8bab005c0a488128ab70afca6786008a9b1744b0b4545977e00346ed4537813639a2292cfcd1fd6076c7d744f182fa026c31844bd908e00c220ec30306c908de20e8236896346dc36f87be8957005ca1c44a79032129c0c98814894f3b140c48fbe882322d459842b985721042241c6650eba356223ace0309d911264008bc888232f2c2f88bb6880b05240a5830e87e31d1c36a413d8116026409e43ed93b600c21e8cfdb1fbe1d947f043bb8e821b521cac501283d0dee298945a86f31d047b1405b802e016a1bbc01710250cfe14f8d42818b570414f85350da20312109c2130ba90c8e3be90da85f71be486e42bb88764dd205ac2d504ed005e1bd8379002e524c05a84a70e7102d62a2854d057602d40e242bb806214dc14f89da85233ac41da90ca845312aca2f4167875e3b6a084c1dd1f61034643383bb20b6075486f40c584ee0a42052cd371a620dfc6994075824a26b2018c07501a20314018850f0212141c9c592af018e259c3688377095208a4957832327161aa4028879d0a0e00c428780a507a249b42ff954f01ba0db42958e610a8a1f14a308395091e126436c91c3119201644609366821303440628981021256c490f922309d2043419f837705761aa40b38806857703241b88bd1123216141c78a830525059e19182fb072a0aec0b342fb806212b427a80a508761c142d288c5118e232463a859511821bfc37e82cf09062a0455787f30e6a0fc20b3c323261a00c427a81670fa22ab436d82cb112a10b4218942b156d059e018813302ce2d4c37582fa82132604068810901a203142fc832305aa1cf2084c229018a00c40528109072a0f441b686b113aa518c1bb43d19386518c19f439580622acc4e0813328c62d62084c0c50062143c25482290576518c19f83770d6204221bbd3d500610cfe0188ab502662d6a15dc03106f6005c49c8def2b09042622e8031014a0cfc09982bb04b225fc56a8aaf156e1cd40848f42857700c409982bb155a143c55e843f0e5e201a15dc031026602949c082d515ba2abc15d8abc867f518c01884f5014a2a040b38b5327020b5456e8b5516c61cd40b441678062143c05286db059a1c0c3d880dd086225a2062c0c30062143c40380752c2e482c17080c5248211d40448097012a046c1b7836509b61e9c1a284251cae1724260950d132d03460b380d100e9059e03a803105c631a4191958702cd0c8e4df803082cf0b8c3d1836f047a0e541a2826918d20cbc3778981006211ec11484f108ba02944f9880702ce54c4191813316a6156c5a843238f4609a41718395068a0dbc23d822908ba00c427886ef13020cbc634823d13e6059ca9892050b32201c0528aad15562af40b0841110322adc1e8888b2072) (ReplayFast.packedGroup 6 0x12ac2bb837123da08f404a809907ba07ec17d802f0cb225b454a827f061e41746008c0305763012017c55f12a60124017843b1175254e46a8ba68abf05342af8953152a09fc187905d02662e222afc441009239da17dd1ed07ba28040338a9504fe0c3c82e8c071a8a0bec6a641fb80ca29f40fd8b19161a2a8c17dc5a305f507ee40481fb08822c944af916683f72c4c5638b09161610fc2af915d03f6422a4c5c25322c5014e0618052867f027c2998543067d25861b88c3a92af3f640ee9176901f125c249846512c11e1e246849100891ae687e911103ba3ee22fcc9570d71170678585c103ba1e1a0c9c1f3101e061c41a85f9032607547c241c38386262c0ea81dd1f25262e84581d11fb521763a7819f1f9120d673681d51cf51e1e42e8f0a8a43450476781ab22010f06290851f091e0f023adc78914161e1a27fc75b06d60d1425e860109fe0154a09883493130dac3ad834511c212f24c3c0b50525261684b914903a23fa24a9c5f112a52606051839492ff2d0430049678c02176c92b89f6860f1ffc18381c08de700c44b38a7c8c3b170c30e43e387c61bcc1ea497d8f9a018a209c413262243fc37a910292db17bc4c5496b83ae3e3a4abc95703aa07447e849579f1e077483f46cf8d9e12f21bcc50706f21dc234ac9870d29246e5bc944f07d90bf66d8930705f91cbe283873b0f2e1cbc3b7454b8a96255a0b4c79302d1084e3c982128bab0a142ea42e785ce53120bac19102e9245e5fe891682cb007c0b24415885e1052476c14712350eee1dd88ec92d3015c36a80bb0235228636a84ec8a171cec3cc924287ab142c1ea42ff85fe2282124c1470491259601e809c85531374154493f8a7205142a3860313b50ac64bc8e6e82b30564158893e92c700244b181cd03aa38b24b1ce25039e38fa158c2b1160924be4978eaa92c3011400c4959875e0edc74c81d11ce907ce0f989591f160774833495983a207547de4911922237fc70281db1c01244648881d703ba38b2488ce3f03b238923e1c911001238fc0e98e008f2b1f0c4ac87951df925663a887551df5255e381861a928325048674955817e00624a7c92b05d124e64a78955127239ba4aac1d903b639ca4a7ceb11cf6075c767494183ba3e9a49cc1dd1d4d24c60eb8fd4925f075c73a492183ae3f4a2cbc5730b2d174e2e9806122c9246e01e801882ab00ac0dd8154923338a42764417882e133a1dec3bd1269245e48b864b0cae464248bd1810c7e460a48ac19118cd244e1d3805e92171144a2749058f3e1b92480c43d1acd23ee262845a8dfb1bf45ff48f980ce11546ba48d580ce04cc03240b1816235ca44ccb970be22e7a2a2c5451035216e3e285710c05213602e84c908960e6c4ac83db0e3a297a258c4b126f5200e3c880ae8f9702ac00c472b88be1eec206803f1131195632a872b2186073483f472b83b6235232ad12720da073c85846438c86195432887ca8b2f15b434b453f8b2e153a293c6830d0e1c9220dc28b05024892197c28504f24892134c5cb1c8905962ab83b50c2d04c63c69405181101960188065152204c4581811300ca2a44a0685cb04d1044e0328a910062059459a831b15e6044c581416580ca2a44098c9551025048e1a884aa80cb2c0c08e812300ca143c293816480cb048c0328b35006204c4579831b04d3180453e89010e55048e0988af30836019459a8031063609a4091878d13ea2b4429f885b049a49340358b212b36172a098c065065e23ec098441b84d2048c0188065166a0bac18d83290c0229f4893834506be0d7456888ad229a12f40d79207137a23e414281c123da0a1c20d426980ca27c4134813182621caa134c7a904d10196581879d29124e2c2b786ef166658245688ab102462f64579926d0bfe39842ed849900ca4934401884d079a2a92032c06500d610ac59040dd9aea03746c946bf90ce21d214bc14b028a030c172828c818b22e41ef406780ce048c6c689f1018a378c06e8dc4818b019c091878d018a056c6f280311aaa0c6c2e540679b1a03146f28031120a0c6c6aa890b0f1a019c6c680c51bca00c4482831b1aaa280430086bf178a016c5968cf1065a244c14b8de3059a0cec966827d220d0a5e35f8bc519e20cb44898d8d018a00c44828a010c02016c596829705c61b2c6208a47053e0b2480d8fbd0cc6074483349139b1a241401880c51bca0c6c6aa86011402242c3a8833b22c1242e6c68031018a3794482831b1aaa371406e832f1bc524160628a011b8a172c0628d8d01ba18046f189018f4622b235fc9571b1903166c6879d17b23554018960919e206bc5369489234e4e2c2b785070d7e0024546854f0f8a045c6c6803117b23554b048cf1035e2ac40918a6d0f3a52248d3938b0ade49b439d8a8d0a9e176c1e98e61091e141c35f80092572310461c80c506ba27b247ed19b1e8e15bc936852b19dd23de47892b111e2290495088f380f21efa478c05b173d23ae172837691d3002447481cd03963802474ce2503a237fa136d5c90836073c136913091cf2bd418d8b3691cb379c18d8d5691c3566c4ad8601106a015246fc6010eca045c77280b50f3a2cf205ac10f021a02d246ec26b051d236e88086f9228123560ea904e9167235445990d491ab07340ed90908bd322c4145938a8207040c46a81d515b2))) (q (ReplayFast.packedGroup 6 0xf063d483c08f6b437c85f8fb103ba00c206fc0df172e2e545cd836d1739083e12b820f13761efa3cdc225119d1e0638987be8ed320bc777469584ae1a52019c033006e26e235cc201098702c45cb418783e6528488c808b1e56026435c840b012a3b040a491011c623ef4206818703820714082825b0a76173408c8637051a080c135883e830f07cc10582090986061c1c34325864a3b9c193475b80ca2c143c78b068e9f05140a483ec83d71c340f5443380ca2bf42198afa8e83130439bc8831282076c0eb8fda8107020c68e80188dfb1e6c39b46f78ade24143e446b3869e36aa32fc985070a07540ee8f98855b0e147be8f8d0cbe3f22029c2d700a508ee15582ad04751abe3a08b228cfb1d3c41a81dd03a23a7a0b5c01d02d5183e1348e0703ba3942306c7030e49182e0a481bf0df9166e247849907b64c0a2adc34f021e182c37e453d898a1c8c49e8702870b0e144c244c3a1f6441c0ee8fb68703141c1c042bb8c3a130c0d1818b0575130e261853d032e20d4739453d9eee075426544ff832a06ac73544cb9266068c0c58e8489873e147f181971cf5122e69e8ba1065234421e0c48b01320f02236c6b102210f06236848b06ba0f02245c46d09160a140a282d506d60d1434f91af012e0234280860f02361e1c36a448b931211b41ae875b002a503401886bb025e17e42618e330116172424544c38cfa46ba245c5c1292a1872243c345097911b653f8b2a87bf104c1ea81d5129a424c37b909487ab0f44511911b0dea44521e8c3d123261be48c543d18df61bdc8c443378bc6175c1f642f385c606e2051c0a302350b9e252845d09f649841ea88a908d9029617980a4836354dc04f40e38362038a158cd13059a2c1a0d8c45f0fed05762b6815c81c7124c245920501c60f7a083c5470c05005600a81b104b20d7495c860081f30f74aa783c3073e1cfa028ce7903a23a7200ad2170062005408b811905ce0dacaa988e9056200c400a81b1242e0b9c1b595530232045c47487c5020e03e404b82e3019202fc28f80510c0624fc2b383350f021a6a19ac4cb00310b9e00a81b1020e0d7c42e814910be0b4404483350cda08e401b8954820f00540d8810710ba052442f82d105ce0cd65de860085cf1a1404e80bf1075041e00a8119022e485c018836b2aa623a408382b18c02259c3574107806200540d8921706d6554c08c811711d21f1435582b10042018c16a82e3019209ec170926f017e553c028809b0c0624fc2b388a7293a041c028859b0352068c35984f11f123e947ce8faf25460cdc1da82f30ea23522083c05100621aac010811106760d141b484f10f22041c0998b4e8563485c4ad84ff0f7a1ed430040638562075c19a4015802a0b44932801505a21804533885e802b0b9c2b78015242e00c403185070eca022404b8051023626cc0a78d2112ce49b4086842710861302031c0310362485c173856f002a1f343008603127e175c1718063012e487c1b0810d0d36210c29b42e783620b9c01885070136140400a9217012e053c16a85d106c200c430686ab06d60cec1a285cb07a2144c243831b1a0205846684487890e34a21e8c51306d3311418d8c0685cf06c490b82e70f9a261c08d42e786c24eea00ac1b1242e0da416a82e305c20b9c0078015021a1cfc3d8811b12fa026c3008501052606041388361020f00c435594910042239c20883450f222b4c5548ae5020e2bda173c1b105c20b8c16a921706d200c41e88051018e34848d3855b05ce549c032954f108e15bca4e85d70986582495e858319210f460d882e105c60b5490b83690062026c3e68601127e256c1b086ab2922008419d8277052615bc03186e714c614143c1848f2582115c0a7851308210da601892170397072c1e8836901d20cd619a8e6e83971da40e580e90a79072e4bc81cb1d291da67a780e91ce50f460eb81d128850da67a681cd1e950b9e0d886010ab64eea0d8c1b127e64e2c30041b986ca00bc1b441b18ed21d941b7856f1a5a1da445a8983036206e42ff41b18ed217dc29d8507116a046c08684e913061d941b495530ade00c469686a90bd6094c04a80990116016c47085e90042109c1738e8916ae13040d881d1211e422484689730c82044a0d8c3d11e0e3f6473b8fdd1f723f4c37d8641035606c2173c5f70a760b9c25c84c52a9e400c1ee42e790f6294c9b682e7185922d63b4876506d2554c01887630a0e045c14591c7116a176c2fb87c512ee22e424982690012074404a809929260f6c2608e02916b1da42b780510bfd1da62b786030bba1da442ed21706c11da6940860082874fac0a1465986c61f142ff455f8e86196421f88b486c31e9c1b044cb80b2132c01a436186c21e74300455b86c6237c08d43638ed218021b0c02f07d90bee2ad87d6805f00bc129836106c61e8c17d81c10e8e1ffc95c810f1136071457085330232563a15cc2b914fa04cc50042fb81320bea2adc8d5098604cca59855b18850bee3d183610f52096401783630f1a0bea224c4c103850bee04a808b2572016c01886011b5642bc0f985f90386170409282b908920bec21f874916921f9c18d885c85f72d0c54582cf176900be12c802e85773a3474281d51cfd07ee7788ecd03aa3a72017c98b028a094c1b083630f1a00c48f685e900b61ea49029217053e) (q (ReplayFast.packedGroup 6 0x6a47d5417587ea027a0a1c245066e400c28c81a31f5618e47d64139922202a4455828c826b04d40cd896e826b42b40cf8faa823f0194055c28506620002032c02f06ca0004153833b0381013672581db1c6d000601780ab06ca0d1c05583c1005e09741f6874f0062016c1ba8001240a022404b956b009a019402c829f016a0064298892b02220604081c3a1067901961f692050756447c0ba88b30206415c791900921960cf42ab83af00ca532c437404d805e00c404b956b01120fb4902805b0f72013488f84c102ea100c4598103067a0192081c1cd0cba3c6c4da8ff880cb415c791900900c207d4016858100de169c761404da40a0164262829f23da1a940a1400186ea00bc12e805b01560d941f68031009a0e9c23681ab020642e471e90751d9e03c40d28065000209043ed87e10fd2202c09c8135064610e4ab5808d1e660184014811f00de1e7402d8065005e02ac1b2878d163e0d145648ad308122b0a0d5c031005e09741f680ab009a11b41d3837500b60d940d581cd20ce3a7c24c81a500ca000412087e1101604e41918439068a00c43c68ac9159613cc1f383fd111e231c884879d0f460cec25688e68647354c2258ac9087e55aa0d5c031005e09741f680ab009a11b41d3837500b60d9429a90ad20ae3ac403281ab00021f844058139064610b421f843927d22b240d78b1f284d0c8e1d38031005e0fb40d580010fb647fc02d90572ad60234791850906461e741a285d306362b4a0d5c1ab09bd01361ba802f04ba016c055836507820fb401883ab0f4e12a423e853520ae3ac48658065003e13bc5848b0d087e55ac046845b1e46100c0308029009a1f6c3f4806f0a1307f419144ef87da0eac86583b509bf481486a447d805e0fb41d5805b006211f40e68e9f0932019412084df076a481484844df80b6137a254c02f00b600c408190b91d9e03c403282410952137e1a28ac689530fb41d59131076a127690291408933419c0788e9e88fb44c420ec1cd210d0dd602d83c106ea1e9c20e446d88ae10ae90291ed07b91076018878d117a1ebc15c437584ba00bc1f6803106ea481404b849886eb00bc12e80ab06ca00c41e0805b0c6e0ae420e850706ea1bca20ec03103b618fc0e7877d20ed0dd6017803106ea03c44688ea686eb00bc018810303aa412a1b0c1db03aa3d4a118c42b06c1040e01891010a1229ba05ac3ed053e48142bb810281571e9c017825d07da0a7c2bc857706be0a1405584df08fa0f04018810f05c60b8425482d5016a1d3c36a810d02164b3c3c688bd057241743f393f1101211b420e40ab805e09741f6835f050a0a7c2bc85770a6200c490283c10e9e1e3408d84dd0a0a141ca28827905c60b5417081bb09de003c0558181093a1e9c45e82b90f1641749f8841d046218cc044808d285a0dd4ab544ef89de0b8417183c10f1a1e9c45e44ef8a0a0f04017825d07da00c417182e109520b5413c835f28a2141c2778285053e15e42bb874f0f1a18dc0dd8019057241749f8841d0fce11b642980770066181c04e842d0a2a232c47f955b048a10ac2368c04883b417432a83ed0d3e163c2ad841d0d620914088455b999e2e341968cfe8a8b073474f45359d6203c485640b5853e14d405a45259eb207347ae449988fe22cc0ed81d50c9e414a23fc47f0cae1c6223fd1370ca242d20bad0b922823ccc0ba9028857f42e48a086452291040e081842b10d20afc46d436195b20d8486e442b95b2076c0e69098883b16bcae4875506c3075482c425d90ba0b44aa9825d276d0cc61af829f0a66027c948827917ad0c2e38d849e854f00bc5dd425da42e02a209bc64f0cba42e2054c137050600bc09b86a306c200c400a89110152046c3b3850504ba09f41b2425d826e4a1c3d18d148153137c054830b016a0414a8f8276826f005409b415f8a4a2f5209bc41d005e0fb409b827b2522046c04f8543016904de018802f07da10741af8563106a0f043d3827b121a0b8417182d528fe1e3416389110296137c277850509520ae445e8bd5107e0bac138827302be1e2c23f86072ab2233c0e381e104ba04dc2168335013904de3c688bd005e00c439b80971272219c36d86f1066219844368903101a2f3c28a8839026d0976018802f05722f543c688bd0952244419a8939013a219c21685450e92145492a88c70b323a04447857b10ae30ba0afc02f083a0d7c17187a70f1a00c41e082e107da158c45e883f04e2141426d814b09321de400c88430856057c04b80590e81057e018802f0296107417083c10a0a1e9c171878d07da0d7c2b188bd05aa20fc13882c704f6243415c8bd50db2210c00c87790932127425484ef28fe097449c8045013a057c331842d0ab6219c2a287490a2a495446285a10eea212455480cd054d219e08882451eba3c8c074812515251516358881b0a8a518492a88c70b32223c42b857a9087022424c848f011a219c39b936d0b5920fe1f688350d9e027c8f290030f16190c15b808d0471158e8ce90af02f612742b148358e8e2c8a29fc5071539149629281dd03b242f220ec02f07da107401783ed0d9e027c2a1951f1a85107e29f8b9a846f127c27693ff083e08da29fd4d11b0913fe24984630a7d0686a5381a109fd20beaac86968f9310fc48047bd8fa203fa0ddd225114d05be01581bb02dd) (ReplayFast.packedGroup 6 0xdd41af955c824304840184375945e204c6cb878d0b96120469e8365863600c21afc8c70b2a0d4401881211a790d566c092bb00fa14b21a3cd971b1e467c51780c30062005c6bb8d6b0be608a421d837f11250cfe517833f0fe6363c28985cb145e467c7b28d891b2e1d4c3a880c3002e18246418d6a867f1e3407a938901ea1e34a448507145e1cec2b7833f233e25a419e433f945e204c07a433d81864c5c9d1425f905a361209cc13904be1db407a86df0f061e6c152425f8eda03d436f833d0f0504e62e5876d01ea0a942de84dd09c6139c27581390efe1d1c5b9833f0132022c08d842704be112219fc3ed046248143a882a31b29097e14f828504bd0cf63b682a501ea0cf412d876d054a03d419e89350b9608c43a8839101ea16f46ca8c851a7e2e0c4759546867b172c3b687cf044a086411887510d42551a0e4c3bd01e904ae04a8097240a0fb4095944b0c4e1a62095c03102561c44161412b8ce6025490283ed0e9e02240e488a32bb604aa0e4c031240a02541f6833d0f3200cc0189205012a24441f685e50bce22ac29d8533296a0a542e381c91a290cf690280950ce60fb4044812b838a027c41a8733069e04aa080d205012a04043a78265012e022419f834700f20cf21a3c089012a025c902874f04ca040419f80010f7e1c741bb833c867f00c439b83ed0e9e46bc0338a01067e233c8f281e1044a0daca3f8d73173a1f246c88529024a01a48cf83bd1e910cfe48b90db0c8e1ed219ec101012a1d3c0188097240a1cdc488800114ee0cf40338d730f7e2c043e484c50e3a1b84266878518260b24686433d812e4a7c99185c8820302543a78265006248141f68507076614fc4b4878d00021c443cc8b3b0062481404a891107da041404b8089264646a40fb858d0b0e027c11c8101126d0ce64938b9481831cfc06084a086630a5c475432986060d3c082811905250c8e2958104863b043c0e042f384e61c92161c2730e3a1c3c161867704ae4814347825901161edc316876d0fde197c0e185c10b96144c66d8d9103fa316a155c2ab06061f62161d20507da1d3c16191e5102d0b0e90282c305260fb42dc874f06062412161d20507da16cc2dc831d12221d3c139870f022e04644558b730bce152c2a74273a40a0a5416183ed122209cc08b811911ba2dca139d20505860fb42d985b9063a244414a8701067e0a3c139854f0bce22aa161c70110390a9e56789d102660fdca6841a18342529c15389431ce10a9e0d18338854b028c07a42a390c6196c238417382e646348c5863f21b105ce2d890df0c721944870407780ee05cc11a4299a16a1dac85d42758a72151c2fd874e84bb123c9bc41ffa27607747ee41759de2000c31e8ef282cf186c2a741438136180c3738298823f27ac73b40ab812e1ef2051c0310f1a047c055928f09d613740a180a32a761ce20a1c0ab028a028a09cc5b70e59047e055878d023e00c407080a2823f1e3494784eb09ba046c35d8bdf0f1a16f4055928f22b200c4051828b050a1c94440897a815700c43c68bdf0dbe31948ac811f0ce223bc0e0893f0f1a31945ef80ab0d764a3c2e5811f09c6137436f88ef0382456433786250ce213f427586f70e4612443728573256e053c8ce8373064e13c4a40891529d9047e5ef860081571e348ac8bdf023e02ac152411f8f1a45645ef84fd251e13ac27184dd0dee4eba055c67104e9028e3c6928f22b2177c632809f0d76172c5ef878d18ca0fb42fc82f30152028c0558d391a7e1d4c3a887932bd634ec36586e4815731945ef80a906362e8c195832919c2344c44481ff05b21b2c16140a3a51e13ac26e80a2815327f418d8a328103020476c9153076a456a040c0811dae0edc8aa40818762059a039c149127d01c61fd83fd07ce35ec1bf8d62806700cc03885e70bca02544888149000222ac174870d0e261c7c149803504e20062038c0330bc62e4a019c5e30a7602540448149000207040388033047200642e882d9129d01c60e085e3012a025c0448001043a0d5450e82e90f3e1aec38e864317b901960928b9e80030004017825d006201941af92870a6617942f3829f0271019603280970112016c3d4802f04ba1d3c018878d06ca12ac055873705c601c43d380811e463c0c0ee8f1c80e31e34018802f04ba000403287a900b6025c3a784ab06ca02aca3f80a902ea0b8c16a8737058e0224092807300e21e9c040c11f0abd01ce02d87a90f1a2dec5d88bb516861b6c28887a7117a110446b8ba526662eb2038c78d006200bc12e800100ca1ea402d80970e9e12ac1b280ab05c60b54039873700e20fccaeb94b50a321e9c0404071806209740178365015651fc05490b9214a402417682a300e101ce0e395170c861a5c45e4071805e0d9416a80ab01524b345ba400780e2001c039411f848a22f2040c55f117a091432786431f56071c0c5900880cb000412e802f023e02a43a7806501021b3c8c2943080cb000408f80a900ca0d7c0ba8835028507d6417809c82eb27e4443414380ca0d7c017923d023e01943d187a902861e9c018825d005e02a448888ab02ea1aa41494175800202a41af83f50f1a157c3a191e5058e1e7408887c70f161b6444a414384ba047c017803112721e8c3d4878d02ea1e9c0a188bc82eb000408f806506be02a40ba41ab8346))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c02081372282197404741378086000485c874f296a1c74767910114be03c40d28a9a80f7022c0218001227242e403d864b026e45248a0816f057a1c74116910120520634606843f18250af689c808b217201ec325914902de04dc8a08043000201043df877711b247ba0fec98f1ae505be89c808b00f604dc8a090b90c9645240209323253e2114aac83ec80f7022c02191390e9e010403d932300021e3406e808f91f201f44268bdc80f744c40218001227201046b483b101123b3a021d1af1159010604790b9011605bc021808f2172095ca7f914902fe14ec020834700f6542c1ee8ecf226244e41d88f330c42102c67181fd038a41d2047c3471d9e0104898807b22720ec4021801f02de023c79982bd047a0c9215ec6372a1607841ff95050fc620f4127408f847a01ec0b7822d0d2e350490283ec80f7010489883471d9e116422b8321115a450434883b5217206a40008c0a8087010489883471d9e05bc01e8f330086116419088ad22821a4433c82bd2171010e0b7803d068e02741a38ecf008244c489c83b102de00f4799804304b20c7c346867b07ba45248fd840b1ac501061a38ecf00f6450402091ed011602647e48f33227200740d1855900520edc159404180f605bc020808f064b0cf434b408f808205bc0a384570e7e0e32020c34700f605bc0218041011e115c1c683ab07da09de1c785332b62027a047cecf011e3f2413b83ec811f0eac3fb825d245d01ee1a38ecf02de38fc19091ab0ad616fc1e783c7241e0c943c6868d21721024a85951b011e44040d2842b00f60004133442b868e0c842b5920f064a1a3404e4409864215ac90783250d1a0d1c4b2816e87ff066c1fbd2051f910d1e04a8097068e04ac34b434782de00dc19ec62729fd05be31b902902de3b3c1a39131296a450419e90b9011226d4799433d867a40a21a3d02902de3b3c1a38095228205bc76790b907ee022479943f78322155c2c0816f1d9e18dc1628825117e16ac1d78393812e44e21a3d02902de04ac767433d82de0254767416f82de06240cb849d1f9105be19e816f074e0d1c89883ab1f9246ac8a083b70ab244e422c88ad0cf2452404687f51e650d1e31b8165076245041909138867b007c00e801b22623f243118f6882df00ac31b804f0fca22fc19e91410726185c0b78fc90aaa452c143828121d10cf618f86730d1a45240aa90b8864b2474456432188b21a2c456431fa48e22b2184c3a7076a0e3c89842bd8332452213bc01d227218dc8a08697076e156430b81c7205108ce2eb801283ef19c43438782831715c42a785ff0c06483c3428502821b00041b740b98ade02e40868177808a17fa086c60101730a2c2b78177042e07dc05c81770bee211a05cc0b90ade0a2c0bb82170a8e01cc28381170ec611449fe40b9851604340c581490d56053c05c80151c4e08ca05cc18b0a8e02e20c5c56f051605dc10b818b0ade05dc2a786c10c05085e23188e9029217742a7417781361d8c145856f042e19bc3408177121622aa0bbc5410a76125423288e909fe05dc42f4217821a085c086809b0ec60c7a10bc61f0d350436145856f0eca043447481f78c06062e2ec85db115504362ee80b880ef52040e6896a80ab34e41ff8d32808b062c08680090bae17dc2a38019008a21ec02a40458bba002404b80990316045c90b8547021a006408780150bae17dc2ec85430a66011403b95c104ee0a4c3978765067a0ba2022c5f70bba175c01880150316042c08780090132025c0468547021a006490b81170bb206bc192948106b621e43c2876523f201120d7c5a919ba08fc60a40558746015422d418b8a0e1f14004808d0132141c08d80310bae17742fb849311d249fc071828b20c6116a004d2a70011029604580950f0d002600495fd2a9e17642ed83d30bee151c00c887b00b224b48018b908013485c0044025a33e02bc5c381af16d100262a385f70bae17642ed80310bba0f4c1f9850707ee009408b8009115500961fb85470bee175c2ec85db002a00c42ee83d307e6053c5ab85cd0a86141c190878d0ede0af436481f711fa14ac430878324321f14ae082770bea042c18481e1042e02947c9908d21123fdc78c864103160092052c1d11fa602947d9432187ee151c2fb85d70bb2176c2998015006217741e983f30a8614ec28383470eca17141908659001311d40e8800886430a54149814f0216043c13b82d923f20254190826687ef151c2fb85d70bb2176c29983d307e6150c29d85070b9644fc71c87650f8a108c455829302160a5413b85c505b20b5c17d913687e71afc260437187a621ea1a3cfe1227e074484743158a26070a180c08914e2046a125c3ed11d21d1c0878601062e36ac18a853904961e343cf83011eca228c19ac0df015e0d1c6c4424b87da1d1c30083150ace15bca29824b2abe1b7c4a587230cde132435c814e84971aac2e58315067e1acc1f98539066a3d94451824b015e037a19ac747021e0c5c6d586b307da0fcc474824b06021aaa125c3ed0ace52742b78c090dea092c7d781d120b10c062b8856f04e20dc429c80190ace1a143bd833501f20c0404e43f38f7e03d435543bd87be0f5437d81d512990dd646787ee86bf02542154355945e363c6bb835f085a10c41aa435f945e12ac4098d971b1e042c90f8d891aee) (q (ReplayFast.packedGroup 6 0x120c5398815178e0cac2fc835d068207cc69482cb06d1039e0ea909c814305142f491ed0382039c902829f0aee0282073c031038202d40008038814302140338031005e022c04a8099140210341ee83d529660b541ae87b31185021612c808481270ef4511408f81a223942e5403980620a1c14f92050a6600e406882310b961bd44594085800202141b7407580ea07540e690ac810b0214000836b068a05143f98031050e0b8c0e080d1046248142e5875111661bd46f3408580024a04171808504b20fb2042c1490382095c04f85330a76150c19b86950c6a171a03dc1db021101d682581db20cd01be89b908903a23f62036c06d210e07447eb406d83ba07547c840658e2e1c743b64061822a1bfa027c6ab05a2289c4f4404b8d560b442ee85670c06466c05c9264808715bc1494041885e0f9c1cb845d09ee0dfc1f1402da91e42dc0c28fc6805707143ff81c1230a0c742998543113620141dd86d6804f140437e401f805601ec7998041012a02647679139005200b401392052282007c0cb852104b640a413c82090bea085483a905d037a452200fc02b012a3b3c0138043003e0632021c02b013244e404a8ecf004e48148a083b7005a01ec79980290082013c3ed890723da096c1ee81e1184204fc8d082152051009e021802b004e440404a8ecf1f92007404c913900f63ccc014819f29ee1f6c3f481e1009641d4030806f00da102c09291490432449a025c02b004e440404a8ecf1f92007403d8f330052067ca7b87db120e5284104914929f240a2013c02b1f92026489c807b1e66010c0f0804b004e40a403290752942082c8a49127081653e409288230fda001a032c02b012a3b3c02580272052078403d8f330052026489c806100ca449c10c889d22910196030801d005201d4092852300da02843f54027805601ec79980951d9e026489c8041028e08242fa821520ea449c8a481250816009c82e823b000a10a40428b44809700ac016809922720254767807b1e66010471f8189034640a48a082090bea08542c690752292009c175905d04760adc0f48c350e160ba2021c02d0056010412d402d805600bc53f88ac805700ac03d8f33217200b48a481f10082010c8a082bf17da06740c881a91f9240a476786752a1d010e85c80432052023c0258ecf005601ec79990b9005a45240f8804117da192c1c9404b80f63ccc01590b9005a45240f88041031e2fb4324914d000206bc01840438056010471f84430d8a14cc0e283ec805700b48a490b90e9e01ec79980f71f920fb4021864b0c9244e48a6809700023b3c0cd802b2052087489381250e7a2cfa015c0f71f9200b48a490b90086192c89c80971d9e00740cd8649229a0afc020815500560e9c07885c90e3a4402021c0f71f9200b48a490b900f63ccc0208043228206740259139081630cc8728429084e308424684db185610ec28d806680973f242ac90b9033a00b48a483ed00f63ccc0208e3d1c8238fc21680971d9e00a400e8199226230ac1fd888d02ae0e9c1dc83ad06120e3495f85310a66452c032804b01d2039c7b4925f08e61b64378816d2052027c5c98c3480cb067404987dc808703dc7e4807b1e6642e4016914903e2010403280431d9e00a400e80fb079644c40a08565220204dc2e483a7056504de38e9207115903ee8a4807b1e66010489c840b1866439410f8c208087010404b804300023052032c0f707da3f2485c807b1e6601040c2819b20523b3c10e9517012e449c1a980430002019207bc07b217200b407b9029046a03ec0c8849c81f700b407d9205057d03ee85c807b1e6601048f69205053e450429985510aee027c0b6914b128e1bb44b040f7805a452485c807b1e6601049029141057e04dc0d481a71d9e440404b91390086102c00080f7223e43946bf40f7806e01ec79980411c7e23dc07d80f7024a33941579126826f00b490282bf228201ec79990b9229204dc0b28ecf033206320b2c041012e44e461091ed075e44c209bc02d240a0afc8a09149217201ec799804121ca47b461991310816066489c80971d9d00b609b9205228200b48148591217201ec799804102ca025c2e8950f2272010c1a9822b0cba0004032912682cb00b481481c700f63ccc83a80612172079c3a78ecf005206a40b2822b224e1cf4092806d0fd220dc127865b229a000459f4165808242e409b802d2052071c83a8ecf00f602740b2837b053d05960d4807b1e6600a403081e70806112c03783ab0fd644c43ef801f05ed04de0169029038e0fb2016c137217200b4047c18507ed00b609b807b1e6600b4767920507da0cdc04f88cf012e0d341128043224e00041c3402d826e01ec799802d1c7e011c04e83cb2262007c047804b01d23da490283ed082e20d4455408f826e01ec79990b903da1f6c432920507da0cdc047413780f63ccc85c9141026e41d40c8858107da01d4893816f012e3b3c0b2865b0efa45320b2d14102ca06368f6913082df1df40214137a28242e42f1807b1e660b14410886b03da023e467809f044a0bac8938125066501ee046807a8057063c01581ef036d01ee03d808f2646036e302838c811f01ec02180010082023c3df85070e761dcc06d9330811f010c00091390082023c09b87c903f904de0338d69087635d2047c07b0116010c00091392172) (ReplayFast.packedGroup 6 0x7c1f68fa108c200740fa8457011a19e478e90bb005203ecaeb83b52836154a07dc277071903062e081c30816197a015c4b9018100560008095013229fc00a86130766141c0f9867d0fde0c5408d80f101862c0200aca7f012a02640458015081a051c0a481930fde0c544d04015800200ac08c8a7f012a00543f7860f0292041412b820901ea129c1bb8266802b00ac53f809501320052015c09501fa00aa00ac001018600540f9867d062a03c458040158232005412b94a1064500ae000898301ea29fc045840d0056551c2e5800101ea0a3412b8a7f012a02643a9831b152a061c5738b0104d60c540ac94a1044100ae14a82570fde0dd401540f58002022c53f80670fde052404a840d057244747f6953f1df5035e06b860081df14e408340d78002095c33886870d06025404c87cd0136035c2b786030a8e1d1412186e50dae03bc452887881af000404d87cd0ce21a1c3418295051e149c077949710c2345c5bf84dd2426147c0d080d681df000412b893b090231740be848f0342119c06bc61504cd024e06a920c80cf00543c685070e7652243b7856f02ed00e6000833e802b000401c842d002a0e4407a85bd0f1a024c03380fb08aa11a2049c00101ea1b7c3c6810c8073000407d878d01ea00544fd85bd08f600e409c930b01de04fc440891f028100e600080f501260a9408480f706b20d5c1fc8935160e03ec3c6801513f60d9c4e9813702c20b2480b803901ad024e04980010f1a03d436f8c5d054a0d4400a89fb039203ec089812e8073000401c80f4827f000407a813f00731c5c01c414180021e3407a801513f60e440aa91670c7645a209fc0010f1a03d400a89fb01f603be077864d0c7645e2077d17d0c8245da06bd03d0c9a40ea033c6cb0d7a1ca498584e705fd005600080f5098a0e4424884c9002a1f2425d825f027e1e341c6806702824754077815522ce17b431d8b071ada035c03e8d8282ab00044e8932510ed0506000806701ea12ec262838d0722172c26480150f9204fcaa382a70ea6459c077c0ef0271019e00080f5097613141c683910b96132400a87c9027e0a941a880672a8e0a9c3a99166827f000407a86df0f1a53242b7813e80cf000407a84c508b61e3436f8c5d0c5e18ac2de854b0e061ca4033813f80724a2a033c0010f1a019a077c00101ea131422d86330b7a18ac31787030976132424882a50efe1e3495d835b05b209bc1b9844d0e52159c00085cb01f603bc6c889d10ea21d4c8b940ef800203bc3c985488273000407a82a50f1a4c2c09c848d11f602344ae4139800203d43c6930b09d613744fd8031013204e441a811b05160fb209bc001021216f409b809300021cd4aa34137813204be01880010f1a056c1fc80f50dbe31740e489fb01f60a9453b824106ce274c26b41138002172c3a98793173a1d4407a85bd013245fc36586bd0e5235f4035808b1e81024e00085cb01f61e4c049410d80721c9a084c001066203d207dc00101ea0cc400a40f78002551a077c1130f26039e0008b0681c30004049c3651a7100e6000878d01ea00e439089fb00cf04e40184039800203d436f85cb0f1a1cb451c872309920b641b380150072359c6c885a30ea21d4c3009188807300041fc8367054a1e4caa285131ada0d642d1893523aa4aec0b09513086d005600085cb054a2f746ca835106ca34ea000c03900ce00041e0801506ba36aca508974810b01d407780a080f727a4005404f809e002e005802f80f600bc7e7407b80f620c2005c00b00f6437a02dc413077a016a01cc0390371016e1ea809300b6039a033c00100720daa02dc6f907bd00e61e0833b002900be0ec801e802b005407b8039005e522c033803101f60514902805b05c60b841ae8279050a47b40dd8259012a026415c83dd20ba0bec332918a80b700e412c81b9007203ec07b948b00ce042402d8341068a00c404a85cb240a00bc045809923da038434f83dd0cca0b4c04292690636095440f4109807203ec07b802f0062288c08680950211043601c9205005e522c018804701e20084b0b82a101c229f41e888e6821300c40108ea303aa3bea07dc0f7007200bc03380310fde026418a40f78072094c0e0408f811e007c7ab81cf1eb500e60008038814302842a28eb0814307540ed8e90811f0d84292403986de000417082e30e9e522c0338031011e028406883ed0462172c01c8751102a2f3447340a180020dac1a281c0811f00041b58287090d02162e5803124d20d041a182c90596239a033c08f00ce141c000825080cf02840428067006203dc171810d0062023c0428067014203dc17191f10371023e050808500ce00c4047802f01f6042407b812f027e1af409b8a6505be4a6a09bc031011e00bc07d8109025e1fbc2e5813703e504fe3f785cb03e61a8409bc41101e2025433e412f8062021403380a1021203dc04780fb005e1842084c08f005e522207dc02f01420214033803105c6242407b408f814200c41f6810d000217a4171808e81ef379c47285ef003d028604280f701f602840008067006203442e580310bd248141b485a11165028612980a081f706c407bc00101ee1bb4042806701f6027c19b9003054605ca07dc12f01ef028412983ec8143028425e802f2912021403380a1097a00bc01886ed03821fbc3c785cb07ae))) (q (ReplayFast.packedGroup 6 0x1f3c08580310a0e01f43a7807b0f32348203ec73b02f64ce404c808b092e126c09693fd0d4e10a4936877d06e9015600981130a8e00c40bd810b0f1a172c033844501520fac28392490e7652243b784ed0172125c99c401380621f3c0bd81c1081a1cd403e808b102602143c684d30b96004c0a7851300aa0c6c1594013905600c440980850f1a134c2e5817b00ce2554206808b04ca229c3e781c1021647d420d832f01fa54dc009823105e601d43a8816d06a9021621c88a700621f3c0bd81c110561cfc39a8265081a022c221832f12aa485c42c841b046203f43fb808504da0b2a221c03107da180433f954f00c502164158955081a022c13288a700621f3c0bd81c1065e03f490b808f010a1106073831b048510e6206808b00621f3c0bd81c109a6034490b807a886f05140a480ef0fdd10ce8ed86b482eb00c48f68099012a485c04583dd01e602dc0ba8437076245ac79d81d5210a458c0d894a10416095c1a6916d22aa18f42194437806247b404a809907ba03cc05b808b242e45dc79f81d52112458c0d8820b04ae0d340408125072505d601880950132022c90b81fb1cba458c0d894a10416095c0ba834d1db610ce09281e088570fb448d876109d9107e48883188827046c6a886d482d31cc4356816887370e6c0794411897e03ca204c395096e51a43bd872a87ff493c07943f9a0de41c41d883af1d2a41cc902867f004904de2df879f12961b7c2628a79026e1b2c29e853b1115009604a83ec8003000401242a780020a9a1aac00106a90cd6000833480ab000402a43f7800216a21f1c001083d092e000824a87bf00043e4420f8002083a038c00100e1037e00080de87af0004aa143d580022b7a16ec00105b90f4600086b8879f00045ee43cb80021d6a1e0c00108650ef600084c2877300043c043ad80022f9a0acc00102b10e8e000894e8163000405843a1800255121c9c00111310e460008802870f0004479437b800212c206ec00101b9099e000826681230004048437380021672131c00104c5054e0008152830700040c14201800208021b7c00129d90dae000860886d300045504367800218521b0c00115c50d760008a7686b70004504432780020c9a1acc00118110d5e0009548815f000405743538002164a1a8c00124a10d1e00094d0868b00045154343800228621a0c00118250cfe0008992867b0004512425b8002096a19dc00112890ce60008d1286670004606432b800235ba192c001172d0c8e0008d76864300046ba431f800235ca18ac00114290c260008d8085ff00046bd42fb8002335a17bc00115f90ba60008c0e85c7000469a42e180022e6216ac0011af90b4e0008d368597000457f42c98002342a162c0011b090b0e0008d88857f000450f42bd80021efa15cc0011b050ade0008d94856700046c842b18002362a152c0011b2d0a8e0008d78852b000459f427780023042137c00115f5097e0008b0484b30004580425580022a6a129c0011a7909460008cfc849f0004699424380022b9a11dc0011a7108b600089fc844300048cf421f8002335210cc00119b108560008cda83fb000456241ef8002337a0f6c0011741079e0008b9c83c300045cf41c980022e6a0dec001170d06ee0008b68837300045d141b780022a1a0d7c00106b506960008d92834700046c7419f8002361a0cdc0011a7d066638b82c28327169407940a9800202a20c3c05d01e5061620a8cc70c7228c2031c06302630f7407940ab828a030c05581bb04ca09e407e40ab800247b474581870362030c9029217028a01e40c287f30322005c055848b0caa04c41ad4185828a0612081c1030742153485940ab800206c490b8187016a09e416b829f0a6247b474580c3240a051403c86ed002e06ec0c980ab011a025c2468491027e57440be813183c204c419a419380021a7434b877d0c4e0c9c32a41878002030c90291ed028a095c04a80990116005c1cc840d01e60c9c1ad808082df4ddc079413d800212bc6bb4139915e1a1405b41218b9644d2089c13d0062108403940f38002064c0c38a1101e635ac0898b95100602bc6b687f300cd044e00081931ac2044c3e48201088a35a2089c00124ea28440cf80011ac228444528d6501e635ac68286db0326061c3c886b11bae2042079c0010326061c08981391ada0664079847b1a6216742228d6102de04841b285ca824344244638595024106660c981988273000408981931422066c40c813883370004508881282270004508819b172a044c0cfc8131ad9044e000819b172a042c508819f0226046a0cfc00103362e540008d610326019c0c38d690a0a1674a3088c70b2a284409181211a61066e0c9811d03330cc409c41938d76000403c8af91ac2064c5ca8d6b0b261e34280850f0a3e11646b48529125235b20cbc31b003d064e00083951422044a0c8c2970e09063622891fb084e0e8c26d8b710235061e0008d66830b24ac16b80c30dfe03f20b9c0010f7e00820b7c0011ac505b600082b0828319fc340814082cb42d475383b1216505860168fff033a3df20abc00105d1018e0a7949d076e018c05b4155813e0fb20a0d1351daa0ec489f413f8daa1f2a09cc0010672359a09bc94b0c3e1864381412f80022b5a089c82b12a904360008d0c82130004683410780022fca014cea7216e) (q (ReplayFast.packedGroup 6 0x16002843300410026063810b070a026400f81d30216007433e907101160022063cfcb003a3f0c06d810b1ce6031c0bdc0990385031e00f8871018d059600e80850215036e00e810b0052036c042c0990109036e2b3818c818f022c7824029803a042c34486830109007600e810b0052095c8f680c70b960264003826906ea1fbc349856b081e0412063c02908b2001c96e80da805b1cec3b94029803a00b4063920f0aea00a2063c01d06ba007a016c505018e00b40b2932308f60af2016c10b01324afc00e8605005a008200ec571021600740c686890d060f0a00ecb570ae2042c1cf839d078e0f140c682570d0e05fc00e410b82f6042caa7845f0ae22d5c0c6818100e6062c0d383c30cfe4c8c902819c834f05ec085845716ad062e2b8840f073e1b5442d418182f6042c5ab95fd2a9d042e0c0817b12fe05ec0858459248e19fc042410b82f6172c08580f308ae0b6c1a4818b010a5484027419d8b96013a0c6c5ff008a18020bdc17b000e46bc010418ba40a02120bdc17b08b2172c0c58007009d062e0bd8457075648140bd84590b96115c0798007115d05ee3a787350316007c0bd835d0be2009c1de418b80f20606003802082f71d3c39a809306b900b623d802c82db141c4504165919a00820b0c6af0ee5007600e80f3248e172c3e08ed5076e44fa00ec3a7010a18dc92391ed0b961f047e78ed5205e156400e8616828303dc11080af037a3dcc0e44139842a07f409981ba81f30bc41eb402d857a00a639d91ee801341bc4388f16800f00140048007012a1a443468085187e030c4714007800e1d3c0048005003e228c0188f6501e60e34014812b012e1a5c09681cf07f201848f240298012001c3a78f65000a228c1c680f300f200c4016868b0052030c45880ab02024d4c98b8350805300c400f802903b203e2080c0c301ba03f207cc9390a320ed47e140dd8156458c13c82a92b7500b60168084801300142378008805b00c40028007003e1a34095920502ca24e439b81d907623f0a004c013000a00c4003801f0f3202ca002c007003e1e34018801301f201e4002834511d60372002c007003e00c40098393000e007c01885f1005a004c07c878d015e0c5419983230fa2002400240f986ba024c2f8878d00860c7c3d681828087143c1de402d800e007c0188013012a1d3c01680430a1e02de1e785f10779010e00f8031002602543a7802d06ba0404021809392520f3a016c9690a0e0d72004c71d06210016003801f008613240048eb70b4603cc016809907c20f7400291ed0995010e04b809508fd002626480071d6e07ac0048175005b0b9412340099c7611842ae80990126548c8d04007800e18040048567000e05da004c043001200b404e8007242e1e3423080130c02469c1b18d21008a1d840c585ff016e03e41df8797027104ee0798333068209dc318837310124bb209cc0f3022202bc5a187d7168e0dfc89740f98f1a00b4004921708c2004c07c84c904cd03e60218009005a027428b921708c2004c1eb40b78896513c1b884b304cd002601680070132002405d8084801302640038601001206d2016c095012e02dc00392170f1a004c30091a701760d8c69080090eca1d842ff856701f200b41338255052a1eb40998340805b004c0188097005a0914712812d053242dc7ff80f3038e168401b85d12a1e4c8c11080190daa1b8c3c2822b27d608da07cd063079d02de00383631a4225a2021c0070112023402180f316ae02dc8d38e8880870234044800701f20f742b3804281f3023400380bb8ae2010e30080090bfd001e3c6867f0d0a1a1c00380890062010c5ab954f01f212e459c80728087042c09840078f1a19b433f86850d0e010c003809d002604e413380570d0a19b414b87ab06ee25a405d86d501361c3426c8301027504e60098255052a099c099929f0681010e09c809d216e485c0b08037028e010a09cd0b51e3a42ec20580130666099c174929f21ca0d0421d80f2825f099c94f836e800f19fc3369217047a11840168007033a409c0a380370112010e018801912aa20040214007847a19fc90b8461005a19b47e58fc71efa069c01b8fb501123c140f8866d242e3f2c3428fc51e0a102c33f8fc7000e04bc7c640079e0a18dc3c691ad11ea1fb400380af024a3f0415781810c421e7c184412fa42e3c140a3885f05a208741a6875d1f820494170818d0b6904b685a90b7075e42ca021d217013624ac0c0812d0bba217c168860304720c0c021412d846a078ca4e81610759042e0a0813881670ef42f980f680370a840d8811b0a0e1414280810b00261fdc26e82eb0626006c05987d101fe04fc8b1821d04461e1a059c7f7077a04b4153401b9dc645cc87880e90036346c3f880b2825b4814a1683dd027e023422b9479079e08741fb410b803e004c3fb827901fa2a541de80f708820b2c0db8259060609c41358873072204bc12f810b054e044e90289228217455c092829d1e7a23b481b40ef821e06c205cd0b30a9a432a042c3dd016e03ca03ec643079d01564a3828b24c9008e22b80f28027042c01887cf02f607040098147028a044c90f805500fa02a403980ef086e007c0119339012a026404581c30cfa1704248849b025a4db43be8429070a0ab406085ad0b9e080a03ec0550026044c2a381450a72) (ReplayFast.packedGroup 6 0x7c06f810f243e0c0c31b80f5016a038c06d84db0256025c02c803713fe00a207ac0b3003e289c06f40e98166007c06f83bd119e0714299920f01d20134153837b002a18d2074c00106f5038e059801f01be0c3413895b1021e1014948828304f6006457080b3003e037c07b81bf01c6000410780f481c7007c1de891102be4ff43a885b50bfa0f3c153838d07be04ec12295d681b70ef400292a301b30e34153804c817f043c90f87f7077a051405f811b012e136c26e89d900320164a1582a707a2459a05fc10f243e051405f827f050a0c3c06e801881af0a2c06b80c9050a02b406c80b301ee1fdc12c81b70722088408982cb04b2007c1de80f3054e31443a8917281b302cc00f80f701921fdc142827f05160ef406c80db016a0af40ae8923054e3b8c078910c81bf03dc18d8441037a04cc11d40dd8fee0ef49028059006e0a7c1538533221a43c481b916b038a027c0ca829b124a041a05ac01500e202d206dcefb01e2447206cc01f0f1a1d443ca80f12235035e2838160818f0a1414580ad04c6314408980f2803702dc03380ef243e1fdc0d683bd029a492400d80f7054e031c86f8f5d03be3ac415e80e91066194c1e0825905962f3c25194b8818f0f3c12283d6803703bc00d90ca8183124c0719582817303bc90f87f7077a115c00a8379016603dc15390cb22ea006c3a8828b22e501c60008457012e1144216807101420ef41d580f3018202b414280c900ea03c415382f7059602e40ed84148183028404780e911621acc2204071836203bc1de83ab01e6015405980f709f656c41538071219622441c4801b015a36c41f1401b828a006a05ac01500024814313869680530f44059903d219e45dc4da8f40802b005442f9163005200543ff80011222070446783bd063a108c0e29185020a1a5c05985331136103c095804d054e16fc2cd8d1506524dea026c04d2bad00a600a87ff0002115c342868b01e600a428c8911012e0704211893901f602cc1da801d009b075c7eb40298d161a1422b801500020eac07987ff012e0704077918500aa56c401480b3003900a61d580f303b6013401483bd054e45aa026cee3054e0ef2014c149076a0134455801b80363db200ac001002a115c342868b01e60fb44598097075602841da80b9039a076c84340158f1a0004014814f077a1e6407b831b002a00041f686ed015e0d840f395b1049610c406f860307d20b82014c001242e0a7c2cb878d00520a1413c88b101ee0c6c3cf877d0eee0fd41b04029816a00563cf822080030004348868d0cf61a1c12b80310116001c00a80c723da00a406081c28053052401491f08183022c000867b0062095c343868d0d22025400380c723da035c07990e504ba03043e180d9241e12e41f0849b073e05c415d899b0e7d036600086870062095c33d868d0d22022c00380c723da025406b80f321ca00543c680130a6215d406c82bb025d03660be82af0569035e1d3838f0a66071433e81c3076e170a063c09507ba03cc063808122c600ac0ba40c7812a0f7407980a322c605d4048ca9703aa0242051c3dd01e6255c04881dd023d024642a9166810302041db83af1cea0774771408180b607747ea8fe51cf221c4784405b9de20ec48b5402b876e0ebc77181d51d310056000808b00620254348868d0cf61a1c0098257002a00ac1ee80f30122016c0ba80a3010208143fe81f9076e4232051c3dd01e62c3c1db83af1cb1024600a800100621a1c33d868d0d220254045802b04ae458c3ff842707ba03cc009809101460494102832505c210bc0ff917c8147095c000868d0d220254045802b0cf61ffc21383dd01e62c3c051832b08de0802051c42f086a11bc18f409187ba03cc040821f05f610bc5874081824a06ea015c00101161a44346867b0d0e004c12b803123da00ac02dc5c10cbe049410281ba802b00c404a80010d221a343438257002a47b42fc802b82920704014c1c50a66043c1c7920f081e00ac08d4015810204c2000c01304ae0004a4483bb0ce20242000c03100020fc405480288003491c0098031002a056c014805b012a0e6400084dd09d6487c08d80ad014603dc01c831b0f2208ea051c0b3028100060188013248e00540ad82570cce016c04a83990dd607dc05180010166426a051c05b248e0d9c00a815b0062004c01480950732110401c88610cee1bac0fb8031012a095c33382cf014607cc06c82ba814702641af819302e9016e00a892b0ac20b6440e86bd0d961064531888b0b0605e400c40158026095c00a881d0dbe0214a8a86190c3e18343818a390e46016c13c8285014a04fa02dc25700261b7c04286190c3e1c0c3388137103a11ec0188375014606bc200838d0af5005602d92470026095c0188095002a030c98b80850cee233c338951506ea0aec1b3408598ba06bc3c4401582ae035c00a405b84ae02148b1921700b5021612b803101ba055a02dd2470026095c018809502024814150805b044100a604a8004804302cc018401d85224352004d0c7076a4332002c10b003a00149028084800b042c00494a102ca19dc9ab817b021600240b28677085a0012004c10b003a0214004801d02160264045802104ae00a434681c5003e0054299853b0332171c96e85cb02423b5489f8f3710e2453a010c10b01320012004c0db0011)))) (q (q (ReplayFast.packedGroup 6 0x29c43a93fc804b006c04c8001012a009402281b502ee02ec2b98048804b025404c801b0386009401b802a8093001403783dd01e62a5c0e8811e806f00dc07983ab01220012019d18b1df60ed48ba402ba11245dc0ea9136804b48140e1401b806610b4000801b1a4200942ee94a10d5e071404f8209041649941fa80a700320fcc0529296804b009400d803301e600ac2b38571012a0014024805107623f540e8908480a30144002404992b20012015c001031a006a012d217003700cc079801b004a0eac9028095005500960798025000a19f41d883b70c3a46ac036402b800a00ac0fd805b07620754842401b803600cc0798507012a022ca5080050d5e1dcc95f80810073000428386af0ee21c442e44033885a000404a8039008a00ca01cd323085a025400095fd00724dac0248055150a01a202ac0110026000404983bd044210fc05781e680931b244968065259e0e7c38087b0807357f428383dd0e76252201bd20507ba57f43fb40338bfe06d40694029888e03ca013c4c90fa231bc1c540118022019c1dd801100ce1a9c018878d00221cec283876f0d5252242f580670002142c3f9814502920cf418a82bf068610c40a78c830045004601880130b960154008803900ce1e34013836b005200dc019803d072204cc0248f6511460ac4a9680f2806700e4008878d02b600ca02ac3f1015100e601c82b301c2172a01cc03903ce1e34240403980221e340ad82b3021a033c0338a2706b20cb42e587510a1a04741b38039067a1b6c1e6884b10a2213c424888f049a49dc4878ddf01e600a416a806b024e134426a88a306d6012401884b50a5e081c203887e809b131c0794027802206e401381ec8093004407382590f22097a01ec25306360a92019c03900221e3424080670b9600cc0148037144e0d643c884ad067206e436d80cf065a01ac1b5803d01e6228c07b403d872e122201bc2e105720e44184402980021894a2984510b7614dc34c40278f22079a008c0670022172c3c68001006600a451388050c32187c013810f0e8e00c4467824b04f20c5a014c0130b9600c401480de80670fc4054803080231e3403380290dbe209c07981e5006600440a381450e020cf419d82bf0d5200dc19f805f034100de2cc833f00920c5421d862880671e3403384190066205c38a866b05e600c2019c0670f1a00dc019861f2abe13ac26e841904c21244094811b007a255201bc0670f1a00cc30f87250d961af436f8037010a026c34a403780ce1e34019861f083209840bc892b003100ce39286cb0c1a186444540298322019a013c7030dba059a010c3ed0bb2176c29d8533042e13b200bc0271cc2182c1ad8767060d003e3a7800f0daa2554414800f0e9e20043a7800f12aa00640108005002e3d9423d8033074609c4146402187da1d3c00789550daa025c39b802100be0cc4030815523ca576c180869709810086007874f0e7e099402e802900a9005e3a7800f12aa00640028021002e00cc138828d05264cc4038403387da07043b480de804300143a7800f00320fb44aa802103822c8c8f2876901be0cc498b87830f1a0cd2010c74f001e0064091811500e9003e007804d006620ac03a802100b2007c06f95b1006d003e0268033001e0fb43a78f650186015c19880fd262e01f419b8d15106a1e2c155829280fb0fb40aa835103890136019800f12220fb43a78507153a0ecc36481050d521b4c3c6883b009a56ec061805702aa479400b929d013a49fc1c0845a809b1d3c007883b1056099c1de8221015e072402680f300b21c1c951815702b202dc266404d95de0db4167874a806720ac03c932301e600cc713821b0126172428c859f15d900ce3a7800f07da2444280810510764c8c3af838d01e601e4415808f0066001449c809d00fa116402683b50a32172490387110e3a0a3a019c08f26461d7c03c891107da025c8d7929f0142055459188870a6622ac019958e8143140420f408f87da24442808105011e2fec5038b78811f003c1f6874f02aa2c8c3ec85330a86201a03ac021005201d203ec0b308b20d7203ac015006224e400f803107ae04d40d5851900ea075c122823f031e0f3c09c8f85033209240ab40758356146409a83ed12223eac0c490090792071c242947f21b63c8c0928205037609240f4815680e300644aa813f07460a4c38b942c80ab025c02c801912aa04fc4958293051a124424d815726621c5c1ec4037803e0ef406c8030802b0ef4018874f002a1fe440087f7003601549028059006e22c41eb8285054e040a02ac01b0ff21fdc1de8031000a0284458828b050a1db403a878d01e2096406382ca803701540d8401580621d3c059801f01be56c404780b525222f5c902807d003607d4038801480fb481404b829f22c608942cb807c816b00c414280d701ba2552047c0df12c60aa418c402980520fb4059828104f209fc00f823100ea161404787f701d60b2c2d7846b083900a6014831d243e02cc00f80df060603a413f80bf0036005600a80b9289500a63a780b50166007c06f82710052006205ac14b01ee019c1e785ef003e037c1868303016a002c13f80bf003502d607b83cf0bde007c06f89d910760ef415e86df06f6283430384cf07ae09147168f23218622ac0928f5d03ce06dc07682128053052c007883b0166) (q (ReplayFast.packedGroup 6 0x4ae31b83b8825318dc1c3412785d60702031c63700c504961f8802c82472834016412193b200b2034c63700d1047e4428048822f18dc98241158dd200b2089c02d100a0122088cbff0059043e0168aeb0091043645b804882174a4401641078e660122081c637150903fe469802c81fb18dc3ea40fb86a200b207ac115005903ce31b932a81e356c401640ef8eb200b2076c637299103aea25804881d34edc01640e7a70200b2071d2c50059038631b91b081bf1d1c01640dd8c6e096a06dc79f009103663d2804881af1a2c02440d38d0a0122067c66d0091033634c8048818f19fc02440c5821e00b2060c34f005902fe138802c8177051413f86d0817317bc0cb40b789c613ac5b9405da40a017205ac3830059006e42f88cf012500260028009039a006a02ec69d242e00aa026c04d030e0172059c69b009100060008048804b0d2c016401b8262009400d408181021e8417782ed20bd02be2bf802c815306e400682a2814f36ac01640a58d3a0122051c5010822146a050cb930059027e01a89128127190c34b804881030c3c01640758736016c02e402d805a024c11d40678a0200da016c6bb04a600b40338075037a024c04f4075a4ea00b2033c78d0022019c0cd924705b9019e03382d30f1a004428086eb1cc2093c303851d0a3e104427c844f05c5019e3c69469002100b6129806704a2033436d8031002e066c049823b0a0202043c682dd005a227c12782e300ea51a41694081812608ec12982510142019c16686db045a10841ca8081033602b49df82d28127024c033402d805a0ffa050c1bd013f0034127406780ce090a04dc46f0091024e009813303790246227851a8047008c024408f89ea2102033c079002208ec018801700ce023c0c3809500ca3d9404840678062005c0618079047600449b4800500ce3d943e8808501230b4c127836906d9023e14b8057017a0062042c04d030e03fa040c409130101260098081002201241988081079d020e1cd842481031aec02281e1034a0adc19080af0f1a1404a34851d235e00c40cf8411085a17cc566407d89f6269203dc4e101810106252804080ef082c107407586fe0b9a039c017016501c600b80de809719fc025406f80220f5201ec017007900be11e802e80170044005406d802201ea035c017086d01a600b835c80cf005c0544065802e01ca031c0170c01018600b809a80bf0e9c2e4405d87b603ca02dc44b01e5016602c80f280ab12e40794051898a03ca027c751045d01260f080af0349011600b8030807318dc15e4037a3ba03ca016c45301e5000e001885f00c500ae008804e804b2a5c1d783b71d31006e844908507623a72004c3dd01e6006c01280091d5900961d783b71d55006e1ee801b01e5000e1ee80f3000a000c028802507623abc0eb8e78804b24c4864400387ba03cc0028003004a0edc4908008804b24bc0024003875e0ed4001401ba19a3abc1d890c8802f006c00b802507da141c015828b005900ae00d8017004a22c41f64025802e006c2838025023603bc00740258a0e006c3578773002e0a2c007401b802e141c022801b0bfe34842b38571004a0b4442f86af021e00ac01b80f31aa62de41b880c4806f015401580170036348401282d110be1abc9328049013a01142ff856f23361e3408785710ace154490b80130bd6141c01c805b0b3e168c01b405b885a3abc7d48f21123219a44a884171206435c5e7816b200e08748608125064a08a40f34039802e011400d85ff0ae200ac02a8d21004a0b4442f86af24ca012404e856f23361e3400985eb048a00dc3768266806f10b401c83a7015a004c01b8e8b02750156022801b0bfe15bc01282d12336217c690878d0026024c47880af0e5e0692024c2231076029c1fa402b80363484009850712d2024c283801b1a4225a404b80450bfe15bc01282d123361e342b392170026005c0248007005603cc028843d077a086c0c140519fb2075c8664049804a0b44022801b0bfe15c469085eb0a0e00ac079859f0b4625a493280ad002600dc01cc21b022100de1de822105fa53141f1402b8036348401b4025808a006c2ff856f0ae2159c69092170026005c283949d2712009404b8969029e024c32e802b01e600de02c88008057053ca4e83af025a277c7d24025a42e005c022801b0bfe15c42b38063293a3484009878d004a24a4397802b012608842d082668057485c00d89290ec2005c4748d2100560f4c0b688ab1aa2116c31980828057141c27487d2804b24a490b8017008a006c2ff85710ace018ca4e88e90026141c01280930056045c215844b01e6167c3cb822080571e3400b801303961e5c1314025a42e005c022801b0bfe15c42b38063000a23a46908013004a105c3be842300ee0e641934025811a141c061811b08264a7427495828037485c00b8e2700221e640274017804a1abc00d8507012a001401583b30ee6026415080170e221b1c99880a2802f022c01280950292005c0e08209101e221c04f85070d5e00ac3b982a101320004002801b20060f4c0b680a3014a294c95f40178132141c01286af00561dcc150801b002600041d98095000a52840a49265238e028c3888569007201a4991857d016e393400b402b812a026401282d10d5e217c10583f50412177435b94a10292141c087880f24ca) (ReplayFast.packedGroup 6 0x3940098042807b037c096807701dd00e60738033806200be0318000803b1404018811b00c6000406240078d521ac4ace881a8007000c0098148800700e400184ad0065000e0158039000e000c3a6801d017200bc0789221068d00e6015874d003a02e4003811d000648841104007802613ec015800712e2232c47f803101660a52003c01303d9000e3a68003002600740a480f1000e00e40f780c1025a04cc01880e92942018c13c800e807300ac27d8971005e232c47f8031016609da003c0470e9a00740018013029200ac07880c5058e13ec0038971118a232444b88c1005e072405282ff01c60b240a880d30172016c2cc918100e204c2017c4fb005625c446380472b65001e023874d003a000c0098149005603c40f682c32aba23144638897014a0c2405e805b07364604038804d0441000e3a68003003a00bc00386b10346128c019c3650169001e3a68003003a00bc27d8033000e0b140158971095a2324460803905ae0d5c05482c880731d340018033000e004c1f1400789f60b1c2f085050192015401c800712e20184464403383460b0c2f0805525b200c2017c0472326009603180308017223c023807d05ea0fea001c0030ad201cc02f8093014e009402a845f0b12162c24f8f650f0a055a001c07300160a24001850f00f20e540ab802f0f1a039c018803d000900be001828700e646bca348031013225f4007400380e601ac00580d7003a0a1c008802f002600c404d8003006501ae039800b01ae0074008827d050e0a24017804b01164a7401880812ba201ac3e8813e80170a1c039800b017e055a005c00b0dd6027a005c287012a002c04b91ae812b01cc14380c7096e25f40188095001d027e143807301d6027c008801d0141027e280803724de139404f40eb850e01cc05fc0bf00f2002e0188095001501ce38980eb0d961b3414387130e2e1c24076802f00e600ce9988031013201a40198130805f00bc018400b80c6002a040c20904220202076c2870e2602860188095005f018c01780a11f6103ae9038010817300c404b806300d24602050d0bf00c6077486f40718ae20284038816e800302e400040e1828a0002047c08f0001017e02f800081bb05a4000407b80f6000206dc13d000103660c2800081af050400040d390fa0002068c1350001033e17e8000819b04bc00040c78256000205fc1290001018e0318000817b18c4000404f809e000205dc529000101a60348000816f045c00040b58eae0002059c3ef000102c65b380008157083400040a995120002053c103000102968208000814303f4000409b96da0002049c0f3000101ce076800080e353c40004065a3a60002030c47900010176070800080af0914000405384820002025c0dd0001012631d8000808f17b40004039887a0002015c43f0001009691880008047167c000401d80720002004c6690001001e911814880030004018400380e203c2000c0010136001c00280170092004c07b831b01e10006001809b000e012400980010fee485c01280090046035c03983e3003a00ac1bf83bc8057004c0398ee322d606a41eb4009800e000c90b87f70002027490280930012089c00d4025a42e1fdc00880130002034403983bd07c645d41bf802301d60334113809c8007026c0088007000a005c0248013000200ac07b831b01e2003c0a580d32a9e000a003c09b002e0004003802b240a025c05282330165001e04b8006802b14141f14007802e012400980f7000e0c6c078801300920f8c1de8073018a011c0008065004a003c3fb801504fe0a0405f811b1ede006426d805928560e9421d82d4804b0004009804907ae001c18d802500c2031c06792170ba20bc4089815680930004032801300f200c4029804b00ae012400c8007002e02f405d80f4809700040328f652a9e01e400892170056012c06980028093000401580970091014e018800100ca014c02b8019001e02ac07a4053818600c400b807900024d4c98b800f020202ac07d40258062004c02e807900020b7c0a48053002e0284012802a81430a8405580fe80bb014c0868031002e004c05080a70292014c012c10f020e04ec26e805d004a0c92053c0310142029c029800100ca004c054824905b200ac05b80f881531b8c13f828504920b02053c0530ff6041a050c11f00a500f618d80a9007901b600681b880a7029c018806d01b2004c19280b1014201b406d800100ca3d9405a80528143049c46780a080a7005c02983ec816b040402b80ab0169029e05380db00da00c2053c03100da009442f806d01b20114009806f0be6007c18d80e6804b03640228013021601bc2f9801f06360094053410b8026036402280cf02160282036c0450dd60004032814300da199c00880d10ae604da075c001004600c4008806d01d6485c06841498292079a032c0650061052e025800e8293004418f800d034504ee287811d0062042e00380bb863601ba016c0c5005a042a05bc0c70e2204ea016c0bb0059017617580b6809301740244147875200b20a2c6372a05050e923804880bf18dc02f41018202012201ec2eb007901ee31b807a80e30bac03840ab85d602ac024413d8c6e04f2015c02b0091050631b8172827709cc024404b8096012209bc143009104d631b827482671b0c016412f8c6e0f2a096c6b30059))) (q (q (ReplayFast.packedGroup 5 0x1402880450dda0ae406e80090dbe0034005800f00ae17547ae400980061b7c022850f0029001e0018005008a143c01880090dbe001c00ac03d0095001e000800300561b7c0348e4d2ad6433c0298057002a100c09180070a0a041200ac1470a0a09da004c0310026000c062805b012e023404c80d10036002408d93530029006e4b1880f1222017403d400981be0464062814727fa0084299853b00590016002800109e6143c0088065118e02f40348030800b0014022850f0022049400186df00120ac413b803100ae023a004c0c50006117c28284bb023600d43dd40058002143c022802b0006004c09286df000a007400d8031001201a40298e4d004e04e2004c00109e6143c0088065119623fc463888f0056002200dc0010a1e011400186df000a0074279801100ca232c47f88c7111e00ac00d823d001300c40348ee91782002200dc0010026143c008802b00060274018808700d255ac00d803b007e4604726830a803b048c0968115007a044405b809c800b000c36f850f01c2048c04c800101be143c279801100ca232c47f88c7111e00ac0628005006201a405e800900a60ff410c83e511350016018800109e6143c0088065118e223c015800300d2001405e801d00a6075c1fd8bc1043239ec1be8505097611da00ec00109e6143c0088065118e223c5e08eb0801b000c36f812305d1001e00186df0432048c17f4003808a000400e80070072000c287800d0f1a566a001c0010046001c08e8011000603da011c0450002001c03c8036803b010c00e80450051007600380430a1e047403c81530072019c22792a70c0a0a9401180410039010e01c878d2b360042020c001008e02b406740078002001c0098011000601140dc40078072001c0008013007207b402281b90a0202c40e484b7012100e60228039008612dc02082a5061201541614041800200e420884b70026011402081b901620722020c0010072143c0228013009a104425b8079001a02ec06682b1019613e40248040809b000415c80bb05c1010e021805f009a00e4064801c80bf00e4287801300f2054c026802300be0154170405f8002013401c850f001a0c2402ac001003a019c05680d8809b000400980450072143c03682a480870c1401cc00100260044001804500dd00de08e8011000601ba014c00100060a92011c00105860d4c0e440078052028a000c001008a0a8a000c3150072042401880630002001c13780791eca030c07a831f1036058c00c88eb01aa0c8c04286db0d6202aa003c03100c6000401c810901e2206c0b18043063e140401b801d0d7602b419180db0db6008c00381b28087) (ReplayFast.packedGroup 3 0x1b7c00787f7053e000403190cb06fe014400786cb0baa16ba003c00100c6011400280030d760acc023847b058a1b7c09280df024600f4060812d022a02bc08882d5001e03a4090805d016e1b2c2b6860704f2006491982f900b21e1a002c0250002000c0028051008a143c008802b09e61bb4003955d118e232c44788ff006201a400f83fb07fa0df41f283e7001a005415c82fb01ba01f400486df00a6002c007804f050a3d7200ac05b00ea0224041400d8002143c008802b000e5574463888f09e600c403483fd07ca0014006805b00fe020a006c0010a1e004401580072aba231c44784f3006201a41fe83e70006)) (q (ReplayFast.packedGroup 1 0x400b800480130cc400140078002000c37780330565001601783a0800300c4003804b0002001400186bb000e08540298063008a0acc023847b058a) (ReplayFast.packedGroup 0 0x30d76001c00480310026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41860 : (runProg 6 (evenMask 217) (s41860,get4 s41860 0) p41860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h72 h78 h84 h90 h94 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7504,(R u1 Z3 1)⟩,⟨Z1166,Z4520,Z1166,Z1166⟩,⟨(R Z1969 u6 6),(R Z5364 u84 84),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z6314 u94 94),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨Z343,Z3649,Z7611,Z343⟩,⟨(R u90 Z1342 90),(R Z4922 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2216 43),(R Z5462 u86 86),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨(R Z614 u80 80),Z3830,(R Z7737 u94 94),(R Z614 u80 80)⟩,⟨Z1490,(R Z5016 u32 32),Z1490,Z1490⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5658,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3075,Z7069,Z3075,Z3075⟩⟩,⟨⟨(R Z986 u84 84),Z4238,Z7839,(R Z986 u84 84)⟩,⟨Z1748,Z5253,Z1748,Z1748⟩,⟨(R u49 Z2579 49),(R Z5771 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u127 Z3255 127),Z7405,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7531 u94 94),(R u1 Z43 1)⟩,⟨Z1187,(R Z4568 u32 32),Z1187,Z1187⟩,⟨Z2038,(R Z5386 u84 84),Z2038,Z2038⟩,⟨Z2819,Z6442,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z3688,Z7635,(R u1 Z414 1)⟩,⟨Z1369,(R Z4946 u84 84),Z1369,Z1369⟩,⟨Z2242,(R (R Z5481 u86 86) u102 102),Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z6815,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z727 16),Z3873,Z7768,(R u16 Z727 16)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5038,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R (R Z2486 u80 80) u111 111),Z5693,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3098,Z7113,Z3098,Z3098⟩⟩,⟨⟨Z1004,(R Z4294 u84 84),Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R Z5274 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,(R Z5793 u102 102),Z2646,Z2646⟩,⟨(R u127 Z3296 127),(R Z7425 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7556,(R u65 Z128 65)⟩,⟨Z1205,Z4608,Z1205,Z1205⟩,⟨Z2066,(R Z5408 u84 84),Z2066,Z2066⟩,⟨Z2845,(R Z6587 u94 94),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z492 78),Z3739,Z7662,(R u78 Z492 78)⟩,⟨Z1410,(R Z4964 u86 86),Z1410,Z1410⟩,⟨(R u107 Z2274 107),(R Z5503 u86 86),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2979 90),Z6844,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4078,(R Z7787 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1605 127),(R Z5199 u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2514 113),Z5718,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3141 109),Z7159,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z4336 u86 86),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1862,Z5299,Z1862,Z1862⟩,⟨Z2675,(R Z5825 u102 102),Z2675,Z2675⟩,⟨Z3317,(R Z7453 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3601,(R Z7588 u94 94),(R u1 Z206 1)⟩,⟨Z1267,Z4668,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5429 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2861,Z6745,Z2861,Z2861⟩⟩,⟨⟨(R u107 Z558 107),Z3799,Z7686,(R u107 Z558 107)⟩,⟨(R u90 Z1451 90),Z4997,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2322 109),(R Z5549 u32 32),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3033 107),Z6864,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z941,(R Z4194 u86 86),Z7813,Z941⟩,⟨Z1660,(R Z5217 u86 86),Z1660,Z1660⟩,⟨(R u49 Z2530 49),(R (R Z5753 u32 32) u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3186,(R Z7248 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z1148,(R Z4384 u32 32),Z1148,Z1148⟩,⟨Z1888,(R (R Z5323 u84 84) u86 86),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z5860,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3355,Z7478,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,Z7508,(R u1 Z9 1)⟩,⟨Z1175,Z4536,Z1175,Z1175⟩,⟨Z2003,(R Z5370 u84 84),Z2003,Z2003⟩,⟨Z2790,Z6350,Z2790,Z2790⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3656,Z7618,(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1349 90),Z4928,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2225 43),(R (R Z5467 u32 32) u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,Z6800,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z634 45),Z3847,Z7747,(R u45 Z634 45)⟩,⟨Z1507,(R Z5021 u102 102),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5665 u32 32),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3082,Z7077,Z3082,Z3082⟩⟩,⟨⟨Z992,Z4246,Z7844,Z992⟩,⟨Z1756,Z5259,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z5776 u32 32),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7411,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R Z7535 u94 94),(R u1 Z89 1)⟩,⟨Z1191,(R Z4572 u32 32),Z1191,Z1191⟩,⟨(R Z2047 u111 111),(R (R Z5392 u84 84) u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2823,Z6474,Z2823,Z2823⟩⟩,⟨⟨(R u65 Z449 65),Z3707,(R Z7643 u94 94),(R u65 Z449 65)⟩,⟨Z1385,(R Z4950 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2246 43),(R (R Z5485 u86 86) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2946,Z6821,Z2946,Z2946⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3877,(R Z7773 u94 94),(R (R Z772 u80 80) u111 111)⟩,⟨Z1584,Z5044,Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z5700,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3102,Z7132,Z3102,Z3102⟩⟩,⟨⟨Z1008,(R Z4302 u84 84),Z1008,Z1008⟩,⟨Z1838,Z5282,Z1838,Z1838⟩,⟨Z2650,Z5802,Z2650,Z2650⟩,⟨(R u127 Z3300 127),Z7429,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z7562,Z161⟩,⟨(R Z1223 u32 32),(R Z4626 u102 102),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2081,(R Z5413 u84 84),Z2081,Z2081⟩,⟨Z2849,Z6625,Z2849,Z2849⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3760,Z7668,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1421,(R Z4971 u102 102),Z1421,Z1421⟩,⟨(R u107 Z2278 107),(R Z5522 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2985 90),(R Z6849 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4090 u102 102),(R Z7791 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1609,(R Z5203 u84 84),Z1609,Z1609⟩,⟨(R u113 Z2518 113),Z5723,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 Z3150 109),Z7169,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1094 u69 69),(R Z4348 u86 86),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1873,Z5307,Z1873,Z1873⟩,⟨(R Z2679 u84 84),(R Z5830 u102 102),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3324,(R Z7457 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z318,Z3609,Z7595,Z318⟩,⟨(R Z1279 u26 26),Z4684,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2174,(R (R Z5446 u86 86) u102 102),Z2174,Z2174⟩,⟨Z2866,Z6760,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z576 16),Z3813,(R Z7701 u94 94),(R u16 Z576 16)⟩,⟨(R Z1464 u84 84),Z5003,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2326 109),(R Z5561 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z6870,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z957,Z4208,Z7820,Z957⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5225 u32 32),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),(R Z5757 u32 32),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3198,(R Z7261 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z1152,Z4472,Z1152,Z1152⟩,⟨(R u109 Z1930 109),(R (R Z5332 u84 84) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z5869,Z2731,Z2731⟩,⟨Z3382,Z7483,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7514,(R u65 Z26 65)⟩,⟨Z1179,(R Z4554 u32 32),Z1179,Z1179⟩,⟨Z2020,(R (R Z5376 u32 32) u84 84),Z2020,Z2020⟩,⟨Z2810,Z6406,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z386 72),Z3674,Z7623,(R u72 Z386 72)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4933,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5471 u32 32) u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,Z6806,Z2886,Z2886⟩⟩,⟨⟨(R u109 Z657 109),Z3859,Z7755,(R u109 Z657 109)⟩,⟨(R Z1514 u94 94),Z5026,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u16 Z2450 16),(R Z5669 u32 32),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3089,Z7089,Z3089,Z3089⟩⟩,⟨⟨Z996,(R Z4272 u84 84),Z7850,Z996⟩,⟨(R Z1781 u66 66),Z5264,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2614 113),(R Z5781 u32 32),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3276,Z7416,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,Z7545,(R u1 Z104 1)⟩,⟨Z1195,(R Z4580 u32 32),Z1195,Z1195⟩,⟨Z2051,(R Z5398 u84 84),Z2051,Z2051⟩,⟨(R u127 Z2831 127),Z6554,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z474,Z3713,(R Z7652 u94 94),Z474⟩,⟨Z1394,(R (R Z4956 u32 32) u86 86),Z1394,Z1394⟩,⟨(R u43 Z2250 43),(R Z5490 u86 86),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,Z6825,Z2958,Z2958⟩⟩,⟨⟨(R Z776 u111 111),Z3954,(R Z7778 u94 94),(R Z776 u111 111)⟩,⟨(R (R Z1594 u32 32) u63 63),Z5049,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u113 Z2506 113),(R Z5708 u32 32),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3111 45),(R Z7140 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1050,(R Z4316 u86 86),Z1050,Z1050⟩,⟨Z1850,(R Z5287 u102 102),Z1850,Z1850⟩,⟨Z2654,Z5809,Z2654,Z2654⟩,⟨Z3304,Z7433,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z165,Z3578,Z7571,Z165⟩,⟨(R (R Z1227 u8 8) u32 32),(R Z4636 u102 102),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u72 Z2085 72),(R (R Z5421 u32 32) u86 86),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2853,Z6698,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z3765,Z7675,(R u107 Z542 107)⟩,⟨(R (R Z1435 u26 26) u32 32),Z4975,(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u45 Z2308 45),Z5537,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2990 90),(R Z6853 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z896,Z4102,(R Z7796 u94 94),Z896⟩,⟨(R u127 Z1614 127),(R Z5208 u86 86),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2522,Z5734,Z2522,Z2522⟩,⟨Z3171,(R Z7206 u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1100,(R Z4356 u86 86),Z1100,Z1100⟩,⟨Z1879,(R (R Z5315 u84 84) u86 86),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z5839,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3620,(R Z7599 u94 94),(R Z324 u8 8)⟩,⟨(R u90 Z1286 90),Z4700,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2178,(R Z5451 u86 86),Z2178,Z2178⟩,⟨Z2870,Z6783,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z582 16),Z3821,Z7714,(R u16 Z582 16)⟩,⟨Z1469,Z5007,Z1469,Z1469⟩,⟨(R u45 Z2330 45),Z5577,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z6874,Z3054,Z3054⟩⟩,⟨⟨Z962,Z4220,Z7826,Z962⟩,⟨Z1678,Z5231,Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R (R Z5762 u32 32) u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3208 u94 94),Z7283,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z1158,Z4494,Z1158,Z1158⟩,⟨Z1949,(R Z5338 u84 84),Z1949,Z1949⟩,⟨Z2750,Z6007,Z2750,Z2750⟩,⟨Z3412,(R Z7492 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3496,Z7526,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1183,(R Z4562 u32 32),Z1183,Z1183⟩,⟨Z2028,(R (R Z5380 u32 32) u84 84),Z2028,Z2028⟩,⟨(R u127 Z2815 127),Z6426,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3682,Z7628,(R u72 (R u70 Z395 70) 72)⟩,⟨Z1361,(R Z4938 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z5476 u86 86),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2890,Z6811,Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3863,Z7763,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1518,(R Z5031 u102 102),Z1518,Z1518⟩,⟨(R Z2482 u111 111),(R Z5682 u102 102),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3094,Z7101,Z3094,Z3094⟩⟩,⟨⟨Z1000,(R (R Z4284 u84 84) u102 102),Z1000,Z1000⟩,⟨Z1807,(R Z5270 u32 32),Z1807,Z1807⟩,⟨Z2628,(R Z5789 u102 102),Z2628,Z2628⟩,⟨(R u127 Z3292 127),Z7420,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7551,(R u65 Z118 65)⟩,⟨Z1199,Z4596,Z1199,Z1199⟩,⟨Z2057,(R Z5403 u84 84),Z2057,Z2057⟩,⟨Z2841,(R Z6578 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3722,(R Z7656 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1403,(R Z4960 u86 86),Z1403,Z1403⟩,⟨(R u107 Z2270 107),(R Z5497 u86 86),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2972 u26 26),(R Z6839 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32),(R Z4064 u86 86),(R Z7783 u94 94),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u32 32)⟩,⟨Z1601,(R (R Z5193 u84 84) u86 86),Z1601,Z1601⟩,⟨(R u113 Z2510 113),(R Z5712 u32 32),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 Z3125 45),Z7152,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1065,(R Z4328 u86 86),Z1065,Z1065⟩,⟨Z1857,Z5292,Z1857,Z1857⟩,⟨Z2665,(R Z5818 u102 102),Z2665,Z2665⟩,⟨Z3308,Z7447,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3591,Z7576,(R u72 Z174 72)⟩,⟨(R u72 Z1247 72),Z4656,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u72 Z2095 72),(R Z5425 u86 86),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2857,Z6741,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z551 107),Z3774,Z7681,(R u107 Z551 107)⟩,⟨(R u90 Z1443 90),Z4993,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2314 109),(R Z5545 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6857,Z2999,Z2999⟩⟩,⟨⟨(R Z907 u26 26),Z4112,Z7802,(R Z907 u26 26)⟩,⟨(R u127 Z1618 127),(R Z5213 u86 86),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2526 49),Z5745,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3180,Z7223,Z3180,Z3180⟩⟩,⟨⟨Z1108,(R Z4364 u86 86),Z1108,Z1108⟩,⟨Z1884,(R (R (R Z5319 u84 84) u86 86) u102 102),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z5853,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3341,Z7474,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3637,(R Z7603 u94 94),(R u72 Z333 72)⟩,⟨(R u90 Z1335 90),Z4714,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,(R Z5457 u86 86),Z2203,Z2203⟩,⟨Z2874,Z6788,Z2874,Z2874⟩⟩,⟨⟨Z605,Z3826,Z7732,Z605⟩,⟨Z1474,(R Z5012 u32 32),Z1474,Z1474⟩,⟨(R u45 Z2335 45),Z5582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z6879,Z3067,Z3067⟩⟩,⟨⟨Z982,Z4232,Z7834,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5249,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z5766 u32 32) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3242 127),Z7399,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z1162,Z4504,Z1162,Z1162⟩,⟨(R Z1965 u6 6),(R Z5358 u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2771,(R Z6134 u94 94),Z2771,Z2771⟩,⟨Z3432,Z7497,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7505,(R u1 Z5 1)⟩,⟨Z1167,(R Z4524 u102 102),Z1167,Z1167⟩,⟨Z1996,(R (R Z5365 u84 84) u102 102),Z1996,Z1996⟩,⟨(R (R Z2785 u86 86) u102 102),Z6326,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z345,Z3652,Z7612,Z345⟩,⟨(R u90 Z1343 90),Z4923,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2217 43),(R (R Z5464 u32 32) u86 86),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,Z6796,Z2879,Z2879⟩⟩,⟨⟨(R Z616 u80 80),Z3831,(R Z7739 u94 94),(R Z616 u80 80)⟩,⟨Z1503,(R Z5017 u32 32),Z1503,Z1503⟩,⟨(R u109 Z2361 109),Z5659,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3076,Z7070,Z3076,Z3076⟩⟩,⟨⟨Z988,Z4239,Z7841,Z988⟩,⟨Z1749,Z5254,Z1749,Z1749⟩,⟨(R u49 Z2588 49),(R Z5772 u32 32),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7406,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7532 u94 94),(R u1 Z44 1)⟩,⟨Z1188,(R Z4569 u32 32),Z1188,Z1188⟩,⟨(R Z2043 u111 111),(R Z5387 u84 84),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2820,Z6446,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),Z3691,Z7638,(R u65 Z434 65)⟩,⟨Z1371,(R Z4947 u84 84),Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R Z5482 u86 86) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),Z6817,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z729 16),Z3874,(R Z7770 u94 94),(R u16 Z729 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5040,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2490 49),Z5694,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3099,Z7114,Z3099,Z3099⟩⟩,⟨⟨Z1005,(R Z4296 u84 84),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z5275 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z5794 u102 102),Z2647,Z2647⟩,⟨(R u127 Z3297 127),Z7426,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z7557,(R u65 Z130 65)⟩,⟨Z1208,Z4612,Z1208,Z1208⟩,⟨(R Z2072 u8 8),(R Z5409 u84 84),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2846,(R Z6597 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3756,Z7663,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1411,Z4968,Z1411,Z1411⟩,⟨(R u107 Z2275 107),(R Z5504 u86 86),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2982 90),Z6846,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4080,(R Z7788 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5200 u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z5719,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7163,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z4340 u86 86) u102 102),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,Z5301,Z1863,Z1863⟩,⟨(R Z2676 u84 84),(R Z5826 u102 102),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3318,(R Z7454 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3603,Z7589,(R Z218 u6 6)⟩,⟨(R Z1275 u26 26),Z4676,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5443 u86 86),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2863,Z6751,Z2863,Z2863⟩⟩,⟨⟨Z559,Z3800,Z7693,Z559⟩,⟨(R u90 Z1452 90),Z4998,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2323 109),Z5552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3035 107),Z6865,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z944,(R Z4196 u86 86),Z7814,Z944⟩,⟨Z1669,(R Z5218 u86 86),Z1669,Z1669⟩,⟨(R u49 Z2531 49),(R Z5754 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3189,Z7252,Z3189,Z3189⟩⟩,⟨⟨Z1149,Z4402,Z1149,Z1149⟩,⟨Z1889,(R (R Z5324 u84 84) u86 86),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z5863,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z7509,(R u1 Z16 1)⟩,⟨Z1176,Z4540,Z1176,Z1176⟩,⟨Z2006,(R (R Z5373 u32 32) u84 84),Z2006,Z2006⟩,⟨Z2791,Z6354,Z2791,Z2791⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3658,Z7619,(R u72 (R u70 Z382 70) 72)⟩,⟨(R u90 Z1353 90),(R Z4929 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2226 107),(R (R Z5468 u32 32) u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,Z6801,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3848,Z7749,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,Z5023,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5666 u32 32),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3083,Z7078,Z3083,Z3083⟩⟩,⟨⟨Z993,Z4248,Z7845,Z993⟩,⟨(R Z1778 u102 102),Z5261,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2604 113),(R Z5777 u32 32),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7413,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z7536 u94 94),(R u1 Z91 1)⟩,⟨Z1192,(R Z4574 u32 32),Z1192,Z1192⟩,⟨(R Z2048 u111 111),(R (R Z5393 u84 84) u102 102),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2827 127),Z6477,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z455,Z3708,Z7647,Z455⟩,⟨Z1387,(R Z4952 u86 86),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R (R Z5486 u86 86) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2947,Z6822,Z2947,Z2947⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3878,(R Z7775 u94 94),(R (R Z773 u80 80) u111 111)⟩,⟨Z1586,Z5045,Z1586,Z1586⟩,⟨(R u49 Z2496 49),Z5702,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3103,Z7133,Z3103,Z3103⟩⟩,⟨⟨Z1009,(R Z4304 u84 84),Z1009,Z1009⟩,⟨Z1840,Z5283,Z1840,Z1840⟩,⟨Z2651,Z5803,Z2651,Z2651⟩,⟨Z3301,Z7430,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3574,Z7568,(R Z162 u8 8)⟩,⟨(R Z1224 u8 8),(R Z4628 u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u72 Z2082 72),(R Z5415 u84 84),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2850,Z6638,Z2850,Z2850⟩⟩,⟨⟨(R u43 Z519 43),Z3761,Z7669,(R u43 Z519 43)⟩,⟨Z1422,Z4972,Z1422,Z1422⟩,⟨Z2294,Z5527,Z2294,Z2294⟩,⟨(R u90 Z2987 90),(R Z6850 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4092 u102 102),(R Z7792 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1611 127),(R Z5204 u84 84),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2519 113),(R Z5726 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 Z3151 109),Z7189,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1096,(R Z4350 u86 86),Z1096,Z1096⟩,⟨Z1875,Z5308,Z1875,Z1875⟩,⟨(R Z2680 u84 84),(R Z5832 u102 102),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3325,(R Z7458 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z320,Z3610,Z7596,Z320⟩,⟨(R u90 Z1281 90),Z4688,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2175,(R Z5448 u86 86),Z2175,Z2175⟩,⟨Z2867,Z6779,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z577 16),Z3817,(R Z7704 u94 94),(R u16 Z577 16)⟩,⟨Z1466,(R Z5004 u102 102),Z1466,Z1466⟩,⟨(R u109 Z2327 109),Z5567,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z6871,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z958,Z4212,Z7823,Z958⟩,⟨(R (R Z1675 u80 80) u94 94),Z5226,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),(R Z5758 u32 32),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3205,(R Z7264 u94 94),Z3205,Z3205⟩⟩,⟨⟨Z1153,(R Z4474 u32 32),Z1153,Z1153⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5335 u84 84),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2734,Z5978,Z2734,Z2734⟩,⟨Z3385,Z7484,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7522 u94 94),(R u65 Z27 65)⟩,⟨Z1180,(R Z4556 u32 32),Z1180,Z1180⟩,⟨Z2021,(R (R Z5377 u32 32) u84 84),Z2021,Z2021⟩,⟨(R Z2811 u63 63),Z6410,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u72 Z389 72),Z3675,Z7625,(R u72 Z389 72)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4934,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z5473 u86 86) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,Z6808,Z2887,Z2887⟩⟩,⟨⟨(R u109 Z660 109),Z3860,Z7758,(R u109 Z660 109)⟩,⟨(R Z1515 u94 94),Z5027,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u16 Z2455 16),(R Z5670 u32 32),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3091,Z7091,Z3091,Z3091⟩⟩,⟨⟨Z997,(R (R Z4274 u32 32) u84 84),Z7851,Z997⟩,⟨(R (R Z1782 u66 66) u102 102),Z5266,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2616 113),(R Z5783 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3278,Z7417,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,Z7546,(R u65 Z115 65)⟩,⟨Z1196,(R Z4582 u32 32),Z1196,Z1196⟩,⟨Z2052,(R Z5399 u84 84),Z2052,Z2052⟩,⟨(R u127 Z2833 127),Z6565,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3716,(R Z7653 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,(R Z4957 u86 86),Z1395,Z1395⟩,⟨(R u43 Z2251 43),(R Z5494 u86 86),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2968 u26 26),Z6828,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z784 16),Z3955,(R Z7780 u94 94),(R u16 Z784 16)⟩,⟨(R (R Z1596 u32 32) u63 63),Z5051,(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨(R u113 Z2507 113),(R (R Z5709 u32 32) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3113 45),(R Z7141 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1051,(R Z4322 u86 86),Z1051,Z1051⟩,⟨Z1851,(R Z5288 u102 102),Z1851,Z1851⟩,⟨Z2659,Z5812,Z2659,Z2659⟩,⟨Z3305,Z7438,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3582,Z7572,(R Z166 u8 8)⟩,⟨(R u72 Z1235 72),(R Z4640 u102 102),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2092,(R Z5422 u86 86),Z2092,Z2092⟩,⟨Z2854,Z6735,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z545 107),Z3769,Z7677,(R u107 Z545 107)⟩,⟨(R (R Z1436 u26 26) u32 32),Z4977,(R (R Z1436 u26 26) u32 32),(R (R Z1436 u26 26) u32 32)⟩,⟨(R u45 Z2309 45),(R Z5542 u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2991 90),(R Z6854 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z904 u26 26),Z4104,Z7797,(R Z904 u26 26)⟩,⟨Z1615,(R Z5210 u86 86),Z1615,Z1615⟩,⟨(R u49 Z2523 49),Z5738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3173,Z7215,Z3173,Z3173⟩⟩,⟨⟨Z1102,(R Z4358 u86 86),Z1102,Z1102⟩,⟨Z1880,(R (R Z5316 u84 84) u86 86),Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z5843,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3333,Z7468,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3632,(R Z7600 u94 94),(R Z325 u8 8)⟩,⟨(R u90 Z1287 90),Z4702,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2196,(R Z5452 u86 86),Z2196,Z2196⟩,⟨Z2871,(R Z6784 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z589,Z3823,Z7719,Z589⟩,⟨Z1471,Z5008,Z1471,Z1471⟩,⟨(R u45 Z2331 45),Z5578,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3057,Z6875,Z3057,Z3057⟩⟩,⟨⟨Z979,(R Z4224 u102 102),Z7828,Z979⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5233,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z5763 u32 32) u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3209 u94 94),Z7288,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1159,Z4496,Z1159,Z1159⟩,⟨Z1955,(R (R Z5353 u32 32) u84 84),Z1955,Z1955⟩,⟨Z2754,Z6117,Z2754,Z2754⟩,⟨Z3413,Z7493,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3498,Z7527,(R u1 Z37 1)⟩,⟨Z1184,(R Z4563 u32 32),Z1184,Z1184⟩,⟨Z2032,(R (R Z5382 u84 84) u102 102),Z2032,Z2032⟩,⟨Z2816,Z6430,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z398 72),Z3683,Z7629,(R u72 Z398 72)⟩,⟨Z1362,(R (R Z4942 u32 32) u84 84),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z5477 u86 86),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2891,Z6812,Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3864,Z7764,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1528,(R Z5032 u102 102),Z1528,Z1528⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z5683 u102 102),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3095,Z7103,Z3095,Z3095⟩⟩,⟨⟨Z1001,(R Z4286 u84 84),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z5271 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2637,(R Z5790 u102 102),Z2637,Z2637⟩,⟨(R u127 Z3293 127),Z7422,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7552,(R u65 Z125 65)⟩,⟨Z1200,Z4600,Z1200,Z1200⟩,⟨Z2060,(R Z5404 u84 84),Z2060,Z2060⟩,⟨Z2842,(R Z6582 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z486 78),Z3733,(R Z7657 u94 94),(R u78 Z486 78)⟩,⟨Z1407,(R Z4961 u86 86),Z1407,Z1407⟩,⟨(R u107 Z2271 107),(R Z5499 u86 86),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2973,Z6840,Z2973,Z2973⟩⟩,⟨⟨Z830,Z4068,(R Z7784 u94 94),Z830⟩,⟨(R u127 Z1602 127),(R Z5194 u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2511 113),(R Z5713 u32 32),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7153,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1067,(R (R Z4330 u32 32) u86 86),Z1067,Z1067⟩,⟨Z1858,Z5294,Z1858,Z1858⟩,⟨Z2666,(R Z5819 u102 102),Z2666,Z2666⟩,⟨Z3309,Z7448,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z176,Z3595,Z7577,Z176⟩,⟨(R (R Z1249 u84 84) u86 86),Z4658,(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨(R Z2096 u102 102),(R Z5426 u86 86),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2858,Z6742,Z2858,Z2858⟩⟩,⟨⟨(R u107 Z554 107),Z3793,Z7682,(R u107 Z554 107)⟩,⟨Z1445,(R Z4994 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R Z5546 u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3009 43),Z6858,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z908 u26 26),Z4114,Z7803,(R Z908 u26 26)⟩,⟨Z1619,(R (R Z5214 u86 86) u102 102),Z1619,Z1619⟩,⟨(R u49 Z2527 49),Z5747,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3181,(R Z7229 u94 94),Z3181,Z3181⟩⟩,⟨⟨Z1110,Z4380,Z1110,Z1110⟩,⟨Z1885,(R (R Z5320 u84 84) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z5854,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3351,Z7475,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3639,(R Z7604 u94 94),(R u72 Z334 72)⟩,⟨(R u90 Z1336 90),Z4716,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2204,(R Z5459 u86 86),Z2204,Z2204⟩,⟨Z2875,Z6789,Z2875,Z2875⟩⟩,⟨⟨Z611,Z3827,(R Z7733 u94 94),Z611⟩,⟨Z1475,(R (R Z5013 u32 32) u102 102),Z1475,Z1475⟩,⟨(R u45 Z2337 45),Z5584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3070,Z6880,Z3070,Z3070⟩⟩,⟨⟨(R Z983 u84 84),Z4234,Z7836,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5250 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z5768 u32 32),Z2574,Z2574⟩,⟨(R u127 Z3244 127),Z7401,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z1163,Z4508,Z1163,Z1163⟩,⟨(R Z1966 u6 6),(R Z5359 u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2781 u102 102),Z6182,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3434,Z7501,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,Z7506,(R u1 Z7 1)⟩,⟨Z1168,Z4532,Z1168,Z1168⟩,⟨Z1997,(R Z5367 u84 84),Z1997,Z1997⟩,⟨(R (R Z2786 u86 86) u102 102),Z6334,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨Z346,Z3653,Z7613,Z346⟩,⟨(R u90 Z1347 90),Z4926,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2222 43),(R (R (R Z5465 u32 32) u86 86) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2880,(R Z6797 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z617 u80 80),Z3842,(R Z7740 u94 94),(R Z617 u80 80)⟩,⟨Z1505,(R Z5018 u32 32),Z1505,Z1505⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5663 u32 32),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3077,(R Z7073 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z990,Z4240,Z7842,Z990⟩,⟨Z1754,Z5256,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z5774 u32 32),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7407,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7533 u94 94),(R u1 Z45 1)⟩,⟨Z1189,(R Z4570 u32 32),Z1189,Z1189⟩,⟨(R Z2044 u111 111),(R Z5388 u84 84),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2821 127),(R Z6458 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,Z7639,(R u65 Z437 65)⟩,⟨Z1383,(R Z4948 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2244 43),(R (R Z5483 u86 86) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),Z6818,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3875,(R Z7771 u94 94),(R u16 Z732 16)⟩,⟨Z1572,Z5042,Z1572,Z1572⟩,⟨(R u49 Z2491 49),Z5698,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3100,(R Z7128 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z1006,(R Z4298 u84 84),Z1006,Z1006⟩,⟨Z1833,(R Z5277 u102 102),Z1833,Z1833⟩,⟨Z2648,Z5797,Z2648,Z2648⟩,⟨(R u127 Z3298 127),Z7427,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3557,Z7560,Z139⟩,⟨Z1214,Z4616,Z1214,Z1214⟩,⟨(R Z2074 u8 8),(R Z5410 u84 84),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2847,(R Z6598 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z498 78),Z3758,Z7665,(R u78 Z498 78)⟩,⟨Z1412,(R Z4969 u32 32),Z1412,Z1412⟩,⟨(R u107 Z2276 107),(R Z5506 u86 86),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2983,Z6847,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4082 u32 32),(R Z7789 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1607 127),(R Z5201 u84 84),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2516 113),Z5720,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7167,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z4342 u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1864,Z5303,Z1864,Z1864⟩,⟨(R Z2677 u84 84),(R Z5828 u102 102),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3320,(R Z7455 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z300,Z3606,Z7592,Z300⟩,⟨(R Z1276 u26 26),Z4678,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5444 u32 32) u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2864,(R Z6755 u94 94),Z2864,Z2864⟩⟩,⟨⟨Z565,Z3810,Z7696,Z565⟩,⟨(R u90 Z1455 90),Z5000,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2324 109),Z5557,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6866,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z953,Z4200,Z7818,Z953⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5219 u86 86),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R Z5755 u32 32),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3195,Z7253,Z3195,Z3195⟩⟩,⟨⟨Z1150,Z4404,Z1150,Z1150⟩,⟨Z1890,(R (R Z5325 u84 84) u86 86),Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z5864,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3359,Z7480,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3473,Z7511,(R u1 Z18 1)⟩,⟨Z1177,Z4544,Z1177,Z1177⟩,⟨Z2017,(R (R (R Z5374 u32 32) u84 84) u102 102),Z2017,Z2017⟩,⟨Z2797,(R Z6366 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3671,Z7620,(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4931,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5469 u32 32) u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,Z6802,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3854,Z7750,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,Z5024,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5667 u32 32),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3085,Z7083,Z3085,Z3085⟩⟩,⟨⟨Z994,(R (R Z4254 u84 84) u86 86),Z7847,Z994⟩,⟨(R (R Z1779 u66 66) u102 102),Z5262,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2605 113),(R Z5779 u32 32),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3264,(R Z7414 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R Z7537 u94 94),(R u1 Z100 1)⟩,⟨Z1193,(R Z4576 u32 32),Z1193,Z1193⟩,⟨Z2049,(R (R Z5394 u84 84) u102 102),Z2049,Z2049⟩,⟨(R u127 Z2828 127),Z6478,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z459,Z3710,Z7648,Z459⟩,⟨Z1388,(R Z4954 u86 86),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R Z5488 u86 86),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,Z6823,Z2952,Z2952⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3879,(R Z7776 u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨Z1589,Z5047,Z1589,Z1589⟩,⟨(R u49 Z2499 49),Z5703,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3104,(R Z7137 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z1042,(R Z4308 u84 84),Z1042,Z1042⟩,⟨Z1847,(R Z5285 u102 102),Z1847,Z1847⟩,⟨Z2652,Z5807,Z2652,Z2652⟩,⟨Z3302,Z7431,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3575,(R Z7569 u94 94),(R Z163 u8 8)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z4630 u102 102),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2083,(R Z5419 u86 86),Z2083,Z2083⟩,⟨Z2851,Z6658,Z2851,Z2851⟩⟩,⟨⟨(R u43 Z522 43),Z3762,Z7673,(R u43 Z522 43)⟩,⟨Z1423,Z4973,Z1423,Z1423⟩,⟨(R u45 Z2299 45),(R Z5532 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2988 90),(R Z6851 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z883,Z4096,(R Z7793 u94 94),Z883⟩,⟨Z1612,(R Z5205 u84 84),Z1612,Z1612⟩,⟨(R u113 Z2520 113),(R Z5727 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3158,Z7190,Z3158,Z3158⟩⟩,⟨⟨Z1097,(R Z4352 u86 86),Z1097,Z1097⟩,⟨Z1876,Z5310,Z1876,Z1876⟩,⟨Z2681,(R Z5835 u102 102),Z2681,Z2681⟩,⟨Z3326,(R Z7459 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3611,(R Z7597 u94 94),(R Z321 u8 8)⟩,⟨(R u90 Z1283 90),Z4694,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2176,(R Z5449 u86 86),Z2176,Z2176⟩,⟨Z2868,Z6780,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z578 16),Z3818,Z7708,(R u16 Z578 16)⟩,⟨Z1467,Z5005,Z1467,Z1467⟩,⟨(R (R u109 Z2328 109) u111 111),Z5572,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3052,Z6872,Z3052,Z3052⟩⟩,⟨⟨Z959,(R Z4214 u32 32),Z7824,Z959⟩,⟨(R Z1676 u80 80),Z5229,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2552 113),(R Z5759 u32 32),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3206 u94 94),Z7274,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1154,(R Z4476 u32 32),Z1154,Z1154⟩,⟨Z1944,(R Z5336 u84 84),Z1944,Z1944⟩,⟨Z2748,Z6005,Z2748,Z2748⟩,⟨Z3388,Z7485,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,Z7523,(R u65 Z31 65)⟩,⟨Z1181,(R (R Z4558 u32 32) u102 102),Z1181,Z1181⟩,⟨Z2022,(R (R Z5378 u32 32) u84 84),Z2022,Z2022⟩,⟨(R Z2812 u63 63),(R Z6414 u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3677,Z7626,(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4935,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2233 107),(R Z5474 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2888,(R Z6809 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u109 Z663 109),Z3861,Z7759,(R u109 Z663 109)⟩,⟨(R Z1516 u94 94),(R Z5029 u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2456,Z5675,Z2456,Z2456⟩,⟨Z3092,Z7095,Z3092,Z3092⟩⟩,⟨⟨Z998,(R (R Z4276 u32 32) u84 84),Z998,Z998⟩,⟨Z1784,(R Z5268 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z5784 u32 32),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3281,Z7418,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7547,(R u65 Z116 65)⟩,⟨Z1197,(R Z4584 u32 32),Z1197,Z1197⟩,⟨Z2054,(R Z5400 u84 84),Z2054,Z2054⟩,⟨Z2836,Z6566,Z2836,Z2836⟩⟩,⟨⟨(R Z483 u26 26),Z3718,(R Z7654 u94 94),(R Z483 u26 26)⟩,⟨Z1397,(R (R Z4958 u86 86) u102 102),Z1397,Z1397⟩,⟨(R u43 Z2252 43),(R Z5495 u86 86),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2970 u26 26),(R Z6830 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),Z4056,(R Z7781 u94 94),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32)⟩,⟨Z1599,Z5052,Z1599,Z1599⟩,⟨(R u113 Z2508 113),(R Z5710 u32 32),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 Z3115 45),(R Z7142 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1063,(R Z4324 u86 86),Z1063,Z1063⟩,⟨Z1853,(R Z5289 u102 102),Z1853,Z1853⟩,⟨Z2660,Z5814,Z2660,Z2660⟩,⟨Z3306,(R Z7444 u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3586,Z7573,(R Z167 u8 8)⟩,⟨Z1236,(R Z4644 u102 102),Z1236,Z1236⟩,⟨(R u72 Z2093 72),(R (R Z5423 u86 86) u102 102),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2855,(R Z6739 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z547 107),Z3771,Z7678,(R u107 Z547 107)⟩,⟨(R u90 Z1440 90),Z4991,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2310 45),(R (R Z5543 u32 32) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2992 90),(R Z6855 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z905 u26 26),Z4106,Z7798,(R Z905 u26 26)⟩,⟨(R u127 Z1616 127),(R Z5211 u86 86),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2524 49),Z5743,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3176,Z7217,Z3176,Z3176⟩⟩,⟨⟨Z1104,(R Z4360 u86 86),Z1104,Z1104⟩,⟨Z1882,(R (R (R Z5317 u32 32) u84 84) u86 86),Z1882,Z1882⟩,⟨(R u49 Z2700 49),Z5845,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3335,Z7469,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3633,(R Z7601 u94 94),(R u72 Z331 72)⟩,⟨Z1293,Z4704,Z1293,Z1293⟩,⟨Z2201,(R (R Z5454 u32 32) u86 86),Z2201,Z2201⟩,⟨Z2872,Z6786,Z2872,Z2872⟩⟩,⟨⟨Z593,Z3824,Z7722,Z593⟩,⟨Z1472,Z5009,Z1472,Z1472⟩,⟨(R u45 Z2332 45),Z5579,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3063,Z6876,Z3063,Z3063⟩⟩,⟨⟨Z980,Z4226,Z7829,Z980⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5247,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z5764 u32 32) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3210 u94 94),Z7289,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1160,Z4498,Z1160,Z1160⟩,⟨Z1960,(R Z5354 u84 84),Z1960,Z1960⟩,⟨Z2756,Z6118,Z2756,Z2756⟩,⟨Z3417,Z7494,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3500,Z7529,(R u1 Z38 1)⟩,⟨Z1185,(R Z4564 u32 32),Z1185,Z1185⟩,⟨Z2034,(R Z5383 u84 84),Z2034,Z2034⟩,⟨Z2817,Z6434,Z2817,Z2817⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3684,Z7632,(R (R u72 Z404 72) u80 80)⟩,⟨Z1365,(R Z4943 u84 84),Z1365,Z1365⟩,⟨(R u107 Z2240 107),(R Z5478 u86 86),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2892,Z6813,Z2892,Z2892⟩⟩,⟨⟨Z724,Z3866,Z7765,Z724⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(R Z5034 u102 102),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5688,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3096,(R Z7109 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z1002,(R Z4288 u84 84),Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R Z5272 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2643,(R Z5791 u102 102),Z2643,Z2643⟩,⟨(R u127 Z3294 127),Z7423,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7553,(R u65 Z126 65)⟩,⟨Z1201,Z4604,Z1201,Z1201⟩,⟨Z2061,(R Z5405 u84 84),Z2061,Z2061⟩,⟨Z2843,(R Z6585 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u90 Z488 90),Z3735,(R Z7658 u94 94),(R u90 Z488 90)⟩,⟨Z1408,(R Z4962 u86 86),Z1408,Z1408⟩,⟨(R u107 Z2272 107),(R Z5500 u86 86),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2976 90),Z6842,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4074,(R Z7785 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1603,(R Z5197 u84 84),Z1603,Z1603⟩,⟨(R u113 Z2512 113),(R Z5714 u32 32),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3137 109),Z7154,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1068,(R (R Z4332 u32 32) u86 86),Z1068,Z1068⟩,⟨Z1859,Z5296,Z1859,Z1859⟩,⟨Z2668,(R Z5823 u102 102),Z2668,Z2668⟩,⟨Z3310,Z7449,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3596,Z7584,(R u72 Z185 72)⟩,⟨Z1254,Z4660,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5427 u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,Z6743,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z556 107),Z3794,Z7683,(R u107 Z556 107)⟩,⟨Z1446,Z4995,Z1446,Z1446⟩,⟨(R u109 Z2316 109),(R Z5547 u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3028 107),Z6860,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u84 84) u86 86),Z4116,Z7804,(R (R (R Z932 u66 66) u84 84) u86 86)⟩,⟨Z1656,(R Z5215 u86 86),Z1656,Z1656⟩,⟨(R u49 Z2528 49),Z5748,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3182,Z7234,Z3182,Z3182⟩⟩,⟨⟨Z1113,(R Z4382 u32 32),Z1113,Z1113⟩,⟨Z1886,(R (R Z5321 u84 84) u86 86),Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z5855,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3352,Z7476,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3641,Z7607,(R u72 Z335 72)⟩,⟨(R u90 Z1337 90),Z4724,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2206,(R Z5460 u86 86),Z2206,Z2206⟩,⟨Z2876,Z6792,Z2876,Z2876⟩⟩,⟨⟨(R Z612 u80 80),Z3828,(R Z7735 u94 94),(R Z612 u80 80)⟩,⟨Z1477,(R Z5014 u32 32),Z1477,Z1477⟩,⟨(R u109 Z2356 109),(R Z5653 u32 32),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3073,Z6883,Z3073,Z3073⟩⟩,⟨⟨(R Z984 u84 84),Z4236,Z7837,(R Z984 u84 84)⟩,⟨Z1731,Z5251,Z1731,Z1731⟩,⟨Z2575,(R Z5769 u32 32),Z2575,Z2575⟩,⟨(R u127 Z3246 127),(R Z7402 u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z1164,(R Z4514 u32 32),Z1164,Z1164⟩,⟨(R Z1967 u6 6),(R Z5360 u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2782 u86 86),Z6298,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z7507,(R u1 Z8 1)⟩,⟨Z1173,Z4534,Z1173,Z1173⟩,⟨Z2002,(R Z5368 u84 84),Z2002,Z2002⟩,⟨Z2787,Z6346,Z2787,Z2787⟩⟩,⟨⟨(R Z352 u69 69),Z3654,Z7614,(R Z352 u69 69)⟩,⟨(R u90 Z1348 90),(R Z4927 u32 32),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2223 43),(R (R Z5466 u32 32) u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2881,Z6798,Z2881,Z2881⟩⟩,⟨⟨Z618,Z3843,Z7744,Z618⟩,⟨Z1506,(R Z5019 u32 32),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5664 u32 32) u102 102),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3078,Z7076,Z3078,Z3078⟩⟩,⟨⟨Z991,Z4244,Z7843,Z991⟩,⟨Z1755,(R Z5258 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z5775 u32 32),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7410,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7534 u94 94),Z88⟩,⟨Z1190,(R Z4571 u32 32),Z1190,Z1190⟩,⟨(R Z2046 u111 111),(R (R Z5391 u84 84) u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2822 127),Z6470,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3696,Z7641,(R u65 Z440 65)⟩,⟨Z1384,(R Z4949 u84 84),Z1384,Z1384⟩,⟨(R u43 Z2245 43),(R (R Z5484 u86 86) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,(R Z6820 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z750,Z3876,(R Z7772 u94 94),Z750⟩,⟨Z1583,Z5043,Z1583,Z1583⟩,⟨(R u49 Z2492 49),Z5699,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3101,Z7131,Z3101,Z3101⟩⟩,⟨⟨Z1007,(R Z4300 u84 84),Z1007,Z1007⟩,⟨Z1837,Z5281,Z1837,Z1837⟩,⟨Z2649,Z5798,Z2649,Z2649⟩,⟨(R u127 Z3299 127),Z7428,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7561,Z141⟩,⟨(R (R Z1222 u8 8) u32 32),(R Z4624 u102 102),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2080,(R Z5412 u84 84),Z2080,Z2080⟩,⟨Z2848,Z6613,Z2848,Z2848⟩⟩,⟨⟨(R u90 Z501 90),Z3759,Z7667,(R u90 Z501 90)⟩,⟨Z1413,Z4970,Z1413,Z1413⟩,⟨(R u107 Z2277 107),Z5521,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2984,(R Z6848 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4084 u32 32),(R Z7790 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1608 127),(R Z5202 u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2517 113),Z5721,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7168,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z4346 u86 86),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1866,Z5305,Z1866,Z1866⟩,⟨(R Z2678 u84 84),(R Z5829 u102 102),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3322,(R Z7456 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z315,Z3608,Z7593,Z315⟩,⟨(R Z1278 u26 26),Z4680,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2155,(R Z5445 u86 86),Z2155,Z2155⟩,⟨Z2865,Z6758,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z570 16),Z3811,(R Z7700 u94 94),(R u16 Z570 16)⟩,⟨Z1458,(R Z5002 u32 32),Z1458,Z1458⟩,⟨(R u109 Z2325 109),(R Z5560 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3041 107),Z6869,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z954,Z4206,Z7819,Z954⟩,⟨(R Z1673 u94 94),(R Z5220 u86 86),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2549 113),(R Z5756 u32 32),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3196,(R Z7260 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z1151,Z4412,Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R (R Z5330 u32 32) u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z5866,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3366,Z7482,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7513 u94 94),(R u65 Z25 65)⟩,⟨Z1178,Z4548,Z1178,Z1178⟩,⟨Z2018,(R (R Z5375 u32 32) u84 84),Z2018,Z2018⟩,⟨(R Z2809 u63 63),Z6402,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u72 Z385 72),Z3672,Z7622,(R u72 Z385 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4932,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z5470 u32 32) u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,Z6805,Z2885,Z2885⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3858,Z7754,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1513 u94 94),Z5025,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2435,(R Z5668 u32 32),Z2435,Z2435⟩,⟨Z3087,(R Z7086 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z995,(R (R Z4256 u84 84) u86 86),Z7848,Z995⟩,⟨(R (R Z1780 u66 66) u102 102),Z5263,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2613 113),(R Z5780 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3275,Z7415,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R Z7538 u94 94),(R u1 Z102 1)⟩,⟨Z1194,(R Z4578 u32 32),Z1194,Z1194⟩,⟨Z2050,(R (R Z5395 u84 84) u102 102),Z2050,Z2050⟩,⟨(R u127 Z2830 127),(R Z6534 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z463,Z3712,Z7651,Z463⟩,⟨Z1391,(R Z4955 u86 86),Z1391,Z1391⟩,⟨(R u43 Z2249 43),(R Z5489 u86 86),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,Z6824,Z2957,Z2957⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3881,(R Z7777 u94 94),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1593 u32 32),Z5048,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2505 49),Z5705,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3105,(R Z7138 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1044,(R Z4314 u86 86),Z1044,Z1044⟩,⟨Z1849,(R Z5286 u102 102),Z1849,Z1849⟩,⟨Z2653,Z5808,Z2653,Z2653⟩,⟨Z3303,Z7432,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3577,Z7570,(R Z164 u8 8)⟩,⟨(R (R Z1226 u8 8) u32 32),(R Z4632 u102 102),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨(R u72 Z2084 72),(R Z5420 u86 86),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2852,Z6697,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z531 43),Z3763,Z7674,(R u43 Z531 43)⟩,⟨Z1433,Z4974,Z1433,Z1433⟩,⟨(R u45 Z2300 45),Z5536,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R Z6852 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z895,Z4100,(R Z7795 u94 94),Z895⟩,⟨(R u127 Z1613 127),(R Z5206 u84 84),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2521 113),Z5733,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3169,(R Z7193 u94 94),Z3169,Z3169⟩⟩,⟨⟨Z1099,(R Z4354 u86 86),Z1099,Z1099⟩,⟨Z1877,(R (R Z5313 u84 84) u86 86),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z5838,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3327,(R Z7460 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3613,(R Z7598 u94 94),(R Z323 u8 8)⟩,⟨(R u90 Z1284 90),Z4696,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2177,(R Z5450 u86 86),Z2177,Z2177⟩,⟨Z2869,Z6781,Z2869,Z2869⟩⟩,⟨⟨Z579,Z3820,Z7711,Z579⟩,⟨Z1468,Z5006,Z1468,Z1468⟩,⟨Z2329,Z5575,Z2329,Z2329⟩,⟨Z3053,Z6873,Z3053,Z3053⟩⟩,⟨⟨Z960,(R Z4216 u32 32),Z7825,Z960⟩,⟨(R (R Z1677 u80 80) u94 94),Z5230,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z5761 u32 32) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3207 u94 94),Z7279,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1155,Z4488,Z1155,Z1155⟩,⟨Z1946,(R Z5337 u84 84),Z1946,Z1946⟩,⟨Z2749,Z6006,Z2749,Z2749⟩,⟨Z3390,Z7489,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,Z7525,(R u65 Z32 65)⟩,⟨Z1182,(R (R Z4560 u32 32) u102 102),Z1182,Z1182⟩,⟨Z2025,(R (R Z5379 u32 32) u84 84),Z2025,Z2025⟩,⟨(R Z2813 u63 63),Z6422,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3680,Z7627,(R u72 (R u70 Z392 70) 72)⟩,⟨Z1360,(R (R Z4937 u84 84) u86 86),Z1360,Z1360⟩,⟨(R u107 Z2234 107),(R Z5475 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2889,Z6810,Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3862,Z7762,(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1517 u94 94),(R Z5030 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2478,Z5676,Z2478,Z2478⟩,⟨Z3093,(R Z7098 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z999,(R Z4280 u84 84),Z999,Z999⟩,⟨(R u43 Z1789 43),(R (R Z5269 u32 32) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z5786 u32 32),Z2626,Z2626⟩,⟨(R u127 Z3291 127),Z7419,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7548,(R u65 Z117 65)⟩,⟨Z1198,(R Z4592 u102 102),Z1198,Z1198⟩,⟨Z2055,(R Z5401 u84 84),Z2055,Z2055⟩,⟨Z2840,(R Z6574 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3719,(R Z7655 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1401,(R Z4959 u86 86),Z1401,Z1401⟩,⟨(R u107 Z2269 107),(R Z5496 u86 86),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2971 u26 26),Z6833,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(R Z4062 u86 86),(R Z7782 u94 94),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32)⟩,⟨Z1600,Z5054,Z1600,Z1600⟩,⟨(R u113 Z2509 113),(R Z5711 u32 32),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 Z3124 45),(R Z7144 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z1064,(R Z4326 u86 86),Z1064,Z1064⟩,⟨Z1856,(R Z5290 u102 102),Z1856,Z1856⟩,⟨Z2662,(R Z5817 u102 102),Z2662,Z2662⟩,⟨Z3307,Z7445,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3589,Z7574,(R u72 Z172 72)⟩,⟨(R u72 Z1237 72),Z4652,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2094 72),(R Z5424 u86 86),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2856,Z6740,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z548 107),Z3773,Z7679,(R u107 Z548 107)⟩,⟨(R u90 Z1442 90),(R Z4992 u32 32),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),(R Z5544 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,Z6856,Z2993,Z2993⟩⟩,⟨⟨Z906,Z4108,Z7799,Z906⟩,⟨(R u127 Z1617 127),(R (R Z5212 u32 32) u86 86),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2525 49),Z5744,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3179,(R Z7218 u94 94),Z3179,Z3179⟩⟩,⟨⟨Z1106,(R Z4362 u86 86),Z1106,Z1106⟩,⟨Z1883,(R (R Z5318 u84 84) u86 86),Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z5848,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3337,Z7470,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3635,(R Z7602 u94 94),(R u72 Z332 72)⟩,⟨Z1306,Z4712,Z1306,Z1306⟩,⟨Z2202,(R Z5455 u86 86),Z2202,Z2202⟩,⟨Z2873,Z6787,Z2873,Z2873⟩⟩,⟨⟨Z599,Z3825,Z7728,Z599⟩,⟨Z1473,Z5010,Z1473,Z1473⟩,⟨(R u45 Z2334 45),Z5581,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3065,Z6877,Z3065,Z3065⟩⟩,⟨⟨Z981,Z4228,Z7833,Z981⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5248 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5765 u32 32) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3239 127),Z7398,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z1161,Z4500,Z1161,Z1161⟩,⟨Z1964,(R Z5357 u84 84),Z1964,Z1964⟩,⟨Z2762,Z6121,Z2762,Z2762⟩,⟨Z3418,Z7495,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3501,Z7530,(R u1 Z39 1)⟩,⟨Z1186,(R Z4566 u32 32),Z1186,Z1186⟩,⟨Z2035,(R Z5385 u84 84),Z2035,Z2035⟩,⟨(R u127 Z2818 127),Z6438,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z406,Z3686,(R Z7634 u94 94),Z406⟩,⟨Z1368,(R (R Z4944 u84 84) u102 102),Z1368,Z1368⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5479 u86 86),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2893,Z6814,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z726 16),Z3868,Z7767,(R u16 Z726 16)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5037,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R (R Z2485 u80 80) u111 111),Z5689,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3097,Z7112,Z3097,Z3097⟩⟩,⟨⟨Z1003,(R Z4292 u84 84),Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R Z5273 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R Z5792 u102 102),Z2645,Z2645⟩,⟨(R u127 Z3295 127),Z7424,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7555,(R u65 Z127 65)⟩,⟨Z1202,Z4606,Z1202,Z1202⟩,⟨Z2063,(R Z5406 u84 84),Z2063,Z2063⟩,⟨Z2844,(R Z6586 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3737,(R Z7659 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1409,(R Z4963 u86 86),Z1409,Z1409⟩,⟨(R u107 Z2273 107),(R Z5501 u86 86),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2978,Z6843,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4076,(R Z7786 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R Z5198 u32 32) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R Z5715 u32 32),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3139 109),Z7158,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1083,(R Z4334 u86 86),Z1083,Z1083⟩,⟨Z1861,Z5298,Z1861,Z1861⟩,⟨Z2671,(R Z5824 u102 102),Z2671,Z2671⟩,⟨Z3316,Z7452,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3598,Z7587,(R (R Z191 u66 66) u84 84)⟩,⟨Z1266,Z4664,Z1266,Z1266⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5428 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2860,Z6744,Z2860,Z2860⟩⟩,⟨⟨(R u107 Z557 107),Z3795,Z7684,(R u107 Z557 107)⟩,⟨Z1449,Z4996,Z1449,Z1449⟩,⟨(R u109 Z2317 109),(R Z5548 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z6863,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z936,(R Z4192 u84 84),Z7808,Z936⟩,⟨Z1658,(R Z5216 u86 86),Z1658,Z1658⟩,⟨(R u49 Z2529 49),Z5750,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3184,Z7237,Z3184,Z3184⟩⟩,⟨⟨(R Z1118 u6 6),(R Z4383 u32 32),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1887,(R (R Z5322 u84 84) u86 86),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z5858,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3353,Z7477,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3644,Z7608,(R u72 Z336 72)⟩,⟨(R u90 Z1341 90),(R Z4921 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2213 43),(R Z5461 u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,Z6793,Z2877,Z2877⟩⟩,⟨⟨(R Z613 u80 80),Z3829,(R Z7736 u94 94),(R Z613 u80 80)⟩,⟨Z1489,(R Z5015 u32 32),Z1489,Z1489⟩,⟨(R u109 Z2358 109),Z5657,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3074,Z7068,Z3074,Z3074⟩⟩,⟨⟨(R Z985 u84 84),Z4237,Z7838,(R Z985 u84 84)⟩,⟨Z1742,Z5252,Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z5770 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u127 Z3252 127),Z7403,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1165,(R Z4516 u32 32),Z1165,Z1165⟩,⟨(R Z1968 u6 6),(R Z5361 u84 84),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2783 u86 86) u102 102),Z6302,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3460,(R Z7503 u94 94),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41860 ok41860)
