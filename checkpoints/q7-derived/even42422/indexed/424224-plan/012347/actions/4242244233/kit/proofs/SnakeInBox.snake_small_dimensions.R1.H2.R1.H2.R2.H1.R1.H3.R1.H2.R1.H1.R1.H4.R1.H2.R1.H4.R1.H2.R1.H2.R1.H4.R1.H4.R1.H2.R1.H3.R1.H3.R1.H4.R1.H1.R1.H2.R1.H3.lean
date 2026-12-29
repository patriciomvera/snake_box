import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29294 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 3589) (lf 3589)) (node (lf 15829951136902) (lf 15420836846620) (lf 15829951136902) (lf 15829951136902)) (node (lf 25684700831) (lf 6204150064894984) (lf 25684700831) (lf 25684700831)) (node (lf 64869095) (lf 8386822127777830) (lf 64869095) (lf 64869095))) (node (node (lf 4758337233296296964) (lf 197987) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31859237549) (lf 24474840116) (lf 31859237549) (lf 31859237549)) (node (lf 8247326714725514) (lf 6274519346467852) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66969323) (lf 8601365677923376) (lf 66969323) (lf 66969323))) (node (node (lf 6581132809) (lf 47269428) (lf 6581132809) (lf 6581132809)) (node (lf 20897309675536) (lf 15348102357004) (lf 20897309675536) (lf 20897309675536)) (node (lf 60999) (lf 8316450161850382) (lf 60999) (lf 60999)) (lf 130807)) (node (node (lf 41760403) (lf 17345794844688) (lf 41760403) (lf 41760403)) (node (lf 64843431) (lf 15971287879740) (lf 64843431) (lf 64843431)) (node (lf 58043085) (lf 8596416264948772) (lf 58043085) (lf 58043085)) (lf 34560931519))) (node (node (node (lf 83595) (lf 219445) (lf 83595) (lf 83595)) (node (lf 5372024291182269986) (lf 30106239006) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 101059) (lf 6697281033626632) (lf 101059) (lf 101059)) (node (lf 24753130737704) (lf 8597104265027626) (lf 24753130737704) (lf 24753130737704))) (node (node (lf 40704651) (lf 203119) (lf 40704651) (lf 40704651)) (node (lf 8468586023) (lf 33870641206) (lf 8468586023) (lf 8468586023)) (node (lf 31863442061) (lf 6697281570497548) (lf 31863442061) (lf 31863442061)) (node (lf 122601) (lf 8601228507404338) (lf 122601) (lf 122601))) (node (node (lf 11416121877) (lf 20408446992) (lf 11416121877) (lf 11416121877)) (node (lf 8527424074368146) (lf 15346766466084) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8670640303869078) (lf 5992770563492884) (lf 8670640303869078) (lf 8670640303869078)) (lf 131801)) (node (node (lf 15281266963606) (lf 27688737816) (lf 15281266963606) (lf 15281266963606)) (node (lf 25685227163) (lf 17623379935336) (lf 25685227163) (lf 25685227163)) (node (lf 54885) (lf 8597103459721252) (lf 54885) (lf 54885)) (lf 131839))) (node (node (node (lf 37032581) (lf 206149) (lf 37032581) (lf 37032581)) (node (lf 88621) (lf 52465704) (lf 88621) (lf 88621)) (node (lf 8036632797480068) (lf 8601222870259720) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16805844557) (lf 9020691122784298) (lf 16805844557) (lf 16805844557))) (node (node (lf 4830535840238408708) (lf 219517) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 23802500775) (lf 27702369356) (lf 23802500775) (lf 23802500775)) (node (lf 115407) (lf 9020687096252428) (lf 115407) (lf 115407)) (node (lf 124531) (lf 8390123615475772) (lf 124531) (lf 124531))) (node (node (lf 7471476828873860) (lf 34124347408) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 49638067) (lf 15348109172774) (lf 49638067) (lf 49638067)) (node (lf 63069) (lf 8315626333429780) (lf 63069) (lf 63069)) (lf 8954181570909370)) (node (node (lf 22051) (lf 27400359964) (lf 22051) (lf 22051)) (node (lf 96829) (lf 6624438387743752) (lf 96829) (lf 96829)) (node (lf 124579) (lf 9020278000614436) (lf 124579) (lf 124579)) (lf 198921))) (node (node (node (lf 39654023) (lf 214357) (lf 39654023) (lf 39654023)) (node (lf 14642600461) (lf 27693980716) (lf 14642600461) (lf 14642600461)) (node (lf 52792969) (lf 6203738284902412) (lf 52792969) (lf 52792969)) (node (lf 66443949) (lf 8316454725253168) (lf 66443949) (lf 66443949))) (node (node (lf 10615537167) (lf 99856) (lf 10615537167) (lf 10615537167)) (node (lf 32123997839) (lf 14521856968712) (lf 32123997839) (lf 32123997839)) (node (lf 6128983214411523092) (lf 9018488341415950) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66448115)) (node (node (lf 48053911) (lf 17340694551568) (lf 48053911) (lf 48053911)) (node (lf 32930876053) (lf 14525088692272) (lf 32930876053) (lf 32930876053)) (node (lf 104091) (lf 8598475701782548) (lf 104091) (lf 104091)) (lf 34021423805)) (node (node (lf 15692245060258) (lf 47737884) (lf 15692245060258) (lf 15692245060258)) (node (lf 33872508084) (lf 6625950216243208) (lf 33872508084) (lf 33872508084)) (node (lf 61196965) (lf 8596691411293222) (lf 61196965) (lf 61196965)) (lf 206101)))) (node (node (node (node (lf 34323) (lf 203051) (lf 34323) (lf 34323)) (node (lf 14103629349) (lf 12528165343262) (lf 14103629349) (lf 14103629349)) (node (lf 34275686047) (lf 8385581150655496) (lf 34275686047) (lf 34275686047)) (node (lf 62770887) (lf 9020690585913382) (lf 62770887) (lf 62770887))) (node (node (lf 27017941637) (lf 199017) (lf 27017941637) (lf 27017941637)) (node (lf 31859235469) (lf 27696077876) (lf 31859235469) (lf 31859235469)) (node (lf 14649952781) (lf 8315212942824460) (lf 14649952781) (lf 14649952781)) (node (lf 62770895) (lf 8175717504284722) (lf 62770895) (lf 62770895))) (node (node (lf 12853773) (lf 48842298) (lf 12853773) (lf 12853773)) (node (lf 7933291059) (lf 17622153363468) (lf 7933291059) (lf 7933291059)) (node (lf 111303) (lf 9020687364687886) (lf 111303) (lf 111303)) (lf 64874167)) (node (node (lf 49100427) (lf 39860248) (lf 49100427) (lf 49100427)) (node (lf 93877) (lf 16795921606716) (lf 93877) (lf 93877)) (node (lf 49759) (lf 6907841270010916) (lf 49759) (lf 49759)) (lf 9024756340350174))) (node (node (node (lf 6836920372497540) (lf 220471) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25144679083) (lf 12530312829992) (lf 25144679083) (lf 25144679083)) (node (lf 11428729413) (lf 6697968228399112) (lf 11428729413) (lf 11428729413)) (node (lf 29153899) (lf 8315766725174314) (lf 29153899) (lf 29153899))) (node (node (lf 53288587) (lf 218023) (lf 53288587) (lf 53288587)) (node (lf 14914708015) (lf 27697650746) (lf 14914708015) (lf 14914708015)) (node (lf 11758050531118094) (lf 6697968765270028) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 122545) (lf 8175856285416508) (lf 122545) (lf 122545))) (node (node (lf 4973805503337735172) (lf 17337741750288) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 8201201173) (lf 14523743364132) (lf 8201201173) (lf 8201201173)) (node (lf 25473609) (lf 8385307883359252) (lf 25473609) (lf 25473609)) (lf 33356411)) (node (node (lf 8141337) (lf 34131213336) (lf 8141337) (lf 8141337)) (node (lf 33738290867) (lf 5005819820644360) (lf 33738290867) (lf 33738290867)) (node (lf 118501) (lf 8175028430464036) (lf 118501) (lf 118501)) (lf 67500769))) (node (node (node (lf 39131781) (lf 214345) (lf 39131781) (lf 39131781)) (node (lf 14642600491) (lf 58769448) (lf 14642600491) (lf 14642600491)) (node (lf 52792967) (lf 6202226456402956) (lf 52792967) (lf 52792967)) (node (lf 12814616116631596) (lf 9023165023965226) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23122482308) (lf 213375) (lf 23122482308) (lf 23122482308)) (node (lf 25682075303) (lf 34144844876) (lf 25682075303) (lf 25682075303)) (node (lf 115401) (lf 8390117173024780) (lf 115401) (lf 115401)) (node (lf 65923827) (lf 9023992073611324) (lf 65923827) (lf 65923827))) (node (node (lf 8139287) (lf 41434128) (lf 8139287) (lf 8139287)) (node (lf 25414690469) (lf 15972892725286) (lf 25414690469) (lf 25414690469)) (node (lf 6237280849675981850) (lf 6697282644239380) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 17346914877)) (node (node (lf 87715) (lf 34124353564) (lf 87715) (lf 87715)) (node (lf 8202770973) (lf 5991532002289672) (lf 8202770973) (lf 8202770973)) (node (lf 30724709) (lf 8389845516341284) (lf 30724709) (lf 30724709)) (lf 198925))) (node (node (node (lf 43851399) (lf 210263) (lf 43851399) (lf 43851399)) (node (lf 14645746189) (lf 34136456236) (lf 14645746189) (lf 14645746189)) (node (lf 29178038921) (lf 8314800625960972) (lf 29178038921) (lf 29178038921)) (node (lf 31869737645) (lf 8316592164207664) (lf 31869737645) (lf 31869737645))) (node (node (lf 27824823943) (lf 17948) (lf 27824823943) (lf 27824823943)) (node (lf 8385998717799566) (lf 15348101308424) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32941386389) (lf 6204150870201358) (lf 32941386389) (lf 32941386389)) (lf 66448085)) (node (node (lf 6564361) (lf 17479207775248) (lf 6564361) (lf 6564361)) (node (lf 7395364375) (lf 15972895346736) (lf 7395364375) (lf 7395364375)) (node (lf 25475661) (lf 8390118246766612) (lf 25475661) (lf 25475661)) (lf 9024618898766012)) (node (node (lf 85543) (lf 53516316) (lf 85543) (lf 85543)) (node (lf 8471211567) (lf 8385168833792008) (lf 8471211567) (lf 8471211567)) (node (lf 64342725) (lf 8174891259944998) (lf 64342725) (lf 64342725)) (lf 213279)))) (node (node (node (node (lf 75397) (lf 219439) (lf 75397) (lf 75397)) (node (lf 6587435529) (lf 23395327006) (lf 6587435529) (lf 6587435529)) (node (lf 34275679903) (lf 6697143594672136) (lf 34275679903) (lf 34275679903)) (node (lf 8671741968485542) (lf 9023439365003302) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13764332424324) (lf 209257) (lf 13764332424324) (lf 13764332424324)) (node (lf 8316454742348940) (lf 34138553396) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 11688645605230604) (lf 6626775386841100) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 62758575) (lf 9020142440708146) (lf 62758575) (lf 62758575))) (node (node (lf 40708755) (lf 55674452) (lf 40708755) (lf 40708755)) (node (lf 5516420955310408722) (lf 16385203297294) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 126675) (lf 6274108103346196) (lf 126675) (lf 126675)) (lf 126709)) (node (node (lf 5119330265992800268) (lf 17475181236248) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 95803) (lf 17617452580412) (lf 95803) (lf 95803)) (node (lf 115423) (lf 9018903611069476) (lf 115423) (lf 115423)) (lf 8989227831901374))) (node (node (node (lf 9703941) (lf 220475) (lf 9703941) (lf 9703941)) (node (lf 31590275755) (lf 17478134029352) (lf 31590275755) (lf 31590275755)) (node (lf 5840189336935760900) (lf 8386818101245960) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65919723) (lf 8316453919946794) (lf 65919723) (lf 65919723))) (node (node (lf 72205) (lf 203659) (lf 72205) (lf 72205)) (node (lf 14910510631) (lf 34140126266) (lf 14910510631) (lf 14910510631)) (node (lf 54365839) (lf 8386818638116876) (lf 54365839) (lf 54365839)) (node (lf 131821) (lf 8176268602279996) (lf 131821) (lf 131821))) (node (node (lf 28628560531) (lf 23096997904) (lf 28628560531) (lf 28628560531)) (node (lf 15717393941) (lf 15971281588260) (lf 15717393941) (lf 15717393941)) (node (lf 111317) (lf 6907839122527252) (lf 111317) (lf 111317)) (lf 66451187)) (node (node (lf 25443865) (lf 21216902172) (lf 25443865) (lf 25443865)) (node (lf 25145726619) (lf 6624300948789256) (lf 25145726619) (lf 25145726619)) (node (lf 117411) (lf 6697971986495524) (lf 117411) (lf 117411)) (lf 199555))) (node (node (node (lf 51718789) (lf 215373) (lf 51718789) (lf 51718789)) (node (lf 8199099917) (lf 15420031537192) (lf 8199099917) (lf 8199099917)) (node (lf 102985) (lf 5850795049756684) (lf 102985) (lf 102985)) (node (lf 66444011) (lf 6908392636441648) (lf 66444011) (lf 66444011))) (node (node (lf 14041895736452) (lf 221567) (lf 14041895736452) (lf 14041895736452)) (node (lf 25681548967) (lf 34145369166) (lf 25681548967) (lf 25681548967)) (node (lf 109267) (lf 5850795318192142) (lf 109267) (lf 109267)) (node (lf 8813030826419378) (lf 8601373194116200) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14433815) (lf 30089957392) (lf 14433815) (lf 14433815)) (node (lf 49638053) (lf 14525087119402) (lf 49638053) (lf 49638053)) (node (lf 128733) (lf 6697969839011860) (lf 128733) (lf 128733)) (lf 6849983639570143292)) (node (node (lf 5263725831013024772) (lf 14591636559900) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 16793233965) (lf 8313700577454088) (lf 16793233965) (lf 16793233965)) (node (lf 28625477) (lf 8601226628356132) (lf 28625477) (lf 28625477)) (lf 206093))) (node (node (node (lf 70153) (lf 218459) (lf 70153) (lf 70153)) (node (lf 23264578189) (lf 25010140206) (lf 23264578189) (lf 23264578189)) (node (lf 61182601) (lf 6203875723856908) (lf 61182601) (lf 61182601)) (node (lf 17074804303) (lf 8598479459878960) (lf 17074804303) (lf 17074804303))) (node (node (lf 14179603649670) (lf 42810398) (lf 14179603649670) (lf 14179603649670)) (node (lf 6589012521) (lf 15971274248200) (lf 6589012521) (lf 6589012521)) (node (lf 8600134121530516) (lf 6697144399978510) (lf 8600134121530516) (lf 8600134121530516)) (lf 64334517)) (node (node (lf 40184457) (lf 54041616) (lf 40184457) (lf 40184457)) (node (lf 10915272581735446) (lf 14525089216562) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 32815701) (lf 9023986704902164) (lf 32815701) (lf 32815701)) (lf 17347440239)) (node (node (lf 5299825134215644166) (lf 66123804) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062196783) (lf 6203875186985992) (lf 17062196783) (lf 17062196783)) (node (lf 118375) (lf 6697285060158502) (lf 118375) (lf 118375)) (lf 199973)))) (node (node (node (node (lf 75399) (lf 208177) (lf 75399) (lf 75399)) (node (lf 10417878186084360) (lf 26885001246) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 17480431525022) (lf 8385993467518984) (lf 17480431525022) (lf 17480431525022)) (node (lf 24753131276360) (lf 6626779413372970) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 3938827) (lf 207213) (lf 3938827) (lf 3938827)) (node (lf 6589011495) (lf 26891292726) (lf 6589011495) (lf 6589011495)) (node (lf 62233285) (lf 8315625259687948) (lf 62233285) (lf 62233285)) (node (lf 62773993) (lf 9020279879662642) (lf 62773993) (lf 62773993))) (node (node (lf 7400970914441363) (lf 58820192) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32664022707) (lf 14523739169812) (lf 32664022707) (lf 32664022707)) (node (lf 114327) (lf 8174064210298900) (lf 114327) (lf 114327)) (lf 64344793)) (node (node (lf 5155429569463331854) (lf 24467500056) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 17620555857982) (lf 8471209515) (lf 8471209515)) (node (lf 115297) (lf 6908253586874404) (lf 115297) (lf 115297)) (lf 51573487712))) (node (node (node (lf 18094597) (lf 222127) (lf 18094597) (lf 18094597)) (node (lf 8245948290520738) (lf 47737896) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8036632798268098) (lf 8386955540200456) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 65918635) (lf 8175853869497386) (lf 65918635) (lf 65918635))) (node (node (lf 10346576397) (lf 211325) (lf 10346576397) (lf 10346576397)) (node (lf 14914706983) (lf 28506630216) (lf 14914706983) (lf 14914706983)) (node (lf 8389164117101710) (lf 9020274779388940) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 67490481) (lf 8319479992864828) (lf 67490481) (lf 67490481))) (node (node (lf 28635900549) (lf 27400353808) (lf 28635900549) (lf 28635900549)) (node (lf 15717386773) (lf 16383598451748) (lf 15717386773) (lf 15717386773)) (node (lf 111305) (lf 9018901463585812) (lf 111305) (lf 111305)) (lf 66975467)) (node (node (lf 25442833) (lf 23365963804) (lf 25442833) (lf 25442833)) (node (lf 8809175004832922) (lf 8313150821636104) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 124651) (lf 8386821859342372) (lf 124651) (lf 124651)) (lf 206083))) (node (node (node (lf 10228231) (lf 216399) (lf 10228231) (lf 10228231)) (node (lf 6588484109) (lf 24472742956) (lf 6588484109) (lf 6588484109)) (node (lf 11547632701049864) (lf 8313701114325004) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 66444005) (lf 9019454977500208) (lf 66444005) (lf 66444005))) (node (node (lf 10607664647) (lf 17578000) (lf 10607664647) (lf 10607664647)) (node (lf 32128196267) (lf 33881651296) (lf 32128196267) (lf 32128196267)) (node (lf 109141) (lf 5992632319232014) (lf 109141) (lf 109141)) (node (lf 16807938645) (lf 9023998516062316) (lf 16807938645) (lf 16807938645))) (node (node (lf 48050839) (lf 12530312829968) (lf 48050839) (lf 48050839)) (node (lf 64318117) (lf 16246161070122) (lf 64318117) (lf 64318117)) (node (lf 108235) (lf 8597925945964564) (lf 108235) (lf 108235)) (lf 6849983638762731580)) (node (node (lf 30783396517) (lf 14179586563100) (lf 30783396517) (lf 30783396517)) (node (lf 34006726325) (lf 5851894024521736) (lf 34006726325) (lf 34006726325)) (node (lf 26511909) (lf 6204154091426854) (lf 26511909) (lf 26511909)) (lf 206095))) (node (node (node (lf 9808650761) (lf 213345) (lf 9808650761) (lf 9808650761)) (node (lf 25413638821) (lf 28499814446) (lf 25413638821) (lf 25413638821)) (node (lf 20748875) (lf 8174200575511564) (lf 20748875) (lf 20748875)) (node (lf 12886153764588590) (lf 8600953361059888) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 2285640201) (lf 99880) (lf 2285640201) (lf 2285640201)) (node (lf 10699422554935312) (lf 14521858017292) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 45639) (lf 6626913094231054) (lf 45639) (lf 45639)) (lf 32943483573)) (node (node (lf 79387) (lf 66649104) (lf 79387) (lf 79387)) (node (lf 48064151) (lf 17622163324978) (lf 48064151) (lf 48064151)) (node (lf 32815645) (lf 6626091413294116) (lf 32815645) (lf 32815645)) (lf 6886012574026480702)) (node (node (lf 31052353159) (lf 14595931543580) (lf 31052353159) (lf 31052353159)) (node (lf 17062194719) (lf 8174200038640648) (lf 17062194719) (lf 17062194719)) (node (lf 29150759) (lf 6697972254930982) (lf 29150759) (lf 29150759)) (lf 208165))))) (node (node (node (node (node (lf 5637) (lf 214313) (lf 5637) (lf 5637)) (node (lf 8104935922943110) (lf 17345794844700) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34275686071) (lf 6626362533106696) (lf 34275686071) (lf 34275686071)) (node (lf 61198023) (lf 8597928361883686) (lf 61198023) (lf 61198023))) (node (node (lf 4758337233298133510) (lf 202083) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 25412586125) (lf 25011713076) (lf 25412586125) (lf 25412586125)) (node (lf 105037) (lf 6626363069977612) (lf 105037) (lf 105037)) (node (lf 62772943) (lf 9023578146135088) (lf 62772943) (lf 62772943))) (node (node (lf 12853775) (lf 51210292) (lf 12853775) (lf 12853775)) (node (lf 20897309151248) (lf 14525079255052) (lf 20897309151248) (lf 20897309151248)) (node (lf 60951) (lf 8386818906552334) (lf 60951) (lf 60951)) (lf 126695)) (node (node (lf 41760395) (lf 17347405463568) (lf 41760395) (lf 41760395)) (node (lf 25683650215) (lf 15972898492476) (lf 25683650215) (lf 25683650215)) (node (lf 66435797) (lf 9018628733160484) (lf 66435797) (lf 66435797)) (lf 34560925375))) (node (node (node (lf 99979) (lf 220469) (lf 99979) (lf 99979)) (node (lf 5372023466279846922) (lf 33864349726) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 102083) (lf 8175024672367624) (lf 102083) (lf 102083)) (node (lf 119527) (lf 9019316733239338) (lf 119527) (lf 119527))) (node (node (lf 44898955) (lf 205711) (lf 44898955) (lf 44898955)) (node (lf 6589009423) (lf 34139077686) (lf 6589009423) (lf 6589009423)) (node (lf 8318657665534092) (lf 8175025209238540) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62771889) (lf 9023440975616050) (lf 62771889) (lf 62771889))) (node (node (lf 11415071237) (lf 20411592720) (lf 11415071237) (lf 11415071237)) (node (lf 8527424342803602) (lf 14522669618212) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25473621) (lf 6203876797598740) (lf 25473621) (lf 25473621)) (lf 119513)) (node (node (lf 15281266963598) (lf 28494047256) (lf 15281266963598) (lf 15281266963598)) (node (lf 33738816187) (lf 17623383081064) (lf 33738816187) (lf 33738816187)) (node (lf 54887) (lf 9019315927932964) (lf 54887) (lf 54887)) (lf 67501793))) (node (node (node (lf 39129733) (lf 209221) (lf 39129733) (lf 39129733)) (node (lf 6588487205) (lf 53516328) (lf 6588487205) (lf 6588487205)) (node (lf 20746823) (lf 9023435338471432) (lf 20746823) (lf 20746823)) (node (lf 16805829165) (lf 8319477576945706) (lf 16805829165) (lf 16805829165))) (node (node (lf 4830535840239196676) (lf 221565) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 25682075307) (lf 28507678796) (lf 25682075307) (lf 25682075307)) (node (lf 59087561) (lf 8319473550413836) (lf 59087561) (lf 59087561)) (node (lf 30729779) (lf 8601229849581628) (lf 30729779) (lf 30729779))) (node (node (lf 14592727393412) (lf 21216902160) (lf 14592727393412) (lf 14592727393412)) (node (lf 47539877) (lf 14525086070822) (lf 47539877) (lf 47539877)) (node (lf 63051) (lf 8597101312237588) (lf 63051) (lf 63051)) (lf 129661)) (node (node (lf 26147) (lf 27669319708) (lf 26147) (lf 26147)) (node (lf 8202775085) (lf 9016975707610120) (lf 8202775085) (lf 8202775085)) (node (lf 8530729332999330) (lf 8317002870458404) (lf 8530729332999330) (lf 8530729332999330)) (lf 200969))) (node (node (node (lf 43848327) (lf 217429) (lf 43848327) (lf 43848327)) (node (lf 8199096845) (lf 28499290156) (lf 8199096845) (lf 8199096845)) (node (lf 56988357) (lf 6625950753114124) (lf 56988357) (lf 56988357)) (node (lf 62233261) (lf 8386823469955120) (lf 62233261) (lf 62233261))) (node (node (lf 4865508142411944966) (lf 42807320) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32128196239) (lf 15346490689544) (lf 32128196239) (lf 32128196239)) (node (lf 6128983214008076308) (lf 6203875992292366) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 64349909)) (node (node (lf 48049799) (lf 17478134029328) (lf 48049799) (lf 48049799)) (node (lf 8597930391455892) (lf 15349722413104) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 128667) (lf 9020688169994260) (lf 128667) (lf 128667)) (lf 9024618900871388)) (node (node (lf 15691169481860) (lf 48788508) (lf 15691169481860) (lf 15691169481860)) (node (lf 33872508076) (lf 6907425195051016) (lf 33872508076) (lf 33872508076)) (node (lf 64346853) (lf 9018903879504934) (lf 64346853) (lf 64346853)) (lf 213273)))) (node (node (node (node (lf 4650039322884967428) (lf 207147) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587436553) (lf 41439262) (lf 6587436553) (lf 6587436553)) (node (lf 25683648159) (lf 8596687384761352) (lf 25683648159) (lf 25683648159)) (node (lf 62770855) (lf 8389845784776742) (lf 62770855) (lf 62770855))) (node (node (lf 20437077124) (lf 201065) (lf 20437077124) (lf 20437077124)) (node (lf 6626779844921484) (lf 28501387316) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 11688645605233732) (lf 8596687921632268) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 62770863) (lf 8316454993688626) (lf 62770863) (lf 62770863))) (node (node (lf 12853769) (lf 51213370) (lf 12853769) (lf 12853769)) (node (lf 5514450355327091730) (lf 14522663851022) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 126681) (lf 9023436143777806) (lf 126681) (lf 126681)) (lf 66973415)) (node (node (lf 7612941) (lf 21246262296) (lf 7612941) (lf 7612941)) (node (lf 93849) (lf 16797532219452) (lf 93849) (lf 93849)) (node (lf 48719) (lf 8174478674646052) (lf 48719) (lf 48719)) (lf 9024756340341950))) (node (node (node (lf 68101) (lf 212283) (lf 68101) (lf 68101)) (node (lf 23533541003) (lf 45636648) (lf 23533541003) (lf 23533541003)) (node (lf 13578312261) (lf 6909074462504968) (lf 13578312261) (lf 13578312261)) (node (lf 28628523) (lf 6697972791801898) (lf 28628523) (lf 28628523))) (node (node (lf 44906123) (lf 219507) (lf 44906123) (lf 44906123)) (node (lf 14911036943) (lf 28502960186) (lf 14911036943) (lf 14911036943)) (node (lf 11759152057324558) (lf 6909074999375884) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 67492585) (lf 8316593774820412) (lf 67492585) (lf 67492585))) (node (node (lf 4974933052512019460) (lf 17475181228048) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15719492147) (lf 14525085546532) (lf 15719492147) (lf 15719492147)) (node (lf 23368217) (lf 8596414117465108) (lf 23368217) (lf 23368217)) (lf 32831035)) (node (node (lf 8141329) (lf 7472851201331224) (lf 8141329) (lf 8141329)) (node (lf 25684698795) (lf 5779876012365832) (lf 25684698795) (lf 25684698795)) (node (lf 120549) (lf 8315765919867940) (lf 120549) (lf 120549)) (lf 67500769))) (node (node (node (lf 43326085) (lf 216393) (lf 43326085) (lf 43326085)) (node (lf 8199099941) (lf 66123816) (lf 8199099941) (lf 8199099941)) (node (lf 60661447) (lf 6272595201104908) (lf 60661447) (lf 60661447)) (node (lf 12815647313008684) (lf 8390121199556650) (lf 12815647313008684) (lf 12815647313008684))) (node (node (lf 27417449604) (lf 215423) (lf 27417449604) (lf 27417449604)) (node (lf 23802498703) (lf 28508203086) (lf 23802498703) (lf 23802498703)) (node (lf 30118877384) (lf 8601223407130636) (lf 30118877384) (lf 30118877384)) (node (lf 64349875) (lf 9023167708319806) (lf 64349875) (lf 64349875))) (node (node (lf 14430743) (lf 17475986537488) (lf 14430743) (lf 14430743)) (node (lf 32932981427) (lf 17622160179238) (lf 32932981427) (lf 32932981427)) (node (lf 114397) (lf 8315763772384276) (lf 114397) (lf 114397)) (lf 17346910781)) (node (node (lf 91811) (lf 12392604915740) (lf 91811) (lf 91811)) (node (lf 16793237037) (lf 6202638236395528) (lf 16793237037) (lf 16793237037)) (node (lf 27576901) (lf 8600951750447140) (lf 27576901) (lf 27576901)) (lf 199949))) (node (node (node (lf 52240007) (lf 217431) (lf 52240007) (lf 52240007)) (node (lf 23801976485) (lf 7191378906877996) (lf 23801976485) (lf 23801976485)) (node (lf 31325522569) (lf 8385169370662924) (lf 31325522569) (lf 31325522569)) (node (lf 34019318445) (lf 8386960908909616) (lf 34019318445) (lf 34019318445))) (node (node (lf 27829026447) (lf 83484) (lf 27829026447) (lf 27829026447)) (node (lf 8386960926004366) (lf 12937537026056) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32939281045) (lf 6626363338413070) (lf 32939281045) (lf 32939281045)) (lf 66448053)) (node (node (lf 9857674860046344) (lf 48788496) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8470154775) (lf 16246162642992) (lf 8470154775) (lf 8470154775)) (node (lf 32817757) (lf 8601224480872468) (lf 32817757) (lf 32817757)) (lf 8918858818762940)) (node (node (lf 7394316839) (lf 54041628) (lf 7394316839) (lf 7394316839)) (node (lf 8471211551) (lf 8596275067897864) (lf 8471211551) (lf 8471211551)) (node (lf 64342693) (lf 8385997494050854) (lf 64342693) (lf 64342693)) (lf 217375)))) (node (node (node (node (lf 83589) (lf 198961) (lf 83589) (lf 83589)) (node (lf 14105727525) (lf 24200636446) (lf 14105727525) (lf 14105727525)) (node (lf 13150432353438) (lf 6908249828777992) (lf 13150432353438) (lf 13150432353438)) (node (lf 119401) (lf 8601364335746086) (lf 119401) (lf 119401))) (node (node (lf 26883461766) (lf 199021) (lf 26883461766) (lf 26883461766)) (node (lf 8316454338906252) (lf 7473129837336628) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 53843653) (lf 6697144131543052) (lf 53843653) (lf 53843653)) (node (lf 34288293551) (lf 6909217538604082) (lf 34288293551) (lf 34288293551))) (node (node (lf 47000211) (lf 58769443) (lf 47000211) (lf 47000211)) (node (lf 25146780339) (lf 17622153887758) (lf 25146780339) (lf 25146780339)) (node (lf 108183) (lf 6625951826855956) (lf 108183) (lf 108183)) (lf 131831)) (node (node (lf 81439) (lf 23125317656) (lf 81439) (lf 81439)) (node (lf 8471737907) (lf 17622165946428) (lf 8471737907) (lf 8471737907)) (node (lf 114383) (lf 6274934884556836) (lf 114383) (lf 114383)) (lf 131713))) (node (node (node (lf 18092549) (lf 208189) (lf 18092549) (lf 18092549)) (node (lf 25144678027) (lf 47212584) (lf 25144678027) (lf 25144678027)) (node (lf 28642218693) (lf 8597924335351816) (lf 28642218693) (lf 28642218693)) (node (lf 62248651) (lf 8386822664648746) (lf 62248651) (lf 62248651))) (node (node (lf 6047408653) (lf 215971) (lf 6047408653) (lf 6047408653)) (node (lf 8468059663) (lf 8881055292500026) (lf 8468059663) (lf 8468059663)) (node (lf 62758543) (lf 8597924872222732) (lf 62758543) (lf 62758543)) (node (lf 67492529) (lf 8317006091683900) (lf 67492529) (lf 67492529))) (node (node (lf 28635900563) (lf 23365957648) (lf 28635900563) (lf 28635900563)) (node (lf 8201194005) (lf 15972892200996) (lf 8201194005) (lf 8201194005)) (node (lf 56994457) (lf 8174476527162388) (lf 56994457) (lf 56994457)) (lf 66451179)) (node (node (lf 25443857) (lf 11978407427100) (lf 25443857) (lf 25443857)) (node (lf 33737762475) (lf 6694669693491208) (lf 33737762475) (lf 33737762475)) (node (lf 120551) (lf 6909078220601380) (lf 120551) (lf 120551)) (lf 199939))) (node (node (node (lf 51726981) (lf 216397) (lf 51726981) (lf 51726981)) (node (lf 14645746219) (lf 17481623703592) (lf 14645746219) (lf 14645746219)) (node (lf 14112033289) (lf 6202638773266444) (lf 14112033289) (lf 14112033289)) (node (lf 62248653) (lf 8175030041076784) (lf 62248653) (lf 62248653))) (node (node (lf 27425577604) (lf 199041) (lf 27425577604) (lf 27425577604)) (node (lf 23533014671) (lf 30120394836) (lf 23533014671) (lf 23533014671)) (node (lf 108227) (lf 6624851509913614) (lf 108227) (lf 108227)) (node (lf 125557) (lf 9023585662327912) (lf 125557) (lf 125557))) (node (node (lf 40185491) (lf 33855393808) (lf 40185491) (lf 40185491)) (node (lf 49638037) (lf 14525355555882) (lf 49638037) (lf 49638037)) (node (lf 113307) (lf 6909076073117716) (lf 113307) (lf 113307)) (lf 6849983639570135100)) (node (node (lf 5263726380768838660) (lf 12805191785500) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16793233949) (lf 8384069322156040) (lf 16793233949) (lf 16793233949)) (node (lf 28625445) (lf 9023439096567844) (lf 28625445) (lf 28625445)) (lf 208141))) (node (node (node (lf 5507387911) (lf 221531) (lf 5507387911) (lf 5507387911)) (node (lf 31855040165) (lf 26889195566) (lf 31855040165) (lf 31855040165)) (node (lf 31329718921) (lf 6274244468558860) (lf 31329718921) (lf 31329718921)) (node (lf 17074802255) (lf 9020691928090672) (lf 17074802255) (lf 17074802255))) (node (node (lf 14179607584394) (lf 51199006) (lf 14179607584394) (lf 14179607584394)) (node (lf 6589012497) (lf 15972884860936) (lf 6589012497) (lf 6589012497)) (node (lf 8599858840176788) (lf 6908250634084366) (lf 8599858840176788) (lf 8599858840176788)) (lf 34021427925)) (node (node (lf 56963733) (lf 55617552) (lf 56963733) (lf 56963733)) (node (lf 10915272581729302) (lf 15971285258290) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 24422941) (lf 5992772710976548) (lf 24422941) (lf 24422941)) (lf 17347436095)) (node (node (lf 5299825683971458054) (lf 66649116) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196767) (lf 6274243931687944) (lf 17062196767) (lf 17062196767)) (node (lf 29151847) (lf 8175028698899494) (lf 29151847) (lf 29151847)) (lf 202021)))) (node (node (node (node (lf 83591) (lf 197939) (lf 83591) (lf 83591)) (node (lf 10421727417093156) (lf 27421874206) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 17480430476446) (lf 8597099701624840) (lf 17480430476446) (lf 17480430476446)) (node (lf 24753131276328) (lf 6697148158074922) (lf 24753131276328) (lf 24753131276328))) (node (node (lf 11278859) (lf 209261) (lf 11278859) (lf 11278859)) (node (lf 8468586027) (lf 27428165686) (lf 8468586027) (lf 8468586027)) (node (lf 53840525) (lf 8597100238495756) (lf 53840525) (lf 53840525)) (node (lf 67493613) (lf 8389847395389490) (lf 67493613) (lf 67493613))) (node (node (lf 76309) (lf 66143868) (lf 76309) (lf 76309)) (node (lf 6556824359486610) (lf 14525081352212) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126663) (lf 8314801699702804) (lf 126663) (lf 126663)) (lf 125673)) (node (node (lf 25677346447) (lf 25004373016) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048293914) (lf 17622166470718) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 12393708112099416) (lf 8174890991509540) (lf 12393708112099416) (lf 12393708112099416)) (lf 67501821))) (node (node (node (lf 9710085) (lf 198981) (lf 9710085) (lf 9710085)) (node (lf 8245123388097674) (lf 17479207775272) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 7473132551373956) (lf 8319473013542920) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61707947) (lf 8316591358901290) (lf 61707947) (lf 61707947))) (node (node (lf 4829408839209325572) (lf 212349) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14910508559) (lf 30117249096) (lf 14910508559) (lf 14910508559)) (node (lf 54368969) (lf 8316999649232908) (lf 54368969) (lf 54368969)) (node (lf 119473) (lf 8389848737566780) (lf 119473) (lf 119473))) (node (node (lf 12389946041476) (lf 27669313552) (lf 12389946041476) (lf 12389946041476)) (node (lf 10844766129644580) (lf 17620549042212) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 56988313) (lf 6274932737073172) (lf 56988313) (lf 56988313)) (lf 66975419)) (node (node (lf 25440785) (lf 24172843036) (lf 25440785) (lf 25440785)) (node (lf 8809175004828826) (lf 8383519566338056) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 120515) (lf 8597928093448228) (lf 120515) (lf 120515)) (lf 207763))) (node (node (node (lf 10231303) (lf 218447) (lf 10231303) (lf 10231303)) (node (lf 14642600485) (lf 25009615916) (lf 14642600485) (lf 14642600485)) (node (lf 52793029) (lf 9017388561344524) (lf 52793029) (lf 52793029)) (node (lf 62245581) (lf 6697973597108272) (lf 62245581) (lf 62245581))) (node (node (lf 6316368399) (lf 17936) (lf 6316368399) (lf 6316368399)) (node (lf 32123999887) (lf 34150087776) (lf 32123999887) (lf 32123999887)) (node (lf 15725791765) (lf 6274107298039822) (lf 15725791765) (lf 15725791765)) (lf 16807938613)) (node (node (lf 41758355) (lf 12805191785488) (lf 41758355) (lf 41758355)) (node (lf 64318101) (lf 16383600024618) (lf 64318101) (lf 64318101)) (node (lf 128723) (lf 9020138414176276) (lf 128723) (lf 128723)) (lf 34023008957)) (node (node (lf 30781295237) (lf 15416541862940) (lf 30781295237) (lf 30781295237)) (node (lf 34006726317) (lf 5992631513925640) (lf 34006726317) (lf 34006726317)) (node (lf 62247653) (lf 6274522836128806) (lf 62247653) (lf 62247653)) (lf 211217))) (node (node (node (lf 9808654857) (lf 217441) (lf 9808654857) (lf 9808654857)) (node (lf 23801973389) (lf 30110433326) (lf 23801973389) (lf 23801973389)) (node (lf 54368971) (lf 8596413043723276) (lf 54368971) (lf 54368971)) (node (lf 12885122300288046) (lf 9023165829271600) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 4464141) (lf 12805194150958) (lf 4464141) (lf 4464141)) (node (lf 20897309677608) (lf 15346491738124) (lf 20897309677608) (lf 20897309677608)) (node (lf 61017) (lf 6697969033705486) (lf 61017) (lf 61017)) (lf 8883330578753716)) (node (node (lf 8141339) (lf 15420031537168) (lf 8141339) (lf 8141339)) (node (lf 64843443) (lf 15349993995324) (lf 64843443) (lf 64843443)) (node (lf 59095765) (lf 6696460157996068) (lf 59095765) (lf 59095765)) (lf 6886012573489609790)) (node (node (lf 12530342511750) (lf 15420568410140) (lf 12530342511750) (lf 12530342511750)) (node (lf 17062190623) (lf 8314937528044552) (lf 17062190623) (lf 17062190623)) (node (lf 31247911) (lf 6909078489036838) (lf 31247911) (lf 31247911)) (lf 197927))))) (node (node (node (node (node (lf 5639) (lf 197931) (lf 5639) (lf 5639)) (node (lf 6587436581) (lf 17347405463580) (lf 6587436581) (lf 6587436581)) (node (lf 25684696735) (lf 6696731277808648) (lf 25684696735) (lf 25684696735)) (node (lf 61197991) (lf 9020140830095398) (lf 61197991) (lf 61197991))) (node (node (lf 4758337233298133508) (lf 207203) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31859235493) (lf 26890768436) (lf 31859235493) (lf 31859235493)) (node (lf 14649955909) (lf 6696731814679564) (lf 14649955909) (lf 14649955909)) (node (lf 62772911) (lf 9023990462998576) (lf 62772911) (lf 62772911))) (node (node (lf 4463113) (lf 47793718) (lf 4463113) (lf 4463113)) (node (lf 46489261) (lf 15349712975884) (lf 46489261) (lf 46489261)) (node (lf 6165082517612825622) (lf 9020137608869902) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 126647)) (node (node (lf 49102491) (lf 17488603052048) (lf 49102491) (lf 49102491)) (node (lf 8668436843023510) (lf 16246165788732) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 66435789) (lf 6204153822991396) (lf 66435789) (lf 66435789)) (lf 34291441343))) (node (node (node (lf 83603) (lf 210231) (lf 83603) (lf 83603)) (node (lf 5372024290913567754) (lf 34132786206) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104131) (lf 8597237140579336) (lf 104131) (lf 104131)) (node (lf 119525) (lf 6626916852327466) (lf 119525) (lf 119525))) (node (node (lf 53287563) (lf 207215) (lf 53287563) (lf 53287563)) (node (lf 14911036967) (lf 26892341306) (lf 14911036967) (lf 14911036967)) (node (lf 106063) (lf 8386131443344396) (lf 106063) (lf 106063)) (node (lf 131823) (lf 9023990731434034) (lf 131823) (lf 131823))) (node (node (lf 11422413333) (lf 39858192) (lf 11422413333) (lf 11422413333)) (node (lf 92725) (lf 14523474927652) (lf 92725) (lf 92725)) (node (lf 23374409) (lf 6626089265810452) (lf 23374409) (lf 23374409)) (lf 17625267687640)) (node (node (lf 15281266961550) (lf 30104666136) (lf 15281266961550) (lf 15281266961550)) (node (lf 25416263339) (lf 17624188387438) (lf 25416263339) (lf 25416263339)) (node (lf 58987) (lf 6626916047021092) (lf 58987) (lf 58987)) (lf 67501793))) (node (node (node (lf 43324037) (lf 211273) (lf 43324037) (lf 43324037)) (node (lf 8200149547) (lf 54041640) (lf 8200149547) (lf 8200149547)) (node (lf 54366919) (lf 9023572777425928) (lf 54366919) (lf 54366919)) (node (lf 12815647313021004) (lf 8389846321647658) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27560057483) (lf 210303) (lf 27560057483) (lf 27560057483)) (node (lf 23802500751) (lf 30118297676) (lf 23802500751) (lf 23802500751)) (node (lf 105161) (lf 8600948529221644) (lf 105161) (lf 105161)) (node (lf 6669628066400871474) (lf 9023442317793340) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 14592728181380) (lf 11978407427088) (lf 14592728181380) (lf 14592728181380)) (node (lf 47539861) (lf 15349719791654) (lf 47539861) (lf 47539861)) (node (lf 38427) (lf 9019313780449300) (lf 38427) (lf 38427)) (lf 17346917997)) (node (node (lf 84643) (lf 30089957404) (lf 84643) (lf 84643)) (node (lf 8202775069) (lf 5780425768183816) (lf 8202775069) (lf 8202775069)) (node (lf 117349) (lf 8387371615160356) (lf 117349) (lf 117349)) (lf 206089))) (node (node (node (lf 52236935) (lf 218453) (lf 52236935) (lf 52236935)) (node (lf 14645746213) (lf 30109909036) (lf 14645746213) (lf 14645746213)) (node (lf 61182661) (lf 6696319497816076) (lf 61182661) (lf 61182661)) (node (lf 34019330765) (lf 8597929704060976) (lf 34019330765) (lf 34019330765))) (node (node (lf 23529856651) (lf 51195928) (lf 23529856651) (lf 23529856651)) (node (lf 6697148857535630) (lf 14522662278152) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 29181184661) (lf 6626088460504078) (lf 29181184661) (lf 29181184661)) (lf 64349877)) (node (node (lf 6414433838244998) (lf 47212560) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 93751) (lf 15349990849584) (lf 93751) (lf 93751)) (node (lf 8811378329097370) (lf 8389843368857620) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024618900871356)) (node (node (lf 15692243223684) (lf 14593515615260) (lf 15692243223684) (lf 15692243223684)) (node (lf 33872505004) (lf 8174062599686152) (lf 33872505004) (lf 33872505004)) (node (lf 62245573) (lf 6274935152992294) (lf 62245573) (lf 62245573)) (lf 218397)))) (node (node (node (node (lf 69253) (lf 208171) (lf 69253) (lf 69253)) (node (lf 14105727527) (lf 17475986542622) (lf 14105727527) (lf 14105727527)) (node (lf 34275684015) (lf 6274931126460424) (lf 34275684015) (lf 34275684015)) (node (lf 64868007) (lf 8600952018882598) (lf 64868007) (lf 64868007))) (node (node (lf 13764332424324) (lf 202089) (lf 13764332424324) (lf 13764332424324)) (node (lf 8316454742348964) (lf 30112006196) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 11687544079550476) (lf 9018900389843980) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 66969295) (lf 8386823738390578) (lf 66969295) (lf 66969295))) (node (node (lf 9573450028423176) (lf 53577292) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5516420680164066322) (lf 15348102881294) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 111255) (lf 5851895635134484) (lf 111255) (lf 111255)) (lf 66973367)) (node (node (lf 16005653) (lf 39866392) (lf 16005653) (lf 16005653)) (node (lf 92825) (lf 17617452574268) (lf 92825) (lf 92825)) (node (lf 65119) (lf 8315216164049956) (lf 65119) (lf 65119)) (lf 9024756338244798))) (node (node (node (lf 3412485) (lf 215355) (lf 3412485) (lf 3412485)) (node (lf 31587130027) (lf 15416541862952) (lf 31587130027) (lf 31587130027)) (node (lf 5840188786643076100) (lf 8175711867140104) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29152811) (lf 6909079025907754) (lf 29152811) (lf 29152811))) (node (node (lf 53302923) (lf 205173) (lf 53302923) (lf 53302923)) (node (lf 8468059687) (lf 30113579066) (lf 8468059687) (lf 8468059687)) (node (lf 11759152057322510) (lf 8175712404011020) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 121577) (lf 8386962519522364) (lf 121577) (lf 121577))) (node (node (lf 4974933053048890372) (lf 21214279696) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 7126927893) (lf 15349719267364) (lf 7126927893) (lf 7126927893)) (node (lf 59093717) (lf 9018626585676820) (lf 59093717) (lf 59093717)) (lf 33355323)) (node (node (lf 25443869) (lf 7895063669542936) (lf 25443869) (lf 25443869)) (node (lf 25684694683) (lf 5850244757067784) (lf 25684694683) (lf 25684694683)) (node (lf 124645) (lf 8597240898675748) (lf 124645) (lf 124645)) (lf 131809))) (node (node (node (lf 51714693) (lf 211277) (lf 51714693) (lf 51714693)) (node (lf 6051088909) (lf 66649128) (lf 6051088909) (lf 6051088909)) (node (lf 60657287) (lf 6624438924614668) (lf 60657287) (lf 60657287)) (node (lf 6561611424266754092) (lf 9023439901874218) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 14041895736452) (lf 217471) (lf 14041895736452) (lf 14041895736452)) (node (lf 32124526247) (lf 30118821966) (lf 32124526247) (lf 32124526247)) (node (lf 43603) (lf 9023435875342348) (lf 43603) (lf 43603)) (node (lf 64874163) (lf 9023580830489668) (lf 64874163) (lf 64874163))) (node (node (lf 8138259) (lf 23365963792) (lf 8138259) (lf 8138259)) (node (lf 32930883237) (lf 14523476500522) (lf 32930883237) (lf 32930883237)) (node (lf 113363) (lf 8597238751192084) (lf 113363) (lf 113363)) (lf 16807942717)) (node (node (lf 84517) (lf 45111324) (lf 84517) (lf 84517)) (node (lf 16793237021) (lf 6273006981097480) (lf 16793237021) (lf 16793237021)) (node (lf 27576869) (lf 9023164218658852) (lf 27576869) (lf 27576869)) (lf 203021))) (node (node (node (lf 43855495) (lf 210267) (lf 43855495) (lf 43855495)) (node (lf 23801976461) (lf 24204830766) (lf 23801976461) (lf 23801976461)) (node (lf 61190857) (lf 8596275604768780) (lf 61190857) (lf 61190857)) (node (lf 8882779749193900) (lf 9020279611227184) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 11978432910470) (lf 34332) (lf 11978432910470) (lf 11978432910470)) (node (lf 8386960790473870) (lf 14525078206472) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8600134121530564) (lf 8174475721856014) (lf 8600134121530564) (lf 8600134121530564)) (lf 64342741)) (node (node (lf 40185493) (lf 52465680) (lf 40185493) (lf 40185493)) (node (lf 10911423350197270) (lf 16247773255728) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 25475613) (lf 9023436949084180) (lf 25475613) (lf 25475613)) (lf 9024618093459644)) (node (node (lf 5298136284355380230) (lf 55617564) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062196791) (lf 9018487536109576) (lf 17062196791) (lf 17062196791)) (node (lf 60132005) (lf 8597103728156710) (lf 60132005) (lf 60132005)) (lf 220447)))) (node (node (node (node (lf 99973) (lf 201009) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 24469072926) (lf 14103628297) (lf 14103628297)) (node (lf 17480431529134) (lf 8174887233413128) (lf 17480431529134) (lf 17480431529134)) (node (lf 14119899689) (lf 9023989120821286) (lf 14119899689) (lf 14119899689))) (node (node (lf 26883461764) (lf 200045) (lf 26883461764) (lf 26883461764)) (node (lf 8316454742345868) (lf 8881054487193652) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 53843597) (lf 6908250365648908) (lf 53843597) (lf 53843597)) (node (lf 34288291503) (lf 8175854943239218) (lf 34288291503) (lf 34288291503))) (node (node (lf 47001235) (lf 58803808) (lf 47001235) (lf 47001235)) (node (lf 32664021683) (lf 14521860114452) (lf 32664021683) (lf 32664021683)) (node (lf 114375) (lf 6696320571557908) (lf 114375) (lf 114375)) (lf 126697)) (node (node (lf 8140303) (lf 23393754136) (lf 8140303) (lf 8140303)) (node (lf 8471737899) (lf 15972899016766) (lf 8471737899) (lf 8471737899)) (node (lf 130783) (lf 6626778608066596) (lf 130783) (lf 130783)) (lf 17347443297))) (node (node (node (lf 5511685) (lf 197951) (lf 5511685) (lf 5511685)) (node (lf 31590276779) (lf 13768073439272) (lf 31590276779) (lf 31590276779)) (node (lf 30791801541) (lf 9020136803563528) (lf 30791801541) (lf 30791801541)) (node (lf 62248619) (lf 8597928898754602) (lf 62248619) (lf 62248619))) (node (node (lf 10342375949) (lf 199555) (lf 10342375949) (lf 10342375949)) (node (lf 14914706987) (lf 27432884296) (lf 14914706987) (lf 14914706987)) (node (lf 27836386959) (lf 9020137340434444) (lf 27836386959) (lf 27836386959)) (node (lf 121521) (lf 8387374836385852) (lf 121521) (lf 121521))) (node (node (lf 28628560517) (lf 14352) (lf 28628560517) (lf 28628560517)) (node (lf 15719492133) (lf 16246159497252) (lf 15719492133) (lf 15719492133)) (node (lf 115417) (lf 8315214016566292) (lf 115417) (lf 115417)) (lf 66451131)) (node (node (lf 7614993) (lf 41434140) (lf 7614993) (lf 7614993)) (node (lf 6697975103968410) (lf 6905775927597064) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 124647) (lf 8175715625236516) (lf 124647) (lf 124647)) (lf 201987))) (node (node (node (lf 69127) (lf 210255) (lf 69127) (lf 69127)) (node (lf 14641550861) (lf 14595931543592) (lf 14641550861) (lf 14641550861)) (node (lf 11547632701049924) (lf 6624851241478156) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 62248621) (lf 8386136275182640) (lf 62248621) (lf 62248621))) (node (node (lf 73231) (lf 201089) (lf 73231) (lf 73231)) (node (lf 32123999911) (lf 33878505556) (lf 32123999911) (lf 32123999911)) (node (lf 124627) (lf 8384070127462414) (lf 124627) (lf 124627)) (node (lf 16807945813) (lf 9023997979191400) (lf 16807945813) (lf 16807945813))) (node (node (lf 41759383) (lf 34124353552) (lf 41759383) (lf 41759383)) (node (lf 64322229) (lf 14526160865322) (lf 64322229) (lf 64322229)) (node (lf 128735) (lf 8175713477752852) (lf 128735) (lf 128735)) (lf 6849983639568037948)) (node (node (lf 5263726381305709572) (lf 45636636) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16793229853) (lf 8595175556261896) (lf 16793229853) (lf 16793229853)) (node (lf 30722629) (lf 9023576535522340) (lf 30722629) (lf 30722629)) (lf 197903))) (node (node (node (lf 5509489161) (lf 207763) (lf 5509489161) (lf 5509489161)) (node (lf 31859235499) (lf 27426068526) (lf 31859235499) (lf 31859235499)) (node (lf 8177644761352328) (lf 6626088192068620) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17074802223) (lf 8319478382252080) (lf 17074802223) (lf 17074802223))) (node (node (lf 14179607584390) (lf 24201947176) (lf 14179607584390) (lf 14179607584390)) (node (lf 6589010449) (lf 17620541702152) (lf 6589010449) (lf 6589010449)) (node (lf 8600133718083732) (lf 8315625528123406) (lf 8600133718083732) (lf 8600133718083732)) (lf 34021427893)) (node (node (lf 56963721) (lf 58769424) (lf 56963721) (lf 56963721)) (node (lf 50163379) (lf 15972895871026) (lf 50163379) (lf 50163379)) (node (lf 32815693) (lf 6203878945082404) (lf 32815693) (lf 32815693)) (lf 6886012574028586078)) (node (node (lf 5299825684776764422) (lf 14045636759580) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8470158879) (lf 6626087655197704) (lf 8470158879) (lf 8470158879)) (node (lf 27577895) (lf 8386134933005350) (lf 27577895) (lf 27577895)) (lf 204069)))) (node (node (node (node (lf 99975) (lf 202035) (lf 99975) (lf 99975)) (node (lf 7931189803) (lf 27690310686) (lf 7931189803) (lf 7931189803)) (node (lf 8949980942916766) (lf 9019312169836552) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 12673603213496360) (lf 8174891796815914) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 11279883) (lf 197999) (lf 11279883) (lf 11279883)) (node (lf 6589011471) (lf 28501911606) (lf 6589011471) (lf 6589011471)) (node (lf 58038925) (lf 9019312706707468) (lf 58038925) (lf 58038925)) (node (lf 122605) (lf 8600953629495346) (lf 122605) (lf 122605))) (node (node (lf 11415071251) (lf 66160252) (lf 11415071251) (lf 11415071251)) (node (lf 8527424343074466) (lf 15349715073044) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 102039) (lf 8596276678510612) (lf 102039) (lf 102039)) (lf 125657)) (node (node (lf 25677344399) (lf 26883428376) (lf 25677344399) (lf 25677344399)) (node (lf 25685227187) (lf 16798746208360) (lf 25685227187) (lf 25685227187)) (node (lf 17622443342040) (lf 8315628480913444) (lf 17622443342040) (lf 17622443342040)) (lf 67501821))) (node (node (node (lf 18098693) (lf 200005) (lf 18098693) (lf 18098693)) (node (lf 8245948021818506) (lf 48788520) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8036082504795268) (lf 8600947992350728) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8812479994762410) (lf 9020278805920810) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4830534739116168196) (lf 213919) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14914706959) (lf 33875359816) (lf 14914706959) (lf 14914706959)) (node (lf 106189) (lf 8387368393934860) (lf 106189) (lf 106189)) (node (lf 131761) (lf 8600954971672636) (lf 131761) (lf 131761))) (node (node (lf 14588969297028) (lf 30089951248) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766129644564) (lf 17622159654948) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 111257) (lf 6626776460582932) (lf 111257) (lf 111257)) (lf 65922747)) (node (node (lf 18979) (lf 20508) (lf 18979) (lf 18979)) (node (lf 8809037429298330) (lf 9016838268655624) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 120483) (lf 9020140561659940) (lf 120483) (lf 120483)) (lf 209815))) (node (node (node (lf 18632199) (lf 211285) (lf 18632199) (lf 18632199)) (node (lf 8200149517) (lf 26888671276) (lf 8200149517) (lf 8200149517)) (node (lf 27030030985) (lf 5851894561392652) (lf 27030030985) (lf 27030030985)) (node (lf 62245549) (lf 6909079831214128) (lf 62245549) (lf 62245549))) (node (node (lf 10611335695) (lf 83472) (lf 10611335695) (lf 10611335695)) (node (lf 25681546895) (lf 34157427836) (lf 25681546895) (lf 25681546895)) (node (lf 6128983214411523140) (lf 6625951021549582) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 16807930421)) (node (node (lf 48049811) (lf 45636624) (lf 48049811) (lf 48049811)) (node (lf 25414683285) (lf 16795916888106) (lf 25414683285) (lf 25414683285)) (node (lf 108187) (lf 9020275853130772) (lf 108187) (lf 108187)) (lf 34560404157)) (node (node (lf 30783392389) (lf 12805997094940) (lf 30783392389) (lf 30783392389)) (node (lf 34006723245) (lf 6203737748031496) (lf 34006723245) (lf 34006723245)) (node (lf 64344805) (lf 6626366559638566) (lf 64344805) (lf 64344805)) (lf 202005))) (node (node (node (lf 4757210232804084740) (lf 218465) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31856089765) (lf 33868544046) (lf 31856089765) (lf 31856089765)) (node (lf 61709003) (lf 9018625511934988) (lf 61709003) (lf 61709003)) (node (lf 12886153764576302) (lf 8601228238968880) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 6581132813) (lf 45696558) (lf 6581132813) (lf 6581132813)) (node (lf 10699422554935312) (lf 14522663326732) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 45591) (lf 6909075267811342) (lf 45591) (lf 45591)) (lf 33353271)) (node (node (lf 15481371) (lf 17344184225808) (lf 15481371) (lf 15481371)) (node (lf 50163367) (lf 14526165583932) (lf 50163367) (lf 50163367)) (node (lf 59095757) (lf 8174203796737060) (lf 59095757) (lf 59095757)) (lf 6885977045520137278)) (node (node (lf 15829952974498) (lf 17344721098780) (lf 15829952974498) (lf 15829952974498)) (node (lf 11197297448213534) (lf 8596412506852360) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 27037223) (lf 8175715893671974) (lf 27037223) (lf 27037223)) (lf 200999))))) (node (node (node (node (node (lf 9739) (lf 199979) (lf 9739) (lf 9739)) (node (lf 5513169417) (lf 11978407432222) (lf 5513169417) (lf 5513169417)) (node (lf 34275686063) (lf 8315212405953544) (lf 34275686063) (lf 34275686063)) (node (lf 64872167) (lf 9020278269049894) (lf 64872167) (lf 64872167))) (node (node (lf 27017941639) (lf 209251) (lf 27017941639) (lf 27017941639)) (node (lf 31855037069) (lf 27427641396) (lf 31855037069) (lf 31855037069)) (node (lf 10354461197) (lf 6907838048785420) (lf 10354461197) (lf 10354461197)) (node (lf 66969319) (lf 6697973865543730) (lf 66969319) (lf 66969319))) (node (node (lf 6581131785) (lf 51211318) (lf 6581131785) (lf 6581131785)) (node (lf 46488748) (lf 16246153205772) (lf 46488748) (lf 46488748)) (node (lf 111315) (lf 8175850111400974) (lf 111315) (lf 111315)) (lf 66973427)) (node (node (lf 49100435) (lf 20411594776) (lf 49100435) (lf 49100435)) (node (lf 48065177) (lf 16247776401468) (lf 48065177) (lf 48065177)) (node (lf 17347430951116) (lf 6626366291203108) (lf 17347430951116) (lf 17347430951116)) (lf 34290392767))) (node (node (node (lf 99987) (lf 214327) (lf 99987) (lf 99987)) (node (lf 5372024291182003210) (lf 45111336) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 100933) (lf 9019449608791048) (lf 100933) (lf 100933)) (node (lf 119497) (lf 8175029235770410) (lf 119497) (lf 119497))) (node (node (lf 44899979) (lf 209263) (lf 44899979) (lf 44899979)) (node (lf 8468585999) (lf 27429214266) (lf 8468585999) (lf 8468585999)) (node (lf 11759152057324614) (lf 9019450145661964) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 67493553) (lf 6909218880781372) (lf 67493553) (lf 67493553))) (node (node (lf 11422415381) (lf 15413589061648) (lf 11422415381) (lf 11422415381)) (node (lf 8201201189) (lf 15348108648484) (lf 8201201189) (lf 8201201189)) (node (lf 23374361) (lf 8174201649253396) (lf 23374361) (lf 23374361)) (lf 128635)) (node (node (lf 7824008685366414) (lf 33862776856) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25416263323) (lf 17624990548084) (lf 25416263323) (lf 25416263323)) (node (lf 6381115388755739682) (lf 6697284791723044) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 131837))) (node (node (node (lf 51712645) (lf 213321) (lf 51712645) (lf 51712645)) (node (lf 6588487181) (lf 55617576) (lf 6588487181) (lf 6588487181)) (node (lf 60658375) (lf 9023985094289416) (lf 60658375) (lf 60658375)) (node (lf 12815647313020972) (lf 8600952555753514) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 27560057477) (lf 211867) (lf 27560057477) (lf 27560057477)) (node (lf 32124526251) (lf 33876408396) (lf 32124526251) (lf 32124526251)) (node (lf 115405) (lf 9023160997433356) (lf 115405) (lf 115405)) (node (lf 64875251) (lf 9023579756747836) (lf 64875251) (lf 64875251))) (node (node (lf 77335) (lf 12528165338128) (lf 77335) (lf 77335)) (node (lf 64318131) (lf 15349988228134) (lf 64318131) (lf 64318131)) (node (lf 63003) (lf 6626913899537428) (lf 63003) (lf 63003)) (lf 17346914925)) (node (node (lf 85667) (lf 33855393820) (lf 85667) (lf 85667)) (node (lf 16793237045) (lf 5850794512885768) (lf 16793237045) (lf 16793237045)) (node (lf 28627557) (lf 8319476771639332) (lf 28627557) (lf 28627557)) (lf 208137))) (node (node (node (lf 39657095) (lf 221525) (lf 39657095) (lf 39657095)) (node (lf 14641547789) (lf 33868019756) (lf 14641547789) (lf 14641547789)) (node (lf 52791945) (lf 8174063136557068) (lf 52791945) (lf 52791945)) (node (lf 34019330733) (lf 9020142172272688) (lf 34019330733) (lf 34019330733))) (node (node (lf 23529856647) (lf 21918923804) (lf 23529856647) (lf 23529856647)) (node (lf 8386960926004390) (lf 14523467587592) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 32940337813) (lf 8314938333350926) (lf 32940337813) (lf 32940337813)) (lf 66448101)) (node (node (lf 78361) (lf 47737872) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 15971284734000) (lf 8470160935) (lf 8470160935)) (node (lf 25475669) (lf 9023162071175188) (lf 25475669) (lf 25475669)) (lf 9024618900863164)) (node (node (lf 8034429470852228) (lf 52465692) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 97855) (lf 8314800089090056) (lf 97855) (lf 97855)) (node (lf 62245541) (lf 6626778876502054) (lf 62245541) (lf 62245541)) (lf 220445)))) (node (node (node (node (lf 71301) (lf 216367) (lf 71301) (lf 71301)) (node (lf 14103629321) (lf 23126890526) (lf 14103629321) (lf 14103629321)) (node (lf 34275683999) (lf 6626774849970184) (lf 34275683999) (lf 34275683999)) (node (lf 60657319) (lf 9023164487094310) (lf 60657319) (lf 60657319))) (node (node (lf 26879528068) (lf 207209) (lf 26879528068) (lf 26879528068)) (node (lf 8315629705185420) (lf 33870116916) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 11688643591178252) (lf 6274931663331340) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 66969263) (lf 8597929972496434) (lf 66969263) (lf 66969263))) (node (node (lf 13380115) (lf 54101582) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 15349981936654) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 108231) (lf 6203739358644244) (lf 108231) (lf 108231)) (lf 64868023)) (node (node (lf 8194894349) (lf 15413589069848) (lf 8194894349) (lf 8194894349)) (node (lf 47802520) (lf 17620555333692) (lf 47802520) (lf 47802520)) (node (lf 48671) (lf 8385584908751908) (lf 48671) (lf 48671)) (lf 9024755801373886))) (node (node (node (lf 5509637) (lf 219451) (lf 5509637) (lf 5509637)) (node (lf 25144153739) (lf 17340694551592) (lf 25144153739) (lf 25144153739)) (node (lf 5840189336398889988) (lf 8316449356544008) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62773995) (lf 8175716430542890) (lf 62773995) (lf 62773995))) (node (node (lf 7118946179815563) (lf 207221) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6319525391) (lf 33871689786) (lf 6319525391) (lf 6319525391)) (node (lf 54367887) (lf 8316449893414924) (lf 54367887) (lf 54367887)) (node (lf 62247601) (lf 9020281221839932) (lf 62247601) (lf 62247601))) (node (node (lf 4974933053049678340) (lf 10500112) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 15717393957) (lf 15349987703844) (lf 15717393957) (lf 15717393957)) (node (lf 56994505) (lf 6626364143719444) (lf 56994505) (lf 56994505)) (lf 66976507)) (node (node (lf 8139281) (lf 7473126079240216) (lf 8139281) (lf 8139281)) (node (lf 33738815147) (lf 6202088480577544) (lf 33738815147) (lf 33738815147)) (node (lf 117443) (lf 9019453366887460) (lf 117443) (lf 117443)) (lf 197891))) (node (node (node (lf 43330181) (lf 212301) (lf 43330181) (lf 43330181)) (node (lf 14641550885) (lf 14595394670632) (lf 14641550885) (lf 14641550885)) (node (lf 8106588688450694) (lf 9016976244481036) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12815647311435820) (lf 6626917657633840) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 27425577610) (lf 219519) (lf 27425577610) (lf 27425577610)) (node (lf 25682075279) (lf 33876932686) (lf 25682075279) (lf 25682075279)) (node (lf 58963) (lf 9023985631160332) (lf 58963) (lf 58963)) (node (lf 65922739) (lf 9023448223373416) (lf 65922739) (lf 65922739))) (node (node (lf 14429715) (lf 20496) (lf 14429715) (lf 14429715)) (node (lf 32930883221) (lf 14523744937002) (lf 32930883221) (lf 32930883221)) (node (lf 113355) (lf 9019451219403796) (lf 113355) (lf 113355)) (lf 6849983639570143324)) (node (node (lf 7125357093) (lf 14041878648860) (lf 7125357093) (lf 7125357093)) (node (lf 8201198109) (lf 6624850704607240) (lf 8201198109) (lf 8201198109)) (node (lf 30726757) (lf 8390120394250276) (lf 30726757) (lf 30726757)) (lf 204045))) (node (node (node (lf 52252295) (lf 212315) (lf 52252295) (lf 52252295)) (node (lf 25412589221) (lf 24473267246) (lf 25412589221) (lf 25412589221)) (node (lf 56988297) (lf 9018488072980492) (lf 56988297) (lf 56988297)) (node (lf 122479) (lf 8317004481071152) (lf 122479) (lf 122479))) (node (node (lf 14177456166022) (lf 99868) (lf 14177456166022) (lf 14177456166022)) (node (lf 90673) (lf 15349711927304) (lf 90673) (lf 90673)) (node (lf 7755433910044820) (lf 6626775655276558) (lf 7755433910044820) (lf 7755433910044820)) (lf 64342709)) (node (node (lf 40185481) (lf 53516304) (lf 40185481) (lf 40185481)) (node (lf 10915272581735462) (lf 16385212210224) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 24422989) (lf 9023574388038676) (lf 24422989) (lf 24422989)) (lf 130687)) (node (node (lf 5299825684777029154) (lf 58769436) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471207455) (lf 5992768952880136) (lf 8471207455) (lf 8471207455)) (node (lf 8601235784829092) (lf 6626916315456550) (lf 8601235784829092) (lf 8601235784829092)) (lf 198949)))) (node (node (node (node (lf 71303) (lf 203057) (lf 71303) (lf 71303)) (node (lf 14105727497) (lf 25005945886) (lf 14105727497) (lf 14105727497)) (node (lf 17480431529118) (lf 8315624722817032) (lf 17480431529118) (lf 17480431529118)) (node (lf 14119375401) (lf 6274935689863210) (lf 14119375401) (lf 14119375401))) (node (node (lf 71179) (lf 203117) (lf 71179) (lf 71179)) (node (lf 89647) (lf 25012237366) (lf 89647) (lf 89647)) (node (lf 58038981) (lf 8174887770284044) (lf 58038981) (lf 58038981)) (node (lf 8953285932850350) (lf 8316592432643122) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 47003283) (lf 58769475) (lf 47003283) (lf 47003283)) (node (lf 25146779283) (lf 14522665423892) (lf 25146779283) (lf 25146779283)) (node (lf 126687) (lf 6907426805663764) (lf 126687) (lf 126687)) (lf 131829)) (node (node (lf 16530959) (lf 24199063576) (lf 16530959) (lf 16530959)) (node (lf 8202774059) (lf 16385215880254) (lf 8202774059) (lf 8202774059)) (node (lf 114335) (lf 6697147352768548) (lf 114335) (lf 114335)) (lf 51573488736))) (node (node (node (lf 9705989) (lf 209815) (lf 9705989) (lf 9705989)) (node (lf 6556273527833738) (lf 14592710305832) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28642216581) (lf 6909211901459464) (lf 28642216581) (lf 28642216581)) (node (lf 62772907) (lf 9020141366966314) (lf 62772907) (lf 62772907))) (node (node (lf 10346570253) (lf 201607) (lf 10346570253) (lf 10346570253)) (node (lf 14910510607) (lf 27701320776) (lf 14910510607) (lf 14910510607)) (node (lf 32132402831) (lf 8316587332369420) (lf 32132402831) (lf 32132402831)) (node (lf 131817) (lf 9020693538703420) (lf 131817) (lf 131817))) (node (node (lf 28635902613) (lf 26862434320) (lf 28635902613) (lf 28635902613)) (node (lf 15719492117) (lf 16247770109988) (lf 15719492117) (lf 15719492117)) (node (lf 59093657) (lf 8385582761268244) (lf 59093657) (lf 59093657)) (lf 66975475)) (node (node (lf 25442841) (lf 14177439071260) (lf 25442841) (lf 25442841)) (node (lf 8809175004832938) (lf 8172413332232200) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 118467) (lf 8316453114640420) (lf 118467) (lf 118467)) (lf 203659))) (node (node (node (lf 3936775) (lf 213327) (lf 3936775) (lf 3936775)) (node (lf 8200149541) (lf 24204306476) (lf 8200149541) (lf 8200149541)) (node (lf 11546531175368712) (lf 8172963624921100) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 34019333805) (lf 8597242509288496) (lf 34019333805) (lf 34019333805))) (node (node (lf 10607664651) (lf 203137) (lf 10607664651) (lf 10607664651)) (node (lf 25681548943) (lf 34146942036) (lf 25681548943) (lf 25681548943)) (node (lf 108179) (lf 5851894829828110) (lf 108179) (lf 108179)) (node (lf 16807945781) (lf 9023586199198828) (lf 16807945781) (lf 16807945781))) (node (node (lf 40185479) (lf 45111312) (lf 40185479) (lf 40185479)) (node (lf 47532693) (lf 15971283161130) (lf 47532693) (lf 47532693)) (node (lf 114331) (lf 8316450967156756) (lf 114331) (lf 114331)) (lf 6849877879488034876)) (node (node (lf 24338844293) (lf 14042147085340) (lf 24338844293) (lf 24338844293)) (node (lf 11126790996121628) (lf 9017388024473608) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 30722597) (lf 9023988852385828) (lf 30722597) (lf 30722597)) (lf 200975))) (node (node (node (lf 9804456457) (lf 211297) (lf 9804456457) (lf 9804456457)) (node (lf 31855040141) (lf 27694505006) (lf 31855040141) (lf 31855040141)) (node (lf 104011) (lf 6907563170876428) (lf 104011) (lf 104011)) (node (lf 17074789935) (lf 8389847126954032) (lf 17074789935) (lf 17074789935))) (node (node (lf 7259959083209862) (lf 83496) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6588486161) (lf 17622152314888) (lf 6588486161) (lf 6588486161)) (node (lf 45651) (lf 9019312975142926) (lf 45651) (lf 45651)) (lf 34021419701)) (node (node (lf 14863981684872) (lf 66123792) (lf 14863981684872) (lf 14863981684872)) (node (lf 48064167) (lf 17620552712242) (lf 48064167) (lf 48064167)) (node (lf 24418845) (lf 6274247689784356) (lf 24418845) (lf 24418845)) (lf 6886012574028577854)) (node (node (lf 31052357287) (lf 14183613110300) (lf 31052357287) (lf 31052357287)) (node (lf 17062194735) (lf 6907562634005512) (lf 17062194735) (lf 17062194735)) (node (lf 31252071) (lf 9019453635322918) (lf 31252071) (lf 31252071)) (lf 207141)))) (node (node (node (node (lf 75403) (lf 214325) (lf 75403) (lf 75403)) (node (lf 5370334616419582986) (lf 28495620126) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 35395) (lf 6626912288924680) (lf 35395) (lf 35395)) (node (lf 24753131261992) (lf 8315629286219818) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 37558923) (lf 201071) (lf 37558923) (lf 37558923)) (node (lf 14911036971) (lf 30112530486) (lf 14911036971) (lf 14911036971)) (node (lf 62233229) (lf 6626912825795596) (lf 62233229) (lf 62233229)) (node (lf 62773937) (lf 9023166097707058) (lf 62773937) (lf 62773937))) (node (node (lf 7121154581) (lf 66684542) (lf 7121154581) (lf 7121154581)) (node (lf 8527149196461202) (lf 17622155460628) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126615) (lf 9018489146722324) (lf 126615) (lf 126615)) (lf 131817)) (node (node (lf 15277104901262) (lf 27420301336) (lf 15277104901262) (lf 15277104901262)) (node (lf 25685227179) (lf 16798749354088) (lf 25685227179) (lf 25685227179)) (node (lf 52837) (lf 8385997225615396) (lf 52837) (lf 52837)) (lf 34560932577))) (node (node (node (lf 18106885) (lf 202053) (lf 18106885) (lf 18106885)) (node (lf 8245948290253962) (lf 13768878748712) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8036632260609156) (lf 9023160460562440) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 121453) (lf 8317003675764778) (lf 121453) (lf 121453))) (node (node (lf 4830535840239196682) (lf 215421) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 5444222897855679502) (lf 34143796296) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 106185) (lf 8598474628040716) (lf 106185) (lf 106185)) (node (lf 17624191848624) (lf 9023167439884348) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 14592728181394) (lf 33855387664) (lf 14592728181394) (lf 14592728181394)) (node (lf 10844766129637396) (lf 14522670142502) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 47691) (lf 8174888844025876) (lf 47691) (lf 47691)) (lf 65918651)) (node (node (lf 20003) (lf 26862440476) (lf 20003) (lf 20003)) (node (lf 8809174868251802) (lf 6202225919532040) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124611) (lf 8316590553594916) (lf 124611) (lf 124611)) (lf 220075))) (node (node (node (lf 37556871) (lf 212309) (lf 37556871) (lf 37556871)) (node (lf 14645748269) (lf 27425544236) (lf 14645748269) (lf 14645748269)) (node (lf 61182663) (lf 5992632050796556) (lf 61182663) (lf 61182663)) (node (lf 66443981) (lf 8175717235849264) (lf 66443981) (lf 66443981))) (node (node (lf 10615529999) (lf 34320) (lf 10615529999) (lf 10615529999)) (node (lf 32128196263) (lf 15343269451784) (lf 32128196263) (lf 32128196263)) (node (lf 6128138514200037396) (lf 8385169639098382) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 6705727163172169780)) (node (node (lf 41758343) (lf 15416541862928) (lf 41758343) (lf 41758343)) (node (lf 32932981413) (lf 17620550615082) (lf 32932981413) (lf 32932981413)) (node (lf 128715) (lf 8387369467676692) (lf 128715) (lf 128715)) (lf 34021431997)) (node (node (lf 12392634598532) (lf 47212572) (lf 12392634598532) (lf 12392634598532)) (node (lf 25416001708) (lf 6274106492733448) (lf 25416001708) (lf 25416001708)) (node (lf 61196997) (lf 8174478943081510) (lf 61196997) (lf 61196997)) (lf 205077))) (node (node (node (lf 4758337232222555140) (lf 220075) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 25413638797) (lf 34136980526) (lf 25413638797) (lf 25413638797)) (node (lf 61710027) (lf 6204150601765900) (lf 61710027) (lf 61710027)) (node (lf 12886153763527726) (lf 9023440707180592) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 4464137) (lf 51207214) (lf 4464137) (lf 4464137)) (node (lf 20897309677584) (lf 14523468636172) (lf 20897309677584) (lf 20897309677584)) (node (lf 42567) (lf 8175712672446478) (lf 42567) (lf 42567)) (lf 126707)) (node (node (lf 15482395) (lf 17344721098768) (lf 15482395) (lf 15482395)) (node (lf 48058007) (lf 15350799304764) (lf 48058007) (lf 48058007)) (node (lf 66437853) (lf 8385310030842916) (lf 66437853) (lf 66437853)) (lf 34560931567)) (node (node (lf 15828877395078) (lf 17482160576540) (lf 15828877395078) (lf 15828877395078)) (node (lf 25684700847) (lf 9018624975064072) (lf 25684700847) (lf 25684700847)) (node (lf 62771943) (lf 8316453383075878) (lf 62771943) (lf 62771943)) (lf 202023))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26689bd807cb2e2bfa01d2cecb222ce603722188b13edd0aa3ed49fb29889f93dcc01643a8f7180ccbb62e15f1f2ca9f1d80bca3a0bb602b7cd9ff5809d0fe43260232c8a01f29b8b3942ad18e42a601b39a87b23758ecd805c0820645f630e49f617f9c7ee7f960133929f8e7cc5f9f2caa01127ec9a27e746e727e89f61b948672688865804cf3a3478f19803cb0a32f8ec5802ce063118e49801cc4a32c8d7d671dbb2671856e6f5600339a88122ca8f363808f1579ec9a22c18dee79e5fff2048b2a7c85f9f3749f9d7fecb2e7c85dc72cb9dc57fdd4ca7fcc3724ab5fef3d39f517facb0a3b45fe70f586e57f8d19a407d15240749e326889e1099c27209980517f7cb2e0b0830a0d348f723d8ac92b0cac22515fdb1e38ea51dccaa22a987717cfcb2e7cf5f1f2019f1d7d9caa62a59f657f5d17a4155fd3266885226e5fcf3949f497f2c082066504b4639049349cd267f05fc722190d346390d22825fc33838e162e15fbf46690b345490b17eecdee2c18ecd7edc6121db5fb32cb88127715faf2bf8b39278c26e2785fab2948b357d7df5e3bb5fa73288e663b15fa32f083c17e7cb062785ee72689ee53f6d0723f65f5f7d78b357e6c66a6d7504f459904d7e5ce0637f8b857e4ce7239b8b857e3c9aa39b8da13f0c9a23f05f8b15b9cc57e1cb2a39d88123c85f832688b0227849db26889e1219c8662765f7f26889d943ed0fe43e48932ca88223478f1d04ac2be2248a41049c12600681297decafe3b35f333129f3134acd2634a8b857ddcdca3778b857dbcf423808b2a3708dce3979f6d7dcc6261da5f6f3c49f6b3408d0e2e15f670b08341414d0724145f6331a84757d7d0ee7d6d18e4625f5739a9f532c28cbe3b45f4f0c28b2e77187720ad82c218f5f4b2c68dfa1fc8eed7cdcb227cd517745e91757d1d17e7d089c1430d0c23a9916645f50bf42f908f45e908d7d0d1664305f3f20082c27715f3b45e91913f1d0be45e8fc57cdca6a7ca5f333808b2a3118b8639c8d023c45f2f3708dce2e15f2b2bf8f522ce5f273948ea57c8c2aa7715e030c183410e8c07e0e84ff705185aa7804f833fd916a3e05f1f39d9f1b3868f152e4cb9230d5ea30e38c1e7a85ee30e39f1a1c08a423079ee17c6c38e0fe9e9f3819e9d7c5cb722de822e1905f132de8b6603183fd7c3c45a2e15f0b05181917c1c37a1cc849e7935eaf3b98cf1798de623f85e1f0519e1d069c3967ab419f067801e0695f03316856e04e84457bfc5963029e657bec0ce2905ef70dc93117bcc3564c45eef497836e4a85eeb04e855e1115ee72bd89e17b8c0de0ff5edf20f89122185edb4028fdd7b5c3961a38d9618f508343a90817b4de563f75ecf0b3871d7b2c09209d5ec73158c997b0cc022e15ebf13684797aec1360605eb720f89b62175eb30e58b662dc840600c86457abc02e00f84062da86457aacc523235ea704c81fa05d5ea303784017a7cc1e2905de30289de1446d162446430f0c4830e0144f9745b8f957a6d0123db81e93d7cf5e0055e9716980d211d8b661015e9315485f57a3cff645a902617c4f673d980157a2cbe630d5e8731c8ac97a0d16244b46037918601220c842250888179fc83e2ea89b62185e7b29789e1457c6a2141503745a9035096cdbe0968edb3dd915d3b2ceca2a88ed979dc21205d5e730358a4179bc8422205e6b0378a41456d14645645070e2809614183bd77fcc560e081362449dfd799c0d20ff5e6345b9029797c3f60fe802e2d9847d796cbd60e286b20f05dff77f844544dc0320a14f7b3de9135795d16a3fd5e5304d891277f84493ffc38a0298bda0f24f633d88ff53dbcf6e3ff510f7938c564068b4e3de910d25bc846035896e304889d793cc561104c633188c662b25e4b17d9e473fd916a4095e4304d848e10f500f45b900d78cc38a1609e420f18b522d59e31790c01a00783fe2d98475185c21e1855e3f4028f9178ec8420298bda21e5e3721080a62f6887d3f0ca622794f773dd8fc1402d16a4025e330ff802e11d5e2f06091323e8d0ea3e85e2b3e69e27458907d788cd961905e1f161846d786c38a0298bda0f15e1713d9e130258191783d12e3f9d1623f95e0b2e980760ea5e0731d815a11e4f633d8911230d51073db91062d35e0331b847577fcc9277ed00a45a912507ac38202d855e0f841e7079802e07a587302c8bea0f858136049872608856a60c587314f853661c58136009812154980977dc14e31a847d425d15242557cb106840a5f257d72c88a6a3d68b395eaddf65ea865a5f55df7198865e5e25df305184da0645def31c847577ace7e39e8b85779c3060145de321089d62f48881310d17a42f4c3f3108b3e30f50b723c89193dfcf7e42d5ddf39d8f19776ce6a3b55dd731b847d1dbc2fa1e287351dac76e2b18769774cc563235dcf2f98c5a33d5dcb0ad83020d34ccf170840532bccae3338b85771c30a0d05dc3050814a2b25dbf089863d76ec37a0e85db70248195) (ReplayFast.packedGroup 6 0x51847584cc0c652b612f2128ac984acd1e7775fdb36e9fd9849cbfe7e461237e48f11847c0960f34c5f3178b857f6ce567f6611b4379082216446b11a8775845d0863fc61132f28879843c89e290610b06ea075841c9ba8198921840cade42da06626e60ff36e824e1e99ab183ecbd221c60f732f8cb221e60f304f819183bce763c860eb23c90d5839cdfe36860e32858a3e0bb60df2f7a0db0268875835c09a834cbd221f5eab2219ea980acace291885280a60cf0d381cf07281ce0144ccf0348ccd832cf36397a0c73808f1118cc63236860c337e9ff182fcbda79b60bb207834182dc2960b560b3026887982bc13e06660ab28f8341829cabe25160a3386881e3c8609f02f8119824c812824609b046a09700c8275824ce763c54a8b42c8fd5246ca8a2464eeb02481912a1ca863ba608f7708199282ca0a42588b1822d0ea44560871d98ac9820c30a0d3607f00f827542fd0be26e607b802a04e3b36077221895181cc08e21d42c723e8ac90aec2c60ae606f7ef894d81ac85226f8916819d0a6431606306a8955817c95a7ef8ef180ac9be31090f22cd60072b7885281789bd7fdc2b60145ff33948eed7f9c33e0c288297f7d0e630d5fab2f488797e3c8862565e6376e9e621815f5f23c89517cccb9a76e5ef30ad82317bace5e3c65edf2ef88797afc0a62f683cd7abce5e3c45eab23c894d7a5df7e276827221e539b0288879410d0424e65e5f021808e2775e530b19e4f0328a41790c86a7df5e1f2a89f7d782c09e27942bb0ae805177fc91625390aa426510f0e0910d61ccba279457cb37e9fe5463cf427cc517b2f99ead45bc4aa77f516b0d79ef1459cf4e80143a32ec83a104acb2e04a51630e49e5d455c3927a551532e39ea9453c4da78751470e49ebd44ec37e7ba512b2e89edd448c4165f246170e18615442c41e61c51030e09e4143fc38279350730de9e090f6c37e0f64ccf0e38ccd188c386188461b0e18619187c38618743e30df83e10fac37e0fa43df0df83dd111c382111443f0e0843d112c38211244430e08441113c382113485b20f8859217c83e217486320f88610eac37a0ea49532c58951270c99a27049bb26689b9271c99a2714b372c48b353bbcb1a3bb43332c783313bccb1a3bc4eeb2c68ee93becb1a3be495b2c58959253cb1625349572c589550e9c37a0e9506341c9061411d07241150db43f90d93f2d0fe3f2401745880153eed1623ee4f6745b8f6541ed16e41e4fe345b8fe143ad16e44a50a745490a5401d166401503f459903d3dad17a3da509f45e909d435d18e435506f41b914d439d06e448508741b90853ecd0ea3ec4f8b43a8f893efd1463ef4b4f45a8b4d3d7d16a3d750e345a913941ad16a41a4fab45a8fa9362d1563624b4f4408b4d437d10a2d34a934398a91436d0e22a450d74368a913dad0de2a44a0b4358a09005cf6a0055f472fa83e70df83e57c8cb127ea46f31a38d9608a86f218f48672978b022195f030aa83413bdcb1a3bd5e032cb9e0179fc07a79f5eff0e09f01799c38e7994ff70e48ff577dc39277d5e230e59e2177bc39277b5ddf2ca9ddd775c39277543cf0e283cd0f2c38a0f24873210887121fc84221f4da326a8da108cc9ae08c43c30e283c10f1c38a0f143bf0e283bd100c38e10044070e3840511bc39211b43ff0e383fd0fec38e0fe43f70e383f527ac9a227a49df26889dd279c9a22794903212890121dc84221d487b2108879227c846227447f0e4847d11cc39211c447b0e4847911dc39211d49732c989713c8cb2a3c84f132ca8f113c6cb2a3c646430e58641191c396191463f0e5863d18dc39618d463b0e5863976fc39676f434b2cb83490cfcb2e0cf43432cb83413c5cb2a3c54f1f2ca8f1d7a0c8027f75e333839f8d781c38e7bf5dcb0e49e05534c4d678c54cf2cb9dc90d3cb2e0d354cb2238a41531df3e1c754c300c828152fca723d394bb3138e4952dc30a20283472cb834552bc082045541f2c9888a29053275d898ea10799594abc41e6bc50434109ff253290cb2bd97d53a9cdba3a9504341089927fd507f7a0907d410d4c6513a02a52e904243294cd3a9c99a2bc87a63a950cb2bc8a4a5f58afa26094be4ab94c221480f205a908f22190b622b908e4275043532836e4c994ca52ea02a5339042292899a2bc835a50790ca52d879a395871a81894ae3a9cea60939f4552cc3d670250cb2cb8b127ff9f227cf94d21f394b23948dfa7d750435338f2a534871a52b824e81887a62668a4a2bc89c243290fe410867a0d6941e7ff871652d861252c606336e871a52b605f42f88a9816cb227c860571a9871d7e8c38a7e860532308125813ce663988b85812caa62b18ed5424d16642460472e19f2e37f8e49810ccb28104fcf41c8fcd810cca22e15f9f39788227e75f2b2c89f29462d18e2c6918a3bb5faf2c89fad40ed16240e5f3b3968b1a1f68dfa3bb50577ce905580fce5a1f69fb57c6cb2e2079f1980ed0aa42249bf)) (q (ReplayFast.packedGroup 6 0x187cd8618755f78e1960258284ae57d63878e1964e12e96598e1c4b213196c58e0cbc28dfc08a0f1637b3fb8f8a03e62af123a2ad535c91253563770d69269599c3664f755e7577842259655c757195e61089665571c426571637330584018dbc8e2047636b77e9dd18d7cb228d783638da93de0d893118dac3520d693495b4cd6239255d359395d210a96d18d9cc0a10063630d695b58d7cb222cba35b510936a0db93158d5d55a0d693c58d4d43e21494318d3c3564bc63472ca8b2e8d1a31a8d2d61a51263472ca8b2e50a95468d0c7e654b516f2e8916d8cfcc0a8cec0c6100633731584458ccd3aa53d835a508632f2cba32e1fd87e250b632f2ca8b2e51287de55855c710b95c58cacc160fe631f03483f55cbd4ee06e92b95a4cc5232454ff53d8f2a53f568b59696c610296895a0cc0a8c7564303183fd588c0c60fd500f40385fd587cc0a0ff547751d961e59084265a4561f106840a599547759396d21049681506caaa2a5a1a94d8cb262cb93624dc81c24e1541307c80ae03e46df1b7941a1fa94751b7c7f61fb9411154d62258785521b7561f58796c9588d6225cb854e5b763272949571863e18e05d63232ab8aaa2ca8b2e20b883611487798c7c3fe00e8b858c6c7f21f6942d8c5cb2a2cb94e250887e653f568f02ca2f1586c7d655846df14b857a15c961a1b79681587c52e155854a58786de5a3631330583fd8c3c37251043e702c83e58c2cb262cb813e8b2630731684458c0c0be07862ff2f98c398bec6fa20d62f702d85768bc54533148e96323540f514940e1fc94618bccbf20f862ef50594920d9929d8bac13e07762e749292920d492698b8d4160d694918b7c14e77562db525879a51e62d70f8a2d330ea2cf43990018b2c0be07762c73059e651b7cb262cb814e03481ed1b6c6de28186d98b0ca7229e81218afc14e169847505ec0722169e2a05e62bb0189db98adcba68a9a2b37838c918aacbe68aa62af04da29d8aacb9a876a2a701b9db98a8c8ce78e629f316853e17e900e1115e4702d9e458a6c5b611d5e472fa854617e9e460f84b3f2cf8b4632462974218f8d8a4c13614c84458a3ccee3bc628b365863d87fc08287f62872988b063749f7d235c8d62ef808e21f6107292a1058a0cbb62f18e4989fca522b58b3589ed19a46790b243e894e27c8b3589dd9226ca84ce730627311c847e051852989bc08e2ef88d621e626b138809606862672c18b0a79b5aeb2f28bd23b257e35f88426106842e5ec57e36ba842a10497e16badaea5ee62636d184c664e625f6d084c664d625b0088195895e2567179b6a1219cbd895e25612284ae6c562576cd849670e625331ba135893cd1a26557e7893842a10497e5893dbe61039845892c086048622f892a22e641849e631622f12aa22d892d95e6db849a718624789184a21319b19891d91212598d1890c4121069b29642e2426429c76128996d642c4a61349909890dd5671584aa654623f00d803a7f05cd3734a23e6df84be6d8623f12b84b67555cd36cb9cd21329cb588ecbce0f1623716a83f988ccbd60f0622f1339b0d88ac0960ef5047009819119fd0ce411867d889c65e6b862236d198de1309ba5887cc6e11c5aeb1079ae9886c03e0a162177709de606462132f383c1883c0920a1620b2bb81720c84ccf3058ccd881caf62968b39880c09a87fc13e06561fb051819587dc96635f61f302780a627761ef2a88aa61dd61eb006819581bde9e1014c6731989010d1c7ee0d15de7024809a277434733b888623ca06e3be42bf872834a0d182be77961e77f08f1d85ac09685a61e304f81e1349cf163498f19877cb5a18e61db30ea1d74398ff1874ce5a0a261cf0c2834528eca1a28e88e9872c3020ad83411b8c6561b861c784588597bcc3027bc61c32c2a1bf3358ed186ecc3a03fa1b73e2911d415e03e4159f3986cc08206561af23c8955818c8f281861ab3308ed1869c24e6ac61a311487697fdc2be7fd619f2a383216a4c64e6a45fc72c59fc5866cd1e35f4a0b2c5888628261973308ec9864c6121f5878e7434a8b2a28331841cade214a105863cfe63e66183860a1928639c3213198fd864c48612c84ae641618f125849a64861838609b2a63084a26c2618386098be12e9b0d862c48612d84ae7186187125849e7306183123848a63154c300694c185fc09e2f583cd85eccc214661770289e6d236cade27048bf23688be2904c033018c0229061732b389c1851e04e2eea14585bc38212183a1855c49612b9c457e6e15685b9f9a748616f195865e6de61576eba156764428b0a28b3585acbce14383cd20ecb2e2ca8839859c85226f61630078475857c13a14e843d856c4ee7d861571939d49854c4521dd614f1188b85414d052468500f403902937acdea3b2614b3de8c91462cd1e3c7428b46290ed09fc28a008827d81aca4a81a51570539155851cbb63b26143075897184fce523a950772d3907584ecc6e16a84752a2ca8a2566137) (ReplayFast.packedGroup 6 0x89da4fd278ca66278423304f811601496f20c082315bbcc7211e4a8b2a296ed255d0aa7d6895515fc3d615f655b346a0c98ece3b237d65571aca3f9954c4268a9654f02d85460f8654b031812189de54a89d84ae12c995d89de54a64c84c689d654b13284ce12d992193fe54a93f98c2134a27593fc4be93f654b6ce98d212e9b6d951de9e8434f3f3978afe3cf8ecd950cc7211c47bb1eea3c194fcb063978ec594ec22209d653726889aa37d495b0aa9fe694a495725689562808a8594cce025f58aa23548f1194bdf1e386847e31c8f1194ac2aa0d2652739d8f11948d3be546835a509485f092885d1d2c022007874a137847a2dc8641947c05a2e38912946c8a621650ff12990fd945c7567756403139a401944c0ce0358a420b98a6253064bb29a8f462ce4c7731d8475482c71648264b77dba4b590bd5aa3ca95ad85cd57a3ca957d790cdda2989e41859ca4685c463338486317acca4a85942b70c082b51c1cc7690b41a71c185a21d581a67ac847d885c9a2885434737e83457d3e4ba7d358730e09871943c8fa31e650b3a6983583bcd9637d480f203a0ed941cd1e8e96503148a42614564ff13098c593ecbc637d4a8f39a9fed2a2c9ae26a863d281cef23bd8a8e2818a022a264f33d09f1d7e0cf2a4d350df2989f8136cca4693c4dab36a8db243747df1f7952d84bc9a684b64f71289c4593ccda685c644b358a44993bc78655764eb2b59f25939ccd63b548f72c988f521bc86e27764e32258c21937d07a44564db0d691d5882c79e882640b2b4a409935de327da64d31e49041297c026012827527ac9da27a8a5e78e4e0f3838f15586e3425869545933c09e0a149d702889d5932d06e40064c702783bd930cdee7b964bf105968d92ec3960e4876992dcf3a397a00d43dd09643d48af22188ad92cc80e77745db0348401119c46617664af2f28bc67df64ab3c58f123478825929c35a4f350c32b890c17bec0d67be530302f80514bed3024be88524bf64a324da0d937ccdf221a89e9927cb9a0ea649b2ec83a9076c0d20766497779819544fd07a44f649341b8ff1923c45214763431fca341922c8f2544648764e983a07c99ed387ce1e5326483138a3fd201ce1a201a0ed91fcbca21c5d3320b9abb74c9aba1969b8191ed19a42ca10991dcc76240610b23ca10984ac80e3d2a12991cc80e84a5ee72969ee586acf5686a646f2969de67ea646b3d29f1d3e5cf963e1518b386881a46264673868f11430c24a43064631219b7922ac8f222a645f025a3f9916de9e10064570068199914c13e5bcc0be076563f59e963e19696f182fc0a682f644f31a847d912cd3a3c464476ba8871910c6ae90fc09e0f2643b027a40190dc13e0764227089864190cc3f60fe80da7a75fab2969ee67ea8ea190bc15a11f642b12b9ba529fcc6a11e49230e28392145491f2478a7e2485edf2329edd1a2c2261a2863d909cbce0f2642306e8951907c0be045641b2f584f68e26417136a3fd904cbd20269e6d903ce1a3c7640b23c8cee89e8ef5901ccee06fa1ad900cbce0f363ff05181992a0cc861e88a818fecbd60f263f771b9c4612b9b218fcc88e30863ef32a8b85893e24e35f428b39482898facbca85d63e7031811d8f8c76a1bb85cd71dc01a00781d9714db3a3629c3d1cac72a71d9d2e1cb9d551cac72a7188726714472b1cc872a74563df2b49f2173de3de73d8d5a73f63df35b8d6273a63db667865e65363d72838a260bb63d364d89b662942330a982316ccdcba6cc84ca737602f72e9cca26d9a797f5ca1280b50bf02f808204747374649fd61cd48ab2668ade3da410b42f88a9041c10600081098f1cef67efa1ad8cbc80a77163170b088160d261672b7a1655a0c38e5a062b7133a2b5791c41a7916007292a0058a4e32e8c56187123a2910adc2b60cf4d8b121a185267c99e3624b372caa3c52b3cace2cd49d72f489d588dcc1688d626b051a2698f3c08a0ef60bb0b0a0b90e8c37a0e8514f0e4914d44ac07244a4ea32968ea185fc6c285f47b339a87b27ee4e0f3858e0e7e49f6a3c6494f221894d77fc8f277f63cb0c2833d81dc8f281d63c7269884629e8e0229063c33758ec9430cdba43089c160aca5a2bd9f7d5fccac63b451235f8982a4489afa10897f18efc64e5f963bb0e6a22e132a2451d6c75a2b263b739a8ed160ad7e260a9b361039bd18ecca6227763af29e89a62118e0a0ac8a418eac2aa290514705191458e9cf428314b372918b353acccde3098d7d3a8caf627749d7275887d2a0cea22a08eb18a6c14e31ba2998e4c02e06455e757996c55b6c01a00b819959be39259b84ae13296d959bd64e12f966d5c5d49a50587f251c48830268bca22056ff3458d0a2e1563b58e971626d96fd8d7c71a8d7615b051a1598e8c3960e487798e7cda22e1639b31e8b85442c37e44255d30318115571d5c657463978758c358e4d70e5b184b6596623b025a2398e3cbc28e2c0960f163871be960b30283f9))) (q (q (ReplayFast.packedGroup 6 0x851e1463b447731dc8ed19cdcb067df63ef32ea3ed9ccc596799672f41b90191aec09e1ae83bd9caca6a3d18e499c9c4d68df6187315a1859c8c936065671f01c81810b5ca4a0b59eb19c6e56e9c5e5563926713607a70f081978187ac13e87aa1e189dc286006a275915c0be6a381e180ec13e915a1e1254c88621488f222ba03a254616736ea1656badaea210a2856baca626ba61df87783c99c2d7c21059af19c1dab60b4986923dcb0a23d640b1fba409823caca24aa08d8edcd6a8ed67033789ee59bfc1aa7a066fb0aaa32d9bdcdfa3bd5c73292a101683c81e90359db676853a1539c71676da0e14d99d9951de6a951410b292885222181099bcc58a11b469f365869d9bbcaa231e46bf1afa2315f2c2965f2609b021a0999bac13e76d651b019a519849ce02972a1263c560ab3478822224a0aa3c666e72a8a4b99b8dbce677855e70c66df0b7a62a264a10d9b6c85242366d72caa32a90ca6d32ada0c56bdc4266bd66cf0f5a6cd82dc6fa8ca607b02888753f1ca5682d8fc67ac5aeb8a18dd22c19aea81e60ab2b1a0a97abc3fa8ca8e167ab66cf1f49be19b2d05a41386d99b1c36a4b966c3884a2323b242d73f182d59afcaa22ce51073c9a02140ec0ae22980fe86d8c3d188c73a1a08639004c382113901240e910600486219aec9367b766b724d819d9accbbe82c66af166a3119aaca421c0a4598b3cbe630e9112795856244241eb2fa841e30ea2ce07a4f5f0e0813a02b8f5d9a9ca667df66a31078bea2298ba28b491097adc07a7ad62d703082de045507f1048bea02da2d5322d07e322461f087861d040d0863e38101217d116447885e3e281019a7cbea3d8669b023a1119a5ca3639266933928e0a37f863d4fce68e4fc535f24489b64d7668f05b92e59a2cb72336668726d807a096c21e361866209665db330a5d999ec596076611784583a1817e67a7ac4ef333ba05d2b3ce5a3bc49572558acd804ce02804605b29e8e023d0a5e2392423302f808208c4a87202a059253df2233b90ee42a9f5a2a1894d9a0cb0a335a5d999fc24226f667b42e90aa7aa5e972bd8a5a378982a90f9e95821c762821601b2bfa01999dce0282450df37890dd820c80a820411b020811a99cc02e0654efb33b8ef999bcaee05a90b599ace023d1a091276cac60cf426709989d990fcbbe392627b2b4a27987bc936880469b2f5a43e1daa1ee1a68d963ffa3b1999cbd690f66634a6945a0dc9371946cb96946665f0c28e76204877596dcbf2316856296d4f633d883e1622d88a76988a6766665b3308f4e97666577639c6e1589c09994d2ea3ca92f115fc5ea15f664f8608516410664b07385ae872664703485a60fd66432cd923d98fc142065663b26a864198dc2aa0cf415305481e198cde2a060662f07f81f65d7417b229817998ac2ae793662710082de7a7589312a9b095dfd77e0829891988d4e250887d65374d8b988a18a3629c31988db2a6db84926c3661f351a5e1986c3060cf661790c9c0937accb237a496f29e8e020aa8b2e3d1a0222a68aa22a98a42831896e0cf6613350a5e1983cb8677a8dca18aa0e5981c2e2981660b01883e67b49db9981c0869075ee390c86fe7b866032e984ce8a965ff1528cf597ec2aa8f265f7021828597ccc8665765ef2858b391cdc6121cd9f395ccd73290c9c0d89eccee23ca27a8a347bb3308f4e1ee65eb2b1a0b90b1c2c62e165e703783fd978d18e39ba3a5255c95643b65df7629b7a1279c6d976ce6a1ed8ed17eaccb62e15e5f2bd9e5e7ea65d7062818e01465d30b08341846c83e84665cf17d902e3dba2f57a6de9a44e65cb3808f1d971c5a63029e658e6c9a626a8ab22ada399514c0761999451970ca1a1bfa30d41cc4ca41c4e1f0ac8a7638754532e9945196fc4f21a883c1112cc56112630f7a884020368a41514c4ca5149e0e0ea5fe77f98835747c192050833d6d6c3564f35a9b6a69ab36ac966649a5ab30d5835a4ba5a9b4daa30e4a45a8f00b801e0475a236889d1e6a3866a1939a9968ec3160c698c5688da2268e9b761989b4968ec65219b9b59688da22689865668e5a8f7479a8e1979ab1747c672199865a747624700b801e045622f88ba24613484a662f5ac701f80766b15df30209df1239c2ea239812596ed002406a5b70f8800a11165b32b1834d96bc0be87865ab075a315969d34a968c372492659f1279ec53b6d2ca0dc9519095c21e26d8d860958eda36f659b1ba8635965c21e0946593964a59668f86526d76597199864e6a765936de9ab61969d21963d86a2299d6d962c88e23a5dbf2f4a0b11a7c69e76f658700c803e07861a736ea1a5960e4320fe8c0a571657f3ff83ca2f088e995ec14e11f62972e588a6041a296216657790985220ef6573022a56f2f083c911bc14e11b656b26b89a20a165670bf82a21f58331958ce5e3ce9f1990fc6c290f655f02b805a07c80fd93fcb96442885a41e8ff9217cbb23f8907a21783a589dc01e07856f3) (ReplayFast.packedGroup 6 0x9dce4ca02380c6233811d3ddcb9a104a789097c3a6120807623596ae2e686720ea8fee4208fea3efa4ca26d9e7e7ad88a224189a209792e5235e4ca0e9848226888d65aa807e2eca77258b8e365ae89b64b986720ea8fee4208f7679f9eb624188a2097c1266a382ce097816a86c95f99dce4ca0b888e204965f726889ae0b8808609e64ff2288125932e4fe932969993fd5ca177a78293f96ae35095ca177a78293f96ae5ada5f6080a77258567835728062108861e3fb8f8a17783a60e6a786585a78e147a78234ea7719e3d5ca10880621878fee3e2a786585a78e5ab8d429dcd6ae572a7725ad678f10880621878fee3e2a7865858ff24398b9a8bf96b63f5967e9e2cbea30e67830e984820e695fa1478d3a8aa96b593fc3a60e6a4a293f851d9dcc062108861e3f8902a3f79e560e9848292f9e9259f96a616ea38597dc062108861e3f8902a3f79e560e9848292f967e30285fa14b8556799961592fc54a92f64cb93295c993fc9a222888a65aa893291f64cb0188d765ab842a1878ff24398d765ab8d6a5ac8ba63549e8a5ad461f0e9848276e8bae2e696ba38d96ad0e9c61e35e83a5928c9a29284dbf26889ae1a9a5f5187c61e0e98dbe3698a0e28896be392a00a3578c4a5ac8e8e35192368e64dbf1878da60e98ab62888a9a2838dbe3b1515b229a4fd36fcd5e392461f0e98d6a1874c5f1aaa771187d6ba410a4ca5a896b213395fa18786aa9e08aba2898c5e6a6808283c833d317d5ca58b8a2628382ee0b4a5a64c447c76a38191187c6aa28387ca3ae9fad0e9d69a9e383a65ae86aa9dc96b212d90410e9d69a41084b212d95fa5ac83a6109840a10896ae59f95ca0e38c0a8cf96424c08c5e1be85d50e9c61e0e9468326d962d187c64a19ca78258b43a726888825aaa78a2eba78e0e98fde3fa90364568dbe3a187c61a086a65a7861e58b4dbf26888825aaa7921a086a65a7962e36189b636f679326888825aa87c79e0962e26d9515187c61e1c887c59e3d6a212b9041317c9aa2698bb6317678b268807e01b96aa22095f9928c8a2229a4a25aa678702b820203f6783024a5699dccebe9dc530302089a626b813e4c064cb13284965ac4cf72fca2f69328cf59dfc48a65758d3634a77e63f84a6648677f13484aa70c58d364c9c3e1289cc162fd8be12c84c21239b1962fd8be634848664458bf12484b662f677b12c84c259a677778ea6667df61db8769db99dccbc694d676f70a9daa107988d7f4ca4a7f4496b2c98a1e25a8ac99dad57a21495a91d7cf7a326475b1d787597b0d9626dc84ce7604e133849ec19cad34a90fd2ea0da93dd8f4e3d264a60fb21ca0fa90f4fd704f89660348fd5822cb8e2f991528228c3993fc06693f6297019a295871c07e871541301694116bacf4e6ba66872eaa685042cade042667f293a67d797ca5a79764b79b3a4b5967cba6967655312ca55194ccf4694c587312a9871218cbb221846971248695806cf5280660b7380a72916fc5be82d461f198861d188c6ea188507319990717adcbaa7ad474b022a5491a4c6921d2651716ca5159d9c08a955647713da38d88ec50e88e415b056a47531dc15a31d5e432c09e419b3c97a0bf64eb179904191bc5a67998b668af63e31ffa3e181acade81a587331598718ebcf2a93a5fdb2b89fd986acafe86a5e6b2bda46d218c07e218483b20e84060369e698d6c08283c463339e86318b7c0827c261c72eca1c60e862c7031a6ad8aec09e1ab83bd502c5c28b1474f2e99db91a5c53a04ea33508bc6961d3822e78853074c183760da94094c1d3060db927d84bc65a1989bad21bcb0221b5f872cb8aca28983417bbc3c20ef8b5600784794aacba68ae4c8b2e88c8a218411329d81120bb52477bb92454a9d2aa4a88f2a4a95e7716da2dd487c31679d52177b59f3e78843630d8a359277c52e0fea6cd1b0df7e1b089dd479cb0684b51cb7e18a3e7ec42ff0bf921e47942ff47791c20bf92168eb836a47265c328fa5c1990ce023d0a52548fca7223a523b48e8f2a48f65673808f4282463af011803a97ea6fa078622f0dc92e585fc3d61789bb1013c84200a804e3a8982a37b8275488dc6e7338492762521f4708356477521b3a8a17e60a52070b08349418c81e7c682c296c4fd717081e13f4e3ba88b42ff0bf8a9347092320dc91dd27fcac63b142ff487a7624708b228eb920e2c582fe47982aa477a6427cd82fa396923a2bc898e48688f25f58af6488899a2a4906280f871a48142ff0bf9f3648e42ff2c8a3ae48381ba9598fd642c8fd20bf8e56263921a23c8aea27f676347291de0da91c192ace0292a675f2bda0219d6d09a42e89169d5ce8e26e642342588ad27fcb163da89fe90867533808f42224612f39aa12d9d3c2aa2cd674b29989dd84bcb2e0c2a12d9d1cea21ad982980dcab62aa8a41294ca5280d67433148ba63239e0e8ae57f331aa2bd33fcaa65fc477339a877133eccfa2d18cfd9cfe362512673b0dc92f1)) (q (ReplayFast.packedGroup 6 0x141c00e591825e1a895ca0e9969a2ac89a22a68bc238da56e5ae85067e88ffe910801a57e850a5aa894658b96b224489b652a9526105866259f969e1bba365187c00e591825e1a895ca0e9969a2ac89a22a6861e2f08e3695b96ba1419fa23ffa44201595fa120850a5aa894658b820e5ac891226d935e79f9526421823e3e98185187c00e591825e57283a65a696ae10b831e57e8616120850a5ac8b8e18696aa229a51e244908244c911e2cf8c39186c00e59189a282f898a78d46175ab831e003964609786a25728a1e2839ebe5aa88ea229861a317a43a5ae861658b461b5aa95fa0e9969a2ac8a9a5ac894613094d5185d5ca003964609786a27af96aa22983a65a6842e26889b6527431f0039646457825f003964609786ae003964609796a21ac96ba1a1969e58b831a0e9969a5a8831e003964688e96b212f8e9a2e7825e19289a29a187ae5aa906682f8f7a2418c9d13ee4be15284167a3431f0e9969a5a895fa12e825e00396460c783ae410431f26889ae13e827a5a895fa58b831e097800e59189a21ac96ba18596aa78d88ce268800e59196a258b95fa0c7825e1a1969e1ac96ba18596aa82f890601a83a65a684ba19295ca08381863e68fba0b4a595185c9b64f644fb0e9969a5a895fa12e825e192800e5918a2628382ce13e962e01a831e1a1969e9658fbe3e79ea658582ee01a83a65a6800e591838a26989ae02f805204b921d13ec25e00386ae591425f2ae8ab626a89ae09787761de86ea18f425f5a889aa26b86425a784fa5a98726185825e572800e59180960e9969a95b96ae187842e928947d185c9ae0039646268a4ce57e96a226a89ae190969e13e96a61c9962e0c786524ee44fb26a89ae190969e5a883a65a6800e59184fa18595fa1be967e186808a02795ca58b84160c786524dd461b0e9800e95d9645185d69e09795ca003964685a96b202586ca0e9969a95b86fa5ab967e10b8b8e92880b22faa2d27d144fb26a89ae190969e5a8861a26a89ae190969e13e95fa09795ca003964602583a65a6a56e5ab842e185461f2688a1e28388ea24da0bd097d6a2003964685a861a5ac96a200396462ad89a22a6a7660978ffe5ae8ed658b96aa3a689b654a44fb0e9800e591816213e95ca022a57513ec16226a89ae190969e5a883a6003964613e967e186861e027a5028ae461f0e9969a5a884ba058962e0c793964dda50210b801a8d996ad13ed6a226a89ae190969e18683a65a6841613e86175ab80e200396462878a0e3ff96aa23a88a651a44fb00396462688bc213e8e3691096aa51b86825ae44fb0038ffe59143a7003964618584f22ae8ab626a89ae0e98686190863e1ba87750e9c00e591861613e96b213c96a213d95fa0e995ca2ad8a9a18786ae1ac962e5ae8ed60c78e9a082927d187c00e591861613c96a25a7861a13e96b213d95fa2ac8a9a3ff96aa2518912543461b0039646194865658ba6665ae4617003964679696ba185800e8ae9645185c00e5918aba2ad89a258b9e1a5aa89b618596ae2f0a38e7e8a5be57e86865a8969e1de831e9a193ca1e593a1185d62e003964678696aa26d83a62898a0e0bb8a1e28383a630988ea57296aa22989a20b493550e9c00e591808a2ae8ab62688a9a95596ba097962e0e9a37e8f39e1a2f386a21a196aa5ac8ed65a8969e1de89b63a6a68693495650e9c00e591825e58b808a95596ba2ad89a22a684f613c84fa57e96a25ac8ed63a6831e50189b65aa88ce78d425f02289a226b86ae0b88281003c00e58ba5f6932400f23596ae2e6a4ca0e9839a2ae89a626b8a2601d825e5ae800e585833e185969a2e4842608180821878fde3fc9e56439825259f838e03180526a39286228832e8bf96a616f96b5185c07623596ae2e6861659f84122faa39618746170e9860a932800e585a2c658896b61be96a615e96a6932a2c65ad825e5ae807623596ae2e683a61208aba2ad86ca1bb969e1df821e19683aa3f79036438861618687262d296a245e86aa5af8eba1f042532faa54d003e4ca02f88d65ab800e094842610481165a6967e1658feb1c59621094c0761878fee4208fea3ef800e9dc96aa932825e5ae80be23596ae2e6811604782ce228885a094930257e831624496b231796a21999376965868e5a7425301d861e3fa8fbe09796ba0e5969e087865a47a82521aa831a5a8400f9dc96aa0e683a6932825e5ae808257e800e24496b23178d6a145400f01d83a6932801e9e2861e3fb8fa23fa8fbe02095fa0c58a9a9dc84822ac921622881860608212003969a04993820b3894614096a219982519e2c8d65aba4ca2ae8a2610984125a6967e165a67a58886fa0d052179dc96aa0e9825e5ae807623596ae2e6848226b885a871908210984123fb969a59f83aa99e864a19692165a7678302f811d9dce4ca09796ba268808e233a0d12e4c516317851d097c3a6120807623596ae2e686720ea8ff2439825e5aaa77259f88d65ab8bea1048b91) (ReplayFast.packedGroup 6 0x92d46a09293117a3d506547879a4ef5e5b61a9b7a10a9d7d747d96a76284aa71b5d1b7cb8ec9744d3527e0934972be42e5695c7b5268f2a5245c3f5ada20d5dbd76e102840e70f477b2a98779636d8da71e84ae12c996571ee25e73258db6dd9b4212e98d9714c67272b54bf32c8cbe8a19f9602894be8445c4b02c8bea86e5c3f60784966005bdf71985566755bc739a877940ec06640e5bb36ec9c6e12e99196ecc48e12299696cecc0a17645376ce9c0e14d9bc56cec5321509c7964ce3f664ca4627335933855848a6d14d8b36299326ce848a12f9b196cedb3a1299b0964ccd8a86284ca71459130519fc9641c14611e58ff284a695634c6b29b058bf2b79fd1624c3925bf9dd55dbd76e6ee84866f3576f12b84966ec575f5d7a26212b84ba637575f65a9b7a12c9ccd5bfcd220bf96fd22acb1622a57035c0841a105976d5c0d75a10b98f15afd75e638841e64b56bb63496ba5af848e9df56bf5ae9c6212e99115aec4be130849264156b700f802206856b31519bb95abc03200682855aadeae85f56a7020a35a747447362f84725a984ce62456a7630849e63f56a300f8022064569f007a2195a6c5ee630567f3119f2d598cbd68474a972a58aaa3b145df177a22212d84b26664d8f39b8d8e3c856477a7964158bc03e8965617881828557ecac62a9a1bd578ce6a572cb0a9394f173808f15559df022a9a021503ce0218e8f151b7c6de503552b2d48b668794f0b2af8f0a25c462b18a8da13bcc1be3bc5527961a27531ddf6e52e47df3978f363b4449b0aa82ed11cd8be6ce9c3e12699310c4c47631d84720c48ac91f4e6221f787d21fa942d1f7c7de50a54bb29c8e023d094b9537d82a4e69ee5535c5b602f89663e054ab2e880722164f8305381e1353cf223538f1503ec0fa3e0968d527cb9a10a9db951fcc5a15884454e8e4a650c53573708da14a1c392945a39d483ca62290520b3b48b0a065503787f986939cc51a362904134ace6e39c8d2a8794bbf619986a3a3985d19ddd5e19d9d21277ce6e39c9f6a879483b01f9e611dbc01a82546771cc9c6d18ecf429b9947e2ef8e5e39d87c2277876e4d5879a19d871654f863a0d6942918ecab62ca8a7a38082aa290920a1c5920e39d8e6e18e8e5e2b18aa2224a0124639ea251c94de4879f0239c8e762ad8b2a3c2883a4a1865a40d9aaa6fe82e210398594a1db726bc857615899ba95e9b0d40dc65a10a841269282e25fa483b74493a26d2467751f8bbe29e8e023978e761f089de1db93561e68e6e39c8e4e2ad8b2a1b2861218e949e9d382aa4a187ce3c288227ed9d1a20e905a6f7903e40d91fa804918e5158da6744841219d549f9b99a99487e6664874f9f3e797e951fc9de2a8a4ba3b64bbf51f8ac69b9949e2ef9331527e6e651f89de2b183620dba0ba54f547f1b2871d51be20609f546b093823e4d15407007a07d4eee2e60da83564c553572778e762a8a4ba55690670dc92d53bfca623bf4f030d695593bfcbba3768e49277d3be1db8e764f1878e3bf931247791d639787c239b8e722ad8aa22ca8e0229e937a3c09356463a0121c593c21849d122778f1e4198b5237d93a26d2a1f295553a310484266f79c9e1649ee1419cb868c38bd66f784126d249df4f0937a39d93c63c28d0e34789de4ea4f033bf93124ef876e39d93c639787c22b18f024d58716419535739d8e6e1c58639419d3c28649f024da4eff2a8a4ba0b38ac60d8a0ba1c7424b09293d92efe0ba0d8476f1db8e5e4f8476f4ee8bbe0aa8ac641993a23978e76557878a1f08bbe3bf8e6e39c8e4e683863a550861274694061f388221db935653e54072ef92864ee4bbf4ee8e5e2a88bbe56ca0223978bbe3d195b14f2c3564bb4bbf397835a5114bbb2ef8bba7df53bb4ee8e5e4d34eff4ee8f0a3978ac64d38efe7c094453bfce5e3bf835a56c4eff4ee8efe3978aa2808934d4eec36e397a6e656c53a3397951d4e5c02204753771c5836120ede9e20e535f86090413d8c0b62fa85463d8535740da6c93e7cf9e6fe4ccf3339c094a1cac67c0521f3ff8bd68ec5217027a56d47ac55e15b9c01419cf020d0503715d856267ca57a7124fbf607841e72f4f9f10a9af12e4dbf272d840a10684166d89d5295c98512d2c9ae98e4a0f202a0cd269c5a611b43df15283dd235c55617e44eb13a90411ebc212061472713990411a8cc522448c91187c39226a89a6187468359584265c04657195842610895e1195d5c210b9661190d11a30c461f31aa031094c41a094461b14a9041185c1fa79145071be85ba8c743df2fc83dd0e9cc5a0978be6406831f41b8cf1097c53e8c1400f003964609785060c786a295c431f0039646141808a09783a65a68ab226a89a226b8a9a5ab861a5aa831e57ea7665ae8dbe1a8962e90989b65ac894624494aa549841a198967e5a786ee18f450709783a65a6800e59195ca1a8861e0b385065ab861610b831e14295fa5ac820e1908ffe5aa4643244a295)))) (q (q (q (ReplayFast.packedGroup 6 0x4b692de27dcdba62f443310c89f67cda43d36dcdb64a780f64b64db703b80ea5204daf0909ab534ac4523e049f710c89f60da92e927dc9f60da92c927dd0ca34a89f639490c29b14d2b0da92ed27dc36a4bc46db7cf87c110cc4327cd934a41086da56d951a415955a27d951a569824e1ed8e6a3308f4e2a39d8a3b29ab65628dce5a7a17675b891286e996927dd23248a94bd19eccee06fa3c510dd0564b3443310c843619e89f533ace563a949f7546934a56d955a41586db1c5953d19ec43210d94429be934910dc67a10d87c21c5934e4cb90ca4d1827e092a1a638b9ab510dc43619ec6da97fa60a184867a43289f61f39f022a997d527dce522bc8b1a0aa89f65409506545a0c20be899a4648f6a5f58aa62be833e54381d692249f733a952e27d953933ae0c24159192555917636e8c8119ed55e33a951d184d52256e9546558861243295ae7f6917e40f867933ad0565504c832bc9f251b6c6da2a19426511944a432943e84f8a4a2d3c99250c46db4d3932e4d490ca4d1a13e29289924ce443310c86da1c593491b6c7161b649f784f9fda27da4ca45c486706fa0751b6c4364d493161f08e0a29a82c24cd932a1f88b222638f5a4cf9d5e5c7924a4c6816a8fd85ea65a9cce4538d5299544371c59f3e4c5443397b95b253d94424d2953e56d951a2bc87ee830919245d9f2636e95a636b8db63698e523aa919a40790b2465904e40188665628c824ba905655682aa8f281aa1fb922648b949217a83d615f86da33a865e2d3843210d911203c8c31219d2ea25e88665668d2a55d660b50a942e512905650965ff4cd932e4cc90564d465f795c986997be5ee50a9422511944a5098dfa2bc87ee7fc919245d9f2636e90ca50f65ef928934e4cb932a4cc93522bc8dfa1fb9ff246491767c98dba4329345928cf5a881a4a197ac16a52165e71029b79333dd8e3339a09974dcb21969b45973d81e07c99dd283c30a28350470109045885c19e2c0a215862cb0a251609b81ca07a126423708d80e21265e6b862a021247d0a62475e5f8269e5d779ca5a2bd9de6065940679a65c3026a72196fcbf297f6553103a6091cdce5a1cd425701e825594fcb8e5a44b5f289a5c1211c8462d7549f018949d52ac91252a462b39e86294d5cdfe4d564972b9a67d923cb9a954426b29982698b3c09a9ae60cb3438d0234682fe2e157378328d02343a55a0bf9f2d5ccd7365cc485f01d885d86ac41e8b360133d0a0112eac54697347371f68735095cbaa095507f2e6907d855c39299250c329390c16aadaaa0c59959850caf6296852a146a033051a4957e9c1fa5e15ee72088d251d7c75e3fc46a71a99ee57dac60a9235ee71aa9ee534accee85548ff341846223f4b7f2588a412d7cb5e2dfa141212c846212a031349cd2a34954bf37489fa2c18f4e7e98e6a52f8ec521bcf42380886e3788dc67da9fa9806e04e86a4f3718ea505376cdd22988e028328f3694f8d32392486f2988dda3128e4909ac26a21b4a5f16a8d2d013c9fa3d4a01e013a01a2978c61098c26220a42672988de2099640b0c28b2e902625b33ba25996ccd1a8e9640b382a4090b1c9a27908b0277a82c5098c26209a81cd940ce0a29889a29404c6327e8dd22c189a22cb830a39a8ec631894bd940dee21c264e789c8e713f4cfd24105e0b7af9e09933c63a7c6871d254ca4a25464cb7d69ff183acb1683a4db33108db280364a73818dfe8fb61435bf884a85082fd928c2aa3d6a0222a9833e2608992915d5269158499918ca9a2ac894590ecaba0d3410730fa1b6041642f33b8955286ca1a28f8e4924ac92a067640b7a0815229063f72909e9e97961530c2880a854628f075a11d22ae28e22a91918ecc816974639f3ec81c5865c7b6865630722190aa7d76007221a005353ce1a207a5ea353447711d801e0f162e702f8f818b4dbb27335f8b6779f8a70c5ddf2049ddd8a5ca9e31e62773c78f1a28fa5b1898c0826a38195897c7160bf8a7a3d08e022ca8c4e38d918e80489aa8868635896c1be15f622f24a893a2b262231469eae148621b00c82a684361e7146a45e14861bf7e4a0c586ec092482467b0938dba19e61932ae833d862caa60cf617f2bfa0ca3cd8e5e375a0b634c8ec582acf4a82a616b2a8a5ed855c1be7e3611f0aaa08123fc8fe31e51370219136047611787e8519844e1fe126577734e9775833c01a99c4ecf37ea409383ca9e2af8ecd277c9de38360bb8139f51825c81e2779f1981fe22e4f65fab18ea3a5329cca67ea55e31ed95e180cc9720bf5fd324d85297f2df96290598734788223c6496b1b089693a7ce9e6619b6a13498cd661c4ca13399593a7d9866e384c675c46c378e86c1287c7021bfa5451b8ce5237e82a21fc9f4a464919645d904e3a786e23aa496b87ca7768fe89e9126ca6e12641530358a1e2b2896a0545fb784588617e0d21248d879a4755f6f18f9a217d1e182145944d4abd2ae5f05eaf025a56d51ac3960e29a21) (ReplayFast.packedGroup 6 0x8af444b35d8d521129d8d05ecb8e2448179112dd7e2f98b8e61a844a75b9e3a6de9e5a133a3964aa444b2f98b8e229a51e420911e30c443f2f2a0b1046c44a733811a49e843e65a927610f996a1129cce046927a61a8202682813e06580966de84224e2443f1129cce046821249e411b1129cce40d811a10f819e65a925a49c92628b4975e130808a762a40231a8bce336899283d87b249b928275b443f264811a4c3925a046844a40d843e430530f898996910fc452058843e14580728d4525b1129cce046925a65a927787f9ecd496c44a0849ccd046c44a733986a046819e65a820e498975e1309d8a264926e78e9e69046d86a49d996a26484821129cce40d8722260930e6828202046852e1149c6e403a15d046c11a496530f1129cce260903604f8196006809687881de6de8a86108930d4edc216733528321492e549dd86a1129cce40d820e016843e26490c349c844a40d92422608d3a4969d8e77790c110fc4821c8852e1149c6e04d843e78f8175490c162762852a244a13d112c44a067996a35a9d8a490904212a9c6e49a858a499c1f66825243112860d430d26649d8cee4a0444b18292424fd927a4ed90c2112a48a65aa1fe68281be25f9401922e43e35a9d8990fc912540c8ce75b444b490927a430938a18290361c8971e5c99502898996a35d8d6a75f844a1359b7a29e8716104a615430d38a18293b690f90c265a643f61a860a13684f671b9b7a796840e3519c0a763a38615a9d5d490c99249090361c8a26265aa43e35a844990fd242049860a40d8982496a2e697e52432648d6a90f996a13d92424dccd767965243182925e4dc937e4909a0a8808d7651b643f61a90361c8844a1358d76796820a497530f497930e03b937d8f1c41275f63538a89d6d885ce2a8c3444b71b9d8a120816204d85261129e3a4059d6e3e889129c761bb49c938203c93e9869dd8e5359a09867c13207c817585dd40a702613f78e9d6d33ddc0a3148cf52fed53e53d83d652440bb2fe80ba0f860730949c097f6cc4262f55a756295a62149575430c20a61a503743090364f75f172088d1e89d524361a81be07c996a13d898235d9e5a4e15037264a206046924240d9f16733524349c926e4b9885275ba09a81ca07a9c192417c5c99288193da4f493ce2149d6e4de8d7681c9e3a7965037084821640d5ecf0819a0979acd5a51b5ddb7919c09540ddda049986a54094a303a94a1782c0829075ddb049931e4d698696accd1a3c28f11638d3c64f987da4f0411b68292fe04692695cbc1be4f5546f9639d7d046c1fe07d986a04699694bfc2aa79a517f31ca579430d36a4f790c21c5917e4bf8a6a9afa5054ffd24a4ce80f24c641b74ff972e06d81c24b853ff4a4943a06f94214bfd46e4bf525b4ff9259586c41a102841675fa5f66de55034bd80f64a854a303b94a14d6d24e03c93594ffc1e668293b34ec927607092654ecc1b606e93b1496d3664db925a07993fd51bc82e5869d5d4ffc1be68252ff512882e50aa31a7574ccf14c853a14f8ccd48bdf162b252274a0816e4ff51874ea93c61f893e545fc7d22099d5d45acdb6492514f4da90c345a926940dd03665a47071c19e8540fde3e097501f05981724bf500731c8e813b5caee2bc958d36be35250d44331209dda3b596ee362426b162a31508fc23e4018ea609a82ce546a20609f8dae545423f10c826a0b38ea6401823e6ad946e08f9ab612094920e7a2ba6de500709a8f5a90f4ea709a82ce10c84821ef8ea62b98eef7cf83613a9dece09a4ae71209f361f24a8388c9e0a0ef46132d6a6890f3c7ee830426b3a99a9a10c848209a819e3a9958a05c934a18483ce2a087be3d399692a0c2aa4ba81721209ffa9be9f3e8f287ce53d953e1798dfa19e959a074949218383f6276c3d663843cf10c848209a819e3a9958a05c95b21f28c8665a8d62657426b3a99a9a0f38ea64d2861210c826a54695a609384824ba81663d38a824ba81662b98e6a7fe9f3e1f3953e37e89da42e90ce7d68fce8678eed2a0c7be65a8a826ad49db8038da640189c109acea64d2826a10c848229983ce0aa923248a92ea27681663d38c621ef99690f3cea66a686123a995b254683ce569a13e401ca4a26295750f3cea64d2826a29982aa10c84821f2951a4ba816679083ce276900663149db2cba21683c89d9401c39e5244ea710c9f3612087ca120898e3d6819e2439969320d8c6197993d2c7d50e2149509243c16605c92dd184c432184890e56d4a835a8a20d243df3624395220bd95ba2bc90ca56b824e36e83223f391862a0898e564490f05992f1184d5b6512935224387167cd8611243ca86928443310c83522439ab210c490f7cd890e10c49c761a820e65a490f24383564b2490f3a9871640182f62c7934e2bc8e523d6a2064d1824a266a13e36e8a4a320933a45c918226190d63f2a0264cf832224389c5401c7164d44ea78d38f5a0d592ce4bb89922639fce464a20631092e6)) (q (ReplayFast.packedGroup 6 0x30d40bb6de807e7629cce12d8ba63098f92702840a1d3a1c67ed8fde3fc8a4a7958f7a5a49d8e02e851a51340bb038971a5c881465359a0a15180b695380ba0f68bf622c908a43486d61b49d5e9459d213e4c0c678a4f8b14c83e11ece44243746a35a4a53e2e88b9e75f9d6e76480a6232a3fa378a0d1190e58e946a4de8bf444749a93b661a41773508c923149d8d046c44635a81761ec808a1118bce0f1811a22881761eca2a275b84463e2996a1a89d7e2e59cce12084e6190411b11181761ec808a2f383c611187b23e2996a1399c6e04d84821a89d7e733811a2cc8d3a763853e097901a41b9dce25289953e2c50e0674c331c5a3651ecdb7a0468176111a13e65a9cce3569d7e1098212497417705d8d6a111444b018a18e527417761a9cce1128c3265a820e3e286a275f84462f381764988d3a6ec9d8e31a87b23369d6e82f9ebe1ab9e7905dc20e016844612084e605d9c6e3e481364028d3a4964f8b61a9cce30c996a111844a78e9d6e1a89d7e34e87b2763417712084e605d813671b4c33112a23a11146a33568445112d86a7339b7a108844a65a820e497444b61a8446067848211288a26de9cce3569d7e4a0949d112c446356a07275f44471a8844665a9d8a1128d7675f8b8e3e29b7a022a2a275b891249c8f9622894aa500908212a911e71b94d27028bea30c4f9704780be4994f8b04686a21128d7675f844665a9d8a1338f8a228a43e233940275b4f8b2cc8d7675f971e5c98d527638f8a104812670282ea0b780c67a78402590a7328c59a993e2cbe62e3a3969804f5f2449d6e235c8ca78e444b112844665a986a01686a276288d668281f246c92722449d6e7868ffe12084d61ab86868679c6e6ad9d223e4821e3d748d7112986a1a88d5276388d675f937a1079c0a14194d216580d20fd9d5e71b86ee15a86761da93a53ddc4820f148d735d86a1112c44665a86a2762844a1a8844665a9d8a228930e4219d6d1a8c8d661a9cce111996a7628f7614aa2a275b81861a84f77235986a111996a7629cce130811a2cc92624e781fa244a43e6829d6e265a26e87d48d7111996a7629cce130805a08392724988912490852275b88a22329d7e2e3842e7128f96702897e35f9a0a03485aa3e044471119d8a06784f66de88d67b39e3d235c19e13d9b7a1369c6e120986a4dc92aa3f7900a2359a0a7bf93f5235c19e12084f66de92aa3fc90e62e9a2024469d6d111c8d60209cce762811a2cc819e06581461468cf611148d77629cce61a88d689a9c6e4888096065813e68282021a5853a40348d761a9d8a7339b7a12d84224aa8ff24398fee3e28062067851a051819602688d67638d4275fa58e3dda7867028fd668248d761a84b610892aa3f8902a3fc90e63f79e562e9a4be2359c0a682a5c675fa58e8bf615f10985322e68bea3dd91124459e563f883e20009db984fdb7a73380822cca15e8ffa13d857cb3213ba13f71b92763569d7e2e6842684f88a2233a2fe75b91163f8a16d84fc53e3569d7e10989969a6894a75b9dce924a16d82cc0662e5a78686da2fd4a0cb9a108928181cdb7a2e6986a73384220188d3a763843e75ba58e8bf9112445911e7958fe23e283a29e1848264c9a0a5fca4be7025ecf020971e5c98d7675f8412702a2d684c80c60ba811e91688c279ac7022905e3f020a41671b849e2e98c5635d9d7e78f88a22339d6e35483a27638ff2439a2fd78fcd7675f80829059c6e3549d8e2f990be0479a0a0319e9a7024cf7020971e5c9a48271b8cf675f841a70280c6430e2d604788c2237a6a933dcc562389e2a26590be0318d422529a0a7029d8e1a5a72e96f44472cc819b73380829209c6e4888cf622888e20669d7e682813a081844533dc0829209c6e7339d8a265894a4309a0a33d869675f8d7e4048d123488f6e590a07133de38278a8d4213880c6763a65633d5e2b020a36d066dd8a75f8b8e733809604f819a1389c6e3159dda7028fd635f5ddb14c8bea30e90e696e48d708088d5446cd763549d7e76388a68bf44478a79d8e77685fa40b9026446900a1118b422d18c39776c53a14ca1766824f97016a19e3e5a7854c3d86a01688a26de84ce4c39cce08384224aa8fee3e88f8a05d800a03f530f6de84ce22888ca75f9e5a354a2aa763464371b813634e9d8e2f9825e1909011061c8a290f8ba252a84c206190824e281fa44c8136682930e71b540352a908244ca53e4fdcd5276352833fc90e64a0538b01ca632216530f23894d675fa53e76352838bf927734e9d8d061c072130891252a9e2a06150876de986a01c891252a84ce8719086796840e3e99c0a8679e06682526f6de8bb201c83a292383aa1029d7e702a33e1bb8e367e6525b0979d8d1a8dd8a2e89cce13080720468b3226590c268281fa7a98fa63de86a27638d423448d2275f964277650c3022a78140dcd4276347b310b820e8ab9c6e31a805a2298b968bf9c4a445911e7028fe23e2a48e9579b7a68284e6) (ReplayFast.packedGroup 6 0x25dcc0a391a2151fedbde14f853a681432f717853e75d4187186937a06187fa0cb9bce8909cbe5b096c60f8432f1fe80c6282861a02081865b096c639c81460e481160478a7625d82fe01482a67a7964216985a20cb4a0b42087fb061981e0618e726ca937a1039bce10a9cbe3e596c63028b5e971832f677832e72d418706187fa120861a8b78e7120fc4b675c47fb0618e724de903e41d8fd61088f9659b8c0a2d7848291b9cd266e832f0d2832d0decc864c241874de861a061837a1fe883e216c61a24189362189b6e6dc99ba6d98fa62e8885a5a448631029c026ff99ca3e98b3e216cf7a081903217f483f3e48d7d1fec37a410861a061818e39c814602f90be25d82fe3e0a156077437b02e861a061937a39c903e41da5c60a797c266e820249a429f9718c26241837a108985e61895d65e08c522e98c921558f96449912e44c8f7a24d985241a90e278990326158ee6218883e01f8cfa33c85fe21681b206b81ba2fb8a4a3dc87fa0a78a09061c186420ce72186814686c507b031808243041874de81866dc8422618507741d97c210b9b6941dc4261089859061c0ba41d861a35fa2ce41e9b6e5f09b6666e8c522e8820215585fe40a90ea0618c8d41ec0ba1868d7e4de903e39c81461088f966148ee641e81950cbc32e4da507b302801a8d983fe46293e541dd37a40f8e72186814616981da99180d20ff82c22d9847e2009dc540fe70a108840a5fa500f152a2f13fbcfe240a820617e4fd75f084b66174fa715285566724fa38b38f9261583a23f8902a7a498523e5c5a28e14d874c095d92fdcba68ac92a92e7c32e4a449a7269a2be076830a7a14b3f2e9969121ec8a221e48e7229a0b1076c5a6076461b5bc86191d2c39277a96ed1b4e4be1529e490dfc37e6bc444781392090dfdbce12d9bfd061ce8e38d9b75046c20279840bb02e8d5204641831638c6e1b4411b0468d6a02e411b76380ba04689067628c520608482061837e71b838212a849e65a9b7a91da41a8f3a37e75f9d927868b8a2f9844675b437f1209d8a31489061d2a3828f3a37e5349e1a75f8b8a2f59c0a75b8be6764837e111c83e8ae86861119ab51d2dd8a6de84ce77c9969061c1821209d8e7628c5202e811a241986a1d2818671b838212a996a025a47675f8b8e2f99e1a75ba58e019a11a90683be76486863619d21061d86a76280ba04689065349c0a0619d7e2e3841e78686411d2dd8a0609b7a133996a2e99d8e04689060619d7e7968936190d86a1909d6d060dd8e76280ba04689060619d7e94f912644b900a789874a060986a2399c0a2cf9c6e7bf947e682813665a84f68d64b3f9c984d62f58bda7649d6e79fa2ba6ad48e7022971e5c994d20319c6e7bf9a0a9cc8596907811e22cd6220ac8a767a741831d29d8e046890694f91323e8912e789912679580ba5c797269469d6e0609c0a107910a8bd852e9958572682892624b84d6757875a11b418302e811a24194d27869c6e13d996a04d805a060474b763811a241a53e44c8fa244b8fe6449900a79580ba6de949e61a874a71b9efe68288e665a88b2702841296d48e701b9eb922cc5961ebc0be878897642f474b046890694f912e3f99b7a527986a44c8fa24499e5602e874a7028412980a2f665a9a0a136a3591d2db7a527986a02e811a24185827c496221b4996a01ba49e060813268286ee981a5911b4c4da84d44477489e7e36190750f8c8e62389e2a0498e2a98a418735d80b905dd1124459e5641e83e2000885902ec44605d80ba2f3808a3dd80ba49d80ba05d8bce111808a046893e65a893275b807273389060619c6e13983c5061c13640f818105dc0ba046893e5d7996a24c9d6e01c8446733890649b8fee3e887ad02edd8a05d9d7e2e39cce02e8446046890605f996a130818622c9d8e1d29c0a1068bea1b49c6e5358616682474b031a3721c5874922cdd8a046844602e817605f996a0619cce1309d7e241a53e3de90321b59c0a106854a17d46d7022a3e5061c4467338186540417f7629d7e35f817e1b5474f2f596fd1b5cb8e73389061b59c0a1068bea1b49c6e138944d1b5c08a5c79726031a37204781160ac88c22379e6905fc4828b7922105dcd427639d8a733817665a844602ea382120808a0468906238a782682813207e817e3e98f7a9d996922e79d9105dcd4202e84468e084e21209d8a7639c6e111811a24188e224d90be75b9a0a2e89efe77e81751b4cc5614ca14a96e43db228811d02edd8a7339b7a12d811a24180ba65a852a01b86d270283da75f8426923a2b63fb8c523158fa27639c6e060812e84e46d301b9cce12d8ba6111811a241840a1d38fde3fb8ff24028fa23dea1861b443db11188e26de806e73384b62e9811a24180c6302a33e0ff852e1be86ee7579d220f6a5920ea8fde3fb8ff24028fa23de9f061b4dea65a4a1a671b43db0b8a24902edd8a7339b7a12d8ba6111811a241893675b807e02e9d7e109874e3fc8f7a4398b3e))) (q (q (ReplayFast.packedGroup 6 0x42f897e96b4c8f8c79a0e99e457315c856a6ee4c233148c8e4548ba66da497325c923e265488f7e58c22223911b225899541fe4725bb8f193f4db7215d99b92d1d8ea1339af1235d96215d9899101c5263f441eb07a9c026ee856e67241eb07a91ea1589a0507adc6615d99d505edb661279c5904bdaf21279bb901cc12e05e8afe3b48e623978e6a3b2911a01c89922d1898226381ea1d39e3a72e8406025a555101dcc264891b22449e7623541eb72f8e721869b2a5bd8a5e16d9dbe14ba2626f399de72e981e229907d04bc17a4469cc201c8b4672f8992263812e347a0b61019e3a07aa76672e9922607891222993e9235d3ee4eb927206f99dd101cd0e3479cbe39c861a5bda252051a46a8508196836801a0209cba101981e44888a64df412f05e8b4626082fe26389924469cbe730807202e91de78e9cba235852e3458d0a04b992246c891216d9bde49c412f7308b8e6dd8096067a26a065848270c812e8cd901a5298f7a7328e8e77448d7446817a2d1899226380ba01c89824779e3a72e8a6a72f9cc207a992246c891231b93ea34b88a6235a00907ade3a72e8a6a7308b8e025a26a0659c3200b813e677a26252a981e0ff88a607a9bcd477dcc272f8b8e39c861a6ca8a5e067a2626f397e2120981e2fa80b24e193824df93924e3a5527738e8a0d14bff29689692d1cd4201c417b02e9b7601c817a3458d223478d0a0bf9d1a430417b4469cc26dd80722d18d023468d0e0bf9d1a2ff91de495992246c817a2f680a63ffa0ca95596f905ed11a72f80723468e027309cba4e293a626299de05e981e022812629ea715495c0ba53f9cca3a393e1477d11a2d180722ff9cbe5bda4f28ca9bce89093792ffc0723409b7634682fe312a1262ff91de49591b1477cd0e34682fe3128d0253f96b27ab4bff6dd8d0e34682fe3129f923808d0239c861a0518e364a14b474469cc201c80ba47790c23b28dd62ff9cbe2d1937a5c8a45e8fe8ffe71299220229cba77c99dd2d1cbfe72f8eca3748e8639c96f65c48a8e3058d126f3a2422d14bff3b28dd62ff97125c85df3607817b04c81f205e538b01c8d1a0bf8e023438d024469cc272f8b8e6dda24e4e988a252e93b66779f7688c80a604c848272e89124e25dcf890a69d771c40e6075d239739921734c21e0054b477308e721869b2a894a4122e9848272e83a23fc8f7a4398c8e2d18d4272f8c3a2288995712d40a5359bce107981d6f7c1f667757235c88ec9446d11a3b29b76373807237096fe5a44047011a6ce0655b770e2839239c59f3375a3f95c8ce72879a6c15c4c39231b9d195bec68678c56f739c8c6e93956bb24498e95acc68693552574958475446c07202e96b226396923488d1634282fe4de96ba35089924f8911a46c85aa16d939e49a511b53fa26244656bb39c861a16a814686c903d5acd0c234796934ea937a17a926958ed63a102841a6da563b6bc84266fe474f0e2874d4b0e4ea17b94554afd2c64b08f2a4af53b795594b9495cd1a0bf838a31289de3439f9238d93b6935803e1178686966525329c94aa0299639493d2564948f2a493563b29ca58a02294a9575d06a2149cad540d59a5688f2a56754ff0e29f7691754ab955a009529df7687954a3138a251500e3465bd53f77fd834d48ee6524bb4c0f3038d2d48cd23a48c53b734682fe3438d027f0928627753a7079a09279d539f4e981fa4e753a7656841a63a539f67f841a67253737899eb54c8d3226758532672532314e96b14c3d78214e98054bed9ba67c865a6694cfb1d98d9e1914a5f31b8c1629748d79d9981d061c08a574407b1ac921d01cc0ba061838a35f8bc23118072263897a0bf92f901cc0ba0618cfa7309cc63148d7e2359cba2f08e36910807a7329a7a6488e8e01c425b3b286b24c2407b8b39cba2f0a44269e807a2e880967aba5561a19cca0969c9d4c2cffe2c28eca3b4a45e8294cfb33e81860e280ba35f898e25e8bc20bf8c464bee5e282e90c14a0c096029894549dce4a382871d033c1de0339e7133eccfa35f481b206a40d49bca122858c2284841db05381d933ec18633e926795c9263238925b1c6812541ae17255d4c8b56395923ca9589042d3d24f393d604293d901cc91201c89b63224cfb31381862f080ba33e9e3a38d8e469108eca279925a4b9926258e906a49984164a752677019bf626d9a49496de3a38d8eca49652636158bee4be506b38d8e4627992e641a89761c59169496c2165d8985e6158bee244958d490d7626178912615518b462976207e978146cc5225ae9041462c202083989944cc20e6184cfb35f8cfa238a261447c11e0498a7a98a511b4468bee10b9d79446cbee3a3842e75c50e31c48975430d3de4f88f2a4f9508b10b84166fe40cf03381dd096c9b63a38259421c8a6822508342094a203b8f2a52950834c78f2a4c8506b5c496fa26d96353e9d00a96d4cfb0618096065813e28292692fbd85e3a398652cfd4fe53e4a0b085a70d) (ReplayFast.packedGroup 6 0x157d9f23b2455b0f083be2d5a1610deca6229c9e3507acaa282940cb07a855a03284d61838586162858e89d9a99032c7c6156837a3548d7626280ca7ea437b156855e07a80363548d76386837a6a69dde8319faa31c871a891847d156c55e07a803643086ce135904248e860e059858616399626548ee615646cf15790c24fb803648e86ce35d898a38681260b888911b3d0c2322816a63a8d7652a455f07a8eca15784d6634455f1f18eca07a8392354973600d81ea33f855e18288d635d8e1a6a686421b3a606224daaa2249a4a1049a25235d41a1828cfe3b293aa35d8e1a3888e3a6a6926a4f783764c487160b79f024f09fe620a83d602f8d2a5a18b7d224da3a0c5841263a46cf38688d633e833e0c5a2d60219a49157d042183858616386ce7b08ee615793e50d3c2aa0d3455f4bc855b0dc95b507ac7c600d840607a855a02280be04793b607a8036101855a022a41e02f811e251855e182871648e90c200d898a322837205a8a35156cd5245b81ea157803610191fe1569a9a0ce8d762248b369d851ff182838a47fa61e224516f251855e1828036430923a3548b3e3c280ea7448716082837228dcbfa63a494700d84063b2a7663548945284c3165e7494700d84063b2a6662f5855e182884607a8f0a2518dd64c28ffe0f2801a00781e235d8a1225fa1b9251cd766aa841e63a831669248eb2ca808a4ed911d224c38a7ea86860ec86b249ba01107ac55e182884635481e9211d3aa190d4f60dc92b9157c036101860e6a6855e1908d1e7e7882254a464306093ed157c60e00d84060e29a9a2119e1a14b916e157859e0758642022a1ca0734643101838a4109a9a2119e1a14b916e4d6864249699862249ee62a88abe2858a362f0894623a8995496d0c248e816665797629a880f253f8c4e41a46430608405157c406157a37e8f38bd62ec455f18390426a69f1614b8406786935a06090c248e816665797629a88d7653f41836348ec900dc0361579c0a0609d8e7628146136819e78481922419b7a02680822e9986a103864204a455f00d814613681820679e1206480821578d76386860e1619529482d45a5178f2a518455f7d49f565bb403700d84f6025a0f24829c0a71b9a0a15784f67869d6e91d9d7e0679e12241915a61a898a6a3520b00d84f631ec096906a0f20ef8bb33b2860e15c888f7c59a9915cd0c21c6812f744836a48e4037354812e00da6567029b7a515814b104812b35d9d7d00dc12e1838d7600d9faa8e98e02990a5ca9b48ac6052898a25f8a7252e871237888261c6a41204aa1e252b8a3a0cf414b7ea80ca1c68571032d25a386403700d8b3e4e193ed00dc4823a1941a3b28dd200d898a9048bb202091de065888e0528e6631e40373b28dce3748e868358bb20209a8e0478126011920a00d80c20328a7a2ad8e667f247c74de94920dc929d04bc60a14b904235d819e262893605e812e02087c55f8cc1688d83fe5c8c02e7c79dd55bed80661784aa5d856f71c0a3f55aec0828f956b30348f8154ae5ca4fb4f0b6018f0a61854a76dc849e719538f78ba53d4a1d08275d99fe15e9d51495d12644b900a3f991524959b0e717842a0e85257495949e6dc9efe66e525775d9efe67f51534959861421c0d28784bb338690862ec9d6675aa7426154bb338683a22ec8ff23de91524e39d7222992854e3cc227749c6504bd4a604b938e4a188a6617538f9a8938e5f0417b05e9d6553fdd7271784aa65654ab631841265654a74bd9d714fbdc7a52553eb2fa92714ebd7c2617938f12798054e2c57a1599c6547edc5e15a9d51454d85e618915261650876db9b726da97c24219b65223ceca373884a07a91fa223538738691de07a53837159b621279d55223c88e746537f07d820a5e048d723598e945fc08a59080c68b094a9284ca1245f96ba6ff535b759995612a9c5945fca12490841e75c8912656516f6ee9bfe63a916e6fd514329e871d420d08210a98625e0857a61450836dc99ba15e9b6141fd24e4a990825254fd345883f60fe84629498b5288f4f9f2fa8b9a30da1d68a94e1b3868f9d33ecfd21049d7615d99fd2d1e64245fa0c51b3db6275583eb13399510dec40614b858a161858218290423a78b462fa935a1049b6e6dc99ba6319b6231480b63b98cf24508f6e0fa86ca1b39b4a33e8c8a05b837933ed07e3c6803e33e535b9728c8a4a9949605ba5f12d1cb466ff531f206859254a840104bc12e6ff52f76da849e7174e1b386841210797c14a1dd8275c9b6e718985e6ff8b9a86a52732e6842a8e5949d495d8067bf9781493d25649380f685c92f5495c0f203aa1724d6520f601986215b97813c2c5625fa45733c292a215c931d3c2d31a0dd929d386db6a616840e6fe4e17268920d284dd62615841e6fd45730dd9491156ca1215c9c021569c65284dc5675685626fc42bb47a838e9b48b2a385a46638682ba3c28a128fd4e177a883fa3859ab147ae6d22caa40e3c78a1690c51df)) (q (ReplayFast.packedGroup 6 0x59083fe5d897c25779862576985a006802e03780da94b83ae3fc8f7a308a53e2fb89064908bd279b8e0a385419b0ae815e0de80361608b660fc857a211801e066847d211c716045457b0ae815e1368d760de848200d94d216097625f095de61895da6168d2a0eb8ff23de8c223a18b3e4fb86fa42043af0578036534858298086fa7b8908233e437b00d815e160a31e58883f63f495de61895da5e080da90c8cfa15e9fe661442bb00d815e160860d066de824dd417b02280c60618e1e047415f35482ba182819a00d817a1018d765c2970e760837a617815e7188036211856a1419d550dec0c6061808a22c811d0aecd52183819a7189d82316904200d817a1018d7675c995e04d852e16485966a68c7a6429a020c9985e45e80ae07ca39e452419b3548199096e2c29c5419b323819a35d803605e8406182815e799a31e09692521c5907e3539a99096c036066860a05e840635d8c8e057a31e33f855e71d82c21418341057c40600d884a0968ab28318e027ea8abe2b183ae05782ba9c593b60de81ea2654ab303886ce48e425b03880363b2941a955825a00680a60ff8c1e38e89722ac9ee1323c19a00d817a101860a45f819a182848235d803605e840661697623239e668c78b52327a4425e783166a69a0e4304c9f00d819a182817a101848235d985a5d88c8e799a31e601813657698625778eca999979e6a6806a0c582c24e39e9e0de9241323d862454920e40692ba3de93aa05aa53d066cd76410817a00d8406786935a53f8c7a06688a61839a9a16485962cb9f163238b5e0d24c8f2d483c21ac8eca494906931ec1861c6a3cd2ece146813a296746417b2ec817a354860a13d9b6e120970a5c380367608d7675c8be649c985e84c96ba22cc8b2590417b32580369ab8bb235d803631e9d7206789064109d829ad898a05e860e7188c5a14b85925ae9382327985d2eccd5235d80362ec8596034813e477a31e90d8c8e78582c236180ea1f18fbe75d842a6dc4fbf1be91fa10a9b0e15a9b61361c03616590862c9a31e799838e36198066189e9e33e856a1be985133ecb3e38e8ec92eccd7600d8bb213d860a33e8fea84c4cfb33e803534ac0360fd9a0e6a64cfb1208cfa34aa0ce24189362628fbe3f59d767199d6a2e38c564958c913f5cc5240c856e67f8fd666e50336c39c5e3f5c42a2fd4fbf4ae945603c94e534ac48233e83f60ff8be203a8d2a75d92726dc4d2b1208d2a67f927266e4d2b4e2856e1be9c5503ad2ba51580ea1c5932933ed8066169152618920e315901a2f98f7a41b8c2233c8e863b78b3d2eccd7600d9042067a6b61838906262852e16496ba2ec92f6529817a4e093ae3148c9f946913e45e4bb39068bb288a4c97006a39131cc56a2cf4bab97892392d0cc962d08c9d28dd18a7484603152860292f4a1305184e27844a0b9b3a0b9181c6069c446d33c4a50e7f0460728281fe67743e73f5981d094ce5e870419b5d884aa60141237bda72901cc0628de92a900dc03601c9c0a7339d8a0489d7e35f8bea2e3841a3d88c3668291124399e5640290320f98252535819a71ba18665a43e7733841a2fa986a28d83e644286ca14b8cce71b94a28a6996a120820e18141237339d8a31381221b4986a3508a111b4cc4e04889461b49035048d7265c7840a105961a6de986a1c6808a3918e2a0488b370309e4d066c17e0664253733841a7629b7a12d944e14694d66828546792825128dd86a7628b8e7339b7a12d8062527944e7988ff214a82024399a0a30ea1ee9634a137629cce251944e76388e22ea9a0a9e090be0228529251c48213084b665aa38e6de48d74c8a6e1218c08a8fe407301c87c50dfc2164a74193120819104acfbe1068416616407300d807204a837e6ff88625faa7663b288d6701486300d837e6f39bfe4228c4e38d8eca2189c050dfc12a00d837e022855e25191b2284841a4998d7e75c94d69d9939e75e8e8e4bb4a1346c837e022855e73099224999cbe35f9c4a677a7667328e8e07d92ed251c12a00d837e022855e01c89461068a1275ca7662359d79284d2627ab4947730a76673288d73a3889356c885b0dc92ed0dfc072216837e730981e1079cbe3138e367328eca218ce8e4bb80f255e485b025855e216841a105985a7ab871a9558bee4c1934d216d81e1079cbe7ab8c4e1c68db64ce80f245a437f10684165d8985a2f0a442284412b00d861a39c814604a9bce0df9af240f963a0208196241898a9e08d42218412b00d968a186a242032808204a840a5b09cbe052ce2a313911d04ac61a39c814603280820648482065a2426ca9b6a262a7823508859032d03e7719b2900dc14a032803665a9c0a762812a2249b7904ac4ce3e78129224d96a02e929e059944e18284d6354a656515414b00d80ca65a9c0a052889261a814a022a2d602280ba0c59a9a6ada6061ab82e294e833d224c0ba65a841e75f8bc29108891052dc0a0529b79224c3166ad46cf4df989a07f9761) (ReplayFast.packedGroup 6 0x2d98cd91fec7161f8455f15797611f8c0c629ea62511dcc6a1398bce11d46d760184865f0412b6d9812a72e46d32c795151a8cd3a00d46977169a5e26d9c6919dca72962412319d812117fd8ea656976245699550f1c08a0f2403b00d8d3a00e417f2988dc6392412b1219c5901ecb4616ba5c900ec03a166817e01e80361398bce0f1808a04a87c512cc02218d417f166803a05f87c5096e6fa6a6425759596c212c9605046c08a096407b046807a0958e029b488e9095c11a01e825600e803617f80be48c808a8db860919dc3769ca460b0228bce0e283c68b0a4a69c5407b095803a0468036166812a01e45ff23585d22cf412f04b90c101ecbce0e293ee8318aa239b91f286f926e01ea009095c03604682560228515153c08a88ea5761c6a41d145cbce33083c504ac12a1539bcd095c03a046859a00da23a33090421458cbe0e29aea82f8e862f383c6884809e1928dd64de8686243825517dc2aa6a6459b3568035095d76265598aa659993e0b4825515ee04e4d5454f04a854d159d132658455f1239805153d08a5fa452762a995626d9965145c12a4c99bba1239bcd046c03a04685267d194562358516477837e3c2452700e8036356817d145dbce70c8562731411b00e811a17385164fb88228bb451700e811a7d180360a7ccbe330819d05fd63a6f3a24272f411b00e811a14580ca1748036331a1fd032c0ca40f9bcd046c03a1749042860a35a032976e6bc40bb0759a9900ecd6a00dc03605f80ba00e94d2733811a305940a16a829e88d96420ff9a0a528918a00b92ba775854e7a0a2fa757411b76294d27339d8e35fa5c62519a0a4108556138996a07e85fe40a90ea1a889063d740bb00e80ba05f80366de9d8a2e99cce12d811a410852614a411b305940a16a9a0a590986a108806204645277629cce12d8ba61498d7e971a2ce3e49a0a75b986a0808839149dcce108842661a8f9275f40bb35480b90f9c4ce65a40bb00e803605f9b7a0f99d8a7638c5216080ba1279042136996a4a7816a8ad449f120860d0f9c03a00d817e16097265c783e679696425888c1a1bfa3f60ba88de04943e716097265c78c0a5828b5e39196f5060c006097417f00e9c6e76280360f9818273392224108522127940a682853a1a5900a40985f617f820261a8d4205f8cf5127c03a00d818248890425c9971e35f90e2888418300e9c6e00d8182305859a50283fa68285be1bb9d5e19d876a15994e1060c03a71b803676381821279a0a00e9d8e15b864202e449f71ba31e14186ee75786761da856a53841830f9803a00d8596212859271b9d8a5c9971e0e3860a410818212a996a025a38a7848c9606783be2d48b562d68142100931e24ea08e7dc8e810f9c03a7629c6e31580366de849e4108526146857a00e9c6e7629b7a127904214685262e98c5600d86d20f98c92241855d1b4c03a762849e111457b6de8c168b1859a0ff986a15e8d46796457b2fd8906833455f71b9d8a6de849e41085265c9971e833961e0fd86fa1bb907a19d876a7969479111c60a41043e77639d8a127912644b900a3f99efe6829e0675f91de52798690ebc7160fd429f16a97e1057cb662dda1bd03ac7fa7e2404741d9b2a607842a72f403b00d8046305940a00e8d1e0fe90626a6403b00d804650280ea305815e46c85aa59083fe28d803a5c49239057c0360118c1605785aa29783fe25ea0cd066dcba2299cbd057c0ea39c809600d80465028c160e3815e59083fe00b803a833897a34b8b56111819a2cf930e607415f00d80465028c160578bd60a7837b03181861c584010a7ceca03a860648e415f011809600d940a03a838e0f296fe8d789aa0a7907a181404703a803635f804646c861a2f0a5c60de884a00d80ea46c861a9718c0a0e383ae28d923a057855e006961d0ebc8e21b5415f48e81821169d19011c15e011803603a8d7e0e3a5c6212a6110dee5c62128c0a0e39f92277a46616896090aec7e256d415f03a8d7e312804600d8c0a0e3815e06682ba833961d0aec04600d80ea35f815e971884a3e48c0a0e3819a067845a2e186060a7d23a3708ec9066ca0a26293ee0669239057ca120518f9260783e65f098623e8829e83381968d980923e586ee5e7985260f865a3b98712548404703a8d7e00d8e720258bc20578046302838e7e486d2919a0ce8d9415f03a8d7e00d8e72025a56e05781db1c49b39057c0ea35f803639c8bc23e48c0a0e3884a181815d066c0f241a415f2ec923903acd5203a9d8200d815e5349b6e160860e1208d7675c8be649c985e0de80c67c49a9a211801e15e40eb35482ba0578036160819a03883ae07680e915edf3e11f40eb03883ae0578d7600d94d216080ea1f186fa4a143af0578d7600d94d216091628c783f60fe8fd200680da0eb8b3e4fb9fe64a143af00d8b527a8a5da7d58a9e8998971066c15e0ae8036160837a06681db0769e662d99f3e95e419b0ae815e1368d760de848200d94d2160819a))))) (q (q (ReplayFast.packedGroup 5 0x8fb843e1bb871638d8e460e99e1e36840bb00d829e004402b00d801288e803a03a85ba16980d20e385da8d98b522db804634993ee6ba8cc2220904204a8676520401302e871202e803a03a940a20685a699383ee00a8e0a48c85ba54a86ca14b838e00da2129098ffe1208cc68fb809e3228d821bb8716095817e72b851670c9cb66489cc672f9c9e72e813631687322f98856004451715992390e9d24e1549855095cc4e38d8e4649389e6575985500ac036095802a145425700d8bce00e838e1bb871215e8cae88440bb00d80ea00e85a69938bce16e852e50280d20e385da8d98b6e349859a54a925202e871a493981e61882560e940bb00d803a03a80d28d985a699385da494a21233180ba265459b03a803a169a64e17680d28d98036330a21232f871a49483620758995159c5660e9820e10b99590e9d85a5d8980661481363b983a50cbc42e0cb455f00880927db45535758c89139c4e65fc4257157981d03ac03635a80e904bc6fa47a40eb00e80ea04b96423068c1e30580c658796221668716046812652ba24629ca64e94b86fa4fb8b3e15482560b2459b04b80361668cc2183459b00e80ea031812e00d96221c5894652ba2469938cc27d840eb00d8d6a03a44772d4883903ac6a2212859a04b803a0e38036182a5e211d8a3622ca15a03a945511dc6a200e838e212803604b859a182a5e299092ba03a847645880461c59245182c60a28da15a35680ea22c9209182c84a0e392a64af80ea31a847657980463028bb6587960a5a0861e384802e036a3f611f8e3218c459b00d8cbe330819e00d8cc204b860e00d812e00e8a36166961e0ff8c16235459b330801a00b85167d8a64d04bc03635a812d0b2c6fe79a42571a096c104bc59a00e803622380c623a884a25c825618293ee0b2812e282c0c61c58a7a1008b52802871a94d87e104bc03a166888e25c825604b42cb5c196c61099659095c03632f8cc2067803600e888e23a884a3288cc2410838e32c9f96251a64e09595f616887fa33080c6049a246045a05229c8a7e0088a4287386fe0b2497323a80c62caa6d2206a5ca38085a2046a64e1f894ad251c186022871a90948eb03185aa8dc871652b8186993488f1668036223a23a01188ea4fb9f168bb48eb16686a218188d504ac6d689588a604a488f16686a228d88d62238a3648e48d700e803632f8cc24a780468849e1a1c48dd67a88e0e25c48b328da23a01146d71b5981d211c0c68b0483b) (ReplayFast.packedGroup 3 0x153401300e80ea50280d20e38012799a31e5878b522db802a02e80464fb807a825a43699340bb00e80ea50280128c7812e00d803a03a84e600a80d2004961e8c79e665028b3e4fb925241a85061c498123ff832e066402b00e80ea00480d2587838e00d802a88ea15a0118cc26ba9042220812a878897e520402b00e80ea00d802a9938cc25fc402b00e80ea004a31e00d8712330a211004c03a03a940a0e3803616985ba004a23a00a881a02e952a48c8046313906a09590421b580f22ea425700d80ea00e85ba004a23a00a940a20680ba54a80463138e0a48c83ee0e38cc6)) (q (ReplayFast.packedGroup 1 0x1e87169938eee77d40bb7998c1a034961e046402b004803a03a85a600aa64e01ede0a1c59e0a0e393028c287e100ac036004803a03a85a6) (ReplayFast.packedGroup 0 0x4c03635a803a03a802a00d801202ea31e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55399466),(4,17622300164668),(5,7154040715702963204),(17,4185967232827815977),(19,17416282535583),(28,1006141595472317387270),(50,3392910798750775337),(51,2272956331818531495562),(62,524607676662008246438916),(64,5857215542374697988),(65,3699312246661129),(66,3826314510307741724),(68,13833189533829),(72,58798097),(73,52506761),(82,16041489535620),(84,4511425703014118543),(86,27702433451),(87,9024754726848674),(93,1705716888382521411653671),(94,4169151441989880457),(95,17625267425493),(96,10492577332614661),(97,22457692297),(100,18960943149),(103,53565581),(105,25682597543),(109,27694545935),(115,3500961729889246852),(118,31320264335),(121,27694546063),(122,17280317884556),(137,16655125145237),(139,32932980379),(140,1792546871317714770569),(141,15483263003145),(143,8949217221441565),(146,28494031381),(148,9024756732229805),(150,30113881753),(151,10492577332614666),(152,314952690281761250435655871119),(153,3970675299255391366),(154,12599466743455),(159,28501422229),(162,1182883855496568156222),(173,41756302),(174,8952236574799407),(175,6838846670838916),(177,1144938071127784680146074),(178,7825802248416935),(181,1533938089839831048),(191,105667),(195,6838640511356036),(196,2310066204542032763051),(199,14328713020230702),(204,10066995192540174),(207,21381065870),(208,25543128214),(209,2292126543291641391),(210,25543126158),(211,13078081647246),(216,58801304),(222,30913940105),(223,12865545),(232,20075359784997),(234,10280715588487684),(235,23397741190),(239,24204364420),(240,30648916133),(241,30648912521),(242,30648912516),(243,13449243309403695),(246,18423023689),(247,10351840516657191),(248,16041489537673),(249,2364574882977436162597),(250,1755832327233042668069),(253,24473325190),(254,30917876903),(255,30915776134),(256,30917873286),(257,16243074091148),(268,1197013482094565828662317),(269,3283132863659391504),(271,16313948932749),(272,10492234943715371),(273,46489132),(274,969248001152232199177),(275,10492234943714826),(281,4294124750027431051),(282,4511881036793994906),(283,12805221734031),(284,8315629300946989),(285,17349178398892),(286,16105367230090),(287,16105367754378),(294,15483263068296),(295,46488621),(300,12806297577093),(314,31859234348),(318,3908838472032265),(321,50155151),(329,2254040223951671818252),(333,4618382753749033519),(340,2347284021680812393029),(342,12392904873637),(343,1154492870975979345218101),(348,17488628771457),(351,2787442124183145030158),(367,62750375),(375,4620000819058598445),(381,58798743),(383,561868901121098636954983436),(384,3908837935161353),(385,6626775675205649),(388,17349985278124),(389,3697732239498765),(390,16243075664012),(392,32530856627),(394,16937804199605),(396,32812922551),(397,12806297577106),(398,66975412),(399,16654588274322),(400,30110407709),(401,16655125669522),(405,8177296181584425),(414,1182883606523211701777),(415,12005850408568852),(418,32528492181),(420,13012050987653),(421,2254040225464574048298),(422,4548261677533844645),(423,32931145365),(425,30254922421),(430,25412323989),(431,32932976805),(432,3970782161138707109),(435,6624438944561169),(436,7473132546853428),(438,17342723352735),(439,8949360850665000),(440,1182883854808692582943),(441,21314999447078),(444,64317079),(449,2171499380147937171098),(457,31854512684),(458,4258096022131628091),(461,2310315555570870810),(466,4529722125584520842),(467,16868815232677),(470,4006951489216804523),(471,5282589130093533228),(474,13081982624938),(475,24199113351),(476,4620603907913119410),(478,8811305308611754),(491,14110884174473),(492,15696682904229),(494,66415277),(497,114728),(500,12806295993407),(503,17557485631676),(510,15283953414793),(513,34288006839),(515,17556546614959),(518,17626474049199),(527,2180901762968771123749),(529,29169095300),(534,33855423005),(535,3330936772472681533958),(536,32930613897),(537,11757019470257681),(539,17556405847202),(540,15696548434117),(541,14595962014340),(542,15695472822345),(543,15696547383940),(544,31865277069),(548,33881651229),(551,15833181032070),(554,605636478808724117937690),(555,11546531981461512),(559,8671397023421078),(566,11970669802986004),(569,2003297341852884489),(573,8918854247750298),(575,8812342414243501),(576,16108059989642),(579,27392227853),(582,11687544077956620),(583,29220293347340),(584,12942929381004),(586,53303437),(595,1182883607762180018735),(596,2996110820121608),(597,2310318996652858894),(598,8949360850973326),(602,7755433908474021),(603,17553718066841),(605,16041489558695),(615,15067310898341426),(617,1050398291187942186360458),(622,11970670340647492),(623,11969020535539732),(624,11970670340647444),(625,2364574883529742115345),(629,32935873173),(630,1626308798237133001228),(631,9024753373904034),(632,16797136153241),(633,16796599290004),(634,8600133716494996),(637,11971287873524277),(638,66431636),(639,9024618093459611),(641,3525638437072755244558),(642,9024546403070601),(643,1792709036090150429828),(644,44911245),(646,34423820439),(647,4006810752267677351),(653,3392909146262108177),(654,15969947823752),(660,11547633910583816),(672,14872042625189),(673,15487026937497),(674,9021723539210290),(675,34010921147),(676,114883),(677,17626207213791),(688,8318657663940236),(691,13449243305475131),(697,30248626221),(717,8670640303837831),(718,34418833624),(719,8954177929151022),(720,25030561142828),(722,28368791731),(723,30240444446),(727,30928359063),(735,4439367835583327375),(740,1755833739226090338345),(743,21222924303),(750,16042431721685),(751,2365587071120497211400),(766,15417636077607),(767,7931630646825125),(768,8213862748890262),(771,8953836360801454),(780,31316587142),(783,48345944104),(784,213845),(791,32945579709),(792,4620602327901750431),(793,16314218419850),(796,2347284019059382582827),(797,17557476443298),(800,1737206285736854186508),(802,8954177937015372),(805,45161095),(809,8530935485400226),(819,2364576360714484342315),(826,2310247114462751261),(831,17626205091995),(866,8316454741559341),(867,17556413734078),(872,17212950832818),(874,3728498226572526126114),(875,7473132541086238),(876,3850766744240416664084),(877,52441609),(879,28369562249),(886,66976469),(890,17626203257013),(892,8072368135432852),(901,16934843550870),(902,4185966545633048617),(935,4259573763872444461),(936,30254925972),(937,4582319454444091421),(940,17623907622505),(946,17626207213756),(947,2310318100881632815),(949,33876392477),(950,30111983645),(954,23124581002),(955,30113885848),(956,1182883747259760533009),(957,13449243307596862),(958,6885977045511994415),(959,17625263749333),(960,15418142506525),(964,17626477227246),(965,34426713278),(966,17626477223102),(967,17626476174526),(968,17557085609150),(973,66939055),(975,17557487731388),(984,3701237604175375),(985,7081983121665035268),(986,7516303143849202714),(987,203559),(988,7298155903778819076),(989,30644963373),(990,208749),(991,219983),(992,14179610992262),(994,5299825340776992262),(997,31322887847),(999,3697388105255437),(1001,7017952859361398823),(1002,199439),(1004,207631),(1005,171793),(1006,203541),(1008,32805062804),(1009,1533938093867149320),(1010,219933),(1011,221981),(1014,221983),(1016,201509),(1017,203557),(1019,10312394461958159),(1021,16447085301389),(1023,51734693),(1025,8954181570884779),(1026,199467),(1027,10351839843208710),(1031,8880497194449421),(1038,3699106086133257),(1040,88108),(1041,45172365),(1042,211767),(1043,215863),(1044,196407),(1045,4512334934207005),(1049,24989955101),(1050,8954177935966792),(1051,208751),(1052,20080732949013),(1054,15283953408649),(1057,14179609943693),(1059,850138279326084241416),(1060,215881),(1061,217929),(1063,213837),(1065,217933),(1066,211791),(1068,217935),(1069,11687544348772364),(1071,26881104521),(1072,17488628744732),(1074,115413),(1076,7444104811786046486),(1077,7444245549811274778),(1078,7732475925962986522),(1079,28642208404),(1081,208745),(1085,181065),(1086,220001),(1087,10492441507945515),(1088,10488935200871949),(1089,30256738945),(1091,539356967590785183143979),(1094,15904317477063),(1095,8670639495910020),(1096,8174891275718697),(1098,22279762250253),(1101,14595419875977),(1102,10492233063878159),(1104,56978612),(1105,16105368540813),(1107,41496604),(1109,12530075127439),(1111,49629837),(1113,34019592880),(1117,213885),(1118,6597816280586419758),(1121,17479757233692),(1123,17556008436898),(1132,16243075667084),(1138,34288006815),(1143,23391443593),(1145,17414667204255),(1153,25549422222),(1157,31320001173),(1158,15490522110117),(1159,8883330576640165),(1160,2365441266262491559981),(1161,8950866207062029),(1163,1182763120097561391229107),(1166,17488628744720),(1167,15969948371080),(1180,7229246818825),(1181,9023998002292888),(1184,8318657665518213),(1195,1736990112678251876900),(1200,11980287269393),(1214,1737206286289965443598),(1215,17622426792590),(1239,6626779710703756),(1240,15347807696911),(1244,27297354648085),(1245,58814110),(1253,26882151046),(1254,15695473642133),(1256,26885014088),(1257,2365785584861923858063),(1259,2180108500249028352520),(1260,14179574233103),(1262,41496605),(1266,33855389213),(1274,7221460879881),(1275,17488628744744),(1276,7473116942186509),(1277,1792762621682010100868),(1279,26883403785),(1280,7859196958174268),(1281,24199113355),(1282,62738063),(1283,34426682548),(1284,9291426235685385),(1286,17626201684141),(1287,8670227180917398),(1300,4546426507119125),(1306,16792828061749),(1307,2365369490963500667452),(1309,8178122433841193),(1311,10492576661261834),(1319,20080191621641),(1323,20438127238),(1324,2364575797764532493865),(1325,25144671886),(1326,66971849),(1327,17414666942114),(1328,14592728181383),(1329,25145982616),(1330,4439684908055106198),(1331,25543124622),(1332,23801450149),(1333,32122936969),(1335,8600685085300936),(1344,8954177937539662),(1353,7473267299920527),(1369,17622434922137),(1385,7895895309860933),(1393,8178122433302569),(1394,8918858810620077),(1396,22454276740),(1397,2347284021680256883269),(1400,17418830575277),(1406,9024612846361243),(1410,31320530087),(1413,9022685335331972),(1416,24473325193),(1419,53552781),(1423,4619544387520626741),(1424,30915776137),(1425,4006810747964042377),(1432,16860476164749),(1433,30072911889),(1435,8318861535430701),(1439,8918513878402210),(1443,10351839440555529),(1444,45638172),(1446,1626272768751976849932),(1447,28501420683),(1448,45164173),(1449,11841130011273),(1450,162575564116793014215271353963561),(1451,28501420679),(1452,14179611004559),(1453,27425580685),(1454,26887395977),(1455,2142998696932736520716),(1460,16937802649816),(1462,27425577607),(1468,8316454739974189),(1470,2180108498599760910856),(1471,16662251265698),(1472,4185190698959786508),(1477,17479216168488),(1480,4620674481872524935),(1483,14162527789583),(1484,2365081049073899830310),(1485,34291968674),(1495,4618312797056466989),(1501,8348335194249224),(1503,3175539957498389006),(1514,4401293662086260232),(1522,10915890115400217),(1525,115420),(1529,4185614698131509797),(1540,4294123993434185224),(1546,32808217284),(1564,7499699213837),(1570,2365478844541708590153),(1572,8531072650925706),(1583,23380213668425),(1590,4402140014942677037),(1592,17479759330844),(1599,34423820487),(1601,16105367230093),(1602,4258096021049998381),(1604,14041903602313),(1612,4618312797868064813),(1649,2198339071678865235494),(1654,4186037186293948975),(1672,8597929985124405),(1699,52500105),(1700,1755652461492973095444),(1702,114846),(1710,2364612251259747990581),(1713,9020688169978373),(1722,34013018274),(1725,1755436854615883403814),(1740,2180253249584195723309),(1750,26862435857),(1772,4618312381515194925),(1777,8914590545564826),(1807,7473129860442765),(1812,2253715536025596480021),(1820,2092666337920059404),(1835,8954177939112532),(1844,3662869445675231742980),(1853,12111836139568),(1862,2365749203880813099170),(1863,2365441265846148167725),(1868,317527664415453450505790979125),(1901,27419548298),(1902,10280714513697284),(1903,16863704746637),(1904,8811378329066123),(1906,27295045803),(1910,501541105224551053938727),(1912,32936921749),(1913,4060747981552431245),(1914,8847113526539938),(1915,17271987721866),(1919,1985390081043893316),(1920,25543126155),(1921,31319215759),(1923,187173),(1924,23128775306),(1926,51730597),(1928,16861283575442),(1929,203589),(1930,31309763206),(1932,34289608370),(1933,28506688165),(1936,60140237),(1937,3697732239499279),(1938,20278834386984),(1940,4439367835577029255),(1941,199463),(1943,4060747981552431241),(1945,30915776143),(1952,25146769038),(1954,24753937369128),(1955,17342319852084),(1957,4620356864485462197),(1958,1913118077396995599),(1959,8142874722520726),(1961,4829585862192536068),(1962,22967089928777),(1963,31320001165),(1964,23376050819604),(1969,6561611423455139883),(1970,12389946041485),(1972,151333),(1973,32931145362),(1974,153381),(1975,31326308996),(1976,15284770004135),(1978,17626478009534),(1979,12806027040421),(1980,23932512403),(1982,8670640303840903),(1983,20493313791503),(1984,25543128217),(1986,23130348164),(1987,2236207379967984883362),(1989,17626457521806),(1990,17626477194911),(1992,24206461155401),(1993,6849983777411741756),(1994,66437848),(1995,8918513877615778),(1996,10281058111080964),(1997,129761),(1998,26268053304887),(1999,49114783),(2000,215893),(2002,13449243308617247),(2003,4512127327398619295),(2004,17626208770748),(2005,17626196965563),(2006,211839),(2007,22962928651278),(2008,16309915047562),(2009,29712019103),(2010,8316385888651404),(2011,1154492870975979347059765),(2012,6697975105284778),(2013,8636282440346274),(2014,9024618900865724),(2015,16797136956100),(2016,33871709757),(2017,8811238468959898),(2019,22967089926670),(2021,17005177570466),(2022,4620283948412502069),(2023,34291932831),(2024,31320004773),(2025,2363746079900447283720),(2026,66968756),(2027,34426176216),(2028,34274623126),(2030,9024618892720309),(2031,196431),(2032,8989020060222626),(2033,7444104398663094806),(2035,13449243309403679),(2036,4258624407532034724),(2037,26749511816),(2038,28671613377097),(2039,27982946682920),(2040,196399),(2042,9024618898758332),(2043,34022726332),(2044,13449243309435966),(2045,6836922120737924),(2046,25550470809),(2047,34274623129),(2048,34291938975),(2049,3665026476184084),(2050,34423819992),(2051,17626208790733),(2052,8988811476952226),(2053,23122482313),(2054,2337664474506245266082),(2055,17626202193561),(2056,34418833561),(2057,219989),(2058,4510276845343252),(2059,2254040225876890908720),(2060,7755433908459149),(2061,17281662946454),(2062,7262022822600333),(2063,11056628142729757),(2064,8918308121838754),(2065,1211263556287815114392738),(2066,17418838702235),(2067,8918925657080994),(2069,25414938773),(2070,8988814429734041),(2071,3876132708717076),(2072,22971527241293),(2073,174925),(2074,3805763695317524),(2075,2051487103508289498246),(2077,22962928652814),(2078,14595962014357),(2079,55624276),(2080,12874072009870),(2081,4006951489215751851),(2086,4060712797184802457),(2087,13764333998724),(2088,17557083483807),(2090,34284592799),(2091,14041896262276),(2093,34289602785),(2095,28507736741),(2096,13449243309407287),(2097,34426713326),(2099,53549703),(2102,14595962014349),(2103,1154438325033162529392781),(2104,33191962760),(2105,33618519730),(2106,7444245411029359130),(2107,8883328695494835),(2108,23123008132),(2109,17417889745540),(2110,4620356245875953861),(2111,4402138085548386845),(2112,2092772303622670348),(2113,4088820294521356),(2114,11757019470249489),(2115,1163827537165161588665478),(2116,4060428223510552205),(2117,2180397364773504752260),(2119,12874072011406),(2122,34284598959),(2123,4620282292405036565),(2128,2180776548677667871396),(2131,2236207379969595496098),(2132,8809037428513439),(2133,6837817086647940),(2134,31855302285),(2135,1894048491457236517),(2137,11971289486223892),(2138,34425663201),(2142,8914589067859108),(2143,34291958453),(2146,8917891502672012),(2148,28361698446),(2149,17626207188653),(2150,9024754457600175),(2152,6697975103970989),(2155,22967089928718),(2156,27417449609),(2159,4620674419475448994),(2160,9024618890623149),(2162,49888915),(2163,25550470798),(2164,1182883607762182372411),(2166,970295055908645915140),(2167,6556824359488132),(2168,14179603651206),(2169,4421844090103093930),(2170,14183638310541),(2171,51715725),(2172,15147331832453),(2173,9023448244117647),(2174,27425315460),(2175,27417975433),(2177,67224277),(2178,5118802021523403796),(2179,14592727393421),(2180,31856875685),(2182,1163827537165161588667027),(2183,16448965138603),(2184,4259608950401489578),(2185,2365583970761425308180),(2186,24204364429),(2187,8811376985584781),(2188,32930617509),(2190,62212749),(2192,3392910653373043239),(2198,2787748967574243398161),(2199,2356165330837481538713),(2200,27432917641),(2202,27425327757),(2204,2180937797416389269156),(2206,1182883748497923013679),(2207,24206468497993),(2208,17625265851096),(2209,66431684),(2210,16860746704530),(2211,14250076356249),(2212,29979401279),(2214,32123213455),(2217,10280714513697293),(2219,3908838338076685),(2222,45173397),(2226,14177456166025),(2227,61180557),(2228,2364576152505227966509),(2229,39654020),(2230,17342288646173),(2231,23130348169),(2232,30106210333),(2233,14179610992265),(2234,14177456167558),(2235,58801192),(2237,20218434833935),(2238,17480428375710),(2239,12674015933009960),(2240,14179603649673),(2241,28391767314958),(2243,4439649723683007655),(2244,32123735686),(2245,24607800974),(2246,12803062398519),(2247,24473325199),(2248,7859265676600493),(2249,14595398087252),(2250,32125836455),(2251,25144671894),(2252,30110465070),(2254,30917873289),(2256,12806283623967),(2258,8949633572699703),(2259,34124348957),(2261,30113559583),(2262,23123008137),(2264,17484844908061),(2265,31320526470),(2266,10528663125645355),(2268,32125832838),(2269,25443856),(2271,30646815369),(2274,30646815373),(2275,31317904013),(2277,20148926335016),(2278,4295746193206367394),(2280,17205151221402),(2281,66974958),(2282,4439367835580972697),(2283,13378805574976060),(2284,24607800986),(2285,9024614859634353),(2286,8316453928327717),(2287,2143034725444812558885),(2288,17626205092021),(2289,2365369205355131981349),(2290,25140472974),(2291,24204364425),(2292,2254039801739206746124),(2293,28360124552),(2294,2365585027127288547852),(2295,24206461147721),(2296,4294054382359633578),(2297,26887393924),(2298,16315023723157),(2299,8530935482505890),(2300,8671741968487078),(2301,4439367835574685334),(2302,32930613892),(2303,14041903602308),(2304,16310720088708),(2305,11760318274625041),(2306,1182624661077190690553494),(2308,16864779537037),(2311,20438651524),(2312,14959416074078216),(2313,31856872068),(2314,2365440418530687476269),(2315,2310318101687459342),(2316,7825802244218023),(2317,11978432912006),(2318,14525352717454),(2320,59853461),(2321,4620602260527876796),(2322,34291182829),(2323,16311526184586),(2324,11978432912009),(2325,1064491531532843658064527),(2326,4006810749037784198),(2327,32930613901),(2328,16246170290316),(2332,34426681007),(2334,13481053702602257),(2335,16315023724741),(2337,2364358781392341983249),(2339,20080192932365),(2341,23376048437785),(2342,10278585284708868),(2345,17005571300002),(2346,9024756324592798),(2347,16317309628629),(2348,17626474051247),(2349,34291948194),(2350,66962140),(2351,20218437193225),(2352,17416282532500),(2353,24204364437),(2355,17626458832536),(2356,23101470237),(2357,4602273061315110050),(2358,42779167),(2360,8671741968490150),(2363,8879260248074797),(2364,66942647),(2365,2364359765720039447053),(2366,8883330581113012),(2367,39916105),(2368,4006703821669096598),(2370,2253678104809418547208),(2372,4439367419224727175),(2374,22279223282185),(2376,30112037940),(2377,17626476174523),(2378,25543127694),(2380,66962097),(2381,17350251357876),(2384,17273598859435),(2385,2272956331818542517910),(2386,13766349623940),(2389,64309892),(2390,66976463),(2391,9293627406424585),(2392,34291936927),(2393,66942623),(2394,28367202948),(2395,31320001156),(2396,31320001161),(2399,3898195767496872068),(2400,1021971353252540728807465),(2401,27694540431),(2404,4618312934497517621),(2405,4973807084423358980),(2407,12815647305127461),(2408,20426537496),(2409,30104631832),(2410,27831131807),(2411,14179603651209),(2412,66974927),(2414,3746602165178009931815),(2416,51714698),(2417,31317642895),(2420,2364396008106186006549),(2421,3699789372880132742),(2423,2365441265849369393197),(2425,2364575727395786740263),(2426,14024149574157),(2433,39132809),(2435,4223477350927264418),(2436,34286699682),(2438,21380013195),(2443,6202088480580111),(2445,21381067406),(2447,27421121156),(2448,66968763),(2449,24472538767),(2451,12942928595084),(2454,34014852781),(2455,17548748608671),(2456,30110407720),(2457,64309909),(2458,34284598943),(2459,11686650724760081),(2461,34426680991),(2464,17626196965037),(2467,14579823565325),(2468,4620286977173972626),(2472,3842321375841801),(2473,16797136160921),(2476,16039071025805),(2479,34425651928),(2480,9024610562562213),(2481,28476193305),(2485,9024751760137383),(2486,850138490570293909512),(2487,1163827591419876204950153),(2490,27419549325),(2491,8390129952855210),(2492,12805624387215),(2493,13449243305475127),(2494,25144671897),(2495,25146768911),(2496,30254918292),(2502,9024133284317828),(2504,26477925508),(2506,58798176),(2508,30916562575),(2509,17418833472196),(2510,34124382749),(2511,17484853345309),(2513,30254926005),(2514,15146924716692),(2516,66936479),(2517,3138274755487652162116),(2518,1946807060977882754225220),(2519,34418829977),(2521,64309897),(2522,8881057171544645),(2523,2365586928871181183017),(2526,8318033647131149),(2528,26881102468)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29294,get4 s29294 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29294 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47991ba52f48430dc8841253c48206748433b78841216cede0c848570dc8435210ccfa21092e64b2897e09392da80a897a4b748430c8843633e836e9be92e24b992ba33b88424b78ece255a6fe4b348434b892ba33b92e64b2824e39a836e1c592ce37e87ee3bd91923d38db10c8e73a0c88f2a21643230dc83220dba6fa10dc2624b543234bc836e0c892ee4ae87164b38dfa1fb9ff246790fa89f897e4b6432309892d60db8ada7fe9f3e1f392ee4ae92e24b38e5289e8dfa4b7894e26292d9098c8560988b3210d872233e8c9e3768321098c36e0c88b3210d8cea3c987221c68c9e3308b060aa89fa374a2861c58ec62108ac67c082620cf43230dc8b3210d872233e8c9e3c9836e0c88abf29e9736380a55a2af8e4923be05e3aca0050c8ccfa0be836e2b68b120c887164b992f24b292ce2668e5a80f905e26290da4b7897e23c92e10c8cb3210d8cea1c88cfa3278cc20be836e2b68b1222192e64bc92ca4b6899a396878a09387164b3a03e416905e7d08fca43689be7ac832223b884e4b781628624ceb1c887be93489f529fca7e7f88c7910dc3720db82aa2cb84364b98d2a1c68d8110dcd2a29191ba4708d4e0db871a4b2843633a8c764bb4d4f2158cfa0db82aa2cb8d4e34a8372360c7224b292ce1e290564bc8f363d08dda38092ba212929e1f094b1353ccfa34a84360dc88864b292da4b98cea09392ee80aa4b64b74d47780a3020d24d2b1c5836d10dcb320dc8eda10d92f1349e11614a4cfb1c6836d33dcb2e8c7a19290c4ce738194c932ccd123419d1932bc79e27d4c9f1f089f67a38c931e98c8f1e2955d31ecdfa1fb8ef9318d3361e6934d308d5aa1e69555306d54a1e695792ffd58e1e6954d204d52e1e69541066c8120664bf71ea87925574bef8ca960a35f4bb727d87aa410419b472819a99746a72bc86a52ecc4123e74487121a15d2eacaf62ff4b7712092c12dbc9463a948e710b88e52d7cb8e8bf48ff39f88fd2d3c5a65ac4b47165908505fcdfe05f4b1f2519f7128cca322d74afb2518de9250c9467ee46c725186c51f2c9461f247bf25187bd1f0c9461f0443f250843d2b9c12a3cf4ac30b0a4092afcc468974ab304aa01926bc9ae8864a7f1fba25928ad1e6318415328a8151297d7025af41d71068f61073c1d60bf81cd11ace7e11a40130049ccd27dcf2600449732a98ac1251c71a20e48eb5fd8e8e5fe48d76a09cde26d9cf922ce4da478488f1f593c5221ca468c948570dc91b9212c9a2298a3f520ec12a1f9e72a0dbc36e96893110dbc36e0dd92691f8cde21ccca6239246ab56c94460d992ed19dc12a6a6456704a8361153cb0237c43ef0da932d04ac67604a85663d687e21f983ee1aa8732260824e1539faa337835626492e281792d9153c98250e9faa337a05e2d343ef15987e21f9867615383ed1f9c12a3d69ffe80787c11f8c6764ee87e6410812a159863a1538f5a99a87e21f047e71598ae51ccc7324b246777cd86751f8cafe3308ec683197363548042009838a0e48196147467749a8f5a153812a15987c299d898284a81e64f486764ec914e881899229b93da4f38e0294c885283e9692679467704a89820bf85661f0a12a3d6a67618e91ce4db936629a940e83181be1ce8cde804a1ae369886e42b8c422648675166c8522b78599159cf5a04a8566380a4ba2a88d423c4411b2148a4a05a811a99b81fe1b6e30642646a739582fa43545bb5dd977104adf3604a854e3d685ba56486a61b6a34e51246db548803a4bfa02206a8af656b824e264957e7ac90ba42aa0761b5c98256845bb1b5812a1a9854e3d683ee16e86ab88186a916ec9923b5899a1b68e521f892924b292da0bd824e7ac90ba26085b91f8c98205a89b21cc8dba0d5943a50c8dae71c47330d594251b6d3ca51146d71a987c23d686d64bfa0222a189922608af691546d71a986da1c746cb0da93391a9c71a1a943ef0fb92dd1a9c712153812a3b586a626486ca492933e05a933a4cf924a4d18a4a214931a03c908e26093411b2c6a69b1854e36d82420da92de4b68fc64b346ab4b986a30d5943d1a0c8f222190d2426891519dd43262f943d04adf3604a45db292811904ad3e649a812a17693e24c4898239486763d693d61c693be26493ce84290ae310a20627d93d919dd36a26489821c5871a4f393d64f087c20d18a864ea461f7e9977904ac5da49a8f5a881899226093da4f393d629380ee04a460b10497fd176c54e4f445bb83a92e1166c88677f457b0da93d1159c6aa82d454f2be97d5145c36a4b644e71c6823d0fbc35650d43a70d5929d0d7c35e98b977d0d7c21608182125d442d703d82d50cbd6d69de960d0a7c29e08482165d9429f649820a608412f04ba34a55140eb03a92f1095c35e4d340eb03a929104be34204b403b00e92f1066e29a873412f8c6942904ac11a07d8951046cade9b640eb1f992d502ecf723398da901ed3e20d5944500ec36a4d440374d3836a4f8402b0d59415) (ReplayFast.packedGroup 6 0x12096b547ec48248651f3120966147ac48278443131208311479c4828d651e312096a1475c4825a951cf120a6f1472c4827bb51c7120a2b9470c4828b7503340c90411aec4821ae518f120a0391afc4821af518b120a6c145fc4828df516f9a0904145ac4827e85163120a23111bc48211b515b120a3fd455c4828e351538c89041452d41a410513f120a21d44cc48283c510b120a3cd441c48288450eb12091553fdc4823fd50e31209e19435c48277250d31209ded142c50a410450f1439041140c50241044f313c9041144c51241047b71ed9041138c4e241044f713d904113fc4fe41044ef13b9041063c18e41044df1379041135c4d641044db1369041116c45a41044631189041115c456410418b06290410f0c4820f043bf12083bd32accaa4104cc73319041336c48233641a312081a111ec48211e451f1479041334ccd24104cbb32e90410edc3b641047cb12087c91efc4821ef44531149041117c45e4104f075729041335ccd641041d307490410b4c082024985e0b49aad3bcc9f671b4a036828f0667d467b19e8a023bc50cf986805110cc4320518519422dbf26149d4e754a6a27555083420908a73a508312284be72148d742088d612e84be65d999626d98b1235c8d6134a3d1422c4a670e50874a881724974fa77958fa5420e02e14984c26ab9d6626d9d8536ac9f676242ff0bf8da9074c2fe074507f0bfa5d532cc2fe32c50770bfa0451d2c2fe1d250630bf93f5417c2fe86f4ab30bf8ab121bc2fe21b505b0bfa4a5099c2fe09942c70bf82c5415c2fe74650530bf967d40fc2fe9354ca70bf8ca540dc2fe7e54c770bf8c75283c2fe28349df0bf89dd40cc2fe8fb4feb0bfa0413f5c2fe7fd4fd30bfa1553f3c2fe8164fcb0bfa0113f1c2fe9844fbf0bfa60d08cc2fe08c430f0bf830d0afc2fe0af4fa30bfa04d3e7c2fe7dd4f930bf9f2d3dcc2fe4634f630bf9fc13d7c2fe77a4b870bf8b85014c2fe01442d709082d520fcf5e6da883e72f4f5f3d784ae1329ce93d7db8e12f9b353cfc7a24f84ec73b19f3e8a24f132f1a0ed3c2d37a04aa2e13becb4a48b4ec7872873a7bc43e70f99b7a63784d26e943e73b183e67624ec713284c66664eb32748b0d3a9d64a9de95f139fc12a7de4df73808e0a20a4cc3330904122ccdf622c8e7305c91d522cc8b237d4e6f2ec9bed384e17a4104df748a8df63d18e11395d5fa4104e3335a840537dd20248a812a0e483964758df64788e123c98d2a1e9878a48d92120c29bc5384d2028818e1137dd1d6480922a04a804a0098df651a96167cd8f260ec923537dd22a37d8e3248a91d64808af6374923644183b138cd1d60d491c5387c1961014e1304a838a01280260e5828637d9a21383e12e8899a3d362e59238b9a21248c3920e289224d7451b1468d8a4104df72e08b627cd8df537fd5e241049db37e89d937ccb329484deb39aa541376dc46741856a7364a93376a2d10bfc2fe2a447bb1ee9041379c4ca6d14ddb6eca4f664e42ff26082fd36cdb266d0866268748d3234922271184a673f4bbb555954a214954d0a2cad60a248d3488848a12f9c9922ec8ba2348a412c1e5de2c19ba61299b212c1c4961329c9921acb063798bba21a8bdd0e9c3a65054daf03782c936ac3928534d9b7839071361d87e1039c1d360d51a1e295591e1c79e1e193c515dc5766b9856e66b457715d856266c4d4f59e974610a95ed34ac17208f4cfb5de98de10a998d33ad3aa4f987f64da4c9f1349cfd2dbd6f27c28d892b6cb029a94a2b2d5847d14ac52a28a4a472998ffe87ca3fa9a949db1fb8679187e4861878202083989d1c1c70611f452b276928a1fb852928ad2d24a587ea4b149fb29c8ce527ac7822db49db1fc8529270d83a08197850b5c2960b544b312ca1dd26fc9f675f495701080260e2839224881963318519246ce96620488770d9cd615b99e1216c65272c48571ab89e9210c3fa582a4322d48e0694d8e491c2c9327f4467f2d6863d18bcd9a1a2460f0fe83f62da85e300c863d14ad2b21fd928d148c9f608f44375f287ee414a0c10ecc7a608f436f588a5810c8c62e1c242636d8865a74341d314a85220ec9f0d067c0324e541730dc8172067843680092f1067c36e0aa82624b59fb20c84173098884221681720dc8f264b591ba28a41730dc836e09892d60aaa32e0db885a09888424b581d24b9871a4b2824e1c5867e29d8f260aa92ba05c8da6067897e4b8419f29188da42e90aa33ba0628f241734ae92ce241a00a86583fa410819e4a7860e05c85e2276467f26292dd074c67e221836e098884221692d63c982aa2cb8ada29e871a46e91c24b692e64b2885209389be42e90c6433a3ca7cfa32e42a90a63f381aa81d92e2074885641087b69968cc28658cb22a688fe373967e7cba06e7e5a4e1215c172246a20919fe07e4b7885a2108f260db82624b58e6a8038da67d587829a090421c688862b692ca093929e270839e19f48430dc8842215885a)) (q (ReplayFast.packedGroup 6 0x159831e1b98cc677880da2e6851214081820db8ff24398caa4ac850230d8be22f9828218c96de2c98d2d060c5660c786e63319de20368b9a13a85121548c1e2f88c1630d9112445900a3f8a2a676e990e0609979307c56625186e64ac88b240c8dc60ff83fa1c594c10a0c94631792b22ca8281273deda09745530c780da2e683a23fc90e67a2831e0e88ff243985661b980da2e6894622c8c362f8903230f88a23318caa33092b204a8dc618c8b2a2c98d2e154974918cc94631792b20a0c3fe0fe828236b40032e691124459e563f883a28a99dba0db98ee64380022fa8f89159c31e0368cc2144812a38b85662ca93ee5a58bb258445670c786321599325211dc0e2ec9971159ccc21b989462738e2e38e8c5e32e8cc64ac84ea22c812a3ac9456159a0560b686fe14d938a4fb46ff29092b21d0874604a81524d64567515812a1c5a4f24fb85661d1853518cc31e1b98cc677880da2e68512140836e3fc90e630d8be62fa8d3a6f5436f0e8a2a664a431f25189ce1b98c5e0368c264ac84ea14285020c7912251d8e3a0b8871e79493210c7c42638e9ee20db8aaa2ab86fa1dfa2925b240db1b992b213a85020c78632036884631786fe4df484737c8c1e19796ea5b99ca67b884222119845307d73a73c973e1089ee261e88470218845036c31e18c92b213a850237c80da307865e7239cf234e9da214f9455307c0da0c7863213a85121409d3a6519ca67138bae01b813676e8fde402825e34e9d35273c8b2416428300c801a2738a7a0a040db0c7863203686e51bfcb2e2ca8aaa2aba2fa1dfa2925ca40db3178cba33092b225188b204a8a1603683fe0fd8b6a30786fa1bfa4fa38b8e164e29019285ca1628b9ee1036c0da0378cc24ac894622c812a364903293e83f22738e2e385a6d6406d3ee5d14d9303180d233084ea144850231f812a3648d3a358a44a4fb9cf6769998e724861e8ab463325188b2302903233092b20fe8e3618c87c1159c7c2159830a200877d39edce21979ca133cccc225188b238d8e790c7c4ea1448502356831e64b904a63c431f33092b213a850231f812a33c9bd270e8d3a73d813673b85622fc8c5a51f8b3e4068ede0c74cf313a8cf2412c40a41292b25154cf332e8cc24ac84ea25188b204a9bbe34e8d6204d9c16707853e316825e2cf901a4178ede41b8be233c4eaf3d08ead412c5321528d3a7224eaf3308ead1b9ccc21b98f4219d8eaf99d87c139bce6e1049a7e1969ca539bdbca1969a4527ed1224fb48db23698b66b38bb269648db196994e39b9d3d1b9d3862518cc227ea4fa36486763698cc64ac84ea142850231f8df204a87c20c2877e1f3880238b86e643096924d346e737c894604a878234a81723b58c8a72b95b256d953e0938e523ab9172460904a8098bfa1b988d927ec6762cb93863178cba3318caa25188b204a8dc640c93960aa928a27e91194e5d2b23308676251871e2cb82c294088021f047f74ac8cea330812a1fd938f4e394451fdccc204a92b22cf87f68d8538f5108f2a512538b3d089dd4e1cdf2140850a1bc938619d8db329e8cc21f0894622c8fca41692b21e08db25a4a00a3c98d2948ec5ea48e538733092d21f04db332e90323d78da11bccdb2188c62269d865e6a146231969c5108bc6f2365822e18883414e0c6ee183537f38e9ee14dbca7a0bb536718e9f194d6e3ca6a64a8b37c89464d68a894d7db46742865e72c535b59d865e5d353571ce87c14d3e5d26a2532733087c14c0c12e74c52b34c08675175d2b2175532302182e20454e7b4168c4640c8da239e87c14c1c6fa1c74e0f3839b5e4c19d494c7ca6229e827d4c3c12a4dd530b9be87e54c0ccc204a93021f9530719c9a9d4c0e6fa1f052f70d694394b4c94604a94c60d852c76c09a1a1989aed4b0d7aa5ef52bf0aa87e54acc6fa174507770a9b061979bed328cca241d52a731a8cd937cc12a2518df25464ae32b89f25166deaa16690ae3a39fd937cc94637c92a605c93bd37cc32637c52ab23ca06a31f88ed37cc94637c52a72519425318cc624c44bf791082ed1e5cbf61e552a34f7955a1e695b14a1d2864f852972e89ec51dddbc61dd88028a2528f3f5833d226c89a4a24d8305c8d82148528b40d8e154a1c17256c4bb743081722ed95b11e5d3c61e593e11abc6ae1a19ef149bc9f65c7526765398b6198999d498da8a72c86627424483120990537ac48237a419b1208199184c4821845043120a2292a0c4822a042ff0bf90412dbc4822db525f8689041255c956410507f41f9041349cd26410470b1c2904111dc48211d525b120a0ad2edc4822ed52577da9041494c482805455b1208559411c4824114c971208c95493c4825b652471209911490c4828e242530949041269c482269492b120892948cc4829314eeb1208ee91d2c4821d248ff23f90412accab2410522f8509041416d05a41052238549041486c4827d852138889041483e1e6410520b8709041480c48270f51ff) (ReplayFast.packedGroup 6 0x544411b264811a53692ca06f898e54393be3d6950a81d90ae427a66e88186d1046c11a3c992ca11a93be05c836a3b6932e3d28f562a183ed11ad2ca50983564ef43ef4ef9e8e08f411b4ef8eda26089920468aa64ef92ca80883ed046d512263950e4ef92ca542846a8088af6046951511ad50a54493be4b2898e543816a2bb8df24cb80ee2958356176908e509951621389a22bd9de67978ea25de9762501846a7a3822a33084462ea884511acdf25d8898e2c8a12a202952211a97662408ee62b285ba39a8e965474adf3b693bd2b0d6fe35f4abf10a96752abc14e4864a3b3448d063e44a170568c6614649df263894d274d24e52b49cf2bfa3b5144cb8214444870e384850a2cf2a0a2455f025855d272e27214649a71e78f3d21accca21a460f367860d23fc07e92646f732a88fd11cc472147462f1bd862d246c3963658b85225ce5e3ce8f165cd8fca8318e023928d323b2873a25186ea2af871d1a0cb161a0488705389a5212c41a776484704a922d157c64a157483716d93a51d0e47e82fa0da18646db214874208382021b690b51ded0c61dea4211fdc98e04a8dd61ee876e3b2894e35a89211ded0c642990ba42a88522b790b607ca0751dbca6a04a8e7e3b2a00a3988fe91d4cfa23b4474325481fa17641d340c844607447332a887791bfca5a2bd898e04a8d622648d7a1b0851a48ba0325bc463356e86324f946e75cb93a91b7c27a1b1469f1ea879e54743b319283b118cc3b25484487961848518acdb64ff460f1d9900517ec7fe2c74567159964a59a84be595456715984ae13296d5159d70a12d96c1154cbbe154891a62345533a48e9a62145374f487a656345334f387a655e452b4f383b255e45133e78629142c51214a850a5ee452b12d84be5f0451360b97ce12b985d142c4ca60745034ee914d13ac1724de448704f80d201443fb2298c390fcd91a12499990ebe6366a6411328e81110c7c30a1ef43133738dc23b08eba3ad86be11c8e3657f960225188b235f8c6e5bf83110a0c86e52e422b1e195061e493bd089d53e05c93c107bd2ea036c17249a408702c8071003cf5e0bf877d000c0020eb8946036a28a08a803e00c800e22c8cba0218cc24e28d9640c8f123568caa4ac84ea142850204a860e3c294764a28e2e304889607b82262cf87f6221831e676422704a82828cc400f0038cc200083ae2518ec61f0400f3308caa00083ae365894622c8cba021938a0038f122988c5e4ac869e08989d22b0930d0ebcd5a251932635888b24b4905a0dbc7160a7431f1069af50b9db822119d950a7d142392428314d8dd9021ccc24d58001003c7523a0400302180024ac84ea142800e0a78b2e2ca8aaa2aba2fa1dfa292597400f0a0808600086e613a850a144894622c89aa0038dbe57095f240c820e3058c0a59c86568ab42db4b992da21492dd0a7c0861b992b2251931e7b8428302180024ac850a140964a59382826d18e427b84283021828230580021428502593964a1b992b22519ee2285a31228c82e621294c10a0c502000850a13a9b0a02186e632e8cc24ac9b3e593964a25188b204a9ee20b993064e28c726cb408702180021b98cc213a850a14485021f0872233c9b366be98ce6c585320849102402902617e91220b892d1060cf62949408702180db1c5812a3bb9325021c9461b98c26036931e02140db251850214286e60378e3a03640df44882e21c740db31786e632e8cc633092b225188b204a8e2e0368b2a2778eae20987461d0a5b23ac886e2b2969e31940db1b98e2e3178cc6330812a3ac8cc21f0894622c905a00086e6142812a1c793ee3c282da7fe967a1bf408725188b24168c265b440031b992b21428512140894622c80da309818202180de4488282000871e36c82e64a78fca20d86de0a7400304a871600082c20d840031b9850a0368c26140808603791222e68cba33184ea144831e2f8927230d91160008fe28fa939a272a2a626895be339431f14280da309850202180de04a8182330851225188b237c903278c89fa35890762eca3d9037d2b20c783ae1b9831e0b982da02181820368512140894622c80d2037835e0db87020fca03636890310dbd2b2140894622c83fa8ca8cf63f38be220d852a4a7927210998210c7c6e6251876e2519306021818203692b213a850237ca3120ff8be249c98120c7983619798190c7c12a4ac842699840871b980860b895d21b982e202180da13a851237c8282109831e1978d3a0db8bea2ec994a6408c5a1219e9a228a09e625436f6fa9bb60db98e50c7c0da0a086e60608cba33184ea1448d3a0c79bc263d9c260dbc136273a48d0c7c4262e6831e0e8a2a665f99164e688a2121431f2faa3950a0c1820368b9a13a85121408df20a0836e1979c4264d9d020c79bd90dbcb9a6f29caa6479c2e0c7c4123e98fde8a9428306080da30986e632e8cc6330850a140894622c8df204a8d3640f935e322905a1cc8e4a8fa8a725758e79060ce2e))) (q (q (ReplayFast.packedGroup 6 0x1aa871a41046ab12a858615e896e11186aa35e8b051aac9de27d871a04687a21aa44ab161839a25b84aa3578bc210144ab1678592161857a25b844614b871a29e8e3204690e244191622a0910a48c89a66a6898e3d69d1e260878617f890e4fc84aa36e9d8517fd95e32185fd1e1cb1656e959e511989a06e828d1dbcd7a808457b0e6896e3d38b522d68b623fa8b5641544ab12a93f10d3d2fe0d38cfe2ed415711e81560d39a99132c57a046449729c84950e6c7861c68399125ce4a8fc8f9d0e6c7e625b87862a3898e111839a4a794861db949605b8c861c68d6a263995e274899218a985d0e6c7862728d6a1c6896e2a3839a1118496132a3ba1608a9a2b8c9920494a9b3d6898e1a08e9e3138e3618a8a0215493e1132c98e25b84462748d76264862a4eb985a1608681125c44612584ca264862a049980e1608d765fd841261d49cb1e1896e11189ca2638f5a2a389922a690e2490917e47e871a18a86b235a85524bb958e05ba76a5da4a9b111896e2a689922a3898e27a8ae213484a21c6862a04997ce4a997b52b8c71a264862a049975527ac98e27a4a9b1c68a9a264862a04997c12a6c98e438924245f8f7647e809e264862a5e798565d886b2280898e61989b64fc4a8f3d68d6a8f0476f3d691ee2a39496375876d2a3c7aa4de49cb30f878725b844604683c21c78a9e0e789ce2a689a61e18a8e2538d6a6a689ca10149cf046896e111898e3d6894e2b8926a4f4816e63189a627387852b8c79e24398c52a7c7c63d68446263894e25b929e4de83565058d6a4bf858a1014a9b27d8d7a6de4a03243862a5d843eb2a7a6ed040c1020fa84d213298c90fac3ea6d849eb2538445272c58a847496f19d84461ef831e251886f8eca6fa1c748276e69b0610797d9204dd461989ad9036c0da4bc436f22c90360db44eb13a9491193cf2691c8d1e10185867ba8b1e19346834ab842a10497e9193c79627d457b1e8a4ed0a0c28215e9632199965115ec65219396290e9c3a64de45131ac8a990b6c12a2bf87dd0a0d6e2595865a58d41b715e8f4626481b64d9896e1c741b706d857a3cd8f465038826095c71614041b70a0857a3cd8512095898e2608f463808a6a04aa56607981b6264a0fa0b699f90a0c57a22c82821a046a71cc8b3915ec57a2b986a515ecdd61a945133d18e0229a812a2048e769908d0e340851215e825629a88b204688961e992ed204c57a29a881222c811a2258c91204c81221ba17e48d486f3a19f81204c57a0958a6a225878f4b5879a4bb45131448b3a2a9a3a23e78f7282d457b49a82572648f4621b896e095a4cd0b5c78e1e993c5095c98e26486820958e8621ba56625ba7523808f4629aa0fa2608ede1c4862a049857a31889ca27a8c22204a2da0b58c19272cbfe4f4457b04a8b3261a98563cb91ae3f989ca5d88a0215e933d280c16a27ad3d61b993da25493cd272c64a25388fe5f0850e1ac855121bc2563a1886e1a9cf4629a86a69afa3a51a9cd0e34089ca350898e04a86a682d49cb3408d0e2638f463808a6a04a8d3234fa282336a0b62558dca40c486f7ea8d3a3cd898206d9faa33781e63d1940e1f3811a0958e86380899229a898e1a0a0fa04a8ede21b89ca2848a0227a809e9c64a032809a126279a16244853527ac12a2cc8f2e46b9e2627a87a66699a0262699fa093912927ad3d64f493da16693cd272c2563a1886e3cd898206d9faa34081e60468f4650388b226486822638a6a04aa53218689ca05881461d59db63f2a5924be8da614c85363a587a684193d921bc12a21ba532146486f22c812a94c8fc646ca45e82d425729a886e09588b22258079095c86e3d187f61c68256511486f264868226389823d18a6a25b886e1fd803521bc8b20469faa225824a33795aa567957a817958d1a9c6b23e78042009839238746832638f463808af63bf9e9653788b221b429b36e8ae10a4c0be01440db0a680da0a4429b4a4a3760a4c12a0a38ede27a92790a3cb823c9a2064b9899a0a692ee26392de2c6898226492e24b682da23c859a2928ee233b92ba1a0828e0a4929249a8bba42a86a681d92d606aa0812eecaea9d64683292899a2ba9fc61a090ba9d542930a882924b38716492429b26392de46d91ba04a8b323c991be3a189921db9aea3cc89824b68da64b982da46991aa4b88a4a62fa1022668faa42e90c642a909681d9eaa22b80ae04c8ee233b805a3d981c60a69fc52adc72e2ee4a9b2ad8a9a2f5a53638b8ed130fc71a1f94c37027a569307caba2899a9a1f9833e475a3d604f8ee92c5cb1640793f9304c9f67644be37db81192efc6c668881192eace468ea871d2e0c1ee6a6426f09ba749131d8d61329961040db7e65b84c67554067229a51a01981012c7cf1e85a8f192c5d01e05b927d2b7d99276084c66e7469738ca64d12ac4aa1a5490326081e519fc3be0f0802219f46d324f894d16ed21a007a40111ac01232799390fbcd763568619046cade0468982) (ReplayFast.packedGroup 6 0x1bcceea0bb44834358efa12046af5018ada5a7469f7f7a5b9193cb262df46231bc86224b1841a1934623188842610286ad0b1d8a219c98f5054cf4e1f092d23d389461e08f2605487c219d82aa7ec8d29054cf4204a93de3d38f26054936a0d98b81054c2aa1f09f3e8cb812a08982aa1f0830a2cb93e64f793e225188b237c87824ea83ce464919e45d90fa0a6a3ae4f68da61a7a6361ce874683981524f4a27e3b393ce25f93d5054c2c62c09e422d981524a246bf05c93d9198d91e64d866262946bb65198ae19899890aed4f60ae95591abda4e6f9866270646a704a87be1cf869f6a69ffa1f946931a4869e750865a6b5469f19c865e6a546936e89a361989b55193db9668c86626d446271c68f3517ec1b655645df4c481724d24223883822276d88f654943d713a8bfa05c83d5163c9b64b944bb03588be258889d123c62e83843f34b097aa61286725e643d74f083d64ea43bf17783f213084ba1239d8a7268df21af9db20ef809e1a488110efc4c212e9d8a25183bd0fcc3f266684be65a86be37c89460ef86ba1a49265161e5ea4a7457b1a789a64ef4503053813e11c44ab3738e3638b8dc237588b2111449f944a10d119cfd20ad439b0e68eba3af86b622c8dc23738e36111c1022b0439b04a87c20d3c25a1f942fb040849d0a5d20a33581e9090e06692541ef0e2839214641cf06d81432e0804e05041570138501050c5027cd8b3249a864e4bb83b21c692c9013c1ee7cd8142193926a05c92ee0ec92ca1c6926a07b804e4b981424bc92ee05c864e0ec92ca1c492ce37e899a4928a4e0908296263898226492de4b892da7ac9fc642e414306d81ed013c1ee01381b64bc404f3b781ee2bd926a01392d605581ce37889e2492404f07b804e05082f9013c28e3b7926a05c81ee4b2823e1e9804e4bb41cf0b38f5a07342fb49a81723b7828e4bb83b24b281ee09ac6fe88141cf7cd926a0be924a4bc8e5a2c6864e03687224bb878e2bc971a07392ce7ce919231091763da8eaa263a2064b792e6242a495073d26a2cc864e1c8878e1c4823d050c9462968dee930a73609c8141055c28e3b792ca1e28d29050c99283d834d040c44604081422f3839a1c49105050c1ce0508446040826a472870e09a81ce050858a16184460e684662d5815509ac1ce050858a847826a1199a9909ac716073c26a11981cd0d3cf563b2426b050858a8c58501073c142073834e0d841cf09a8361050cd52040844612a81ce25391ea26381421e19a99073c4aa0738d7a111896e74789f61c5846512ac1ce35e844625b84aa1329d1e26489f5132c98a25344ab049862a61a96fa27789f5073cd7a040896e11184aa07384ca3b286b246244cb11189a61e585fa04644c76a689ce1f943bb0259259040c4c60408f4218941031ab83ba1a981010eec4c61c583ba25b858e1118b0627d84c615e81ce347a4b21c684c9189c716073458f1898102051858e13184463ba86ae0e681ce2d59146838880d1abc716131462704081464948445131c7e60eec9ea040434f9d481cd040cd7a25b8e32160858616384460d3898e131890e25b83ba1ab87aa1e4879e0468d6a0738586163896e04095ba55886261dc46af65a98c665498ea6588d6a35d8ee63a7841252644c70d3898e25b844649a93d205b8e32163858604083ba4f9410325b844635a83e60408ee61318add1aac90e49a816e4f4434f35a834d12ac4aa11146831c387e5193c28e4bc45ff104929d12ac81a92c857a1e5434f25b84461f983e61019a9a161858a7c5834d119c1b607343bb35a896e111864e0f941cf12a846607387862a9876d073c4662648d7a0738446438839a2f08ae22f58bce26384aa253857a2d8896e14b871e1ab83ba29a8e4a28f8a0e1e58a02638868249a93d24f8816e17f4683160859264241cf35a84662b88466263844612a894e25b84061618102162839a2d581ce00794b611e41cf12a858616294ce160858e119898e111894e15e839a2d8896e0738796638899228044671a087e5073c30a20281ce11990611a0c9d212a8b2e15e839a2d68b5225b84460aa8bb62a384ea1c6811a0e796566de8d6635c8e2638b8e426daa30e2f7868222e86a92a3c57a11189a62a0c71a04649d31f9844612a89cf0aa89cb29e871a471910a0bb47870aa833e1679f01072c306072833d1aac2e20678be11a9c9ca0e644ab6a6898235e8d7635a898e12a857a0e68b5225b844614b86a627390e247186aa046867e44283be269801a0078402077908a5c589a62748a821e1841e5e7866260f47872539d7e1e19d712a0c94e7029bfe1e1ce8e1e149d375e98661079c05273cb5a2f78992263a20681e88762ef802218f86ab1c685011a9c39a2d88b562d484462f58f9e046871e273839e2a744ab35a84aa1c786aa3d6a206263839a3778c4a161896e26486a683784051a9c58612a871e1aa8f5a29a868625b86a620b46ab0d884ab0e686aa12a89cb1118cb625346ab12a8446)) (q (ReplayFast.packedGroup 6 0x636822e18ba68e631867262a422f2639586046812a4b9816e32041a304a855e051898e0684153037812a2778619037cf5a29a916a4588e4a28f8e0a272871d036c7a256a40d704a8afe1d440870ef846901ccd6a003cf3a3b2400319d800208b800d002c7167b54003003800229e8946218a66604a85f60bb40030038e361c58a7a0548df2251812a09680de03580da08c87b6000963e21088da6c183d66a6400308c80d604a80026a68152251878299d8d29000c2e209682321ed800e1c58e3603780d603680020b3815204a82c600298de5f688266a6820a421400b002977a66393ea63e400b0218bb20a79c225ff800a082842a01c40877079d9e61f820a10380850a7cbb20a742c70038e361c58a7a0548946210a31e3539362589429f0b197fd08cc00e1c58e3609680de03580da25188b20a7823220a42c708284490a7c00e38d871629e8152251812a0a787d2503876d0a7c2e60f49731036c0020548df225187820e69256040851e35fa19a16c930234a98e26ae40d7037825a000800e38d894622c81520359256040851e35f845a3458f921f040d704a9a9a035815229e89461c58b2e21082aa037825a000800e37c812a1f0872299d80da4fb90c22cf817208983d656c95b63948a7e5669ffa1cf829e0b8897a322816a62898ba19698e50a7c2ee25f89d641a80f25d697ee5fd98725f740d7096800e1c5894622c87b65cd867620a82aa94a834219d82aa2cb800e3888a7a2ae830629080d6088c64e07840df19d825a13f800e38d8e221c58a7a054894604a87822cb82aa08887b699da6fa8f28842037969234a91de27e40df04a80dd088c25a13f80020a7800e38d815235f82aa1c5800e29e894622c87c23748eb63738dc228e96fe20a9f02351834a7808aba08882ed0a7c00e25188b208cd7361f040df13a8b2e25188b237c9122037808208c9ef239ba63659283062cd8051096c00e1f28ebe0be825a1a98471096c00e1f28ebe25188b209682e219d831e98d84aa08c425b096800e1f28eb63b08a7a04a9a9a2cb82aa77086f1096c7ca0be800e04a8c1e3af8ea60cb84ce12d8311003c6760a7830e09685ee1f280021f081521c58a7a25188b237c812a0c2a6760b18692383a00a31293ee43080da3d78172089a0e656c95b60038b863a2880a1bd8b3e29f95990b1c15217b87c299d80da0aa8b2e0a7825a1c58a7a251a6fa8f282c62a28c0238a84ba2ea42c72cb85ee0548a7a251871621087c299d829e1f2800204a93ee31382e20fa429f17b87c20548716251812a0a78e0203684f24fb90c20b1897e6a683720c2822621b95b256d959a1908e5229f42c717b81521c589460a78e0204a84f243093ee096830e38180da1f2800237c906a03c84de1a483f28ce862213f81026a683720f595b24b18e8e0b1831669544df04a9a9a05482e213c8716251829e3808a7a17b825a0368a2e1f280021f0812a0c2886e21084dd13cca7a054871617b825a0c389460a78a2e1f08df204a8e0e0b89a9a0c2886e210866213a44df4fb89fa04083eb430906a05c83d603c88ea56c425b096830f17b87c21ce9ffa19d425b17b87ca13c89464578a7a22c8fca096830e48583ea036430f096894622c8a7a3f285ee1f284f23ff915e1f0830e2b6897a03683ea02782e21ab96ae0a1835e07881de202a1c90fac15237c926608492610c3c15217b87ca13c98fe251825a22c8a7a3f2915e37c830e499926208480d90c3c7ca13c8002251915e02782e295f80da054812a265a1f60d7425b25188b229e8fca054a00a17b87ca13784f23ff915e00087c21c5812a4fb90c20968aa22a9a0e61df830e0a78d7e16f83ea2c38c8a3f082e21dc8a5d0fac1521f284f20008d7e04a90c24fb89463ff87c237c8ada25e898a72b80da41a824e03c83ea303880a6a643eb04a93ee2518b56342a4420f28b3e022923a5e5430f25188b22f08b8635083e9096c5ee25188b229e8fca04a90c2054a00a1f284f200087c237c8a4672b824e0968bc295b8c4e3d7906a8398b861bd830e32288ee540430f23e9281096c94629185ee22c8a7a3f2812a4fb815280287ca13784f23ff915e00087c21c5829e35f825a910809e5ab82e22d5830e1008a5e1ae8c8a25e81ea0368c0e1df85c60d746bb04a8772430425b05485ee1f284f21c589460a78a2e2888df222c8a7a3f2812a4308a4672b824e4fb8ffe45787c283887fa0968c8a1ae877305a80d91aee3d21ae841a628425b251808a0f28b5600084f20548d7e04a897a0968c0d1d1c76e04b467f4f993c21fc9369198c15237c88269db865e5f945ef1d1812a6a6812a13a8df20e781521ef8e6a803894622c8a7a22587160be80da25386aa17b98c219f9232198474725188b229e8896054a00a1c580021ed8a9619d82aa1d1877220a833e040894622c815216b85c635f916638aa39a12e8a411dcc15219d80021d19f011dbd8e205c822656d87da55647472a989fd1bfc48a60340d3034a435) (ReplayFast.packedGroup 6 0x1f86861bb84b101fc00275591be74583860878f663eb81c60c980ea3639e3101bc002018806e617807e0399cc20b991b1039cd76000806e617806201f995e0169d721079bfe16594d29cc85060c79c622d49d56745876a1ca83823168136910856a4ad844e47d9aae03980ff734901101fc00201f8076730407f000842e1059d726ff81da7ab406f00080620e280be022811e01b813e08b8076730807e034c8e275c407f000808a90782a602f811e29d970a5c3841a6ff8506916a1ca0b2888a8b240770be84f501bc0026578062022a41e02f811e29d970a5c388e22309d7201b9cc246c841a6ff82ca991406f00080625c2970e0be84d6718813601b85969cc817a8c7406f00080620be84d671880be022811e2339d662289bfe51fa766981901276193726ab40630009b6e018806e01d985e02f807e0f8861901fc0025c2970e78a9d72104839901dc00210a842210381f101bc00201b861a1469cc207b80625c2970e06680766ff80d201f822e6178216013407f2d3895e034a1ca06983367bc893a9ba4077000819a01d806e186806203f985e01fa45103fc00201b861a7309b6e92f9ed203f407f000806e01d819a01881ee730861a01f9d56140851a5c2970e96b895e0cd893a86c407f00087ce01f985e08ba1ca914419b000807601b861a1469cc207b806214b85a616b84526ff9d5601f985e08ba1ca7928002730819a0f794160d5888d066c5f24a492d640b87d63db83dd01fc21613e4077000806201b861a1469cc201d85a66ff91e6617821618040770009b6e018861a0fa9d6601f85021469cc25c2970e11b90d2325a4360c29f3e88b90ea49692466ff82d2617821603e406f000806201d985e0fc83be657840601b830e0828002473995e35e8daa7628902263828e066890e489406f0008bf22f9806d0c3c0020c3800201d985e49c9b6d0cdc14e0cd875a1c143bf00083f201d985e0189b6e0fe80fe1368fde7188fa66ff8b460008d7a0ef43fb0008d7a36a898e260918d0fcc0026db852e01d985e01885966ff968e3fe8fe2162840603f83ea400906e4399c623168bf21679d560fc9d8a45e830d0fcc0027598d7275c8b9a0fe43eb24d809a49640770009b6e018a6066ab80760be83ea22888e275c8b9a2f9a1d90fac00202f90be0f8c4061628d7a3e083bf2608da907cdcc201bdd727819bfd018c002680806207c985e6db806e0ef80020189cc268081f2617806e146812a75988e675c8e3603743bf0009cc2080842215580fe3f8902a17c40ff000949e0e880fe75c41f30009b6e0189cc20ef80c66ff840a02a900e3fe8fe201b8082146814607c43bf000806e020806214681466809cc215581ee6db805278a9d72109a5c275991e23fb83a107ccb6e00083a29709d65018c00201b9a026db970a5c3806261782fa1369c627bf90123db81f20e6d07a6ff41f3000970a5c3a2f610483e275c4063000806e6809b6e0be80021369c627bf90123f9949e75c80620e880ff8b39d65018c0021369c627bf90123f9949e75c806207c83aa2eb80fd07cc0021039bfe5c2970e25d86ee745865e03fce36761406f0009a021868d7600084061869b6e5c2970e75c806e10a841261781f26ff406f00080fe7599d722f99b6e2e6995e01b985e229a55e3e390e630e406f0008406186970a5c3806e07cc5825888d7a36a89922608a1e0ba812501bc0026db9d72657806e1869bfe8bd8ffa3f882fa7cc40ff0009d726579b6e03f985e02388ce8f99bfe07d85fd03fc0026db861a03f8f863f882fa52740ff0009b6e10a995e50482ce07c80ae01b80fe22886290cbc8a2275431f1a1938103ec41602c854a03e4313000842e1089d724559b6d0c3cd7675c42e7000841610b9bfe9719d710b5c002186898e35589f65d741530549e8d05dcbea05d8c390b1c3ae1f940df0b1800203742c70be80020b1851a04a8bde051856659b81ee3ba894e478892a2ef893a0b984324e2860e2b287620b5871212042c735d80024558c4e1468146494850a0b183071c586290b1c002455851a05182c62ef91e2312894e311874a159966e0b5876288b42e71ba87560b5c6462dc84790b1c00202491562db429f0a79c9a13499190a7c4a212999990a4d0aa2ee42773f5a3c9096c2762b6828508cdeda110422f020813e0a441a398fa1fe98d40030008839054c2d632393e104ac9360269159037c2fa18640db7cd82fa0378f5a046898e29a812a03689b205489de186861231aa4fa33698da8a08dba068862e2698b1632041a3037812a277861a263815231a8cda04680da18489b293e98da36e8bca2698b16149415303689b2037898e04aa64e1468882184a4fa06840db037898e22c812a054861211d80da2f28b8631aa64e264843d036c98e05486120378f5a04a80da99381a2881a4f9068c1a2263982a4808f5a29a812a2ef8d5a9a441a326391fd036c98e05486120378f5a0468a6a04a8c6a3368bc68a0982a382958603681a2)))) (q (q (q (ReplayFast.packedGroup 6 0x97e90b1c002692429f00099210a3c002607428700099fd09ec00271742630009c6d094c002677422f0009969087c00275f42130009c0907ec00261a41f30009a09076c00273341c72169a89069c4b6005419b06686fe60b419b12984be600418712f8de505ec0020a79d1d05dd9ea12999d1055d57605c93cd04cc17256640b732f800214682fa02d411f000851a24fa64d03ac0fe6a640b7000811e335a04a03a80b6101818e062898e2ef839604c414b000814a0989aa1047ce2e047414b0529a2a1949b4d052c6666a4411f26380023358e5603a8406063818a04781336a68fd60d0411f000a3c222c40eb7cd897a0008cd61468d520008cd60478e5614680ea16782c503ac002047825203a883204c813b53d81724ea4133000811e09480ea20a8832335840624d80b6063851a2418e8604e814a15b856204c89f626286fa05581766689452673417700089f647783065fd94525e3415715d91de0c197b104cc0021018176055813212199c1055dac60554177708848668541570008ba6967912e3f983aa1baa591052c00224d8cd62418e860529d9a6ea9dae7639ade3669295052c9360638cd62418e862628d760529b8a6e49b9e4a58c56449912e4029e2694697d29e096ba66f913a6bf414b00089f63a1814a0559ad1052e59e44b8fe641c9aca6af949e0e897a610496ba694413b00080b633589063a18ef204e9a6e6c79c9641c8ff23de8b4104ec0023bc8cd6101893602d818e14689063a1813a2628d760529b166c49b1a2e38c52326912e789a51a5eda7825ae8575052ce860529a6a055c6661ee80d1052cba63148c9a514912e6999a623f983a252784125e496ba690413b6c89a727209c9a41c8ba2314875d04cdbaa6c185626c8411f047813104dd42e1e2936904ccf526a6411f00080ea335851a0008f522c28cd61f787e61c58e2e20aa04a1e140eb37f8e2e45b40e70008e6a0c2877502dc002335840602d80ea00088b241f818e0a18dd20398f0503ac00203a80b63358406063851a30f82da1ad8dfe812811e09e89369d1411f1c39f021e1882903fce7248a40eb7cd9a99039ce662aa82867b28a6621a82ae2268fa1019c41e01940b77cd80b5034d3be05c951902dc0b66a6800200c8cd610182b625ea1e102dccd602d40cb0008e3638f8ec902dc0021469a9a0ad859e87240ab000807e253975d01fc002331893e5d7407700089f635b89c6004406f352800201b8d0e34781b627d801201d8d4226f4077000842e106986a5909c0901bc00234781b627d8d4a0048076682806e0008d1e151853a7029c6e2fb97228c4407700081b60048d1a34789f650281e601d9c0a61a807e3c3881e20d8ef20858cce4a6407f0008d1e27d9d5e150a66101dc00202fa5ae3e091b101bc2064a6406b000a3c66de406300089f69798011017c0028909cbe1029b69016c002032400f000800d005c05a00581cd016cb82005c0020059d820168d4a36a405b000805a7308062000805a7308016760806a259805d01ac00201a808201681ee0059d8201b9a0202f822e87fa5ae8ba830226185c67c0a09d01bc0020168206730406b000805a7308016760995e46c81fa5359a01018c216617405f0819a01016c0020058d527604017000805e617805a73080160df405f000806e6ff806a02f805a730805e718853e31691b2018808a005a78278a88a22339d727598b9605d884a24183b901bc002016805e46c970a5c3907901ac002016805e46c970a5c3839a0009a027309c6214f8c5a0058cde0f48bf2174806e7a6405f000805a730806201a84e2657807668081fa0174077000808a9559d869e0a41e23788ce0b89d666ab89e6084858d01bcb764a6406b000805a730805e084820665791e6680405f005929d016c002016985e000801601882fa13d995e082929d016c00200580620228076657805a68081f64a7405b9e0937a4a785860dc8986524401700080160be806e68080621359c6215b807665781f64ae805a02d9bfe164804e2e79d55016c002005806e680806201d995e07d82fa1359c6215b9efe4058fb204c81c60c981ce6a64017000806e68080627308016016985e02b820210b831246f9d7213892122f0a44271886866ab838204e9efe745805e03f405b0008062730805a06181266ff841a034405b018801628480020ba806200580968b59cc201b8cde5c2970e0169d721069bfe0319646175a459016c0020188016025970a5c38149005c002018805a617808a01b9a02730995e07e807e03983c6910864a1a19aae7458316087838601a81fa46f81327a98f9a3ee801696580aa0b38115039c002018806e6809cc265781fa016985e01f8b522f09d72791837a6ff407f000a766657917e47190e244288d64b9854e1aa405b000806e6809cc265781fa46c855601880ae10b84160169d726ff8bc23028f96910807e3dd83c2006a3661c3815501fc0026ab806e680995e04c80620e28cde4ae84521168b86) (ReplayFast.packedGroup 6 0x11d891a015c39606940072e69e8a44491164028fe209780067cc40532e684ee08ba48e2ec8ff208490e616a9e8a0ef403f08783a22e68102076838635f85aa16d821207581f1002c00a0408086014807635f88b23458d0a133809e12a809601b811a3ff83ca2e280ce0158086040800a01d8d7e345805222c8d0a133809e13c84aa02583ca2d68ffe2e280ce05480d61c88a1a14b811a0c282a600f8a0e4dd81de1c7403f0218102002807635f8d1601488b234284ce02784f212a80960f28b5a3ff8b8a03381520358a1a00f8e0a1ff832100fc52e0408086002805201d8d7e22c8d1634284ce02784f212a80960f28b8a3ff80ce05487220a9830a2d680d6348811a1c7803e20281df077a2ed0a9dcfe71182a6742430b7249d9e76a82a743f8e9a8da41df106842e70a97fe19b82e2696403f1c7815200f803204085ca9be81dd035c5be15286ee1788401033c4aa14b85260c2831e004801616586060f78c56033821241e85c207e81f210b820240e40cf2fa841a1a7409f11484e216a85b60548526004860608b821218581f101dc09e014800a021810222c8c4695c8ffe7ab84fa485845a11484ce054852601d83de0c58e36163860d027c00a021810222c8a620278c4a31184fa3ff921611689e63718b85027c8b2298805200280860408d7e05f8d22111874e79083b62f689e663f92760b8a57e26540532638a6a0148af62648969014c98e2c8800a021810201b88b2014a5720228d7e3458d0a26484ce8988126282a7821c584aa4bf845216c812e05484b60e940532638a6a2c8800a021810222c89920338c3609f969e5ab809e065805212a82a6116845226080d6290833a30189ad033ca6a002808604080ce03584f213ea0e249d420f03c8551035c00a02188b2116845213890363128339033c99229a800a021810204688b2033845a1148456138833a3128c460358b8605489aa073851e08385ae071d566071433b04088b235f8d1616d81ce133815214740cf13c84fa392400b0218cc20db88b2416800a29a8d5a392a4fa2da8cba94d810226087262648b22909801a007889e2908a3234e85d2173833a033436f8818009083cb22147898203341c718a824a0c441071758b39002c086330806e046800a149805743087a656c81720d6938d002c00a01540fb113871d015c12201b8141002c086041a426027808a008810204680fa0028216015400b6a281c619b800a74240fb5eb85c619b800a623405729e82ce0218cc222c905a32e87260418152909809e02280560088ffe32a811a3568d3a1c5836e94da28a12085d6110921e2daa30e7f5923e14c988a03e9c1e2299c11041e4260228ffe1438102004822e07e820e1f982ce35681fa181859210b8105021d1060368102121857a149904202145c761397ae19481f9071c1c6004439719a86666b841a76eb83a219b9a3d01bc3960699faa34e806d0e5c8b20e58896054a56606d9a99069c1b6069a5666a641a722c83962258f420698b2a040884218e81b6054a4aa14983d608441a706d8716069439706d8a7a3d0a4ce0d8400f330973600342b352e8d0e3408f9d012d8427499d2a6509be274b891201240b30ac82a618f40674f48172562404b02c8065009ce5e0e58026012838a22c871a37589421b741a74d98361058c16211c417702a8175061cdea85685c6253417705d818606983a1061c18690a4177004818673f407305d8251000c00201c46130008695021c00202145130008511183c002304460700089bd180c0028f041ef00081ed0a0c0020a045ff0008e19159c0021594297000829517dc0022ef43ef00083ed154c00215445f30008a1517bc0021d0450b0008509074c00207445d70008731171c0027fa459f000926d165c0023bc4593000946d162c00248845870008d81160c002384457700089550f9c0020f9456f000883d15ac00236245630008921157c00223445570008b05153c0022db40130008011152c00249745470008cad150c002349453f0008709148c002148453b0008cb1149c00227d40470008045147c00228d451b0008605141c0021b34503000940113fc0022a444fb000921113cc00248344df0009bc5134c0025d744cf000905512ec00264c44b70008b9112cc00283f44ab00091b1129c00233f44a30009ae9121c0024624483000869911dc0029644473000861911bc0027d5446b000a445113c0028f8444b0009b31110c002454443f000914910cc00259b441f0009f99105c00299344130009f51103c0027d344070009fed0fec0026bc43f300096850fac0026fe43e300099550f7c00275b43d30009cb90f1c0023b243c30009cc50efc00276343bb0009a250eac00259543a30009b790e6c002101438700085190e0c00262a437f00096350dec0026a943430009a790cdc0025b0431f00097250c5c0026ad4313000979d0c3c002576430b000971d0c1c00261643030009cbd0bac0026f342e70009b290b6c0025d842d3)) (q (ReplayFast.packedGroup 6 0x5e2400f0128cc2044813a00a87ba01b814204980f23d383c63748dc2001811a27596ae0a580ca1c5868a0fd85fe8ef97c60039a9904ecf4e33083c637487ba6a3819e44d8f4e33087ba001811a10f8a7a3d383c61298e221c582de7b582826a68b36088833d044c7ba01b81423d38139012c7ba3d38cc20f18dce99983ca21880ca0128ffe044404b29e8f4e33083c699987ba2188dce0f280221c59ed6032843e14480067b8802a0b3806e0508dd204688b2129812678d829603c899614e85c635f852608784de1d1882a61b980a2ad804907cc1f2264813b04e9a9907cc14246e8c7504ec13a1c5812104ec0fe25f81f2096800604e81be31d822e33b82261fb802a29f857e39390221018f7e86b8065096cc4e29c8dd61808afa8028ca1003c0660038125092d2860ec80d108bd3e605c95b5087c2fa13541c73c98cc212940f72618125013cf260ec400306d800203685de0dd804d000c02a0558002071872204992a214980da9d48f4217783d603d41fb329894d009d0f6294400f56988521af400306da5627e78f3a39781c61c8802604e8226831800e5cd913e10e80025aa802907cc1324f541df03c8029071e56617ea56605fc1724f140f703d821258881f9055c71201b412f465904e5f28029049d2da4f38126263956a05a81de07195726d6943204b852e055950a093817e4cea01e4bf8532260952687a8381055c17e05541df07781262cc8f2607c950a3d4852907cc12e04981f2077957e55b8f5255e8e521c4953229f948107cc98204941c707781c655e93ce0498b3207c8f260ec950a1c686c907ce20604941c70499b5a50c81c63d5a01d077c1b6049412f04b9f3604941d73d487f6001412f539812e4f381d61459339075cf26072c71a001412f539812e50c812682a93ce049812e50c81ca2a18c1a2cc84e5072d2da071d33a05fc36a4f341571c6933904bdb5a4b6412755d81564e840fb0399e21036c71a01b402b1f1937a4a7836a4c68a6e00a9f2a525402b4de929e00a898e2649482521931a0368f2688192fe260948e06a948a292885281d88f20a440db4de931a0368ede2cc83b21c69465036c1b652640d713a80f235b80760c140cf95580860338e9a0c1841a0b440cf5fe841a61e4087942828d01fc082022847101dc0f235e88a201f80f235e88a22cb841a02183f201d82d1021c8a235e8e4203c8b2e021830e7b88e2639088a22cb80ce4af9e9d033cb2e28ca30e96aa545021c42601da3e602283a901fcb2e0cd828e01dc1263098e261fe911e022806301782ea10983f900fc10200f84520018d620e1403f0018f5a3d381020188076018803e0018f4e0548f5a040806e38b87160b885f68bb882e04b85022d287fa12d40770548e3e011a2ed018c00a00f800635882aa0728a7a0408472018a1fe76d82ed018c1020e184720aa81ca01b80063d381523c98d2a046a6368c5834a0bc85a2018a1b201640634e4947a1cd947100fc006004cf5a1f9400b0018f5a1f980060408cc611c818e0e18f5a00284666a6400b001810233184720638386114871618d853e38b825a17d4007040811a22c800a0018c4a311803e263807601f8386051808600484520549a9a01884e9021c07e0e1898e05d874a149840615e407f2638cc632f807e15e852501dc4723318cbe15e82d500fc006002803e0fb40530c58672183403f0018c46002810204688b2014808600f80621e787a60048891018c526018403f0218c4e9ac8c46312811a22c8b2229a80da2ac807602780d6033853600f9585035c53255c803f093803d033cc4e9ac8a6a036807602788b23128c462ac8b22021811a03395aa1e9803e092a0ce8988c32016403f0ee83420df842210283120b189761c5803d033c24e214837a68b866a38d9ac1027d69e76d4087313a6b2309811a52094861f18a6a0368076523824e801898252240772bd982a356a03213c406316780620c7821238d89761bb841d014c94e0018c4e4f3806e4de805203c8141014c00635688b2002800631180124f88c4e8988e36154403f020a549004c102330858211684cd001c00603681020028176149808615e811a151806e4de839e32f894e1aa969a0504007002810222c803e330905a33180060548452105801229a8e4a014962e7b585d65f540530408d3a113401300f8cc201b801243080060548cc631f811a14d93de4f893e62b480521c593c21b8930a4da405301b801200f8cc24308006054845232e8caa040807603e401300f8cc204680061e98891001c03e0028102027801218185260e8842601482620018d3a0ef409f00f8cba33088b24168a6a392a53604089822c8800a027a75e93e8b6a9b78b2201183a60aa849a4bf8992127409f00281020278ae2011409f073937a0da931900fc00a040811a11c838635f808611585b200f852626389922119db686c804607183a5021c00a04088b20e18d7e3458d0a133857a114815101dc00a04688b234596fe05f827e) (ReplayFast.packedGroup 6 0x2cca20609a8f2618c416704ba4067ef8c7902bc0ae04cc1726a640af02b806e00e944205b816502bc2f602b806e00e835a01387ea07082a20cc8fda468813203695b504cccee9bd404f013812625f8056018804f01381321b581b604cc04e04c816f036803904cc8a29cf800208b404f0138131059c00e1c6824904ccede6a6817201b800e00d83b2046871a00e405756681324bd404f0738ede260898e560803a29b8b3214b816a0d59f2a50e8036256a1ea015826a881804e046405729b9f2a00d898e2609582228959682688520f8831a3d69eb266090c63a5891d00ec03a015817601b405700e806e015898226393324d4933e4d0812e0d1806104bce5203fc0e200d4057015803b05b80fe00e8992000403b04b803903fc12e05b80fe08b412f04b81660038035059c16e04b822605985dd04bc12e26081764d0412f05b812e4cc85de263933e27681cd04bc16e05c812e54f81770da81cd04bc7ee33b8dfa04b8ef505bc36206d8a6a3d68b3a2bf803605b835250a8166512416f0d88a6a06d8f5a2ce8afe00da206260898e4cc93164d4933e4d093461fa82f639488a9059c43600a41637eb803504dc7aa012412b31f8161043c36a05740fb42080160c0849209e40e798d85dd038df360034093024811102dca2690e407b2f3917d00dd3e2224803602d95ba4f889822638f5a5678ed65638992049815e03894fa040800603995aa9da85ee1b69ce500dc06e01893e23c9806e02d807a56e898256780e253e810200180e656a898e563815e05a92aa176823600d40e72638a6a2bda702378899209c94de1b0a4ae06740e3263958e057a40642b909e99b8992881a769032c16a09090b502dd3e206d8891015c1b601b405301b81a6015805102ac21607f99ed003c0b602a8f4e0328d7e03880e60038dd622c8dc237384f2051812a62440b73d380e600380e2375811a37484da13d80b601b962e883847603e9a99039c0aa3d380e2375800601b80e605e855a0f940e747c818615540ab3d380e2375800601b8cc202a80e605d85ba13f40e70be8cc102accc23d3806e88e82fa02a40e33d383c63308cbe2538f4e0f18cc20be8f4e0f18cc201b817613f8c3e00185b901bc13603980e204381c63c98c3e001806e1f9871620a9f0104dcc3e039811a057852604d96661e28f01039c0e2043800e3c9846e58b8c3e33083c622c812a0399a9904ac46e33083c63708dce0038462117a26a13682fe414a1b20448c1635f410f0388c3e22c84a23c98006046815e149879e043841225393aa1aa93da4f481f2179812611a88520be9929043c52630f80e239a8229042c6661949b265ef820266d410731a847e4868cba06040e3038806e1c4810603f8361041c0da038c572038852604695b21e990c1038c0e24e3817243040e30d690c1016c386105812a04380e2001805a40d8fbe0428c4629a8e4a1a3810504accb62538cb9042cc3e001405b001871a1f98416001838604a8cc6833805a1c6852e1c4802a52b810a3569121042c4160e1812a331a0ce52b802a29a898258b810e416864a05784028d9a3722daa00a1f886462648da676f814204297c65ed8ab65ef410b042982660c981a60088fe316872e08c410b109810a0da8c61016c71a1c4802a52b80468d9805904ac41625384ba1e5898e149410f4118575038c3861058b722de8b6607e8ca9037c38611c80de4708509037c472037812a0e140df03780e2012810e05984ca11c416704988a638d856d043c44a12f844a12b9b8502bc35a54f40632648125012c2fa01886d20124063057851a01280620259131018c15e14282160e1804a0878ff60f0812a0f482e6051850a10c8566005894e24a8eea24e88860d0825202b810e018856e011885e2d7410f0128c96087850a10c85660578c0a00a80f228ca366049870222f404b057804a085818a057404b0b6810e059816e00593d224c8d5a3588049068c98a049404b262898e0128125018c28e0188301062c20a0a7410f0a384c20b640eb1ac8855024c5a6020c35e05740770aa81dd00fc71a00f40130048092020825a01d81a20aa91d60408b2e020898e06280ea29e87ae98d81de09d82be2ae8df62cd4077004825a0aa80920208d6207b822286c898e01d80d726290bd01dc2aa00a815e077810e0498d6e01d8205024c01203580924db82aa096cf5a6a640d705780123d69a9a03a82aa088819626280d6049422300b813e07742070c082060a1406322983d1017c05e01883e9087c05a00a41df0ad90cd01ec07a057c1ce2e040ff00081de208806e26480fe3138f4252e8e0229ca6d60ac8dde0578495077c21e264922a077421f2cc80fe077c06e52e8dde4e2419f1538541050c1ce077812504ec38e0e28113448802902cc98e1f9404b1498591003c00e7cd87e5003df361ee806e050802a29e8f4e33083c63708006046843e012811204980f204e800e032871602c828290c819d02cc0b20bb419f17fa3be5ef8652))) (q (q (ReplayFast.packedGroup 6 0x8c0c20aa8115006c01a018802100cc48e2a08e26107402300a801a05080d20298022448806e35e8039008c06e006814202d80d201380a600881020114023029801a034806e057804e02d81420088032014a1ee02a405318485a618740333588129008c03235e95c600886565b3964a10a95cd011cd7a00ccd4e00897422af95e9008c2ca90c401b05680a600680220268611008c1069c88399006c05a03a80a6006805201d8bd221e81720088de237180321d9a28a011937501dc01a029805a17d87561d880ea05781227c09a99014c0ea006805a029892e249853e0578d7a01b81e604684761d587661d89f866a64033066811a37886c5006c01a008803205680ea0298052060803e0d8405303a806e029847e2d58b6621e893614f83ee055401b05680ea01b80a6014801a026808e0fb807611fa44e2d9847235e80a200a40770408091014c0a60418112056805a03a80a60408d7a052847e2d5816e437811a01b80527888475010c042007802e01d8121056c01e041802e03a806e029815a24d853e057839a0fb8d7a053802a0f68cfa03c81f65e1407701d9a99056c02e21e8b527b7810603a806e029812a040815735e802a0f680a30ff8039016c0a2057810604a832e038803635e802a03c805a154414b21e8196184810228a412b029811314f81ed041cbca07140eb7cd80a6263898207380ea04181ee32e8d5a21e801a007809a0238612044851e16981e1041c0ea07389822638d7a040810a006801e026808e078850503ac1ce260898e029810635a8d7a00a80f2042809a184815a03a410b881815503ac39200d8b22006801e02380a21548bd205c89a22bd826600d811a05480ea8218e96171410704a81ce260898e2c880a607b8cba34e887a05c801a007809a02380a22688af607885f21848d62913861e041a0861d6810a9c08119042c10a04d814a0778ee666a41ef11c8386026a1f904ac10207389822638036029884e00a80f23d6816a06f8aea04a909a42890aa424a10a81d88ae02781aa29592fe04e412b23c90b604a891503ad7ce19997a102ac0aa27040a73ff871a1f980a682f8af603a41e71c68121029c1a22f680a61ec816d021c08660b4003000867d077c0021b941d70008ce9074c00246141bf00093d505fc0024f7417700093c105ac0024f4416300093d904ec0024c4413700093e5043c00247640cb00091d102bc0024ea409f0009369019cbc20fb405b0b8a4fd011c756103400302b898e000804622c84a200d80ae0008af6296804604687a60278b39000c04604680021e980fd000c09e01680ae2608046046800203281be01994f2073824e05a83560e094225a796ae07892fd032c04602b81be05f409f01180ae2cc8f263d2823d016c05a019c0ae073804602b81be075405b02b81ce01680661a8a1124bf406702b80620168a6e0588046046824e02b800212ca41206f837a21494e9016c09e011c0ae073871a01140572d48b5a07440470388036077802a0198de20158e3604080e200d813600a80ae3d686b2011805a1e684520594067000810e02b8f5a032806603c8d5a15440cb040813602b8f5a29a8e4a04e905a0838061015c0ae260805626380024ca94ea53c817603241df2b880ad075c00204341337cf8165043c36a4ca40af043a5a604c871a54680ae01b818618983b200d40af0008641015c0ae07581ce01541d7075871a06f837256641d700094ed071c93221e41c353d80024f7417f4f4800253a416705f81660da93c5059c1c2556816606d9561059d336070955a2609552263954e05f871654b8166538871a06f40c703183d9070d0664f141bf3d6800505fc1ce55681be05f942d06fc1ce8d5417b05e8049069c71a054405b0618059041c392041419f2928779032caee032419b01b8569062c19a0124187075800d060c022119417b038879505cc8a221c416f228887d055c8a221d412725f8125050c8ca04940d3233812502dc8b604940673138125013c8c6049403b2098d8610a8609000c03a1c5804e0d88002013c982013806602bc10e4d040671c58039000c03a000a56200e868205c80ae05c80d21e28521000c04e05c959a00e80661c48e0a0b08586000881e18e8f2229c941e25980b5019c03601b81727a0871225980d220183b1013c156013817a1f3814208b815e01b817200e88025568e5a19e806606f8cee2b3816e466417b0139a9a05e920600e417b013814214b894a079822e33b817200e815e06f806e7cf955a0ae8e5a2b3867a466806605bd0b27e381a1055c04e4dd8039050c15600e40af7cf9559013c04e05781be05a802a17a89920578142049821a3eda075013c1ce263803a0da87164cf403b02b81b600e804e02b815e2638a6e7ca8ed605b9536551a40642b90ca05e953905bc0ae013815e263816e564812e29f802905bc0ae263803a29b9f2a3b5804e057816605b95ae060817a42b4183219806105ec16a42790b605dc852018416f29b9f2a) (ReplayFast.packedGroup 5 0xd8e527f3828a466919e27b89f242c90da0ca9f5d002c0e2057801600a81a203c898e01b803a002804a24f8036004803260e40130578016010818e00e802a002897a26381a200d802601b804a02c893a0069a9a031a5ae0088052352801e00b84e2004a6360158ac609b807202ba0a20f599c5014c06e01281da01d801d009c02a309802500ec98e0058042038806a13d80b200a893a063801a057803a06883da03182ae02f897a35e810235d805201d801e6a64077015826e036807100ec016010806a13d80b205781a2040802a03c8d7a35d95ea57b803a29e9ee101cc0ae07781c205881be90b8135006c042006402f1c8802d019d30a059405f1c881d1016e28e05940571c88151011ca86059403f52d8165007e3ca059400b038815e0108016007898e048806e24f852e24e801a00d897a06880f20098c2a30b8a7a03681ca043817e04d8ad67c88e521c58e2e1c68a8243b90f243e81767df800a7d68c4245d8dfa05884e27cea16636e829a6058652620899e443403338b8085009c0f2009401f0688042007803e93f402f3a181a6017401f0078042005818e13881a293f80c61748d4a072401f0358017010815e0078b62334802e068806600a80f200c805604080e211c84aa00d83b611485a6054801601180cd00cc15e06880420078cd200a80f2019897a00b8b5201a9e6600c8bd60ed80e200d804a0168d7a0118551016c4aa8b98085012c5ea02b403311c839a35ea2e600e402f010801e334801a25c815e26383ae048401f068897a057898e0489a9a0128042006806a3318972918a6360489a9a0aa803200b801e05383da0e68a7a2fd40330489a9a0aa8b2e8c081e229e9efa2fd8e2200c404b03881022639a9a010804a3318471012c5622638042006815e0128cc607a897212a858a1158152016808a048851e16b9f01016cfd24a3404b2638c3d010c05a010807a010806a01282fa35884d1010c2fa016804a010898e068847201f834e12a807200b83d901cc47a2d5917d016c04205e898e0d3404b0be893e01281460648096037404b24f82fa057811e025805a064804a062813e01d81fe01c406b263806d016c2fa24f807e064802e01683da03d40430be806a010811e037893e2ab808101dc4aa24d848a12f9c7e26381a201b88a61578d6e03e4043057806a04791c211c921a2ab898e010406b26384c5016c15e06491e6010402701b81be05f802689f405301a8211013c71605d404702f83d9)) (q (ReplayFast.packedGroup 4 0x581760019f3a46690b281d815e07d81fe176801b4328161000c00a05a801204d8006057800e06f801605d8dfa23c8b1a05f80022b4809e04b801a7ce87da464919a0dda1d242c89ee27c8f6a7d782f206a80e5006c00a004813605a8006057800e06f801605d89da02b8002019809d005c00a05a800e06f801204d8006057801602b81de90190b2466801a007805e04c401f002801204d800e06f816a001815e04b8679006c13602b8cee02781d6281401709588167d997d61c587e5003c9820578122049898205f815e0068366027800e0028006049816a260817e8f790ee7d680120058135006c00a001812605a898205fa3de43b9f5a00481366a6805a005df3a013400f0028006260817e05aa3de43b9f5a02b801204d800e00d83ce04c8175004c0da06d87e5001c06e06d800a04380ca05a806e26081be3c9815e04d801606a81de06e81ae06c810202792fe04e801a295818600180362ba801205888524aa859a06789ba091823a33880b9006c06201b401701b8062002806e26081be05a88f23c9a076005a206058401742a88522928bba03f4013002806e3c98de29c0982a09c8109000c00a0c9816a23c817e2b48b1201b817604d800237e800e) (ReplayFast.packedGroup 2 0xa001815e004816a04d800e06f801605d800204b8062006809e91e9f49006c00a0008062057816a0048136001800e06f801605d89da02b801e011813a03b803e06a8952006401f0028002018800e06f816a0048136)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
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
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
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
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2638:=zu 51 0 [50,35,19] (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  intro h16 h32 h72 h78 h84 h92 h96 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29294 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z986 u84 84),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1610,(zp false [3,20,23] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z165,(zb 48 0 (by decide)),Z165,Z165⟩,⟨Z1136,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1136,Z1136⟩,⟨Z1939,(zp false [5,20,24] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2815 120),(zp false [23,54,57] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,(R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u96 96),Z359,Z359⟩,⟨(R (R Z1226 u32 32) u56 56),(zp false [5,23] [46] 0 1 (by decide)),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1395 92),(zp false [29,51] [40] 1 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 25 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1064,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,24,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 54 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1153,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1153,Z1153⟩,⟨Z1988,(zp false [5,24,30] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [24,53,57] [] 0 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z472,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),Z472,Z472⟩,⟨Z1305,(zp false [17,18] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨(R u107 Z2241 107),(zp false [9,18,20] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u92 (zu 59 1 [63,43,27] (by decide)) 92) 124)⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1495,(zp false [51,63] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨bk49.1.1.1.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u124 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 33 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1095,(R (R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1095,Z1095⟩,⟨Z1782,(zp false [3,53,57] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2742,(zp false [20,33,63] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z272,(zb 61 4 (by decide)),Z272,Z272⟩,⟨Z1175,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z1175,Z1175⟩,⟨(R u120 (R u104 Z2083 104) 120),(zp false [5,33,63] [] 0 0 (by decide)),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨Z2893,(zp false [29,53,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z509,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),Z509,Z509⟩,⟨(R u92 Z1334 92),(zp false [18,23] [46] 0 1 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk45.2.1.1.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1519,(zp false [3,6,29] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1111,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1111,Z1111⟩,⟨(R u104 Z1870 104),(zp false [5,17,23] [] 0 0 (by decide)),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u120 Z2775 120),(zp false [23,29,53] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z320,(R (R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u72 72) u96 96),Z320,Z320⟩,⟨Z1193,(zp false [3,17] [40] 1 0 (by decide)),Z1193,Z1193⟩,⟨Z2178,(zp false [6,17,63] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u124 (zu 57 1 [56,59,61] (by decide)) 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,61] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1353,(zp false [23,29] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk109.1.2.1.1.2,(zp false [9,33,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1568 u78 78) u96 96),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 2 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z993,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1614,(zp false [3,20,54] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.1.2.1,(zp false [18,33,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z182,(zb 51 0 (by decide)),Z182,Z182⟩,⟨Z1141,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1141,Z1141⟩,⟨Z1962,(zp false [5,20,53] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2819 120),(zp false [24,29,51] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,(zp false [5,63] [46] 0 1 (by decide)),Z1255,Z1255⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,33,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp false [29,57] [40] 1 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1070,Z1070⟩,⟨Z1742,(zp false [3,29,30] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.2.1.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 9 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1157,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2018 u40 40),(zp false [5,29,30] [] 0 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 (R u104 Z2876 104) 120),(zp false [29,30,51] [] 0 0 (by decide)),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨Z480,(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72),Z480,Z480⟩,⟨Z1313,(zp false [17,24] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,18,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1499,(zp false [3,5,6] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u124 (zu 63 1 [61,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1099,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1099,Z1099⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2757 u56 56),(zp false [20,51,63] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 62 1 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1179,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1179,Z1179⟩,⟨(R u120 (R u104 Z2092 104) 120),(zp false [5,53,54] [] 0 0 (by decide)),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [29,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1338,(zp false [18,51] [46] 0 1 (by decide)),Z1338,Z1338⟩,⟨(R u45 Z2312 45),(zp false [9,24,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1527,(zp false [3,9,20] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.2.2.1.1,(zp false [17,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1115,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1115,Z1115⟩,⟨Z1878,(zp false [5,17,53] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2779,(zp false [23,30,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z344,(R (R (R (zp true [13,31] [16] 0 0 (by decide)) u32 32) u78 78) u96 96),Z344,Z344⟩,⟨Z1197,(zp false [3,23] [46] 0 1 (by decide)),Z1197,Z1197⟩,⟨Z2200,(zp false [6,20,23] [] 0 0 (by decide)),Z2200,Z2200⟩,(R u124 (zu 57 1 [59,61,41] (by decide)) 124)⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1374,(zp false [23,51] [46] 0 1 (by decide)),Z1374,Z1374⟩,⟨bk45.2.2.1.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z936,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z936,Z936⟩,⟨Z1583,(zp false [3,17,54] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.1.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 22 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1001,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1001,Z1001⟩,⟨Z1618,(zp false [3,23,30] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2626,(zp false [18,53,63] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),(zb 51 5 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1145,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1145,Z1145⟩,⟨(R Z1969 u40 40),(zp false [5,23,29] [] 0 0 (by decide)),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2823 120),(zp false [24,29,63] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1280,(zp false [6,54] [46] 0 1 (by decide)),Z1280,Z1280⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124)⟩,⟨⟨Z696,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z696,Z696⟩,⟨Z1466,(zp false [29,63] [46] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1077,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1077,Z1077⟩,⟨Z1756,(zp false [3,29,54] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z247,(m.conC 2 (by decide)),Z247,Z247⟩,⟨Z1161,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1161,Z1161⟩,⟨(R u104 Z2029 104),(zp false [5,29,54] [] 0 0 (by decide)),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),(zp false [29,33,51] [] 0 0 (by decide)),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z489,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u72 72) u78 78),Z489,Z489⟩,⟨Z1317,(zp false [17,51] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [9,20,33] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1509,(zp false [3,5,29] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1103,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1103,Z1103⟩,⟨Z1837,(zp false [5,9,18] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2762 120),(zp false [23,24,33] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z298 u78 78),(zb 62 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1185,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1185,Z1185⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,9,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2942,(zp false [51,54,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1344 92),(zp false [20,29] [40] 1 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk109.2.1.1.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z906,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1537,(zp false [3,9,53] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 44 4 (by decide)),Z141,Z141⟩,⟨Z1127,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z1882 104),(zp false [5,18,23] [] 0 0 (by decide)),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2801,(zp false [23,33,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1202,(zp false [3,51] [40] 1 0 (by decide)),Z1202,Z1202⟩,⟨Z2204,(zp false [6,23,30] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u124 (zu 57 1 [59,41,25] (by decide)) 124)⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1383 u28 28),(zp false [24,29] [40] 1 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 62 0 [63,58,54] (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z959,Z959⟩,⟨Z1587,(zp false [3,18,23] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2575,(zp false [18,24,30] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1010 u28 28),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1622 u96 96),(zp false [3,23,54] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R (R Z2649 u56 56) u60 60),(zp false [20,23,29] [] 0 0 (by decide)),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1149,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1149,Z1149⟩,⟨(R u104 Z1981 104),(zp false [5,23,53] [] 0 0 (by decide)),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2867 120),(zp false [24,30,63] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),Z455,Z455⟩,⟨Z1293,(zp false [9,24] [40] 1 0 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u124 (zu 59 1 [57,51,43] (by decide)) 124)⟩,⟨⟨Z750,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨Z1477,(zp false [30,63] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨Z2435,(zp false [17,23,33] [] 0 0 (by decide)),Z2435,Z2435⟩,(R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 11 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1090,(R (R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1090,Z1090⟩,⟨Z1778,(zp false [3,30,54] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z267,(zb 61 0 (by decide)),Z267,Z267⟩,⟨Z1166,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1166,Z1166⟩,⟨Z2048,(zp false [5,30,63] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2884 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z505,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78),Z505,Z505⟩,⟨Z1327,(zp false [17,54] [40] 1 0 (by decide)),Z1327,Z1327⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [9,20,63] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z792 16),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1515,(zp false [3,5,53] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.2.1.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1107,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1862 u40 40),(zp false [5,9,53] [] 0 0 (by decide)),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2771 120),(zp false [23,24,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z307,(R (R (zp true [7,13] [32] 0 0 (by decide)) u72 72) u78 78),Z307,Z307⟩,⟨Z1189,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96),Z1189,Z1189⟩,⟨Z2155,(zp false [6,17,20] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2963,(zp false [53,57,63] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1348 92),(zp false [20,53] [40] 1 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨Z927,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1552,(zp false [3,17,18] [] 0 0 (by decide)),Z1552,Z1552⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 47 1 (by decide)),Z160,Z160⟩,⟨Z1132,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1132,Z1132⟩,⟨bk45.1.1.2.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2809 u56 56),(zp false [23,51,57] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z354,(R (R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u84 84) u96 96),Z354,Z354⟩,⟨(R Z1222 u32 32),(zp false [5,17] [40] 1 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,24,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z618,(R (R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u72 72) u96 96),Z618,Z618⟩,⟨(R u92 Z1389 92),(zp false [24,63] [46] 0 1 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z982,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1591,(zp false [3,18,51] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 19 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z988,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1611,(zp false [3,20,29] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z166,(zb 48 2 (by decide)),Z166,Z166⟩,⟨Z1138,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1138,Z1138⟩,⟨Z1943,(zp false [5,20,29] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2816 120),(zp false [23,54,63] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1227 u32 32) u56 56),(zp false [5,29] [40] 1 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,47,61] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1397,(zp false [29,51] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1065,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,24,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u124 (R u120 Z2659 120) 124),(zp false [20,23,63] [] 0 0 (by decide)),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1154,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1154,Z1154⟩,⟨Z1994,(zp false [5,24,51] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u120 Z2873 120),(zp false [24,53,63] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z474,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u72 72) u84 84),Z474,Z474⟩,⟨Z1306,(zp false [17,20] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124)⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1496,(zp false [51,63] [46] 0 1 (by decide)),Z1496,Z1496⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1096,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1096,Z1096⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2754,(zp false [20,51,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z273,(zb 61 5 (by decide)),Z273,Z273⟩,⟨Z1176,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z1176,Z1176⟩,⟨(R u104 Z2086 104),(zp false [5,51,53] [] 0 0 (by decide)),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨bk49.2.2.2.1.1,(zp false [29,53,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1335 92),(zp false [18,29] [40] 1 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1524,(zp false [3,6,63] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R u113 Z2521 113),(zp false [17,33,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1112,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1112,Z1112⟩,⟨(R u104 Z1874 104),(zp false [5,17,29] [] 0 0 (by decide)),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u120 Z2776 120),(zp false [23,29,54] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z321,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z321,Z321⟩,⟨Z1194,(zp false [3,17] [46] 0 1 (by decide)),Z1194,Z1194⟩,⟨Z2180,(zp false [6,18,23] [] 0 0 (by decide)),Z2180,Z2180⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1358,(zp false [23,29] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨bk109.2.1.2.1.1,(zp false [9,33,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp false [3,17,33] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z995,Z995⟩,⟨Z1615,(zp false [3,20,57] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(zb 51 1 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1142,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1142,Z1142⟩,⟨(R Z1964 u40 40),(zp false [5,20,57] [] 0 0 (by decide)),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u120 Z2820 120),(zp false [24,29,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1275,(zp false [6,20] [40] 1 0 (by decide)),Z1275,Z1275⟩,⟨bk107.2.1.1.1.1,(zp false [6,53,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp false [29,57] [46] 0 1 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 28 1 (by decide)),Z35,Z35⟩,⟨Z1071,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1071,Z1071⟩,⟨Z1748,(zp false [3,29,33] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 56 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1158,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2020 u40 40),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2877 120),(zp false [29,30,53] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z483,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z483,Z483⟩,⟨Z1314,(zp false [17,29] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z779 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1503,(zp false [3,5,17] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1100,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1100,Z1100⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,6,24] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2758 u56 56),(zp false [20,53,54] [] 0 0 (by decide)),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(zb 62 2 (by decide)),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1180,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1180,Z1180⟩,⟨(R u104 (R Z2097 u72 72) 104),(zp false [5,53,57] [] 0 0 (by decide)),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,51,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1340,(zp false [18,63] [46] 0 1 (by decide)),Z1340,Z1340⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1528,(zp false [3,9,23] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1122,(zp true [21,35,37] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1879,(zp false [5,17,54] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2780,(zp false [23,30,54] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z346,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96),Z346,Z346⟩,⟨Z1198,(zp false [3,29] [40] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2201,(zp false [6,20,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u124 (zu 57 1 [59,61,25] (by decide)) 124)⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1377,(zp false [23,53] [40] 1 0 (by decide)),Z1377,Z1377⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z941,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1584,(zp false [3,17,57] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,23,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1002,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1002,Z1002⟩,⟨(R Z1619 u96 96),(zp false [3,23,33] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2628,(zp false [18,54,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(zb 53 0 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1146,(zp true [25,37,41] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨(R u104 Z1970 104),(zp false [5,23,30] [] 0 0 (by decide)),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2828,(zp false [24,30,33] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1281,(zp false [6,63] [46] 0 1 (by decide)),Z1281,Z1281⟩,⟨bk107.1.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u124 (R u92 (zu 59 1 [58,63,27] (by decide)) 92) 124)⟩,⟨⟨Z724,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1467,(zp false [29,63] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,23,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 29 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1082,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1082,Z1082⟩,⟨Z1768,(zp false [3,29,57] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z261,(m.conC 8 (by decide)),Z261,Z261⟩,⟨Z1162,(zp true [28,41,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u104 Z2032 104),(zp false [5,29,57] [] 0 0 (by decide)),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 Z2881 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z495,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78),Z495,Z495⟩,⟨Z1324,(zp false [17,51] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨bk107.2.1.2.1.1,(zp false [9,20,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u16 Z786 16),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1510,(zp false [3,5,30] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1104,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1104,Z1104⟩,⟨Z1853,(zp false [5,9,23] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2763 120),(zp false [23,24,51] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(zb 63 0 (by decide)),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1186,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z1186,Z1186⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2946,(zp false [51,54,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1345 92),(zp false [20,30] [40] 1 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk109.1.2.2.1.2,(zp false [9,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z907,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1538,(zp false [3,9,54] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 44 5 (by decide)),Z147,Z147⟩,⟨Z1128,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1128,Z1128⟩,⟨Z1883,(zp false [5,18,24] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2804,(zp false [23,33,63] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1204,(zp false [3,51] [46] 0 1 (by decide)),Z1204,Z1204⟩,⟨Z2205,(zp false [6,23,33] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1385 u28 28),(zp false [24,51] [40] 1 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z960,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z960,Z960⟩,⟨Z1588,(zp false [3,18,24] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1011 u28 28),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1623 u96 96),(zp false [3,23,57] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R (R Z2650 u56 56) u60 60),(zp false [20,23,30] [] 0 0 (by decide)),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 5 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1150,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1150,Z1150⟩,⟨(R u104 Z1982 104),(zp false [5,23,57] [] 0 0 (by decide)),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2868 120),(zp false [24,51,54] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z459,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96),Z459,Z459⟩,⟨Z1301,(zp false [9,29] [40] 1 0 (by decide)),Z1301,Z1301⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124)⟩,⟨⟨Z764,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z764,Z764⟩,⟨Z1489,(zp false [30,63] [46] 0 1 (by decide)),Z1489,Z1489⟩,⟨(R Z2456 u40 40),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2456 u40 40),(R Z2456 u40 40)⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1091,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1091,Z1091⟩,⟨Z1779,(zp false [3,51,53] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z268,(zb 61 1 (by decide)),Z268,Z268⟩,⟨Z1167,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨(R u104 Z2076 104),(zp false [5,33,53] [] 0 0 (by decide)),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u120 (R u104 Z2885 104) 120),(zp false [29,51,54] [] 0 0 (by decide)),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1329 u28 28),(zp false [17,63] [40] 1 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1516,(zp false [3,5,54] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1108,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1108,Z1108⟩,⟨(R u104 Z1864 104),(zp false [5,9,63] [] 0 0 (by decide)),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u120 Z2772 120),(zp false [23,29,30] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z308,(R (R (R (zp true [7,31] [16] 0 0 (by decide)) u32 32) u72 72) u96 96),Z308,Z308⟩,⟨Z1190,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),Z1190,Z1190⟩,⟨Z2175,(zp false [6,17,24] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 57 0 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,22,28] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1349 92),(zp false [20,54] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk109.1.2.2.1.1,(zp false [9,29,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨Z928,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z928,Z928⟩,⟨Z1554,(zp false [3,17,20] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨bk113.1.2.2.1.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),Z161,Z161⟩,⟨Z1133,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1133,Z1133⟩,⟨bk109.1.1.2.1.1,(zp false [5,18,57] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2810 u56 56),(zp false [23,51,63] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [22,28] [32] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1223 u32 32) u56 56),(zp false [5,17] [46] 0 1 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨bk43.2.1.1.1.1,(zp false [6,29,30] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1390 92),(zp false [29,30] [46] 0 1 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,30] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z983 u84 84),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1592,(zp false [3,18,53] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.2.1.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z990,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1612,(zp false [3,20,30] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.2.1.2.1.1,(zp false [18,29,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z167,(zb 48 4 (by decide)),Z167,Z167⟩,⟨Z1139,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1139,Z1139⟩,⟨Z1949,(zp false [5,20,30] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2817 120),(zp false [23,57,63] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u120 Z1231 120),(zp false [5,29] [46] 0 1 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2225 43),(zp false [6,29,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,61,62] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1412,(zp false [29,53] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.2.1.2,(zp false [17,20,23] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1067,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,24,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [20,24,29] [] 0 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 54 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1155,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1155,Z1155⟩,⟨Z1996,(zp false [5,24,54] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 (R u104 Z2874 104) 120),(zp false [24,57,63] [] 0 0 (by decide)),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z475,(R (R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),Z475,Z475⟩,⟨Z1307,(zp false [17,23] [40] 1 0 (by decide)),Z1307,Z1307⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1497,(zp false [54,63] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u120 (zu 63 1 [62,55,47] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1097,(R (R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1097,Z1097⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,54,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2755 u56 56),(zp false [20,51,54] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z283,(zb 62 0 (by decide)),Z283,Z283⟩,⟨Z1177,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2087 104) 120),(zp false [5,51,57] [] 0 0 (by decide)),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2916,(zp false [29,53,63] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1336 92),(zp false [18,29] [46] 0 1 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk45.1.2.1.2.1,(zp false [9,23,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 61 0 [60,63,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1525,(zp false [3,9,17] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨Z2522,(zp false [17,33,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1113,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1875 104),(zp false [5,17,30] [] 0 0 (by decide)),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2777,(zp false [23,29,57] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z340,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),Z340,Z340⟩,⟨Z1195,(zp false [3,20] [40] 1 0 (by decide)),Z1195,Z1195⟩,⟨Z2196,(zp false [6,18,29] [] 0 0 (by decide)),Z2196,Z2196⟩,(R u124 (zu 57 1 [56,59,25] (by decide)) 124)⟩,⟨⟨Z559,(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),Z559,Z559⟩,⟨Z1360,(zp false [23,30] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨(R u109 Z2328 109),(zp false [9,51,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R Z933 u84 84),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk113.1.2.2.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z996,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨Z1616,(zp false [3,23,24] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,51,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z189 u72 72),(zb 51 2 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z1965 u40 40),(zp false [5,20,63] [] 0 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2821 120),(zp false [24,29,54] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z376 u40 40),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1278,(zp false [6,23] [46] 0 1 (by decide)),Z1278,Z1278⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,18] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z683 16),(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp false [29,63] [40] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 28 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1072,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1072,Z1072⟩,⟨Z1754,(zp false [3,29,51] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1159,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1159,Z1159⟩,⟨(R Z2021 u40 40),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(zp false [29,30,54] [] 0 0 (by decide)),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z484,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),Z484,Z484⟩,⟨Z1315,(zp false [17,29] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,18,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z781 16),(zp true [11,35,47] [] 0 0 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1506,(zp false [3,5,18] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u124 (R u120 (zu 63 1 [59,55,47] (by decide)) 120) 124)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 37 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1101,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1101,Z1101⟩,⟨bk107.1.2.1.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2759,(zp false [20,53,63] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R Z296 u72 72),(zb 62 3 (by decide)),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1181,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z1181,Z1181⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,53,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.2,(zp false [33,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1342,(zp false [20,23] [40] 1 0 (by decide)),Z1342,Z1342⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z883,Z883⟩,⟨Z1529,(zp false [3,9,24] [] 0 0 (by decide)),Z1529,Z1529⟩,⟨bk49.1.2.1.2.1,(zp false [17,51,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1124,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1124,Z1124⟩,⟨(R u104 Z1880 104),(zp false [5,17,57] [] 0 0 (by decide)),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2785,(zp false [23,30,63] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R (zp true [13,31] [32] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1200,(zp false [3,29] [40] 1 0 (by decide)),Z1200,Z1200⟩,⟨Z2202,(zp false [6,20,51] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨(R u92 Z594 92),(R (R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1381 u28 28),(zp false [23,53] [46] 0 1 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨Z957,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z957,Z957⟩,⟨Z1585,(zp false [3,17,63] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1620 u96 96),(zp false [3,23,51] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2638,(zp false [18,57,63] [] 0 0 (by decide)),Z2638,Z2638⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zb 53 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1147,(zp true [25,41,61] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨(R u104 Z1973 104),(zp false [5,23,33] [] 0 0 (by decide)),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2831,(zp false [24,30,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1287,(zp false [9,17] [40] 1 0 (by decide)),Z1287,Z1287⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z726 16),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1468,(zp false [30,51] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,23,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 0 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 30 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1083,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1083,Z1083⟩,⟨Z1774,(zp false [3,29,63] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.2.1.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z262,(m.conC 0 (by decide)),Z262,Z262⟩,⟨Z1163,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z1163,Z1163⟩,⟨Z2035,(zp false [5,29,63] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u120 (R u104 Z2882 104) 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z500,(R (R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u72 72) u78 78) u96 96),Z500,Z500⟩,⟨Z1325,(zp false [17,53] [40] 1 0 (by decide)),Z1325,Z1325⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [9,20,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1513,(zp false [3,5,33] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk113.1.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 38 0 (by decide)),Z88,Z88⟩,⟨Z1105,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1105,Z1105⟩,⟨(R Z1858 u40 40),(zp false [5,9,29] [] 0 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2764 120),(zp false [23,24,54] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,(zb 63 1 (by decide)),Z300,Z300⟩,⟨Z1187,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96),Z1187,Z1187⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,9,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2952,(zp false [51,57,63] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1346 92),(zp false [20,33] [40] 1 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z908,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z908,Z908⟩,⟨Z1539,(zp false [3,9,57] [] 0 0 (by decide)),Z1539,Z1539⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,54,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 4 (by decide)),Z158,Z158⟩,⟨Z1130,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1130,Z1130⟩,⟨Z1887,(zp false [5,18,29] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2805,(zp false [23,51,53] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1207,(zp false [3,63] [40] 1 0 (by decide)),Z1207,Z1207⟩,⟨Z2206,(zp false [6,23,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1387 92),(zp false [24,51] [46] 0 1 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z962,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1589,(zp false [3,18,29] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,24,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 24 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1044,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1044,Z1044⟩,⟨Z1624,(zp false [3,23,63] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R Z2651 u56 56),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1151,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1151,Z1151⟩,⟨(R u104 Z1984 104),(zp false [5,23,63] [] 0 0 (by decide)),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(zp false [24,51,57] [] 0 0 (by decide)),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z463,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96),Z463,Z463⟩,⟨Z1302,(zp false [9,29] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124)⟩,⟨⟨Z767,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z767,Z767⟩,⟨Z1493,(zp false [51,57] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨(R Z2484 u80 80),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1093,(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1093,Z1093⟩,⟨Z1780,(zp false [3,51,57] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2731,(zp false [20,30,63] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z269,(m.conC 7 (by decide)),Z269,Z269⟩,⟨Z1168,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96),Z1168,Z1168⟩,⟨(R u120 (R u104 Z2078 104) 120),(zp false [5,33,54] [] 0 0 (by decide)),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 (R u104 Z2886 104) 120),(zp false [29,51,57] [] 0 0 (by decide)),(R u120 (R u104 Z2886 104) 120),(R u120 (R u104 Z2886 104) 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1330 u28 28),(zp false [17,63] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [9,23,29] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u84 84) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1517,(zp false [3,5,63] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1109,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1109,Z1109⟩,⟨Z1867,(zp false [5,17,18] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2773 120),(zp false [23,29,33] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z309,(R (R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u72 72) u96 96),Z309,Z309⟩,⟨Z1191,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96),Z1191,Z1191⟩,⟨Z2176,(zp false [6,17,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1350,(zp false [20,57] [40] 1 0 (by decide)),Z1350,Z1350⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z929,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1563,(zp false [3,17,23] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 47 4 (by decide)),Z162,Z162⟩,⟨Z1134,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1134,Z1134⟩,⟨bk109.1.1.2.2.1,(zp false [5,18,63] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2811 u56 56),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z356,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),Z356,Z356⟩,⟨(R Z1224 u56 56),(zp false [5,20] [40] 1 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1391 92),(zp false [29,33] [40] 1 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z984 u84 84),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1597 u32 32),(zp false [3,18,57] [] 0 0 (by decide)),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨bk49.2.1.1.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z992,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨Z1613,(zp false [3,20,53] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z176,(zb 48 5 (by decide)),Z176,Z176⟩,⟨Z1140,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1140,Z1140⟩,⟨Z1950,(zp false [5,20,33] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u120 Z2818 120),(zp false [24,29,30] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z365,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z365,Z365⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(zp false [5,53] [40] 1 0 (by decide)),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1442 92),(zp false [29,53] [46] 0 1 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2381 u78 78),(zp false [17,20,29] [] 0 0 (by decide)),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1068,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1068,Z1068⟩,⟨Z1731,(zp false [3,24,63] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u124 (R u120 Z2671 120) 124),(zp false [20,24,51] [] 0 0 (by decide)),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1156,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z2017 u40 40),(zp false [5,24,63] [] 0 0 (by decide)),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2875 120),(zp false [29,30,33] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z478,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z478,Z478⟩,⟨Z1312,(zp false [17,23] [46] 0 1 (by decide)),Z1312,Z1312⟩,⟨bk43.2.1.2.1.1,(zp false [9,18,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z776,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1498,(zp false [57,63] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨(R u49 Z2505 49),(zp false [17,24,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 124)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1098,(R (R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,57,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2756 u56 56),(zp false [20,51,57] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z292,(m.conC 6 (by decide)),Z292,Z292⟩,⟨Z1178,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96),Z1178,Z1178⟩,⟨(R u120 (R u104 Z2089 104) 120),(zp false [5,51,63] [] 0 0 (by decide)),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨bk113.2.2.2.1.2.2,(zp false [29,54,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z512,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z512,Z512⟩,⟨(R u92 Z1337 92),(zp false [18,30] [46] 0 1 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1526,(zp false [3,9,18] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1114,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1114,Z1114⟩,⟨(R u104 Z1876 104),(zp false [5,17,51] [] 0 0 (by decide)),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2778,(zp false [23,29,63] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z343,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z343,Z343⟩,⟨Z1196,(zp false [3,23] [40] 1 0 (by decide)),Z1196,Z1196⟩,⟨Z2197,(zp false [6,18,53] [] 0 0 (by decide)),Z2197,Z2197⟩,(R u124 (zu 57 1 [59,61,49] (by decide)) 124)⟩,⟨⟨Z565,(R (R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),Z565,Z565⟩,⟨Z1371,(zp false [23,51] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z934,Z934⟩,⟨Z1572,(zp false [3,17,53] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 22 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z999,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z999,Z999⟩,⟨Z1617,(zp false [3,23,29] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zb 51 4 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1144,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1144,Z1144⟩,⟨(R Z1966 u40 40),(zp false [5,23,24] [] 0 0 (by decide)),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u120 Z2822 120),(zp false [24,29,57] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(zp false [6,30] [46] 0 1 (by decide)),Z1279,Z1279⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z688,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z688,Z688⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(zp false [29,63] [40] 1 0 (by decide)),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1076,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1076,Z1076⟩,⟨Z1755,(zp false [3,29,53] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z244,(zb 57 4 (by decide)),Z244,Z244⟩,⟨Z1160,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96),Z1160,Z1160⟩,⟨(R u104 Z2026 104),(zp false [5,29,53] [] 0 0 (by decide)),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u120 Z2879 120),(zp false [29,30,63] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z485,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78) u84 84),Z485,Z485⟩,⟨Z1316,(zp false [17,30] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z782 16),(zp true [11,37,41] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1507,(zp false [3,5,23] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1102,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1102,Z1102⟩,⟨Z1833,(zp false [5,6,63] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R Z2760 u56 56),(zp false [23,24,29] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(zb 62 4 (by decide)),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1182,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96),Z1182,Z1182⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,57,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk113.2.2.2.2.2.2,(zp false [51,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u72 72) u84 84) u96 96),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1343,(zp false [20,24] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk109.1.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z894,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1536,(zp false [3,9,29] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1126,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z1881 104),(zp false [5,17,63] [] 0 0 (by decide)),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2787,(zp false [23,33,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,(zp false [3,29] [46] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2203,(zp false [6,23,29] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u124 (zu 57 1 [59,49,25] (by decide)) 124)⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1382 u28 28),(zp false [23,54] [46] 0 1 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.1.2.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z958,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z958,Z958⟩,⟨Z1586,(zp false [3,18,20] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨Z2574,(zp false [18,24,29] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1008,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1621 u96 96),(zp false [3,23,53] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2644,(zp false [20,23,24] [] 0 0 (by decide)),Z2644,Z2644⟩⟩,⟨⟨Z194,(zb 53 2 (by decide)),Z194,Z194⟩,⟨Z1148,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1148,Z1148⟩,⟨(R u104 Z1980 104),(zp false [5,23,51] [] 0 0 (by decide)),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2839,(zp false [24,30,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1292,(zp false [9,20] [40] 1 0 (by decide)),Z1292,Z1292⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u124 (R u92 (zu 59 1 [57,63,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(zp false [30,54] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,23,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (R (R (zl 63 0 [62,59,55,47,31] (by decide)) u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1089,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1089,Z1089⟩,⟨Z1775,(zp false [3,30,33] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z263,(m.conC 1 (by decide)),Z263,Z263⟩,⟨Z1164,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1164,Z1164⟩,⟨Z2041,(zp false [5,30,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 (R u104 Z2883 104) 120),(zp false [29,33,63] [] 0 0 (by decide)),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z501,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),Z501,Z501⟩,⟨Z1326,(zp false [17,53] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,20,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z790 16),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1514,(zp false [3,5,51] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1106,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z1106,Z1106⟩,⟨(R Z1859 u40 40),(zp false [5,9,51] [] 0 0 (by decide)),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2769,(zp false [23,24,57] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨Z304,(zb 63 2 (by decide)),Z304,Z304⟩,⟨Z1188,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),Z1188,Z1188⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2953,(zp false [53,54,63] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u72 72) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1347 92),(zp false [20,51] [40] 1 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk109.2.1.1.1.2,(zp false [9,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z926,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R Z1545 u32 32),(zp false [3,9,63] [] 0 0 (by decide)),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 47 0 (by decide)),Z159,Z159⟩,⟨Z1131,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1131,Z1131⟩,⟨Z1890,(zp false [5,18,33] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2807,(zp false [23,51,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z352,(R (R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u84 84) u96 96),Z352,Z352⟩,⟨Z1213,(zp false [3,63] [46] 0 1 (by decide)),Z1213,Z1213⟩,⟨bk43.1.2.2.2.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u72 72) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1388 92),(zp false [24,63] [40] 1 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.1.1,(zp false [17,18,24] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨Z980,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1590,(zp false [3,18,33] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.2.1.1.2.1,(zp false [18,24,63] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1063,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1063,Z1063⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,24,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2653 u56 56) u60 60),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 54 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1152,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1152,Z1152⟩,⟨(R u104 Z1985 104),(zp false [5,24,29] [] 0 0 (by decide)),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2870 120),(zp false [24,51,63] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z471,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z471,Z471⟩,⟨Z1304,(zp false [9,63] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,17,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u124 (R u92 (zu 59 1 [63,51,27] (by decide)) 92) 124)⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1494,(zp false [51,57] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 1 [62,61,47] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 33 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1094,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1094,Z1094⟩,⟨Z1781,(zp false [3,51,63] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2734,(zp false [20,33,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z271,(zb 61 2 (by decide)),Z271,Z271⟩,⟨Z1173,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1173,Z1173⟩,⟨(R u120 (R u104 Z2081 104) 120),(zp false [5,33,57] [] 0 0 (by decide)),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 Z2888 120),(zp false [29,51,63] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1333 u28 28),(zp false [18,20] [40] 1 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk45.1.2.2.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1518,(zp false [3,6,23] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1110,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1110,Z1110⟩,⟨(R u104 Z1869 104),(zp false [5,17,20] [] 0 0 (by decide)),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u120 Z2774 120),(zp false [23,29,51] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z310,(R (R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u72 72) u96 96),Z310,Z310⟩,⟨Z1192,(zp false [3,5] [46] 0 1 (by decide)),Z1192,Z1192⟩,⟨Z2177,(zp false [6,17,54] [] 0 0 (by decide)),Z2177,Z2177⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,22,47] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1351,(zp false [20,63] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨bk109.1.2.1.2.1,(zp false [9,33,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1566 u78 78) u96 96),(zp false [3,17,24] [] 0 0 (by decide)),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨Z164,(m.conC 10 (by decide)),Z164,Z164⟩,⟨Z1135,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1135,Z1135⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2812 u56 56),(zp false [23,53,63] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1225 u32 32) u56 56),(zp false [5,23] [40] 1 0 (by decide)),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,37,61] [] 0 0 (by decide)) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(zp false [29,33] [46] 0 1 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.2.2.1.1.2,(zp false [17,18,54] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R Z985 u84 84),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1609,(zp false [3,18,63] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 18 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
