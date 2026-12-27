import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s33964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 936842186350624810) (lf 57349)) (node (lf 1342130965958639626) (lf 1144014369366392848) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772262603) (lf 8265096218100487585864) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7010555456314998652936) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 1071971067906097212) (lf 79791760605864921497911300)) (node (lf 16107700401) (lf 7379562404179991855128) (lf 16107700401) (lf 16107700401)) (node (lf 62127843418129) (lf 1004399483322499084) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 7231916387398939181068) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 819744752580083736) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526455) (lf 9150485867354883948574) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 1004399485067329574) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393785) (lf 1071946882005975076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10738630796) (lf 1144021520621748288) (lf 10738630796) (lf 10738630796)) (node (lf 581699) (lf 7600959378354602573878) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 17181696060) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7674638258362913259556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3547567) (lf 936845484885508144) (lf 1597587)) (node (lf 4094042125) (lf 927853678659469328) (lf 4094042125) (lf 4094042125)) (node (lf 130306155323595) (lf 9150539935839179931724) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1062924286098374664) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624270987) (lf 3408241) (lf 1153049061915164752) (lf 13624270987)) (node (lf 16443187379) (lf 7822338305145354944536) (lf 16443187379) (lf 16443187379)) (node (lf 8855446076609906966728) (lf 140752454795278) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 7674728317161321299980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1745045) (lf 878307491057238046) (lf 1745045) (lf 1745045)) (node (lf 12752142506) (lf 918834384642424872) (lf 12752142506) (lf 12752142506)) (node (lf 16711884953) (lf 1062965521945559082) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 1098971778305130538) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123705863954585) (lf 1117009268907638868) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 9371873831031705026614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 140753059438696) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 1044925280483246116) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 9002947953457562779696) (lf 13221568645)) (node (lf 16040468647) (lf 1117015860944044048) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 9371954912317672259668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538450182222) (lf 666609714691473420) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593097067841052682) (lf 3506553) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 34638441930791) (lf 9372026936926361485336) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 116011228725310) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675405039932162148) (lf 738668408241160206) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12282224791) (lf 864791194952532022) (lf 12282224791) (lf 12282224791)) (node (lf 1564855) (lf 954873077803057192) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 950373882396278832) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 130852622024764) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348921001831055364) (lf 1080947480969019408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874311) (lf 9150485886046581620800) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 9003074047650059616292) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 7674728341350577111096) (lf 13355786375)) (node (lf 1071961176731369614) (lf 900803493189976088) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1712209) (lf 122604673794056) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 105557411520528) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 8264961087021922041886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 116009483075620) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 8781442893991406600212) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349897) (lf 1144014369366392867) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047669808) (lf 1117009263874179112) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345375905) (lf 1044957721445335096) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358904033) (lf 7010510435711887654948) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 26940786663433) (lf 109955994943504) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 9150593972437638709312) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 8707601867903835865096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 1044926379994873894) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 140748897353770) (lf 77978150488493595035746308)) (node (lf 4094042155) (lf 954868679756480528) (lf 4094042155) (lf 4094042155)) (node (lf 8634004080183119200394) (lf 8855446071655795523656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8707655911099364409352) (lf 15906726091) (lf 15906726091))) (node (node (lf 83572078723204) (lf 3228009) (lf 1071984262045827132) (lf 83572078723204)) (node (lf 11289920813158002606098) (lf 8265006119719660945432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192721) (lf 116009215311886) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 9002803818478277361676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678052057092) (lf 864774695835664408) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 9371864810638310735902) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 140751649685542) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 91270203015206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777399822) (lf 1144024267454660680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1062972120357503038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 9002803831672416895012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1098975073886765104) (lf 1409359877)) (node (lf 7315365925) (lf 1117004865827602448) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871693) (lf 9372026965513663807564) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1153025967338799112) (lf 15906676941) (lf 15906676941))) (node (node (lf 42332338626565) (lf 3506545) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416491669) (lf 7822347312344609701912) (lf 12416491669) (lf 12416491669)) (node (lf 1080987069898670280) (lf 1004399483859370004) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 1153035863212032012) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677910023) (lf 954870333990141982) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956087) (lf 1080963973643681832) (lf 69823350956087) (lf 69823350956087)) (node (lf 761883) (lf 1098994318964588586) (lf 761883) (lf 761883)) (node (lf 8523833451) (lf 140749300826160) (lf 8523833451) (lf 8523833451))) (node (node (lf 15101075617) (lf 1144037463741677664) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 9371900852629469298742) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 140753461993582) (lf 15906676933) (lf 15906676933)) (node (lf 3293455) (lf 140748494700580) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 8781713125362212110384) (lf 11074183301)) (node (lf 12819194023) (lf 1144050653250650128) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 9150666047623862812768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 765699906978791436) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 900806791724859422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 127558315409512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 7674638246268285353998) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759285257) (lf 900819985864613942) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 1144024264971190312) (lf 2089151) (lf 2089151)) (node (lf 778271) (lf 1062965522348212272) (lf 778271) (lf 778271)) (node (lf 1153061708850118878) (lf 140750240350270) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10847144912192706764834) (lf 819741997224149008) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120437257) (lf 8855355995265201438784) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 87970057519112) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 6789194543922755797030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 1153035866164822072) (lf 11208417415)) (node (lf 4362477609) (lf 1080947480969150488) (lf 4362477609) (lf 4362477609)) (node (lf 44535523155985) (lf 950373879711924232) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913457) (lf 9002749775282748817420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035244958226898321416) (lf 112163272884240) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953558553) (lf 7379562407478526738462) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 1004410480049553444) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 140747420958740) (lf 16712130803) (lf 16712130803))) (node (node (lf 6789122479188201341064) (lf 900825489529700416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744817) (lf 1117024657037197352) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 122608297689148) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249018049) (lf 8707610890496253411364) (lf 17249018049) (lf 17249018049))) (node (node (lf 57727112241161) (lf 123151745089552) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 9372062987713613070400) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 747672308961034248) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195179) (lf 8707908129171172032550) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 828759092486406192) (lf 1335429)) (node (lf 2885984269) (lf 1144019866924613648) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162573) (lf 9372026963314640552008) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 828737102253850632) (lf 15772246187) (lf 15772246187))) (node (node (lf 109961364447364) (lf 3195245) (lf 140753326932028) (lf 109961364447364)) (node (lf 16308953267) (lf 7527172385566955733016) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573325) (lf 1004396184921784334) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347177) (lf 8707691942095406694412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220755) (lf 927848735823216664) (lf 1220755) (lf 1220755)) (node (lf 16711622809) (lf 9150539910550412492830) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 792727003643379754) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 999903581619609750) (lf 1144026466477916236) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 950373883738456132) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 1153025970023153712) (lf 2483134469)) (node (lf 11068532859376584917004) (lf 1080977167783411728) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 130305886822541) (lf 9371900865823608832078) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 8707800026287440527368) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758472325) (lf 3277173) (lf 13758472325) (lf 13758472325)) (node (lf 101167016476820) (lf 8265096191712208519192) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728707) (lf 116009886548010) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 828750301896310798) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691241495) (lf 1144021518340046878) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 918839882200645672) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 950360688256548912) (lf 1007691) (lf 1007691)) (node (lf 2097388) (lf 1062950677867495480) (lf 2097388) (lf 2097388))) (node (node (lf 319523) (lf 83565568262160) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 9150666024534118629430) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 630578718649188360) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 8707745998485074772004) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1062947375842558002) (lf 1006706695)) (node (lf 16040583339) (lf 7526983234382605828120) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 122606285029384) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 1062937482385784844) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892837519) (lf 3473791) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091751) (lf 1008893184392364062) (lf 105015777091751) (lf 105015777091751)) (node (lf 778263) (lf 17181597856) (lf 778263) (lf 778263)) (node (lf 16712114389) (lf 1062927584633257998) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573028832560988168) (lf 954863182198259747) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551833759) (lf 1080976068271767592) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 1098994319367241776) (lf 1826975) (lf 1826975)) (node (lf 1148553160883421374) (lf 1071971071261786192) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12282290311) (lf 927828389891653648) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 8855365002464456196160) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 6125057697579801018376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 8707655927592038826022) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 140750239547452) (lf 13745036271623)) (node (lf 7583834161) (lf 7379517368183718068248) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 140751649439752) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 6494019602851450667020) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605734408) (lf 123158389325840) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136281) (lf 8855301933377975222302) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 1062965521542905892) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 792723705108496420) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822190145161576584) (lf 1008913531800387648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197695649) (lf 7527136373262611120182) (lf 141300197695649) (lf 141300197695649)) (node (lf 876647) (lf 127557509644348) (lf 876647) (lf 876647)) (node (lf 141303956250849) (lf 765702100633337892) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 31338833158153) (lf 864791188308672528) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 8855355999663247949896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 1153012773199069192) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244337) (lf 8560081977201117233194) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 8781478938181588418608) (lf 1335431)) (node (lf 7315218445) (lf 1008916274136809488) (lf 7315218445) (lf 7315218445)) (node (lf 100344827885064449117683724) (lf 8855365009061525962828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 1153022668803866632) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 3244399) (lf 1153035866567475262) (lf 9597722763)) (node (lf 16308953267) (lf 8855337958876459368472) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353743) (lf 1004407180038225934) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 1044912086343712780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295441557) (lf 107212987236382) (lf 14295441557) (lf 14295441557)) (node (lf 12752142506) (lf 9150666011339979096094) (lf 12752142506) (lf 12752142506)) (node (lf 16711950553) (lf 950367284923760682) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 882798996190953514) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805829785) (lf 1117005970372755534) (lf 10805829785) (lf 10805829785)) (node (lf 125908377215173) (lf 7822347328837284118582) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1044957723055947856) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 1153022670682914852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 8781532981377116962864) (lf 4630814725)) (node (lf 11879669903) (lf 1080980466318344208) (lf 11879669903) (lf 11879669903)) (node (lf 1062962225558880396) (lf 9372026966613175435342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541573222) (lf 6493893502061884063756) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 17043571204103) (lf 3408249) (lf 17043571204103) (lf 17043571204103)) (node (lf 134152767963284) (lf 8855446045267516456984) (lf 134152767963284) (lf 134152767963284)) (node (lf 64327135043605) (lf 116010826072120) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019665060905138) (lf 1044923084010487822) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12282175639) (lf 107214597963816) (lf 12282175639) (lf 12282175639)) (node (lf 12953575607) (lf 1116998268757737512) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 950363986791481392) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 107762877497404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368227) (lf 918817891967762448) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 7600959383852160712768) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 6493893499862860808200) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 1153035864822644772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 1044936275599523896) (lf 4765048839)) (node (lf 16040386703) (lf 9150296712871999160344) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 950356287525617672) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 6493992581253686394892) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 107212584452112) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 7084369466302363254814) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 1004396186398179364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007269) (lf 87970862825492) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462601) (lf 1080963977066709046) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356260913) (lf 1080977167783411752) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 122607895019576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067201) (lf 1071986464424575084) (lf 17249067201) (lf 17249067201))) (node (node (lf 31338833174565) (lf 1116979577059786768) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 8855392024062220468288) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 738665109706276872) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 1071964470836232252) (lf 40134926016521)) (node (lf 62125695639569) (lf 8264961083723387158552) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 1004392886252634124) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 1153014972490792972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 136352529055760) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 7600959365160463040542) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 140751649669156) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 882795697656070180) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747853) (lf 1080971125838446656) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 130856849883196) (lf 1925349) (lf 1925349)) (node (lf 9482770504547611443392) (lf 6789194542823244169252) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 57728186064937) (lf 954863182198259728) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 7674611221371986198536) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277107) (lf 828755793951522858) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 1044928579018129450) (lf 155653)) (node (lf 1400971) (lf 900825483422728208) (lf 1400971) (lf 1400971)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 7231916385199915925512) (lf 7315742763) (lf 7315742763))) (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 1098992666072973372) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 116007872462860) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 7674638245168773726220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074117) (lf 878301993096364056) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639129) (lf 9371846796239801221150) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 1004403883113906214) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 1098968479770247204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 927851485340483656) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 7822320307239519846454) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 950367286265937982) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1044931877553012784) (lf 7158066364012550996100)) (node (lf 7315365937) (lf 954875276826345488) (lf 7315365937) (lf 7315365937)) (node (lf 114912724082829) (lf 9371900864724097204300) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 1071931485487333384) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624500363) (lf 3441009) (lf 1153051260938453072) (lf 13624500363)) (node (lf 12013838485) (lf 8265060162915189489688) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229322191048) (lf 1004392886789505044) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419117745) (lf 8707745985290935238668) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408773) (lf 900827138461597726) (lf 14295408773) (lf 14295408773)) (node (lf 21206925373) (lf 927841584031383592) (lf 21206925373) (lf 21206925373)) (node (lf 761939) (lf 1062972119015325738) (lf 761939) (lf 761939)) (node (lf 9445854497302006923448) (lf 828759099197292592) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 123708011454623) (lf 1080987066810892384) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1099008066416705644) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1062939679261163556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 1153035865627951152) (lf 10000375941)) (node (lf 12819243151) (lf 1144037459110920208) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 9150666041026793046100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 8707529812508821061644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593097067841052678) (lf 3539321) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339772698647) (lf 9372062965723380514840) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109380) (lf 122608298491966) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675403390463279188) (lf 1153011674090078222) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 1008916274136809512) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 1004417077924724784) (lf 794719) (lf 794719)) (node (lf 141304358953199) (lf 134151156957244) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125355399856260) (lf 1116976278524854288) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453641) (lf 9371846814931498893376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 738678308946083848) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 1153051257985663012) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 1153029269094957112) (lf 10134610055)) (node (lf 1071961176731336846) (lf 918817891967893528) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523156041) (lf 1004407179635572744) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 7674584201973245181964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 105564055535632) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 122606552842276) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 7674674278363839266836) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394313) (lf 1144014369366499382) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691389105) (lf 1080987063388209192) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564909264) (lf 1071979319209607224) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358904001) (lf 7231871364596804927524) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727649128487) (lf 112155286634512) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1153011673687425032) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260711) (lf 1062940778772791334) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 8707908131370195288106) (lf 1106053)) (node (lf 3288686605) (lf 1008911876090232848) (lf 3288686605) (lf 3288686605)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 8781442887394336833544) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3260777) (lf 140753058463804) (lf 900803497552822404)) (node (lf 1378164161560985618) (lf 8855301930079440338968) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 101553901283135817486237712) (lf 122606285078542) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 1153018271025725452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243039678253408260) (lf 878307490654584856) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136901614297241) (lf 8265069173412979130398) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 140752454991910) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543862660726840) (lf 1044926383753330726) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960982613777367054) (lf 954875282128011340) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1071979319612260414) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1153018272636338212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 140749300006960) (lf 2483101701)) (node (lf 7315169293) (lf 1144026463994478608) (lf 7315169293) (lf 7315169293)) (node (lf 130306155323589) (lf 9372062994310682837068) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 7674728314962298044424) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5167521805) (lf 3178869) (lf 5167521805) (lf 5167521805)) (node (lf 16443187365) (lf 8265069170114444247064) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898653896) (lf 116009483894820) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464106941382832) (lf 9003074034455920082956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691192343) (lf 1008913529518686238) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956063) (lf 1116992771199516712) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 140751649718314) (lf 680011) (lf 680011)) (node (lf 17248985325) (lf 97867272781874) (lf 17248985325) (lf 17248985325))) (node (node (lf 123708011454617) (lf 1117024662070427760) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302181895) (lf 8855446061760190873654) (lf 5302181895) (lf 5302181895)) (node (lf 15906676901) (lf 140753462091886) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 8707718976887310499876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 9003074054247129382960) (lf 13221666949)) (node (lf 11476983951) (lf 711652306692849688) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300615) (lf 9372026976508780085344) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 792721504743063564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 918821190502776862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 129757338665068) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 882783596854083598) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 927841584031383587) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 927853678659469352) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1062972119417978928) (lf 1843423) (lf 1843423)) (node (lf 1153061708849987774) (lf 1062957274937262148) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10847144904496058220550) (lf 864777994168942608) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57730333745221) (lf 9371864829330008408128) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 936836692550746120) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 792724797909237798) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 3288670225) (lf 1116976278524985368) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412361) (lf 936823495659749384) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 1153011673955860492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035389073414974177288) (lf 116559171977232) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 7600923336363444011038) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827015) (lf 950373881590972452) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 1153029266679037972) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969714099905612644488) (lf 900825483422752832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197744801) (lf 1144046255204073512) (lf 141300197744801) (lf 141300197744801)) (node (lf 843877) (lf 122608700391484) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1153012775078117412) (lf 17248952545) (lf 17248952545))) (node (node (lf 31339370061861) (lf 131948911853584) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906121) (lf 7600977402648716738632) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 7674593206973476683784) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326251) (lf 6789194546121779052586) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7674674293757002055728) (lf 1597573)) (node (lf 7315218469) (lf 918844280247222288) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 9372062992111659581512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 7674674271766769500168) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1006739467) (lf 3309933) (lf 140753461166140) (lf 1006739467)) (node (lf 1466515) (lf 7600959361861928157208) (lf 1466515) (lf 1466515)) (node (lf 132505178595533) (lf 950356287928270862) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 855760899175579660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408787) (lf 1080953530968047640) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184537) (lf 8855446048566051340318) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885013) (lf 950360687853895722) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 801734202898137130) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 999903581619609742) (lf 1144026468625399884) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 97926681115941660810297348) (lf 8855355989767643299894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1099000917779185732) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 11068532865973654683660) (lf 1117005965339246608) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1062963875027697860) (lf 8855446074954330406990) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574823) (lf 8781587002582412951560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112159649513604) (lf 3309941) (lf 112159649513604) (lf 112159649513604)) (node (lf 134152768077988) (lf 8855392002071987912728) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990867) (lf 122606956314666) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 87970460172302) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 100059182333987) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 927847081589604392) (lf 1581247) (lf 1581247)) (node (lf 614427) (lf 1004403883784994864) (lf 614427) (lf 614427)) (node (lf 1999084) (lf 1071957877122252856) (lf 1999084) (lf 1999084))) (node (node (lf 352291) (lf 819738698689216528) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 9372026953419035902006) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1153029267752779812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 140749434224690) (lf 2617319431)) (node (lf 16040419471) (lf 7600770210677578252312) (lf 16040419471) (lf 16040419471)) (node (lf 113813078204559) (lf 1004392885984198664) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718443) (lf 1071944681640542220) (lf 17114718443) (lf 17114718443))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 1080950779504033822) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 17181696160) (lf 974919) (lf 974919)) (node (lf 2040053) (lf 140747018305550) (lf 2040053) (lf 2040053))) (node (node (lf 10330573028832560971784) (lf 954863182198366262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 1117004865827602472) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1099000916437008432) (lf 1843297) (lf 1843297)) (node (lf 17249067257) (lf 140751448309840) (lf 17249067257) (lf 17249067257))) (node (node (lf 15503646887) (lf 954849988058529808) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 9150512907644345892928) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 6272631650169745866760) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 1153018272770555942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 936856480001851452) (lf 13745036271621)) (node (lf 7583703057) (lf 7527091320773662916632) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412305) (lf 140752454746120) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 6789167508031340363788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 131952334995472) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 9150449838557864919070) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1062972118612672548) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 828752502127525924) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822190145161560200) (lf 1080969471201902627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197630113) (lf 7600923349557583544374) (lf 141300197630113) (lf 141300197630113)) (node (lf 942183) (lf 127558314950716) (lf 942183) (lf 942183)) (node (lf 141303956250817) (lf 7674611236765148987428) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 57728185999397) (lf 900819985864507408) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 9150503904843137646664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 6494019600652427411464) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309873) (lf 8707655929791062081578) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1153022671488221232) (lf 1597575)) (node (lf 4094042149) (lf 1080973869248479248) (lf 4094042149) (lf 4094042149)) (node (lf 100344827939109294114947084) (lf 9371873843126332932172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 882780298319200264) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 3285391) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 16308920467) (lf 9150485864056349065240) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 1004417075643023374) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 1062926485121630220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 819744752982736926) (lf 10268876933) (lf 10268876933)) (node (lf 1556658) (lf 9372026940224896368670) (lf 1556658) (lf 1556658)) (node (lf 15101272217) (lf 950373881993625642) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 936842191719497770) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12953329823) (lf 1144027568137027662) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 8265069186607118663734) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1071979320820219984) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 855774093315112996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 1153029268558086192) (lf 9463472261)) (node (lf 16040468651) (lf 1117009263874179088) (lf 16040468651) (lf 16040468651)) (node (lf 1062963875027648652) (lf 9372062995410194464846) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503521126143666995278) (lf 639588116927201292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9150593950447406153752) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 122607895838776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1062937482520002574) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 123158389325864) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 1144019866924613672) (lf 106115691372703) (lf 106115691372703)) (node (lf 14899888330) (lf 1004407182319927344) (lf 14899888330) (lf 14899888330)) (node (lf 14093884496544902398014) (lf 114359947362364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 927825091356721168) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 639585917903945736) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 8707908128071660404772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 1062950674377441336) (lf 9597689991)) (node (lf 16040583311) (lf 9371657641756916432920) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 6789140486433576091660) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854089) (lf 107212987154448) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 950356289404665892) (lf 1777875) (lf 1777875)) (node (lf 2007253) (lf 792714902304587796) (lf 2007253) (lf 2007253))) (node (node (lf 88520954912905) (lf 1080971125167358006) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356228145) (lf 1117005965339246632) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 1004407182856798264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969585) (lf 6494001601647080685604) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 22542605918217) (lf 1144001175226662928) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9150539929242110165056) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7231862342004387381256) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 8707691956389057855526) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 140750642249788) (lf 40134926082057)) (node (lf 62126769446929) (lf 8855256894083166552088) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 950352989259120652) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312604388730732592) (lf 6789194529629104635916) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 139648916504592) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617518104) (lf 7822320294045380313118) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288981) (lf 140752454975524) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363702) (lf 936838893184614436) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1310868) (lf 1116999922857476160) (lf 1310868) (lf 1310868)) (node (lf 1153027620231053472) (lf 9150449851752004452406) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990885) (lf 17180549180) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 792723698397610020) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128457) (lf 1008906378532012048) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 8855365006862502707272) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465800) (lf 1153014972222357512) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309875) (lf 8707691958588081111082) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 1062942977796046890) (lf 90119)) (node (lf 1925291) (lf 918839882200645648) (lf 1925291) (lf 1925291)) (node (lf 15772278987) (lf 9150539933640156676168) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370119) (lf 3178857) (lf 140751447654460) (lf 110511187370119)) (node (lf 1378131176212152338) (lf 7600923333064909127704) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 53331750363153) (lf 122604942229516) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 8560081960708442816524) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243006692703223812) (lf 864774695634100248) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622839) (lf 7822338308443889827870) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 1004407181648838694) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 765703206855852070) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960965571011592206) (lf 1008916278633300040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 8265042165009354391606) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1004417078864248894) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 8707655926492527198244) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1062946276330930224) (lf 1089541)) (node (lf 7315267597) (lf 1008918473160097808) (lf 7315267597) (lf 7315267597)) (node (lf 130305886871749) (lf 8855446073854818779212) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 140746615652360) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3457393) (lf 1153052360450097232) (lf 1155085)) (node (lf 16443138213) (lf 8855355973274968883224) (lf 16443138213) (lf 16443138213)) (node (lf 1080978823360118984) (lf 950352989795991572) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818464107210014896) (lf 1153029266142167052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 954863182198259752) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 1071972721200316458) (lf 761931) (lf 761931)) (node (lf 9445854496202495295672) (lf 96767761154096) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12953329817) (lf 1080987068958376032) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 140753327775852) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 1071946878650122276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 8707908134668730171440) (lf 11074117765)) (node (lf 16040583345) (lf 1117024657037197328) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 9372026969911710318676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 738678309214519308) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480971) (lf 3187075) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 819741997224230942) (lf 65424767508519) (lf 65424767508519)) (node (lf 972894631594852500) (lf 116012436684880) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675405039932047444) (lf 765690006005432334) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1253401) (lf 900819985864507427) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 1080973869248479272) (lf 17114325175) (lf 17114325175)) (node (lf 778319) (lf 1044951123838697520) (lf 778319) (lf 778319)) (node (lf 141304358953151) (lf 17181179964) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 1143997876691730448) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 7822338327135587500096) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 765699906710355976) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 1153052357497307172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8707800052675719594040) (lf 11208351879)) (node (lf 1071961176328683662) (lf 954846689523728408) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412365) (lf 1004410478170505224) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 8560027917512914272268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398541) (lf 105557613084688) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 9150404802561591132190) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 950363985986175012) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 936830091722719252) (lf 8523800691) (lf 8523800691))) (node (node (lf 119309428072601) (lf 1144021519950659638) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691389089) (lf 1117015860944044072) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976446263456) (lf 140751649833016) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17249018097) (lf 7674593222366639472676) (lf 17249018097) (lf 17249018097))) (node (node (lf 31338833174537) (lf 113254932480016) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 9150666030031676768320) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487591464) (lf 6494001586253917896712) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 140748628918310) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 9003074050948594499626) (lf 1138821)) (node (lf 7315267627) (lf 1080969471201902608) (lf 7315267627) (lf 7315267627)) (node (lf 59928820162629) (lf 9371954905720602493000) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1153018270757289992) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 3309929) (lf 1071986461069115452) (lf 109960357789828)) (node (lf 1499315) (lf 9150449835259330035736) (lf 1499315) (lf 1499315)) (node (lf 101553901350691461298487312) (lf 1004392886386851854) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419363505) (lf 828739301277106188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 900809545872900120) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 8855364983772758523934) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 950356289807319082) (lf 8120901657) (lf 8120901657)) (node (lf 13872496542763149099064) (lf 1062940782262845478) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 86441664369572064459407374) (lf 954875284275494988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 7600977392753112088630) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 140751649882174) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 828752495416639524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 7674701315354766327856) (lf 4630585349)) (node (lf 7315365901) (lf 954876376337989648) (lf 7315365901) (lf 7315365901)) (node (lf 114912724033677) (lf 8855392031758801862734) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1153029265873731592) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 3195253) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443187349) (lf 8855364980474223640600) (lf 16443187349) (lf 16443187349)) (node (lf 696403) (lf 122606553661476) (lf 696403) (lf 696403)) (node (lf 9445818463007429755056) (lf 738678309348737038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080563219) (lf 1080971123556745246) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 1144014369366392872) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 140752455024682) (lf 1007699) (lf 1007699)) (node (lf 17181868268) (lf 101165807665208) (lf 17181868268) (lf 17181868268))) (node (node (lf 1008911880453079192) (lf 1144050657881211000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 7674728330355460833316) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1153051258790969392) (lf 13221798021)) (node (lf 16040419495) (lf 7084261376612771282968) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967755) (lf 9372063005305799114848) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114734831) (lf 828750301762093068) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730988573316399126) (lf 927828389891735582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 974937) (lf 130856044986478) (lf 974937) (lf 974937)) (node (lf 2007283) (lf 936826793187835918) (lf 2007283) (lf 2007283))) (node (node (lf 10330573011789929414664) (lf 927841584031490102) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 954875276826345512) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 1071972721602969648) (lf 1827023) (lf 1827023)) (node (lf 1153061708313116862) (lf 1044949473497514064) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88859811120682653817520134) (lf 900806791724777488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 7822347334334842257472) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1062937482117349384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 7674638259462424887334) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 1153051259327840312) (lf 7305658333200028598407)) (node (lf 7583703081) (lf 1143997876691861528) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 1004417075240370184) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 6494001588452941152268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090457605750796) (lf 116561319460880) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339772715033) (lf 7822284265248361283614) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 1004417077119418404) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 747687708834709540) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161576596) (lf 927848738507571264) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288670369) (lf 1144050653250650152) (lf 106115288670369) (lf 106115288670369)) (node (lf 876645) (lf 116012436029500) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 6494019616045590200356) (lf 17248952513) (lf 17248952513))) (node (node (lf 26940786647049) (lf 136347495235600) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 7822338331533634011208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391789) (lf 792726996932493354) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8560118009296671146032) (lf 1138823)) (node (lf 4093992973) (lf 927851479636181008) (lf 4093992973) (lf 4093992973)) (node (lf 100344827939109294114947140) (lf 7822347340931912024140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3162479) (lf 140753863868476) (lf 2885787659)) (node (lf 1990835) (lf 7822320290746845429784) (lf 1990835) (lf 1990835)) (node (lf 123709085573321) (lf 1004399483456716814) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 882782497342455820) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 1080971123154092056) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 9150593953745941037086) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564368537) (lf 116009885728810) (lf 14564368537) (lf 14564368537)) (node (lf 136905641238745) (lf 828755800662409258) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843072142) (lf 954876383787122766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115943859833552900) (lf 9150503894947532996662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 140751649931332) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8560172052492199690288) (lf 2483200005)) (node (lf 11879669927) (lf 1144027563506122768) (lf 11879669927) (lf 11879669927)) (node (lf 936861435992506508) (lf 9150593980134220103758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856897103) (lf 9002947931467330224136) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 9150539907251877609496) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728659) (lf 116010289201200) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 882793497424855054) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 100066497314856) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 1008911876090232872) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 116010288382000) (lf 1007643) (lf 1007643)) (node (lf 17181868268) (lf 140749837697080) (lf 17181868268) (lf 17181868268))) (node (node (lf 417827) (lf 864774695634010128) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 9372062982216054931510) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 1152998479547695112) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 8560226089090658467876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 855785088431390776) (lf 4764803079)) (node (lf 12819161231) (lf 8264852997332330070040) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 6125057699778824273932) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 1116979577059868702) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 1004393987374891044) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 1153035863346249742) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 1008906383028650038) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 1144026463994478632) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 140751649767472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067249) (lf 1062977066146562152) (lf 17249067249) (lf 17249067249))) (node (node (lf 1035927981061849222) (lf 1008893184392282128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 9371873836529263165504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 6493992579054663139336) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 828753594928267302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 1044942872669356092) (lf 22541666230281)) (node (lf 35737416572945) (lf 7600878297068635340824) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434513) (lf 122606285062156) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 765688906493804556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 131954482479120) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 9371810767442782191646) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 1071979317867429924) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 90170691387428) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595987) (lf 1080969474624847936) (lf 2080595987) (lf 2080595987)) (node (lf 869299194036617376) (lf 7822284278442500816950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106994141370981130044981282) (lf 129756532932668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956119745) (lf 8707628904894762926116) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 57727112224777) (lf 918834384642424848) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9371864833728054919240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465828) (lf 6789167505832317108232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 9002803834970951778346) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 855780690384879664) (lf 1335435)) (node (lf 3288637453) (lf 1117002666804314128) (lf 3288637453) (lf 3288637453)) (node (lf 100344827939107644646129676) (lf 8265096220299510841420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177963) (lf 936823494652952584) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624254603) (lf 3342703) (lf 1153035866970128452) (lf 13624254603)) (node (lf 12416606373) (lf 9371846792941266337816) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579145) (lf 1071979316391034894) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 1098955282677465100) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220741) (lf 878301993499017246) (lf 1220741) (lf 1220741)) (node (lf 1556650) (lf 864791188308672552) (lf 1556650) (lf 1556650)) (node (lf 16711885001) (lf 1004417077522071594) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 1044928582776586282) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813471) (lf 1008922875703066708) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 8855364996966898057270) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 140751650029648) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 882795691481989156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 8560226095687728234544) (lf 10000343173)) (node (lf 12819243175) (lf 1144030862041055248) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 8855446078252865290324) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 7674485122781442850828) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 43432789794827) (lf 3449251) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930803) (lf 9371954879332323426328) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 14161281084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 1071944681774759950) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159251) (lf 136352529055784) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 918844280247222312) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 950367285326413872) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 127554087092284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 954846689523597328) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1153049058962374692) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 140749836877880) (lf 10134560903)) (node (lf 855780697633505422) (lf 819738698689347608) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 950360685572194312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 738667308729532428) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361898505) (lf 100059182293008) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 1004399484933111844) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 7674638249566820237332) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349909) (lf 1116992774085738550) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222010417) (lf 1144027563506122792) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457315920) (lf 882806688410271800) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358969569) (lf 6789149506826970382372) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 57727112241189) (lf 100059182333968) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 9371900858127027437632) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 7674584199774221926408) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 882796790993616934) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 1044949469739221052) (lf 79790579942186610048679940)) (node (lf 11216124835161333628944) (lf 9150404799263056248856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192781) (lf 1004396184787566604) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 792710504258076684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788350218387) (lf 139651063988240) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11511308769138242404392) (lf 8265042151815214858270) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1044925284241702948) (lf 2039929) (lf 2039929))) (node (node (lf 1310860) (lf 1144019866924613667) (lf 1310860) (lf 1310860)) (node (lf 1153027619828400288) (lf 9371810780636921724982) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876131) (lf 17181597756) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 1080963973643681808) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 9150512912042392404040) (lf 7181279307) (lf 7181279307)) (node (lf 1117024664621449416) (lf 6789194527430081380360) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359031) (lf 1153022671085568042) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 1098971775351881770) (lf 155655)) (node (lf 3288686629) (lf 927847081589604368) (lf 3288686629) (lf 3288686629)) (node (lf 13893197963) (lf 9371900862525073948744) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 8560081958509419560968) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3211625) (lf 1062977062656868412) (lf 110511187370117)) (node (lf 1378164161762451490) (lf 7822284261949826400280) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 62127843385361) (lf 87970460360718) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 8707655913298387664908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981044251920580612) (lf 864780748853870616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288719513) (lf 8855355976573503766558) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1044957720237375526) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164280) (lf 828753601639153702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399830) (lf 1080973872671359048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1044957721847988286) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 8781442902787499622436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1071953475719888944) (lf 872488965)) (node (lf 4093943821) (lf 1080976068271767568) (lf 4093943821) (lf 4093943821)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 7674701293364533772296) (lf 16175177933) (lf 16175177933))) (node (node (lf 42332338626571) (lf 3482023) (lf 1153055660595642472) (lf 42332338626571)) (node (lf 16443138197) (lf 9371864807339775852568) (lf 16443138197) (lf 16443138197)) (node (lf 1080987069898670284) (lf 950356288330924052) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8892402629997261095088) (lf 8560226075896518934540) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080579607) (lf 927848736225869854) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 1008906378532012072) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007709) (lf 1071979318270083114) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 1062946279820984368) (lf 8523833459) (lf 8523833459))) (node (node (lf 15100813465) (lf 1117015865977405536) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 140753327874156) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 1098968476816998436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1153049059767681072) (lf 13221601413)) (node (lf 16040468623) (lf 1144046255204073488) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 9372062998708729348180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 747685508469276684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 864777994169024542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 122609506451536) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712114419) (lf 792711603769704462) (lf 16712114419) (lf 16712114419))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564831) (lf 1117002666804314152) (lf 1564831) (lf 1564831)) (node (lf 1040479) (lf 1044957720908464176) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 1062953976402378814) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10846928731713944436742) (lf 86864103194640) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 792721504474628104) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 765703200144965670) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 9002947957855609290808) (lf 13355835527)) (node (lf 1450033) (lf 1008889885857480728) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 936823494854443016) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 8707601870102859120652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44533509398537) (lf 107215269134352) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558569) (lf 9371765731446508404766) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 1004407181514620964) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 1062930883168141332) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007049) (lf 900825483422728227) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691323553) (lf 1144037459110920232) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564909216) (lf 140752455139384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018081) (lf 8560036937906308562980) (lf 17249018081) (lf 17249018081))) (node (node (lf 57728185999399) (lf 116553870016528) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 9372026958916594040896) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205353373736) (lf 6789149491433807593480) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326247) (lf 8707800042780114944038) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 801737494722134064) (lf 1204357)) (node (lf 4093992997) (lf 1116998268757737488) (lf 4093992997) (lf 4093992997)) (node (lf 44535388872717) (lf 9150666034429723279432) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 7674647250169005228040) (lf 16040943787) (lf 16040943787))) (node (node (lf 109961364447366) (lf 3342697) (lf 1099008059235991612) (lf 109961364447366)) (node (lf 12282388627) (lf 9371810764144247308312) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 950352989393338382) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 7674674273965792755724) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 900827138058944536) (lf 10268876947) (lf 10268876947)) (node (lf 16711688377) (lf 9371873817837565493278) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1004399485335765034) (lf 15101272277) (lf 15101272277)) (node (lf 136905775456441) (lf 1071947981517602854) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999887088878010510) (lf 1008918479804039244) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 46734412128261) (lf 7822338321638029361206) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 140752455188542) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7010591500505180471332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 8707718983484380266544) (lf 1409392645)) (node (lf 11068316686594471133196) (lf 1008919572671741968) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 130306155323533) (lf 9150539936938691559502) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574827) (lf 8560226073697495678984) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13758472331) (lf 3228021) (lf 13758472331) (lf 13758472331)) (node (lf 16443023509) (lf 9371873814539030609944) (lf 16443023509) (lf 16443023509)) (node (lf 1745107) (lf 122606687879206) (lf 1745107) (lf 1745107)) (node (lf 8255348851) (lf 747685508603494414) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080563207) (lf 1116999920575774750) (lf 2080563207) (lf 2080563207)) (node (lf 1432179870104207390) (lf 900825483422728232) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 679963) (lf 950357389721616432) (lf 679963) (lf 679963)) (node (lf 2097396) (lf 1044936279357980728) (lf 2097396) (lf 2097396))) (node (node (lf 303139) (lf 711652306021711888) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 9371954895824997842998) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 6493884492663606050824) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 8560172045895129923620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3408207) (lf 1153052358302613552) (lf 1105927)) (node (lf 12819193999) (lf 7379409281792660979736) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 9372063014101892137072) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 87970325954572) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 954849988058611742) (lf 101717107957927) (lf 101717107957927)) (node (lf 729111) (lf 130856850292846) (lf 729111) (lf 729111)) (node (lf 16712114405) (lf 1044913185855340558) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573028832560988180) (lf 927848737836482614) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325175) (lf 1008918473160097832) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 1071979318672736304) (lf 2089183) (lf 2089183)) (node (lf 9445881518900173848766) (lf 1062963872007028816) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10847144912192639614982) (lf 918821190502694928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 8265069192104676802624) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 140748226887688) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 8560081975002093977638) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1062953972912341052) (lf 1122313)) (node (lf 4362477585) (lf 7084369463003828371480) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 1044957718224109576) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695729) (lf 747674507984289804) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750792) (lf 123156241842192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279136297) (lf 8265006123018195828766) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826967) (lf 1044957720103157796) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 765702107344224292) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822186296669536392) (lf 1008911880586788928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197695665) (lf 7379562420672666271798) (lf 141300197695665) (lf 141300197695665)) (node (lf 942181) (lf 122609505796156) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 6789167521225479897124) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727649128485) (lf 139646432772112) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 8265060189303468556360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 8707610875103090622472) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178801) (lf 7674638261661448142890) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 8707691961886615994416) (lf 1204359)) (node (lf 7315365931) (lf 954873077803057168) (lf 7315365931) (lf 7315365931)) (node (lf 100344237589254090412032012) (lf 8265069198701746569292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 8707691939896383438856) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885804043) (lf 3211631) (lf 1153029269497610302) (lf 2885804043)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 950360685974847502) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 936825693676208140) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253525) (lf 1116999920173121560) (lf 1253525) (lf 1253525)) (node (lf 12819259563) (lf 9371954882630858309662) (lf 12819259563) (lf 12819259563)) (node (lf 15101272265) (lf 122606955495466) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 93469226270762) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999903581552427150) (lf 1008919579315667022) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 140752455237700) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 8707746005082144538672) (lf 4630683653)) (node (lf 12819243179) (lf 1008922871206674448) (lf 12819243179) (lf 12819243179)) (node (lf 1062963875027697804) (lf 9371954909019137376334) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574799) (lf 1153035862943596552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17043571204107) (lf 3375481) (lf 17043571204107) (lf 17043571204107)) (node (lf 134152365310100) (lf 9371900836136794882072) (lf 134152365310100) (lf 134152365310100)) (node (lf 1744981) (lf 122607358967856) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 936836692953399310) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 100060054863912) (lf 10268893319) (lf 10268893319)) (node (lf 17114341567) (lf 1080969471201902632) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 122607358148656) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 104464342564924) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 900803493189845008) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 7527172407557188288576) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 720654014831771656) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8707800041680603316260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 936849882932019256) (lf 2617368583)) (node (lf 16040583335) (lf 8855148807692109463576) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297862) (lf 950352988990685192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 6272631652368769122316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854093) (lf 89620398407696) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841255) (lf 1144001175226744862) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 950352990869733412) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 765699907515662356) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349911) (lf 1008913531129298998) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356260921) (lf 1008919572671741992) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 140752455073840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067233) (lf 140753058922600) (lf 17249067233) (lf 17249067233))) (node (node (lf 26940786663461) (lf 1080950779503951888) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 8265096213702441074752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 6789140484234552836104) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 7674674288259443916838) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 1062957271447273532) (lf 40133852274697)) (node (lf 62126769446953) (lf 7822239225953552613400) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 950349690724188172) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 8707628891700623392780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 136350381572112) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 7527172388865490616350) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 1099000915631702052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 855774099891798052) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595979) (lf 1080969471201927232) (lf 2080595979) (lf 2080595979)) (node (lf 1153027620231119024) (lf 8265006136212335362102) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 129757338239036) (lf 1892581) (lf 1892581)) (node (lf 141303419248833) (lf 1153014974101405732) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31339370061833) (lf 927841584031383568) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 7822347338732888768584) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 765686707470549000) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195187) (lf 1153018273038991402) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 882802288551755824) (lf 1597579)) (node (lf 7315267621) (lf 1144024264971190288) (lf 7315267621) (lf 7315267621)) (node (lf 100344827939109294114897932) (lf 8855392030659290234956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 1044909887320457224) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476787339) (lf 3375473) (lf 1153049061109858372) (lf 11476787339)) (node (lf 12416606357) (lf 7600977376260437671960) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353737) (lf 140751649488910) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 140746884087820) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 864780749256523806) (lf 14295408773) (lf 14295408773)) (node (lf 1458346) (lf 900819985864507432) (lf 1458346) (lf 1458346)) (node (lf 14564270233) (lf 1044951123436044330) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 1062942981286101034) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 106113677910169) (lf 1008922877850550356) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 9150512902146787754038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 140752455336016) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 936838887815741476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 8707800048277673082928) (lf 11074084997)) (node (lf 11879637135) (lf 1080987063388209168) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 9150593983432754987092) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541540430) (lf 6493920523659648335884) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 14966587452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306045013) (lf 140748226936846) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546503) (lf 139651063988264) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 927851479636181032) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1004410480854859824) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 129753110380604) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351717) (lf 1008889885857349648) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8855337980866691924032) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1152999579059339272) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 8781713118765142343716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8707718987882426777656) (lf 11208302727)) (node (lf 1071953479747289230) (lf 864774695634141208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092016033906830) (lf 116007604027400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 7010501415318493364236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44533509398543) (lf 100060054863888) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925142) (lf 7600878300367170224158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 1004403882979688484) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 8707655917696434176020) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 1116999922186387510) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 1008922871206674472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441441) (lf 950373882933149752) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358969537) (lf 747687702123823140) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 31339370061863) (lf 105557411561488) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 8855446067257749012544) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 8560027915313891016712) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 936839987327369254) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 1062963868517138492) (lf 79791760533807327459983364)) (node (lf 16174817457) (lf 9371765728147973521432) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 950356287794053132) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 7010555458514021908492) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 878288798956634136) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 8855337962174994251806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901717) (lf 950356289538883622) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 1062939682751217700) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1212556) (lf 1144019866924638272) (lf 1212556) (lf 1212556)) (node (lf 565315) (lf 7527172402059630149686) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 17180647484) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 7231916400593078714404) (lf 3195139) (lf 3195139))) (node (node (lf 1400875) (lf 1116992771199516688) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 9371873840927309676616) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 792708305234821128) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 882798990016872490) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p33964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445628c9114a23f04d40b6511b8b7e1d22367c13902d91b1e36386cf0b111f3e43c87cea22b1d9c2b351138e1243d643b8879118138d61af8e318f9238be46688149c5704e437b82de9c4f14442624e13872e13123eec2f70a1a05422e5c0810fba23143ca45c98b96172427b4deb8dee1d2a035c1b90b9601aa6eec8c10f8b21e43e24dc18b3e17d26dec5a10be907062cf862a835f06bc0e048ad858216ec4564c6d8a3a13da2b5c6950b3e17142fa41c9835e200c40388c511361f743eb81c9038e15ac00081c098d3138487a480f9136203a456c1af03b20722162c02f1bba0b1471882291c390b166348c6d058a31ac4568db2905721b441548ad805e37741138e1c858b370430588ad005e37740d78235047608e46f58e331b7a16ec02b82c50c56162c2d4859f1c5638bc01c81dd0382072c6fcc7890fa537060178ddd1bf2083c70e4c6b885214ea633c4270a7522c61d98022915f0dfc25c8392915b38140178ddd04363872392c67d0bed01ae03581d48e3b1c742708724911322d444447a1918e1e82441c8cd116d1dee3bd80088eff1dfc004480d870e14ea404c6690bbd1fe645688c7110d1906320827c874b0e0c21883a4872b0dfc2cc84b907291fd6212853a805f00bc70281b70fea070c0228db3044238723fac02f1c0a16ac71882231c391fa646287f48fc305443c9c7930f8d1ee689188b28f67019c27b479187060e923c7c8290f1b226c4584789918a1f723c2c5bf0e2217d23c0c7850fc11df62ba878f11051abe304853a8c831f7446287ee8587231c3f4402f805e4454889910d1c56190471a87b31c2606dc16180450386169471787031c3a370425c85991c260d5c36288af0f0a203419142c3858600ba320c02f036e16bc0e18045058736cc70e8215046a37e2017c02f1c390a1607b8284805f37ac1618e27005e37e43d98e1306ae0b040d8823b047238cc6de85bb00ae073c3ee877d10120c8a2ffc7890ff100be0178e350b5e06dc2ff42c39c3a00bc71a85af036e0b0a2ffc2151b660ef602281c2858b1a6471b402f9bd61ecc70981b7223e0b047138e1d005e38bc2d282c3838601146d98237223500be3d98e1303ce16e4381858f222637043c085e30776448436288ab0efa1f743d98e130e06163c8898dc103ce16e43c085e30776448436288b30f1a1ee44588789105222bc3c2880d0bbe0b1416182c10d7600bc1e583bd1c550f2e1c1804d0b620e821ded1131b820eec89087b31c26079c2c78c6b18ce0dfc01b83cb077a0e5426c88670f22214446785ff0c3238c22ffc89510fa19842dc858f036231ac2d5862b0bfe181c30585751c6637e4357910b0e7619041fd8442805f444c6e0840b005e38ac1bf8037072900be3d98e130582389c8898dc118d20e0c02685b10746131c289850f224e00bc71851278cc2198c71b8e3306d21d1e3a38778a24312dc25c8e2b10170e0c02685b107451e063d98e130e06163c1608e272226370444288870efa1e043ee87b5101622b436284b7097238ac1c1804d0b620e9470e802f1c62085c11b8df8805f38742188db3064600bc70981e70b7206c41748105000e072a88fcdeb222637043d98e13221a38ac2cc84b9223e38bc38191210d8944960d881c8a2471e343dc512183ce16e40d888ab0efa1f740e4511fa22644762d281b7038601140bf511b842a37e288cc60b0c55444e0db8049222638c42d581c2a22f1f7c3fbc8c70fed445611e8e26839b06d40f382bf0399444e8898db302f2372a889c22d1c3907360e680070511443e28884c69c1f1e8c413c8b5104d1ece8868e2b222600940248dc1053a0aac7078e35036a03dc35884b90212443c3d95113a21a38ac0db81c305520a74155858b1b82383c71a911181ee12e40da86b10d8622ac887c77d0fea0a2a886c1b7009a16c40e1510b8366015c0e55109919a1f22882c4d90f9622f44335103a2124414881847908c628c2884d1092206286c2338a14a21344245f8846917f54426240847517d5441e17a82eb05ee297284cc2ef05f229ba834d069210a0d5c84c5105890e11ec2378c18a2072884513846d1425440602985b9039543fe051853aa1fb1624323862aa1f71b8487cc70b21ef0d8445d88bd103143d62a5855f0e9117662ec8ac91602175c57f45fd914e20ea2ecc5d915aa175456945d98bb2176c58c45fb8bfa15dc2fd50f38a9612bc28784f6a1e3078c0eb8ddea1df152c28c87710acd43b62a5849107fe1162875c54d21a543a669f8d3d09ed0fde873865e839b16e40e643f187ee137c1f847458e8a1de2873c60d0a754396202853aa1c7147c0b750e18a3e05c286fc8710bcf232442e45e58bce15ac2f250dd87f6105a86dc40708bd43662a7853a89a3135c268873aa1af15341d783ff091e116286ac54b092a434e1d7845ca1a3152c24d8562a19f0ffc21950cd8a9e1bdc3a890cb84a60c72864c5490a1a049c17b818b218f0544862c7c9119a1ef20b9c73b0f9e21e4469416982e6138c0b44857904a231c42b50c38b6a181431d50c18276065a85fc6210c52162285ec50d05e21c2285dc199032142e619390b0a16f199c3329086a16b150c27d853d0ab142ce29f855b08fa11fc52250b18262061a857c53f08fe105a856c5430912141c2ae50ab8a7e150c23f85558a0e1552854c09d0a75) (ReplayFast.packedGroup 6 0x116222dc54d08b5115e2a6845688bb153422e445f8a9a117a3a8c54f0ea11d262a787488e9b153c3a641958aa206520c8c5510321064e2a881928e97153c3a5474f8a9e1d3a925c517249544fe0cd913ea4d71bc435c50d18a2e4342860c551218149a60119137026605aa933c0a501e149960a0834d032f15440cb44c78a2612bc09084c6a4c706142998442a4c304ac2aac5070a8605448c68554a4bf141c85a925d8fc221ea92dc7652421496601d8088a4af04ac1654399895e1b5c1cc511b8dea446a92ad25124a61cc28efc4af0242477a929c61d2389494631186d90e69493e037838907dd493625c8d50a497152c24d8564a45709e433c484990f22122897c3a921ba0f4c8978842a32316942fb513b862204e48c851218a9e448243bc85d07a11f062a1913b10ee21cc43c88bd11821f04915483b914e134c41d83d4a457143417c807b0bb648aa924c3f107de16842e185f48ab3150c2ac524789e60fd2922c2ef0dc61c22921c50d05f201ec2ed924182a2377438548838a92049c0c3484d9106213241cc8bd107148fe8c6814aa477188c91d523d8a160542915d22b02a148ee30e8588a1a7193c86951678eaa459a466c353240d232e466854711961cea8b3c54f22cd48e687a870aa2eb1bbc3699174a247448c26784cd02e548de17792358dc61c2a919c6150e61488e28a9222a463029420d50d38aa2034486944bd895a12f22b3c5510a3606842b3522f80f203c2916c0791c1947662a491d8a457135c385522985ea0d82451c67b117622f445152278a26482a912c2e704ee0d8290bc1b705651c8e39185c309ed1c7e3a986eb0e3d37ae2a787531bd547f6159921705691f2619586e105ea1524093850d23fa1f223c5c00910da1e2a261c3450985464e2a49192a4471b6c8bb5221824e053a201c4030a75487e1a49206a43b01d40a850b18a920cb4858521b8a9e37aa90cc34122c5485e02481c2a3070ebc8c152158bfa1f0a715c70b0c6e38ac45f48218bf63d5a3d8c8210f61484e466884ca4231b4c39741538b7e197a0a5c153099e052a3e3c7c70a8a11144108854a41f1dac8de52078a9e481a906d1cf1029482e25784c6a2fb12bc8be4e13895e384a904c5db0a1201e41d4846f07a90d7e194835ea40f1d54326874c9c5719e4452c8a71149130e1468e2a87330e6426152058db21cca901c54f0ea61bac3a544c78da2131a3fec7fd119a480640a8360a2ef12bc8bb51ff8eca454a8fec8cd102a22dc3de83610e1607ec0a851fb892e43aa8fcc6270e6538d62a48e349c570c0c71541738a8e05ca8f3c50d23cd47de8ea8708a273151c89c51f58d761cba8c3c11d0045048e0919186a3e715440a08196a3e31db413f8376a3df0ffc29d51ed87f214ea8f5c0b102fd1f263e488cb030e14d439d43bd877a0ad42d782b0a3d30c041bc51e7829e47966ee8708a3c70a3416ec319046a0b6e16d84f505b946768ce870482e705cc0c351e18a9e1d643a551df8db6131a8a0c551228137ae1a28deaa3bb146c8edc1390606466a8ecc1871c6338c41b051d7851a0c0c15a51d58bce22e2887c4af221d474e256838b0975474601d80b2a39f23343fe51cd8ca647128e5c72f23930ab40bd51c787522196466886509b1471637886f50b11470e2d3862aa38314d48a251bf895e046428a84c6a37b152c24f85170ac546ee334870a903f208440f51b98f7a45340a751b791a2214e4538852a36b01dc0a851b38db61cba8d8c30d02d146be3b78566a35b15441a58190a3571d5c2b351a98a12469e2ea870aa34b152c0ce9140a3470cc41ba5143896614ea14cc34106360c7414c9142a34317142fb519fa152008a8cec4d307a9466e08b816ca32b15448ca51998a0612142ab519789da13d48cac335032145be40a881d119a21e43e4887722de061a8c9d13b024e21ec0c387d190421f428c8c28d0dde0d0416f47ff917a1ffa8c7c14f231b21cc8c5c8bd0f81462637686e90b11461e08980229c6b38d40c35185902a207446688790f9221dc0c385290ab138be71788caa177154409a83472175460e3258456867f153c19f8190a2bf457c3e446b989661ae28c0c54f06961d428bfc4af098d45f61cb84c2a2f712bc261517990f221da8bbc119098d45d6182871ea18b181c33e81c0812343140a7408f811e002c04851738a9e0d4c3a547258b7e167c39251718c5a19e28b7c4cf0ab145b62e7916b85ca1c8a8b4c6530cb216228b3c64d0e9145961468318a2c70a3418d51618a4205b2891c5472245457e466886ea27f154419d913ea247156443788cd0f92232c891515d834e05ea894c501095a44a21dec17f077a0ac28adc87710f2207288ac54b034e44528acc51d0be21c8a3bac54b0a321dd28abc33306f1455646688caa2a7189c39851518dde0504146830505bd453e2a386e706521cea8a6c0ff02f5452e43790b4a293045c0bd5147823205ea8a2c5470dce0cb439d5143840a16228a0c343227f05040c8513d83a60b8a3bac1a90ee944ee2838558a2731cec46588cd102a0d7a89bc115021a008a89ac54b222944ce2a58566a2630ebc1fa47758eea159a42ec85d225f232441b485f917a217a896c4ad09f612fc895d0df216944a625f9127829e217446487bea247061c26b873aa2430d243a5475f8dd6153c3af83370e95)) (q (ReplayFast.packedGroup 6 0x4e1e17c807502954e163138432a707462c43990b4a70314742f883eca6ff1cbc39886210b4e47129bec09f00454dee2cf8734a6f321a441153778b4a070a9bac4990c9e1aaa9b3d3670e694dce14a858886730c0419c91f0a43b0be490e53718e5e0ccc18d82a126b54dbe85a936da38221ba9b5c49308b54da602f9258a6cf1a5438e534586660c6a8f0c0410f2120369a287590e62169c2a783370e9a0c748f086070376139c40691c4a6cb19343a753638ec60cdc9b0c64d0e994d7e87a90b4a6bb0c3c9adc27f26b30ccc1bb53578a7a155a9aad15f21694d4e3b49210a6a3173c33c534f89ea065a14bc29700450b7618082dca69b20043ff87cf2697233c85853498dc21c229a3c33122c54d163ac872ea6870a8418d5341a1ea42f216ec331051a0b741bb533f90ce20ac1c8533d80ea4ce417c88c10f8a054299dc0af02fd4ce617c85d70e194bc605d92f108894cde0759335814a05fa999c20506394cc605d80eaa65f038406d92f10835232603a88c88caf20b43ed46518cae19442c4532d8b520e828cec0bb23394cae25d928f083d475625d91d50e0920be41788c0a5f34be40c25329838e3f5a993c13701193ade05d8eb6a64b0cb47a4532390861c22990d2df02fd4c7e27883f4a63b0ebc22b531b8a62106a98cc84310724982929c62324a54c5e37486b8a62b011c1cf531389ea05b2988c0b100454c3e023930d8b5a0e8a985c53d09f611dc1c5928ca613065c983c0c50196008a982c5db246d23161d488c4a19f124c86753038ea64c063758748a5ff137c279816ea2e302d406d917108bd4bf62d88790a5f7214c43a52f989aa110a97bc46522594bd635d8732a4d304dc93452f38c6e111c22284d525e314cc0c252ef875e129a976c5cf0cf54bae32c86530d8d4ba6303862aa5cf13c422f52e58eaa486a971c85311a21cfa3e3c12701761f1c0a752e1a31e155a96fc04707414b763278456a557462c95552db819a063a96cc09901654b5e1fc8414a5ab127c969c5170ac94b461d480bb255620e41ea52cf824205fa966c04101154b2e05a8196a593016c04548c581762312963c74b0e920c94316818b088a4b1642987cca5871cc4397853b0b4e182431552c1885e02ca95fc6150de7029420f42918de60a4435c52bd8a621ce295dc5350e754ae6101831ca56f42a405951c1a2124554858d1c121614ad628791dea5671d5c90d52b18a1e158a957c6e10e71377694e8ddd24694ab601e808aa507197422d485d87ae217425d413d827a4a0a955c7cb10a22312954d29d1bba42f294dc32d25364512953c03b0166005404552a58c2a19da951c6e10e754a868738455081148d617892348e5b1aec396529f8a22477a94ec12b05e205428cec3a90885231e2ea919c8287050c463529b91a61f3c0c552998a321dc42b152978a321d9c2b152958f2216a42d68732a52744244378558a523437c25d528f908e2182946c4bd0bce21c42ab48778a820e2c43b84bca51704ec011528986a6480a943c5070ab94a16271818ea5070a3c07e52818b5a0e8293fd1d5097549f61ff8456a4f714cc22152798aae437c25f5277827603f293ac4c907960ae2939c78b10cd49c61e28864a4c7168c1d05261a30a1c128c1c1512316460a8ccd0f50ab9461626983d0a30721cc2ae516f90de1572896c3fb0881440614682daa1fb012c1d050f1884214ea872c637088143362d1839ca16700a408080810efe1e5a84cc3af07d92326176926080c3018427b48c7827a008a462c54524c522f630390fc9177150c85948b58a864612453c54322dd227629e912c86bf0bac1af489b8a9a439244ac3412199224624b9182911f150c8cc488185ea4262142c1e121e106d60da828490f307a488041898a9206220e3c1b1038d15762a1855c851306d41444287836a0a1a145c1b50515072e0d881ca839f06c40e74201836608021c8c37f07210e4e1bf83928887151422144bf895a12fa25dc4ad0975156e2a1855a8e77151c39d418d8a9206320c2c5490309062e2a4818a8e7b151c39e47398a8e1ce23a0c5470e8111262a28448888f151422344418a8a1102222c545088920be43c882e907b21e441e4783916a1e0a3ccc8b50f311dfe463877e904b231c41247b5918e1ed23eac8c70fa921fe4638890908f229c42347af914e1eba41ac8bd1069210e45e88ba9027232442147ed91921fb23c3c8130f0d21f6409889c90db204c447482d902620b2419c86d1065216643688588f5321b43d4479b90da1e6a408c89b1021201e44d88068f6f226c3db4869918a21a21d6c8c507591dee462877a90d7231444a47a5918a1e922bac87f0ae921a643e857490cf22042ba44d990d2136241ac86709b120be43584d8875b20bc1d6483390660eb2418c83107591e1e41a83ac80131e1c00447838f060022937c131030f15240c345578a86155a8bec51122f949b60cc813503211cfe2a3873ea17b1b8c85e50b98a9242e288dc54f2235434e24b90d2a3bb069c8ee433f83360cfa713c4af1c4d46ae2a791aaa35f152c8d74395806e0e520c7c551031d436e2a690da873b0e0c1ce43a387060e8a07ec4b501f9070e0db81c283ab06e40ea45698a9615a22b2c54b0ac9158e2a58562899312bc26444c5895e1312204c38708110e7e1c1839e87430e0c1d044598a9a) (ReplayFast.packedGroup 6 0x35a2a5fc3552929363ea5f8d8ea9931e6c3ec457f8afe18aaa63cce706ae337aa62c6a10501530e34a8280a98332b465781d9197552fe6b383571b01529ea538c6f03da33baa53c1ef294d52f62e294b8a93352aca4c54bb995a075c0f78caf29563322a5cc6911b8152de1f4808ca91b51f4342948ca96b337462d81f51a8d52ce2e281d4a963017c02d825ea927524c6c054af8176322a2b7c56f051152b6a568d3319ba076468054ada95a33540f58d02a95b077c0eb8cdea9571714a54c05f03a949060939240a94f07ec62954a585563372a51c36706d2334aa50d4a11a02316c0ed8cdca94352840eb81e118a5528662a81ed19a9330e6c783731985527e31b8dab06e6333a861c43f21855276a4e949f19aa07bc683549f83c6075c677549d99ba351c0ee8d00a937350c34b8d56a93351f413154979bf252026accd591a6e0d5c6995495a92205faa49cd6706ba355aa48c54b0aa2045c0d6548f997e32dc1ae8cba857b014ca3d4287857a0a1aa46c54f0a961de4a45c6d30e6551be2a6855128dd52262a585511986318c6ad948782c206b26acc35906b63562a42c669290716d42f0548180ae51eaa3fc057038d51f62df854d0a9e181c33e865ea8f716ec0e54b3f96862cfc2328b3ca8f30264069547780ae16e40e5547588e612245ac5473855205faa38c2af02fd51be04c9464a8db156c2ae85250996110a9abc4fb26ad51ae05d8b22a8d3072c2f0946790da1f9aa32c05b01a55186a308d611a6607bc66f54638a3644ca166c131065a4d341665461a8c2351c0f98cdca8c307ac0fc8ceea8bf07bc0fa8dfc9c1f00cc1c88e0f015951763b69446a8b70204416879ca8b306940c05457875211ac221545581a24992a27d44f17e211ac60c545188fa5142a29c46708da2fbaa28c47109062faaa27c46508ee2fea289c5130da245ea323c647076a115aa26c3e30b4601041d1533188d24cc2995c4fd2655512e281855ca89339f47bd822b2049511e30594458b5618aaa21c5d70baa2d0aa20c119098950fe341862a9c2b38547ca8f6703ca377a70ace1503b207c46f64e159c2a076c7ec53fd8a0a4ff42ae543d914a21d29fed3fd10e950e66358730a82b16a42d687349bcb37940f781e303f637426f2d41503ea07746f24e8ba8723a2c8155415a82a3752745cf8b044e3a2aa1dcf89044e3a22a1cd4391f52087474f5439843608847354e659cca3e8474c821d20453996a1c8e8504363992a1cc22704423e0aa1bc6290e615086a108f771cf2089c8045421a84208541078e6aa84350847d45419a86e506473a82131cb9506610c9418a86f3a6c7d18211200950d6a1a8215044e3dd2a1ace77041e399aa19c50508fa4e6aa18c1dd03c63deaa17c67d1b8150b621784a6a857056c044502f8032006c8e24faba05e50ac7d582231f3550ae10d821f20dd40be7be902f04524072a14c5ab038549e627d9278a84f1ec443d515f89f6457aa12c2ef2825508e2488562a8433a7ca0fc211201106ae0d591aea6f74dec2fa541d9c92083c722541b9f3e3a5c10e9020a83308ac7b85417829203c287ad0f50e1550560f48f5aa82714142eb92390ab150462879132a81f503c23f84891549503e4e0847d137150360cd817ca81714142ac5409888a14942ab54078a7e155aa02c0cd018e008aa01c507090a01dc2ae918d253950061c085b7106622342f053ff82621b8c282832d271f4e448d3d36d0ab1466628284832332469a709c51122fa384c35d80ff271d4ff64528676a7f74eac43841098f6e0422295c7cd10a61f2c2a4852aa42b14342ea807702a248541eb452b81760ea441a852b08854fe6286814ea7ef14c422053f5908621129c7c6e3271d4fce2038022a7e311742798196a7df144470953ed8c1210229f5c51107e94fa60218047098947363a591cd0e990ff629583fb07fa2194433805510654f9e2838558a7cb06bc2f093e390da1f6a9f0c5ad0b114f7e27184f307e54d569aa926ea7bb138c1f7535fa6be42f29edc76d22a54f661298196a7af1b9c16353d5833605ea970c53d09f64b829e9c13b03214f462f08081279f1e6c4465197a32e1d2a9e6c451094d4b8623f92e0a79711949e4c3fb08894a2e09f928aa1cb11e41fd83a921c94f1e27f850915294f16199837a905f20bc38551c78a8a471a9e1c0d1032547de1c591f70975160e2c1862aa65715041c5932a812304c4048926ea77b4ef49e293c31fda089c73853c5840e087410d8e74a787083c1088e7ca77b4ef47bd8e59042a3db29ded3bd1cae08847b853c1840e087c10d9004a77f083c1099024a77b082c1048e5ca7074e0c0a74ab18a0a2ac29ddc04b0f214ee62938558956313fc2868ab0a76f150425f53b587ca0f6427b53b38b86170427b53ada75a11629d8c53d097d4ebe27d850109fa2a5a61fcab50a0e30fa9d6c25b08ad4eae409841aa6f716849bd53a9841e086c7fb53a78c4e02ca9c4c6e72712155a9d2c6e10dc628029d1d18f21554e86095814ea73f0e2c25e539d8dc21b8c5d4539b8e1243d687a8556a7331b843718a7ea72f1b843718baea72b1434421918b0e16135c0a75393893215a29c8c5290a4e05ca9c7c12b23cd4e361d7849707e90e6e244855a823f0e6c08f8e26a717117426f8562a3c347841f65389919621ba8afd15f26ad))) (q (q (ReplayFast.packedGroup 6 0x83c63a47ad83ce07640f28d8719ce535463142e3864a0b8c11c831c85c70ef42a78c510a9a0b8c5ea854b17c6154457a8ccb04ce13743d6891f142211cc6568c9b29225254052809b01da1ebc43a935717ba4fa4262842d0165247e1de8c5105c6337a3d6c3bd199631441718cdf19210b8e192893f18a20c941de8551193a0b8c56c831b063a0a4c1018ca10f5a15442a581ad1b4d1eb608b85510a960ef45778921123e1534575826709de13740b7816d00de52544e580a5007611cc07880230f5a1ebc042883910ea2b1c574935724122bb49058af299430a841408cef0e5d0b8e628832509da152c277855105c20b8c181829f293532766288325077a458c19683250a9a152c5b98b77063a08ec11c8c9d16f227c405d847319361a8c6504c9d865a15345b98637193a02ec4f84cada95e08e46594c51864a153c2a89163063a08d46288cad26e62b9a656ccaf18a20c9418e82350472458c2a78cc906e652bc6568a0099930c9418e82350472458c6c98da31a1532be6288325063a08d48b1854d0a9e4dcc5d04cad86de37e2628c325063a08d411c823b22c609fc2a6938f065a36846858373199e4f845918cbb195e07940ec81e718a232b4a6a8cc8a7c352bc31b89fc9a1715346508d0b1ace4f84a3589dca7c307940ec81e729ed4e3e2a68551271e4dcc56f538f8aa24dcca4f8ae2a6e736846d18df986e6369e65d82c1195d368e6b382c11a1536861b78d9386da334a6c7c63701763272665c32503fe0c7263accad18ea532c6654d2d8a9a152ca164d2380de03c266fc54d0a9e154457a8bd501762842651c2a30635315602294e0927332fc665822919590ef649c83bd19a6523c1aa82810d3231bc39982a702f50ef66328939297e0d542a584ef0aa2137462a94931ab2337c0d69491077a05bc1468317007651bca58825f03aa15dc0e18ca31a0f1cac15c4cdf927231546ac949306aa533ca4694d3062e1ccc1528ca3a9da31cc66f835d19b931960de81bb063d0b3637382cc98ab24e41aa854b09de154426e81ad292205bca5f803b12720d541408c6f037a0a5462a86990d1a1a7c3518733054a328c6398c64994714dc27584ed013608d410280b30b9a10cc1c193e098e731cc68b82131aed31ce10782291a4531966718cf3298e085c11b8cd898ab31bc49c8d8f046e3604696820f29c633ea309c6130b112cfe65b8cbf043632b243cc1b110f124e659f8939297e0d5426e8ca3290e0a04a488cd518aa31bc63282a122fe33bc6858cfb18e636840d8802b1b2621e467bcdf9035d33be34c873299ab0a746374ca3927205ec14f8c6fa99a0c6a632c69f0d2a33ec6d382291b013156629869f1a1633ec0ed8c7298a7315466a8cef03d2314a62acc6518aa07746374c6583b607d46834b3f927208f449fc235063924e659f8311060a24fc49c8ca318ca2cfc18894bf26d233dc38c8d5698cb2cfc1888939194652fc1aa854b0aa231940d68cac98cb07b49b48c649ad7017c0444c6599ee1c646394b3f9272328c59f835518ca0a8414683151ad60584a5d8cb69ad733dc2e2872f29721cca67bd4a72969328e14e8c658636092418f4b3f927252fc1aa84eb0a9e152c26e949d0ef22cfc330800b004a4fa401d8047008635ac348872b0d2e0fd415b828d03aa16cc6518d93035e1f6c4368ce918ca351c10d8d7298cb31942f04ce99a86086c6b74c65879e0f1c6324ca399ee33bc6518ce919da12e41e38b40927352fc1aa84eb09da153c2a589390022004c01d8045008652849c7949d0ef235ac30e867f0d221cac31185cd26e60ada6b5d4ed1ad6368aa4ecd5719f6086c6c0493992724e3ca7c8939271e0c441aa854b0aa21c64a4e82a9293706b40bd538f860a0c4449fd2110eca153c2a58551127e09c45948a6916c62b4c5b5812b0a0e0cac373938e927f0d54a528cb6927722d41b04939a9f62cfca5f835509d6153c2a584ef0aa21cbc66982ad054203f418d831f0376026c1a0824f062a05840368023127e24ec48c893927fe24f259fd4bf06aa153c2a5877929ea526c59f94ed1ad7088c10d8cf2967f52fc2a684eb0a961374348872b0d2e188c31394fd1ae635bc8ef83a5167e35aaa7ed4bf06b2082410d8cd9195a339c18b8179056d526e2a684eb0a96137469b8da30d221a5c311949b0c4e351c8ef83a51a7e2cfe1f683c7167d53ee1aa854f0a9609a4a7c87791a6e53d46d18691293953d614e82a9055653d2a7ccd0b1aae075c0f081e329ef33ec63994d51b4153d639982b70c46070aa79c20719c553c60d68cd2a9df32fc659820f195953b66bb8d37043e338a1ded4910779534e276854f0a96137433f94d2a9d705e415c54e99b0234b41078cfaa9c7538ca5f54e7838616aca72c5af0e65538e02281c3054a35862d587329a07340c6b08cef03b2341a6b0c1e703e63352681cd031ac2077466f54e18b5e070aa65c045285152962a585510359368e6a58733045252926accd592995364e2c5859d0b36165c6c98da3008e0e92a64d4c9035d537e2d294dd808a070aa6dc6b1051531e6a6c8c81190a086c63c54d9a9b233741108ce2a9b308741138d36a90f152c2a89486a9af52440b754d58b4a5342a69c7790e561c82a5fd4bf02f9534601f81c2a99f094418f54cd846e0c7a9f1d3e3035d532e69d8d5b06ba) (ReplayFast.packedGroup 6 0x4cdaa69d21d16d552fe40694bea99f325439d54cd8a7e4f9aa63ca4727fe27f2a5fcab915824ffc53d54bb84e20d82a5cc733288e0aca898c517092a44c2a5ac32b1196133c87d54b18a961d5ca5354a591461c2a906c361241a0b1a8a2d10922aa529289cc327024e0bdc94e90bd116e230c884881f228938d61958e350a6a44e2a56c12705ee20048e787c50f9e20543ee91458316036c1b040918256053c04887bd0a6a45548a254a786924b0c273874aa93f527c79f48a1913e22848aa88130e764c6e293931aa1e71be41da90f291971b84195836123b2205429a88caa7570d848ec88170a5214cc9d554a58656528e95185351105528681585612041527e848856120fd526607687ab292b44248aa81890a6a4a8a880c3412201490628682f70e15419e2ea827121f53b8e28692409d1f15848328e8f0e560e940bc906720c212e47715493890202ac30c8849883e19ec42488a8a92311e42408a02a91f3e148dd8ff2a91b1b8c3708b7ca9133fec381900ca90f0e1425884f6a8df186433b491d89fe2472a35cdc10b3e15fa823d46b208e1a4c826546b8d3a1a5c8225463848208f43a8546199de14549409176a4d3138c934545f846e08d41704e898526517a71fce89097238faa2fc13301f9514e80f8f7f045240da989c4e12625427e1c585db213d513e80f902909723b6aa20c3b300d950ce1fa83ef0b461e42a17c05b00760232a16cb2704ea27ea715c48108fa119c51745ff8dc238aa2bac6bf0d7a0a2c2ff85748e0f1c1c266870ca8571b84a12c6370e7e46dc9e4527f8a8213fc2ea838b123b49fc386491b9236247401153f3a26613848b953e18c9e43aa9e3c17b02fa010c9c753bf8a2e12542b2538f863a4e1610180b2a70318dc2338676a6e7151c8aa88650a5a4a8a99cc541273d03e609f80f900454aa62eb85d514c14a863719424a43b143490e529d8a1a4aa294dc50d267137762868ddca51b04c494d487789fa21da93cd451289d49ae23894528f0b16843c25267807a50aa91ac1f328bd482e29e9278a32f0d2c8cb51bb840e4efa61fcab1187d466e28692348f0f143494e438187021e1a1d6c381075920c61c0883090670e044194d878a9e361a260c5ad098146562df942ea32714349e3517b868a458a8afc34322c522462a78890a23f13ec29e928c833f04d40cf44c58a1e1312874c1a728c506ae28d81aa873314441cc4df9852a49aa6f6c7bd23161e4c8aa881911861cfc8dd83609bcb18dc9fb873c9b4f117422d83b727e5368e0cc817a833f067c8ca4da188d60ea42204d938a7602849504d8b8332447a6c4c5510a75361e25883850a421bac27b4d858ed21b4c39a4d7986660dd26b4c0a50301356e287917a9aa702ac9954d4b824205ea693c54d19cd337629f9432850b379466e82851ece07b46f64d0b87060e1428f83f29a0b1cec681c4d7030d340603a8554837f06fca0c82292869332637b8cc899eb124c679c383070e4e12677c515288133a62a78ce7870e12c429d4cdf8a7e11941fd93fb26ad33766f28e071f06076c7e74cd987060e149c04ccb8a4212c41c286ef199304e427b4cc3a2be061a38fc6d30a420c4438f4caf85ee4fe2656c75b260132a624b90989943499c0bf44c189820e8a64cc6d10e5d32562938535232531d6a75837498a70b8c5758c7915da0ccc629837706ea1caca754c7398e631d468b821b19b131d610494f298e734dc66e820f1a1d314e62982e32939314e57582e306e22cfa628c00b002a02ca576d4ed15da086c1148d4a95db33741118cf295d70ef42a78aeb15da09ac508826d141a48644f8854b141615444e593ff24b6283a576caeb077a48642a7854b0aa22cec5638b35163a277c13993ff166e496c59c4aeb85c60ef448f854d0a9e34dc66e820f0452343c6a58aeb0492093c1288d01192a353c2dd805718a2316ca50802b16762ccc0e58637087e1f7c59b8aed0faa1a4c0d785931a8d314617183bd123e337469b820f1a1e2bac1278c950a9a15446298ac718a22cca629c2e3123e337469b820f1a1e2bac12494ad290e2cfa575c2e3077a247c6299219063631e466e8d370452352c2a88c73193252445758c7528de526464a946119be2b1c1968b1c95d732a41de84eb09da13bc26e82a1062245fc6a98aeb097243a41d2c0470b520e9264cc2e3123e31cc64c8c9d853e05ea64cc4ef09ba466a648ca0b178e323623d8bbc98eb13bc26e94d702e131ce2a58551035a2cfa629cce71ad2086c69d4aed99d233b2322c6490c8a1622575c54f0a9615445ee8bd715da2dd49ff8bda923f539c3d6c045009205fa171c2e329460b8c11b87ad123e525449fc04529cd247e6598cbf042a247a3d6c2e3046e1eb41b394ee8f5b0a0417182370f5a31cc34c94e88f5b0b8c11b8245077a1eb4121823d0a9a33646718c8d042e085467982810d361a54676843f1666314c6819487123d1eb66bc8d27041e33d2171c7ad077a24fc171854d063a08e464c8aeb18ea324434d8a071b0a0374a444c91927e0a0263acaeb05c624fc18e8239193208ec6c5843f1b0a318e34d828095d70b8c3d68d5b1ad236241148cd519cd1eb61de893f05c6154418e8aeb047208d464c8d050f5a2b1c628c0bb13bd2bae1de893f05c6153418e8b33046a1eb4682493f85c6330a48fccb3042e)) (q (ReplayFast.packedGroup 6 0xc7a836c17b02fa010c9c24d67a0da0d540c182ad0cc2102c19993c706e6359c6b292c2a0db41b4963d34726b541b61aa8183055a41b44df8481214e2ac44068abd0dc2186413994a50bae299a836d347258e20349a393971af2049c1aa8183055a1984205833306ee0c7418d82832886545c4fd93a3015641b473d872b288e53aaa8bd34d065a0b1aa21ca430902510aa89c709116e44248aa92bb1105540e03a8ee2a887198437e8b670bae09e403a9015202637f4990c3e90bf549d61b89274a14f352c85386bb28860dc439745878992443c9a593208afb15f42c3862aa887102c85386bb24eb048493a50a7a886429a940d08f2096086c7e044c58a1e45fc94084c4a88706a428791aea14f048485345838af6160a20cc4190a4a107a853d503214e1b6c6a583710e69429ea81835503060ab4330840b0dfa4d2c36d929f0992510c2fd92df214e0dc40c0506d8c3209cc8368f3106e6405aa81c40b2a05498ea8982f905e22c921efc3df24c5545641587d9035d478e19891e32345544e53282ef14ed544627084e305bd543e09391e6aa17049ca85550d8176110aa85c6e123cd542602d8088aa0f2adc1c58a9ca6331b8c98c54cd80764e12a03c5ad008e1e427e1c21b1f854e8e13989faa6c7137429d535ba58e29e41778a66a697169c2d484c8a58f0bc417c8b269fef1194a034a5582625334178918d27f10ce61968090866f18b413142ad87fa0cdc3b687c1055a4d6a19bc3fd066e0ce47fb8a550f821aec4ea929d00ea2b427fbc3390dc60cdc1fe8ff726c62af43b687c123661aec5588f7710861c24172935a9fef4d8c7fb95071eed3fde52187c10d764a7403a8b669eef1f2c9a54ca185e21b8c42187ff217a0b1c35d8283056922468048ff704363dda2aac3b708bd0ce619b83fd0aaa0ce45704555866e0ff42aa833914f1155619b83fd0aaa224420593a2912322445c2491d8bb615041c5891c912327ec23d876d0f8246cc0bf86bb0e622e8c05286152655155619b83fd06721db4093850d13f622449cb87c10d76155438488c10f8a4874593489192aa255c65088910e622e6c929846901764b1a448c3f907f622445cd4915819e008a19bc33707fa2454a8489af0a0a14fc23f855710e6210c3e086bb248a292a4bbc64d12ed541629f8558a9ff12b49db84bb10ca03dc1c780590b7a04143da8830922b542448a86e30a0a14fc9b1950b08fe155c43988432a0a53faa85d3ff13895426a6688732a0f210c48a90bca7c3125c9f0550585ca1c22a81c6db24e90cde19b83fca9ff1db49ad548988ee11fc4f9433786720cda805d489201552fe23f846514594e8e180833123e1495603a80f0a3e30a3418c82b102fe25ce04d94be8ec709fc1bd433792e61b7c8f893a50ec60cda8f8c6e109ae14fc282855910e6462c4069399243a2cb219bc3370e9532863258977a4aa1d224b9c53f0a0a156443988430aaa1c2448ac6bb0f831db4397455586660b948f843fd994242ec650891517be2a2c1fe853f177e1f0459b43fd994224545ef8505151653fc5bc82f107fa03fc9d18a0c87fb04ac17886e30776141429f854312e625dc2ac8a0d10de21c4439847f2746204c4218555233642f42c786bb221e2f6425686bd097221942db83fd02fe029485754ffa2be3282a5fc04501654c663708bb2922b24544d189a52617066c970d3d5023a4c6248ac91527aa4c2c97053a382564e8a985c0ff0a0a048455982f102564e8c51c52e1a27e04845d24915a7aa0474a5f940d122a066c47988f52615245607f819b25c2244c19a891501f14b86178812b25c152fe89f819b12b2256c98cd40d26170cd407cc1910326026407c517792b2256c0114ca1a97e2f7ca7f8ca126321aeca8394bf17be53fc578917719424c6435d8bbf261603fc8eb53198a0a14fc5df84770aae21cc9488bd9263233ba650d4bf17be2bc4a7f91770a0a14fc2ac887b0f62045c65052ef87e64bbc1f84ca18a3e04e4181816f141a01bc23f8ca104d62cda8bbcb7922ee2efca8186bb2a0a541e8df8bd8aa0b2de48bb8bbf2a061aec28286e3261603fca8255038a0a14fc948922317b145de37185050a3e540c35d917717b2045ca82c4ad026214fc2a18559234e21bc4388be72212219440983a70e6618540bf80a5141a337c23f8bd1083614cc1fc865d030a02d422f55038a0a14fc2ac88731086491459b531987124c642ed8b36a9ff52fc5ef8af1151653fc5bc94cd10de4554a81917b17cd540e37094cf2a030c948b154ffa97e2a2c5788bdf299a21cc8c5850505e253f691094fb81fe526aa7cd29f29ef0e941f851b1834a045c8d854f58a3e53d29ddc5a9277553d601d82e129e7017c046529188ee0e2c9488556a9df19743a854ed88b6117c1d784aaa9d305fc257854f0a76184420480b327d219742708750a1ff153c87f831ca9cf27ac03b8b44a4eb45fc2889274a6270cdc18e81a5022e0c34989837504761d42a5fd4c7297d538e0db82b0a9a711dc50d54c7834a4522a5fd4bf14ae2c4c29f850d0ab221cc8c594c7268e2b8aa63c12b13ae487456954bfa68e52fc9a38127101a538c62594cd10e6462ca6994c6a9c7049c37094e317560bc49a6832d058e0a0c9a254e3a99a4ffc439918b101a049ca6394e1a43a2ca2a6bce650e06488299bc0ff0292) (q (ReplayFast.packedGroup 6 0x1bf44be897f17ba284425685410902218c35d86bf0d7a1ccc397861512ce2f5490c948d0c6203fc0bd817f0ac225aa318c0bb07f61204093850d0a924fe43e387bd0f7e18c431a910910ca204c43381850756106c0ba817701521e2a4b5c5170aca185405283151d1d259e5ee88630d761ccc30a8a110902150428b81270a1a102c1d784952a9a47842e79219291a552c77194a50f962114997486397ba28442408541024e143489480ff02fe02944318bd507f6186490c841b291a4c8c42248638a2e0ebc24a924f2432523242ec06f01c20fbc1c484188aeb049c286950f0e1203fc460817f0f8a05440379433008e0fba08fc481023d0e6694f841e823f02ec9e44091883e024417c920f166d024620f8517024e14342a4811f073212b49078be7141a1b842ba8b79065a3ddc0488843231620d407f90bd0e1605441d3817b0d76173c03783f50ac21cba2bac12722c60c94a5187bd243a2cda1ccd20f17b1047e20f840b023e12bc2a58ce7241e0e64632853b17ce548c192832d063a2de41028203053210240a190f2883f15d420f8661106f102ca584575883e31948bd854b19ce1d5caa389770e5e2efc5bc86bb00ee4a7220fc40b0a1e107c2ba82f1224e20dc052817f01fe218c0558a02906f0bc4a4892a70a820bc428685d50716218c0a483d710ba20dc35d88130e6621de30a84188aeb5244093850d0aea03fca85861717864fe43de918b251d185e2a085d5273e21dc2f384d3117246a22bad491024e14340bf80a52a164fd44b5896717861b8490c8b6f065a3ddca8b934d0122528c42180f70596210485e870b0b7212e42ba8617083154f63d580eca7eb0e2c93f92150d76284439986e10c2a46a49fa8418aa17554c504441f8816143c286841f05f20bc4a8580ff2a7a218c5df8bc316de1dac8b1872f064a1aeca51885b276d218e2a081270a1a4e7c42d88630f26053403b8a1113e25404a51553d824e14345048bbb17ba2dd403b9163029a0c94a5187bcaa17102c287817f262a449c59b876b2a7a0524a858eeaaa7b102c287931523ca542e1c592a7a4322dba8f2c76b254e38b2893d21916e9107e205850f024e143489380ff02fe02948f2841f177e2f0c3b586e10e5e1aec38488b710864a3ea518f77064a458c5b7441f8a8214341c5928f0d761ccc39786150ed6283423d8077083e54f40a8528f8a1a12ec43185e70f2622e40a8870900ee1b8450851e58a1a28248f28bd8a24f102c2878127251e15048938bbf2a1644a2893c541024e1434893939ea51f2f64947950b8ed647d2947d50b17b9143e090850e883b4a3c20e55539776554c5ee51e597762f743b580770dc21cbc0a886bb23c9554e2ea80770dc23b8a287c17f098b143c9f484c4aaa309bc4655185947a287c2ea847923520e2c8c253c98c6e4f2442a88530fa22344aa7c1850a6a4aba8f0c495075e145c8f09130aa9b16a42cf83eca49f143438488b91182179c3e284bb249e0542aa5c50d1086462c38581510b9e01bc898521589024852aa4c38b2a69551e47188e712ee283290ac38b242955163d08796aa870bdc09386e3064e5506a95953f90320d821a7c6f7069e1d429b2c6f7069e4d92a89c2f70a1a1b841959512aa7b1e4c425553b902654e624080ab2a6f186420d50d5816a18b486a55358baa3d5a41dcee310761f0a634c7610c9612649c98c690ac554ce13980f0aa631d848de4e35840e3ea2660ce3510422a241de81830816486453c82eb064e04c40d689bf02f605f4137811d256e232c66083491579002600487b70209549e37182eb0e1117ce2cf85f2aa3b19fc12f4e35aa4e486441081831c6a102ca8e4e359c6a54bc9cb82f7024e232c1b08baf2a56206271ad52f272e049c71a952b1eee09bc521552b85ee210c8c587ff233642f465787dd058e0b2c35880f72a5538d6a97939705ee049c286840b175e528c71a9523116e1ef4420822104462e8c3848caf0a8212e420e85330a6205caa97c32b064e2ebaa96c87900a6172aa95c28b222e21e2a94c1210db9549e410952705e248645bb55279042060c205921916ee549c5f1951d86925472a93c6e3024e143419695171eee4d34048952301ee210c8c582cb17ae1c2c384815110f21af43ef87f7051525de3aa8976aa4b1b6436691688dbb1b748bf55238dc2049c28694a3116e1ef4384814f0d7603fca90c5870e65528e88491552945547e370862d0e7e233c42187090d761cbc33f8732aa3b06b49e3551990a62182a49d109030d4aa62e481d4a14f3eec83581d91fd1427e9d985f29043531c4104f3588be1a2c22c4d678a62105a410d0a71ace427c79a876f035246bc28b86610dfa4aa4410541594ca01e44de4f5784e6524a79ad09f053e19840d491af0a2e1dbc37e85fb1eae17542eb8f3505e24d1c58f52fda2aa1cfa026c04d25f9427e0d4840b0dfa5464a0a91af0ede145c9a1909f0ede06a4a8e5415aa3206a420591af0ede145c9a1808f2a3a547ca0a94e71b9d547e51c8a1b26f627aaa8ec5692a371a6c398509f95662a6453485fb213d546614f837ca82b01d46e7537b871601ec7165343a82a0e721bec1a90ede0df288dd11b26f5359e6b3829f853e0dc41b2c36526861cba14fc17b053e4d12a21c5a722314b1e30c867a9acf4b1c6b353a382f641b4397935b854e) (ReplayFast.packedGroup 6 0x4e6419390f88733024400492b5025e483c3b59193153a1cbc370832b0d7609bc4b5885c825f4ad400480910a1211ec097839905d6185c370832b12fa15041c5897f04f6175447089630d761ccc30a867b1152228441e80d507ad185e90c8a7e8733185c1cc87c3a43229ec3dfc1312aa1185e23d8ab71582185c90c9398873309ec2ea94b4825f11ec28492b5001202443b5812f05ea1efc24c872f0e621aec30a83991aa60cac55480bb015609bca4c47bf8ed60eec2059343213a1af61c58a64825f1dac23d8509025e1cbc39886bb0c2a0e64370884d1aa62aa21ccc3bb156e15043e1412f8ed611ec28483bb081612642b184df26864274a83832b2a3e02ac137845d016a5262054cab7155e2b042a083fb017609ec05e40a78ed6126495840098122102c0048a8f014e0e6454040a781224ad40048a8f120e242c4bb8a8707161504a9a8a8a8013024448489050dc21efc54283fb017611a495a8a870a820024540920f151618dc222953b109d00262a084ff095a11a41fd854907520e2c35e884f10a2204c2f38835082e4e7c096812f0152029c00447bf8122102c4688a8b09024ad454389b7150212542e787bf0d761ccc30a88d91d4a227c537c2730cf51efe9df84ff0dc2102c37e8705116e22e475285e7064a4edc07f87bf02fd12561d784950a2e47841f685ad2a9a1cca4dbc091256a2a1c2a088d12a922a2a4b1c4ff23a92366192832d22c629ba30bc38b0a8213fc30b927f235203fc35d88b902fe1ccc40992be91a3102c907876b09322a04958847b150e0e2c84e931501563aa23e3c821198202444b187c7106e236446b89768f8f02443e389bb138a0cac77189b7241e270474784670c6e1b8439f88d110a644b426588a5119e210c38486bb0e6618541389380a0c71e043d14ee386561b844dd8ee3138218dc97190e49dc726ec231850907f61dac95a89bd0a820e2c39786bb09761cc44308615108e10526f6c27128dd25fe90c8a7a8f8f102c4bf94b1012225fc4e0840b138a1b8419592b51bda26dc75288b71d1e0ebc24a8517137a13fc384870b0d76173c3e387329d4b1b848aa949521aa1cfa6f6c9c51bda3a3e1759219136537b6195850920cd25fe048840b241e1dac6348499136e27149588509065626f42a0838b0e5e4d0c35d90970976217c7bb8341136525f690c8a7692d70bac4b3d21914e1258e4108cc1012226d205ec481015602f4a9c49618a2e12542b148e5890202eca1248e1a92a216c2a084ff08f64e7c08f94989163205413783608887062c9628442909b142435e884d0e11219e25d88610bce17f445c926090c7175c383485da1ee1c22425d0ff10930c74419c61108111f1e8f085a907d91f0e55b8aaf2a0e1af4a8c84ba8de702ec076444388d2110a35ec47b07f6467231ac31d024253a2048c091081631942a58ce712ee52c2318c5d52335107e3b083ab86924d82048c09105ee049c20586fd083e1bcc31a929f0f8e120413d954310661aec399861524322ea44b08963095a150435f86bd109203fc65787c3114a19ec37f83ab0c622e82424c40b02f605fc05293ab064a1efa419c1270f8e09ecaa1840b0de6143499e921916591f1e20586f32432280413895428f7f0c741028203241e145c2a5938f0076011c3c984090a7613941f983ef0ac251ac39847938a2e0ebc24a83ee8de70bdc093850d0dc20caca8991452a461aec45b87bd23721cbc39992410fba32bc2b085cf00de03fc1f883a502fd18d620f920f077602445239219176644e417b81270a1a152437183272a56550ca5687cb05960b1c85c818b00ae1ac429781750176036c14587dd1bba1fec3de85b910662192287c3851161107e04882f7024e102c31a86f304f6232c28795432432107a379c63501220bdc093850d08161bcc370832b1196544c8a28ded2a461aec45b8841195e1ccc8d4924101fe185450b867302fe12e405284188de718d4048840b0a1e0bdc093850d0c3209c437980ff195e1f0c3c985fd11864612379c17f014a287c51e85d508f215041c588488c6b024417b8127081618d4379832b1196544c8a295230d761ef4420872f0e661f74657876b0c2a01dc07380e1083212e460146f38816024431a850f015609bcaa1921917522ecc5c5838b0ed601dc9a191e51d4918d604881270816143c31a86e12a26451435d88b70f7a2104399872f24821f7465786150ed603fc51c8a1b02fe15041c583cf0de518d6205850f05ee48645238a1f147a28043b5838b2a861cbc9a1906320f60aac10d8fb2883f2e2c90a8ba88123102c20f8091073354c4a584381a46205fa08fc0ff266902f607687b11095024620f8127012202f417892b507021e2c08f839924322dca1ccc2e505f20bc4330840b07322c722bad11906390e66370850d051a458c18f83252972528c35d86d9116e1c142e791e087030bc490c8b7c817b024420f83bb024e14342a483990c6a1b8405e811f07562f34256921916e60cb47bb934d1086462c41a82cb0e1648742db805903960e043f343ab8902145c093850d08160ebc24a954b0aea211435d87330c2a55348f085cf1dc62174a5240bd8dc20eec093850d0a9223944708a09095a1efc421918b2a9620d4385814f02a2281c1d585d72166119c05e93c88f7f3ddc3c5d21913e118d61cc8091083e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba13bc2770bae52d2548c0091521325e8ca87850e6531060f082bc980309a45b14bd7814a337a5d1c123221d2d7e05a90d6955f175c13b8678951f06f40dd8318950f45ec5c74a858db61cca53fc0b5250529d6172870a87a70ea423183d2936f154c004499f80ca07524cec2ef1675215642a87d1030925f628682f10dc620ba4b7c11728b125ae421870492c7016c01149578a124c124aad3b925452476193813123b11fe636187f90bc1242e14591170395242624280f0920f09a4137827113d51b3e18186ce920b42a42044903a2d21d42470c50506561b840939145192a228e43788a302e50e5e1cb8cee91b3139429d48d18a1217541d484ad105d22c6248856490031b8c09882c7100245e43e788b09173549c45b88c1221245e4458d0b9114714a42ac48678a0a4e6a42dc65d069d212e17a883d84ea0d8230bc2f505d62c92004c0090c6a185a3e3c38b11451f0e19589068e1b1d5c87446dd96f20bbc59b4635834e452230bc00911a21f1c35d91bf0c2e18d417a8b5e8c6b1f0c00487c70d7646fc31a8617180211ec468885b17460c9c09880ab04de20f49d546178f8e150435d86350c2e23443e180090dba0bac381884b071624044ab895512ee3d5c5d546dd8c2e1f0c46886dd06921c3236ec85b0c2e1f1c2a086bb0c6a1f0c004884b071654d436e484b91ca2e123e3c6350c2e1f0c4688009028a102c3e386e305d60c9c42588b10a12217413d884f10cd22c69118c0090970c9c17586e309fe15048fb884a8f8f002442d890510b618d45c287c308f625544ab86170a820e2c3e385d512ee2eaa31ac8d110b6240c31a48a389fe150425d4867933e26744bb8c3c909704c4371854909fe150438488b7117244248e785e711b2062a31ac63510b6185c3e188d106922c9c386c3270e1a473c458470d82621b8c1638283063518d631a86bb0c2e002428f840b0dfa0d2408b921f0e6605fc18e857528d616a49c2808725dd1b7690f8baa8c6b1c3426784cd09fe185c42d88d108160d2418e82030dba0c9c31a8ba28dbb185c1a4831d040a0c6c1418c650012045c3e188d104ea216c28f884b06c21d4440a91cf058e255c5d186dd23891c363e188d104ea216c30b834910ce0c9c90f8bab0902175c30c88a30e19219e13a884b10ba1b7c3a8485b90ce185a425c27506c2216c40c84cf0996212a42dc27506c2217440c84d709a6212e42184430e0e175c3df4821909614ea3dfc64d0cba30ca30bc8e10f86234400487bf181a11ec410952f175e0bac09886170d76045c0bf8733014a185413793aa8c2f2ebc175952f272e142430b48218f7e2344004890110420bd45b3482191c21efc6068009081620844278c40904324745b347bf91c223443e180091042102c37e86e1065624243df82eb170a11ec2848117109e2e8c2a0838b02fe029498a885b09761aec381872f0e661de434886972135216e42d886122aa211c6b3873a8f7f242446888e10f86242c3df490f9abe34c406f8c968f7f1efc593490b84ea242c46581311709242648482e50012102c08b890d868247c2484c00912022422485c2750bb652d2484c8d106561f0c13789078dc2232c267885c92031aec472c11723ad2386004882108161bf447086bb11c923be09888ca91c31f0c4688009081623bc26784ff11c2241caa892231881110e05d83fb0885238608b88e091df1f0c46888ef1201241e1758905a4462e8a480c90112070bd41758b26920354bc9cb870910ba210c13a942d1eee2d9a477c009022e002420588e182fe04e4181828d21c60c7c043938491a3208459a840b104200243e188d111de25c44b7897722f62ddc1fe848124462f5c27f861911c123be9118bd709fe045c37e8be311ca1aec36c88ef16ee04e4181828d21c60ac404381c291df3ddc42192451669239608b817f15d6488c28f872f0e661de434883a50d2e0fc41f6808709ca4ada470c6e304f2175c17794a491b30b2c16380bb29fd2346410897112de1f0c004840b0dfa2ef423d811724462bac5eb838b11a205fc98a88d90d761cbc39987790d2e1a648398d9120664adc10d80451f59236600488210f862ef49118bd70716150423d87c70bb62cd2468c38b0a8225dca9a83fc909f145408c946127d205fa3e1c8210f86282c47788f1109e28dc27f88d113f60bac1938977147e27a413b85d721ee48da468c7c310cf130c004484fa446002241bc5a907391f1e28488668f87002441087c3022e488c41b851f02fe213c51b84ff095a290c37085490dfa1f1c384870b0d76173c399872f074a48643bc89fb0d2e04c47bb83ed074e20d241bc7c30012290c50c8837109f0bd44f44837a44628dc27f86e10f8e1c2c2ed89e88f8f210c7bb921913f51f0e4108a0a815304e4181816e8013208466080910f8e02a40048837241e243c4868976801302a40048836825f1aec42e40098122002405485090eae04bc37182eb064e1cbc35d861784de21721ccc6d90d9a1622097d2b31202240c4bb40a9a56a0024048840b025e0e6405482eb0c2e1b8419587c312fe12044728967243229d453b8ea5092a13fc45b889f0b9e1c1433d884d8d7620f630a87328f8709ec4bf40a981520cac3e1827b06c2205440b915510264a8c29385312a7102a62058ab7158202a454e84ff04f612542e7921914fe) (ReplayFast.packedGroup 6 0x1cdc19587790e6210bc2148c6b09ca36746c693ad0c3d1bce5bc89f116ea122413990b510f621d43d888a501e203b405a80bb16e60ffc1db90d722e217545b7461f897e27f423889f6897f12242398b9c81d7141431380eb097e4bd445c44bf8306154c02a81ad01d6189c39986bb18ca449c2829223022e0ef46b3817f19ce029405780b1004612fc5008ba90a7a42d4137887110f6179c3d884bb0712433c5d0861788e61bca25fc1450a0a1b8419584bf11be23744fc853d216a2274437887110e644248aa85e710864a8c39f84bb0e0a14d439387290b6a00dc2c881870efa04b43dd8104897f0cac6a9804f0a0a12fc85a826f0c2e0d8225fc6e10cc221bc438887322124554a4a85e710864a8c39f80b5017602dc38285350a4e1ca431685b50c76061c44b812d0c3e2e644a5894d097612fc01b877e81d703ac02a8553030606b431387330d764ffc893850524462f7485a88731086491459d40eb80aa27c40c18553035a25044a186270a0a488c08b8b75224e14f485a948d10e221cc43d85e710861ec46b3817f0e66029405780b10d76008c3848705097604dc1728389219e2dcc23980bb01d601bc1e690e316dd19d62578c6719dd19be037816e8c4b080c8c3461f87fe4daa2e9c4af0ba315348f7432388e602ec90991090a6a14c497c405580aa1db49b842ad8a9a0ffc2498647219e189430f914280ab0ab402a81a5101a2b049ff934714f50ab62a981a506aa060c02a82ad101a4d1c8cf832327fe27f42a9835503060ab48cf8127075b08cc5d290b510e6462ca704323824e291c5d9940305e230447098c4524be01d45b542fb890a01dc8c1422f81764bca07acc6b0e65015602a91b30db608cc93a4055834a203402a93470a0a4b8c244855d10e6210c43885e70fda21bc9cc835506461c2438285d50bae17442e9822f01ea4ffc53640f58a7e152453b82fb095a482c25d8803100a00dc3da8105000e05d407a91d9075a2192117c48906aa141433793ff156e0ccc18e81ff04e608ba337ca7705f614f490584bb100a00dc1d3c82507210c8e0d2880d00aa4d1c14f850525c612242ae8875114a21cc42186bb0e5e1ccc1b98323074e4ffc89c8a6c874f29cc8ce8a5c8647185428284890aba21d4452870080ab0c8c36d832302420154a90432380aa4d1c093880d034a14141d38323091242b499e887110e621ec2f388430f6242f459686e10e1219bc0bf80a51642498c1399417276d19be0d280ff2416498a191d3a506464ffc4fa8cdd05f227721d3c0550a0a1aec1d38489215a21cc43a918b114a0a7c397873306d6185418e9447057203fc910870314dd0e9e35d8055268e203428283a7216a0a7c397873310e60dac1b9918b063a511c15c857501fe05e42cf94d6874f27e49ff8a3c80ab0154119c6db23be13749474055a68e049c40680550912120c23882330d760c8c9ff89f913e627dc85a921d21ae21bc31680b522124554aa74323947a4d7c500423384664ffc4f989f70e5e487486b836b219508ce2828a3d122a42d202ad347101a0d54282855d10de21c4439887b0bce210c41c87b100aa42f494d8233118e0c8c37087090e0a17442e98b250816049c2a484ad0a7a482c25d886502064cdc1c880bb017220c2191cba91716482c07f817f014a09cc07680b50176435c5d042338a0a15744398843253642f443885e70fda21bc20593a5140227e438294a30a7a482c25d85d50ba60c9407f810307220c740bf8829105607fc052880f0fb208bc19181af0cde08ca02ac5050aba21d44529347101a34cc35d85050aba21d44528873231621bc20581270a924e9448a93ff13f21ccc14f84ad00aa19d443280ff0c5a18dc1d3817f13ee10bc2148456922b21cc4218a01227227ba064c0c912294b8e4e293ff136520c64128830a57f108c29d4d338d761cbc399837106e61854380c2730cf61c0c6988d3321e2404a1dfc6290385015635f84ad024e14142a49221029a447c17c8701005a21941df805528b60e420e9c1d304c519d630a86750e06488407f84b902fe10bc1d29060a46f48dc95f52c7904a221a95fc47325e108be29e84bb241600dc1c880ff105220ac0bf880f0fb2029419181af045d4ae605d924ea54f0fe4a9c52a584e64b1a947c4af259e048463384c8a50709cca37527f822204f2463c077118d49861ff848f243a10dc31692a4a49f4bc491bc4d5088d48c699b814ca43b0ffc247931ca42b01dc07751f78a9a191c8a151e5a6b605fa8ecc4730a7e155c4379109242647628a1d1430b110e0607f8380a3c314a42ab51d987f6475e05d92f8a3ab1f34884885310de50228dcc5e907e1467e5c993ff185146762eb90f8a3270be41788b20a30b13a409b919ea28b0714316825ea27b4ae401151398bae48da896c3412279449e3aa915292eb0c94314862112ea25e485f91c50cb21d424b5c6bb12d5445e2d48790a1ff0ff45e450f984da4b1a87bc2131e2d43ce01584c18b2e06ba025c04b098143963bc8f44a1ab20748bc944aa167120c2ae509b8eae1cba84bc6bb23f13d5e794835d1e89255645b895511813b8e43e87e69d5321ec40f94ba9d4b0ea4a25886f24264bda747c009169d0a461488e89a17e1cca6b3c10f1d11354e2828d529abf04c4193818a9aa7205440e8955a2aa45e44aa4cc18faa)) (q (ReplayFast.packedGroup 6 0x2c01d80ed25de02d4140911b192e52cc131412d8a0a14fc2ac8875114a21ec3d888711026154c2559489030e105c4f98b8704f603b430b80b517020d2432e812c830f27e45c18ba50baa4a9205cc5050aa602e485a887310f621d41df88430f6222944fa8b93091209ec07880ed0c2e01bc05a8b8d0692061c32e83af0ea2147c1f984f50dbe25d40b74187972612ac5bf85d50cf218b4096c45d09e21d4205ccb8f0a46307a05bc117121a1b6c08b817f014a141437e855314e614fc2ac886f10e221ec1df91551026207c1c6884d016e1de439787310db2185405c812d140227f4951847d263504b6282853f0ab221ec40f8871102621bc8aa847f2636212c9518b2c81730c942ba40b78a0a14fc2ac887b103e02dc50089dd065634ca05bc5050a7e156443d87b1103e11fc4a8884b165a11fc282853f0ab221cc4218871102621bc8aa91090dc24a8c39f94950a6a14c419187270e524c6c31680b5017202dc0c390af0c2a16548fd812d06fe0e3c399894b0e092546195826f01da185c05a93e1174121364fc8ba90656212c592438d8a0a14fc2ac8871102652241c6895107164a44426841892a35224282853f0ab221cc4218871102621bc8aa910913e62e2c4a489450dc20cac951873f292a14d429887270e524c6c05c80b7030e42bc30a8595025a0e3c5b8438da912141429f855910e6210c438881310de455488489f9273a254c4a88b8317520cac951873f292a14d429887270e524c6c05c80b7030e42bc30a8595025a0e345b8c7330e0b49cc35d85b50e0929ce53990b510f6207c1df89f5172e0cac4258b2094eb09bc53b4a73971e4ffc61146db82421b6ca9044178a7e105a537c75512ee1cc400e8011274d26762d582b89283011496c45ed808e4a52261c5ed18890f5e02a80eb0f76045c0bf83d7098600ec3e3c349271d130e2a98aeb19ce31944bb90ff0a0a1bf4261853f08fa1564438881315d6339c6328977022e05fc0528349271e0c7430c804508360fe41fd853b09ce44843a8823b049a197464b82851665130e261922316e22f1429e92a116610f5e3dd811701d6243402a87bb244629cc85a8871102621bc8aa910901d629d429f811702fe029437e855307ae43fc3bc847d0e5e1cc436c86150aea4c6c20d8325254614cc9378b7c87af01543dd922314e642d443d87b110e6210c43885e701d629d429f948d022e05fc052850507ae11844a686bb280e1f1c433870512820b942e7849714de01bc6c693ff133936364f8933116e529be28f93df02dd253639986970e5d0f5e02a87bb244629cc85a8873107221c440980eb14ea14fc08b817f1ace31945758ce70a0a29bc94a8d8d00de058c0b0894d128211dc948838b07ae1c0c830494d94ea29cc5379385216a21cc4218c65010a008c04c90a909ca25341f694ab0d3e1a1412f4a6fa16a21cc4218871102614fca4680a50a0a011c6ce851f14dd363653a853f244629cc0528aeb252a36346cec941082f11dc1c584171b2247b26c6c51f28661394854850e9a6709a49144c458bd2162253bc2eb064e0d82486c303121929ce5ba93ff17b925364a6851f14e529d65e593ff16e129cea468505129a29bc95b93851afa34ac107821719f250a46d24a6f808e00ec1f783f125fe25d62e78a74929b4c544a0894d0a724adc022803b12ea121423b8a0492eb42741628fb9210a0f34114821b2142428c34a9042929b14ec2728d9d25ba20024a0cb6f27fe2f0a48ac47114590a4614886cd0b121b64148490b84de03b2481c2f510c5237e244855c8ceb19d40bf48dd82fe1cbc07f86bb2761231e50188b988e62ee2418c83114111ffe3ff8a0309122efa418c4731799203e8479007041a40a2400c48508d6281a3ffc485090628323fcc1bd29c51f2e08b817e81d7486407546f3810a438a36ec3ff08b516de35d91130ab903ae37980eb077f0efc291c2eb0a0a04c419383c1916a52ea1dfc50511720bac19388010d6204c445a83610dc615241df8559216a1574294852321721f2c42187ff106a1c2c16583c10b1e16dc0f187f8877f0bac19383610dc604c443788732212473c42190b903160b2c385817500ae09a42dc890a81d71bcc07580550a0a1eec36e9223077e42d42ae848914110efe36e850510e6210c89c81170dc605fc6b380af01622bac6738c65004604dc1df8b2f0a3e143c04290e305ca1c2c38485cf0d760fd4402c42f0e650efe28285d523321c1417286bb0e660efc15c46dda7fe1b8c098850517ce488c5ec90b510de21cc8e7884306920c6c14182950dba1c2416386bb12ea1cca3ddc0550aa6060c0d647b5824e32ba379c1830aa601540d680eb0de51df63db8828897714f425d470187fe236422f46f3822e1bf40bf8d67014a02bc0588aeb2446339c63280230de6187c38089fd140227e413890b510f6207c3da87331bf218a43be8c6a8f6b488c4fc90b510f6207c4fe827118ca2bac36686d9100a1df6273877d064a0d8417a89dc8e031bf408b817f15d602949118d67015e02c46328ce700461bcc30f87010f761ccc6fc86290c421ed23ddc6fd022e05fc57580a52446359c05780b118ca339c01186f30c3e1c0436686d90f76201629d84010f6b47143da47bb89ce1ed61a4877d98ca240a380c5530ef22ecc3988489085e3674635461f8aa6) (q (ReplayFast.packedGroup 6 0x1b6a25dc4fb0975232627e93388f0b1a143c2452b88de14aa462c46f1189228e231912e8c2f12242428bfa85bf023c16241438ed20dda039c2df0a4601cc16f8143016e449c52281a5141e09c430b917b13fd185e2a78617147642d443d881f064e0d8417389ec90630cac31b890c85bf01cc0d28143016e0b7c402c61f0ceb148408b831102fe1b4c39094df0571187e63284e709da1bb4374853b19ce42fc200883085bf154c5248a0f11f219d4519854d071e185c3bc8a3b09f614f416f91a72432187a33aca490cea21bc8e087c7a43227fa33ad0b5147604641cb87c7289628720a1c1430a9e339c63286558692195418d86592a4a0a54744466f8e8650dc8e246558a9e339c6328349063a1d4410286f10dea471485f92048c2f046433a45238692480a117c52301d9050e90c822f0286319403981a5016e19bc29091ff17a6185c2a685d119ce12cc32d86550d8e3a22337cc650aa625e44a5854d0ba2339c259838f0ef21cc432d90be871f0ffc632838e845f48641174523814a49821c7c6270926148c15687330b5a47da117c1430c5a319403981a5016e0e3c8ff8bd3045e1534673866f100a2f745f390b5091221d445282730cee196c32a861510631b1c3994805900a21bc85a88a316ea14a4293829782620a5a402d155188a254439e873f091214d426b8cc28cdf174427283ff064a0c74129880508b10e3e5f48b7b16fe47042e8886f095e42d45ed414380e60694464838f23fe19bc377830b0682050c1408d5919cd19be5e991ff0a4220c430bc617216a19bc5b98c31173230b4373813127220e6a337c32706562ea230bc86f10f6207c3d88617171a2e848e08c39133612243374ba1897e2e744a7866f84f60d841728c651ace2bac08b817f014a02c407891850cdd2e36193832b1741185e43d87b110de29cc193832b176609ec30b438f919201cc0d280b72432154c4bc894b0ba20e3c272877924fa1cc408b842f02fd252e4a5886f216a25d45b98bfd072e30ba5b9c0bb08e625542ae85290a4a132c0c492c52a19252e539894a92f30c9c1958bb4929730ec8e08b9e919301cc0d280b7171a08bc418c5d109ca49f4402c11702fe1b4c402422f97a647fc46486ef061608bc43790b512962f645ee8bcd106214a429286370aba21562678854845f08bc4b68143827231941a08143063a2dcc170422fa426442409c8c6508e629cc192831d05c225e4117898117a925e609c832505c20c74632897917ab050c5b9c20303a244dc0bf48c996e642d45ee8bcd11922dd25b9c86f10f61ec46228c4717aa47045b94c4784e6185e30b80a50f9531165f391c116f12f4e08c9226971b154c5f48b7f0ba20e3c90e84e5095e1de45e0927d17b61cc4281842f05bd2dfe5e9847316fe42d4a258bdb072e2f025bfcbd311922dec437950114e52df6294855a90ab02ec42a844496e3156c85a891496bf19744994b41817611cc4aa855b064a21bc3a89109242618b491b48a397b2254424488a2956b47044514a7388e6105a268c189031614d42684975890a512a4aac4730ab6105c43749538d3a1a4421d495197ba47045ba494ba16a20c42ad49378a0613ec5fb493386921d42486d10922aa1cf439f85351a0523761958815103a22d48aa91792772134246cc2251cb9232619680bb08e64a3420b8527114721bc2ad4877a31e42b2426c9e700ee2d02425c84b06da0dc47c5484b9f320dcc7bc48039c7a038476447c788e611ac51d93ef14391eee4f68077168d1dee17383608e4f1cfc2698de480e701cc0c1855306aa06b22bac7bd2316442443985748e0b435c123921c8aab0ffc2aa407380e6060c2a9880d0359061603a81848c8745e43e78575a7ce14a444141738a0e049c19686e7234e3254294817285bf42d486f88dc823f1664016927280e708cc0c18553035a4d4c9ed9347016e01cc5da8ac31492313c6238489215a14f443788c90ae901ce0c18553035a4d4c9a38233016e01cc53e936f156901ce28381270306154c0d693db268e08cc05b829f05be4f9c8d3886f10e621ec4ff8bb12212484c8c587b10912047c03b822f00e50b7e29485270a7a2e9c19682978dce05ca0a1c0af0162050c17082df03a20a5a08fc11f029914c669e853a830b0bb40a8411f81fe05fc052953280e7049c283811f00e62d7c0c2411f90f61ec4439918b173a047c591418590f61ec4439918b163e2e1c08fc07504f2047a039c507024e21bc88481850c8614c40bb817500e601c449b8b1f12662c8c3bd877f21ae487424788030fbe096417e9328823f053408f80f08c87049c43d87b110e6462c91881508aeb45548848b2b21622db2298c507024e21ec3d88873231601d49188d008a47190c1c74417a426442405d818b0312135493d43d7824e062a1c7c54d07fe124c46c927c871b14144aa432381fe05fa14cc0a510ed074e1a081d30531061e10d8fb8825b325409385050dc2528c45140b984d20d8205bc3d700aa2bac07585050aa6339c63286db0f76045c0bf80a50bda02dc8bd8977017214fc2ac8875077e2294096851f030e27f423e89fd0f8e00ec30c827125da4bba0c3caeb0db6045c0bf80a50bda02dc8bd8c6519ce25dc05c85050a7e15641df812d0a3e21ec3d886fd0aa611fc6328aeb19ce25dc8bd86db0bda02941a487c704de) (ReplayFast.packedGroup 6 0x24562db8a3d0e7228ec37080eb147203e4504827124de48140d3851b2496159450b8461092217545168637122a19e2937c325065649ba902c0f90b6e03ac39c8779147a282451d8a370e5e1aec282838d2a4e48644fc5175a87205f248ad2fd113d1ce607c8a090e7226f448a89f905d204ac2db8a3d0dce0ca40758a3904e20d8440a91cf23820b1c4e990e1850636661a3831a922b1ce445488b58a321d9c8ba48a9937a03ac51c80f9141209c42db8a3d146e141c8af89d30656049c45a836105e6279a39cc6d306221ccc88a8a370a4203ac51c80f9141209c447688eb0c2a22a485f84b30dd21c842e7891503321ce248ad115146e16dc51e80eb147205f4214842f1b32174448a48a9946e148437687210b9e17ac50b8503090619ec4549179216503e6a6380f89b3704dc04290e09b33174429d8a2d1b3251f431b8d9a81f326f490285b7147a23b447580f913a60cb49a389f8a40b16dc51e88ed11d64d4c51d80f913a604b451b854b03521dbc8f3c17d19a250e207cc19b281a4f5419a80b101f1053e09582f1029d1ce603989d281d7454c8f386270b6e28f447688eb0eda1d943b58a09147628dc370850501d6274c0cc89bd240a233c43985590aba149c2308733071e4a8c8a78739145a0c944fc862d08d60c7418d9265142e081435a823909861a9a8f3c62723ce1cca93dc2132011479e35d817b01fe48a451b85b7147a47fc9ed8a3b14121b848a489bd05ee544c61c91e713a60e340928325032149d617a89e6a4e7274c0cc89bca4df49b44e945b78b6e493e4068a088b6f16dc47688eb249e28ec3a99261a5d61cba927c5b70cba28b43268a390c5a49844e986db249e28da36dc19d0db549862db864d14721974516854524c228dc3ab90d121d24acc50b89bd13f20ea42ea812b064e466c4be88b70a5e524a930c5b70c9a28e432e8a2d0c5a493e2388441248b2abc4f345b791da23ac9228a09069e27e492787570ea628dc51d85b7077e274a2dbc8eb11da4914504834f13f2493c3ab8a370ea628ec37182eb0a0a1d5451c83530ea2194437886f501a242fc516873308e216da927c8eb11da4dfc3a452458eb249143108730a48b1d64a1b9237a38a1d22328d34f0ea110de27484b50a72065c2198437008e4c1a066c5d107fe139425a84b308ae116432880cd018e18a401180b1086d48c69028a391412210c37092410bae279a902c84314120bdc2869231147a1b8438486bb240a28242868145146e06b48af873313f2189c26b9505144548c60a29205119a06b2914c627242b1dac39852058ed61cc43138a230aa606744e9800924b628ea8fbc6d50b3e1c728f6c37f267d45fe9a584c922fe10c428892de8c2712c425985390c251e3e2cc878e909b47b4426807b00ea285a8f6d415152947a62d183a2a3c31a54218946a8f1f12e4457878f0d8901a627182d300d1476679f820f1e3d475e10c8f1680d301ac0ea806909ed47561148f26a36f525c0d74c8d991a282a8dacbbd08de2f3a8cfc015001a0232775c015001a022272bd419286a08b410b8e568d6f00d401c8eea8d671acc35b82b6a33b542402d926d01a51c6e38d83e50bf50a263588288a31f166c01a81aea30f164c0d7518583b206ba8c1c0d127e145c6a92909aa2b30ba49d0512f8b4617e288dc50b2369444e28f850f004602141f751058eee4e4a87fc33d278543d63b59392a1c702ec5ba953c82db05b49938168a1bf0d3493650cf8dce545a865c6950bf51ee607b84b90d62041c3dc86c2a163364c3a450af81ee0412851c1db03da3f4a7dccfb921434bbc255509d9c4a0f3483d5099803e004c0595061803a00440594fb98a3a14642554f998072209430c8390880b101422f4ec988ce50aa75ec50521e9399e23f80ab1cbb132c71ed42701d9384e1a5874b0e9a13d49ec4df982f203e26f2c051004e03540404da58b1a16e41e7866d0bc136762c888791b1b0e446acc8250fbd34ce0b080889a0716746604cc7895606a45df4bdd9dea081c78b48d997ba2362410c34b0a9e2082267cd93269d0f5626784d507a9330e8659180992f3314663853a8c2f11cc30b4c478aa2339a622c5050ab930ee909915509a530e628682f70e110cee19d91e88c97192c6564c318a32158a5f3cf791f2a078c7ae4bdd97ba2f9c10d821d1d352f9e5ee8e87044e51225eec2290456087c73e48d997ba236472c822d2891236611188d897bb3e1473382211f450b2e37382ca96ff484c88491d696fb123c84c422fa1ae02d413d822e899714fc23f855a8883227c454921322f2156c2ae85250996110242ac48524291f3e37b875089a7111c22284d32579063642a873b119e234c41a87cf0a5e063242ac5350a5a44140c64741833a4b5226bc8730dc204ac194952a889311cc5ba886f16fa21520c4c18b0312135426b85330a6a11248db874096e711cc5398b7310de2dfa5ecc1a922652f560ce819097a7009c2c68413179b0f341c84ba98ffe2ef42438bde974318dc75e44d1865613425ccc7530cba4c02170d0d7243a096412d82e089a3455488484d0971b1d948ac4b7f8316062426791e096eb484c88492b896e71f348ea88530996111a42ac55b0aba149442a474f817644249098417064a1d3c316924e92f30cac4a8c4731297105c4378b728db71d5c9f942338466)))) (q (q (ReplayFast.packedGroup 6 0x21ec3d88ea906c20c945948075145a497c07f812502fe065c05280b501d13aa64fe814304de2de233ac6751d5246cc5d24ea98cea2f345d58cc924222ec233acbcd175619d45d98753176231b605b8ea918da2e92754c0b71a9537e69118a7a999302dc636c17b02862de485a8873231603fc3da8c6c8ceb2f340a187370ef2332433a8a7a9993050c5bc832b179a3324680c2f3165133265d585750a0e05140a1818329f92f365e6863514f52f364ac895b1a022f343068ae2979b2f343698bb10d76050c5bc895912b63322680cbcd0da62ec435d814316f225644ad819d15c63326a898bb30eae45c43a44cad824e0bdc4654c6d822e29ea5e6d09b176625644ad872f0c6a1d9c53d8bb1179a0eb45714bcd833a18360bd834711d50eb60a18b7905ee049c465826f13f90e0630684088613462ca9f414393fa0ccc0a1880d1765050e1c08ae3298e29ec0938355075a06a45d580b700e62ec45c9853f215611fc43d83090f622f340a143ad8e6e0e0457194c714f6049c1d68bab0eea2ec400493191726492c5c3924316512f361338b2901564952184c2e51a020c221d6c55306aa0eb45c983fd0e722ec21d6d4c714f60e045718127179a1da41d68bb0979b334c8f34381867a066c4ac895b07012e369348170966f13c41f7430996520c2459b4b718b222f32275c34b06390f7627584df09e613949d983dd0bed29560cc818e947b072ca3385de88870cac09384428e7f1b8439f4a3b9e223c941078ef0947302dc00447018a9a1c0244ac89524c928de09b92da945b48fc2ac44158bae48aa186c1a506190f4620a866307a1241e4838a2d166e09cc4ef4a2d84d609b45064a23939600245024a178a9e42a44f3853a9413153c66449f9837206ec12f49e7a1ce113420449d38bae0be4a8149bd868645424dbc5f70bea1bbc636496f92de42dc83e866320fd25be84090890cda4232476c8ed278246ec7f648ed9ef63e8c1068f70861b04e418691db236225bc27094f48e731ce40bd472da0ba3ea40ec8fe48d9302bc0be4687a12a1c0c845466f83e207947af45ff9fbe07647cf44cd88ea2dd21bdc687195905962c485f50d920a5498b415782ca055c27b40eb8aa2067485840a18142282419980a1141203ac337837913ce0dec13382e50e8628ec26689bd0a1a09fc51c85d70e5a274c0c8919721fe138c51e8a2d0bfe44cc2388a368e5b028450480eb0cde0de418089f9101a4c9451e466f8142282433780a1141203ac3968743147623b451e80a114124ffc0cd89d291db028492744cd8142282407584cd01420ccc50440eb8142282407581a5229203aa475c11d1bf205f2075ca170e8628ec4db89f9137a028450488ed11d61dbc51b80eb1446295498589d2942f03fc0508a09142e4f544e94a1781fe05ec3a18a3b0142282405b866e860f0c1c0d291a2936f02849a38a088e871d0c908476388fa156a3a1c0a10ed2282239cc7690e5e0a9c9a2472d85ba27e2337c1a9146d194e19e8762899b0c340d28378870305eca0682e1823a37e207cc03f2a11028617089b7014228f44fc832901f1028647688eb014228ec3a992612601028605084cd14720b844fc926f136e28dc282855910e221cc409884323160efca9389d30d760d4c3a8865d145a03ac936847114461ccc4de83fb0c2a0e048ac40a185c227e493789b7146e139c3758a3b0a0a156443988432a4e1aec1df89d306a6194c3a180eb0e66436432880a10c120344204465385c227e43758a3b05d6133451c89b7146e49bc282855910e6210ca9386bb0dbe466450b84f109c223b447583530e9a473432e86530e6a19bc253954c899b0b844fc926f136e28dc47688eb0eaa459c3759253147614142ac887310861cb4a9342e185c228e426692e514791336a8084cc85c30b8439c8a3c85c33aa45c683250f9e18b45b88a3b05c221d445289b7146e1974516847124893aa65b8927514752e3675482e096e31ce46f58a3c8e73133493789b70e7228da266c9b709990b8693789b7146e156c2ac85050a0e140c51d89bd142e1bbc1858139171a28e45b8847d05c2288a937c9b7146e14fc937512189324a623aec6eb0eba44824dbc9b7147649ce3b3921084ef0bd413b49b7936e49be0758a22936f49bc4db89d29bdb22946f6526f833a49ba858d1ab0eae136c27084e32162063a937c34701d64f1a918c5190ece48160ce9132a2c301cc8a4491586a649b246ec51b0ac922a609a88a7822e0c448b047398656274c9329455016a28b45b8863708e216de61d886e899b486407c42c7902a23744539155025f133495d40f9946e03ac511853f13f21b9c07c8a39025e26f4283812b05d205cc2ac89d310de473c87082c6825f27e40758a230a7e45240cc812f13a652fc23b83bf234e285c51d84f90eca17c4398938d1952021c88b40f993f228dc0758a2308fa14fc07c8507137a4524097c1990ab64db44e940f981d6288c23e853f2712155c43888731026462c07c80a50c324c6a07cc17d02fe03fc8d3915924e503ae2db8a3d01d628e407c8a0904e21ce451d86e1122a26f428682f7240a22a43bc89f90e5e0ca4097520581f228242db8a3d240a0c94195832913a627e40a08bd4a40b1ce451d80f9141224544de82f70a1a03ac51c82710b6e28f487d83610baa206450b92312495) (ReplayFast.packedGroup 6 0x3c4c35886c10f1a222c20586190bca07f40598dc5022e3baa361d4df1e3a00dc3614a7b8b5e070c02288c4915f00dc4574a3d92b6443477746c592b63bbc30a86c51e3a537c46246c5947a37144ad8eef221a3c6453d8615079a1b141578f2105523c540fe8703168e1cd46c2876505011b1651e8dc512b63bbc8868f19079a00b430a8ed7118a1b0e8868f190b2a315479084b9115e20a43c686c50d861c0c3588f15053a3c4a53dcf1104463c5a51ec95b1dde00fc30a94d10b5e16c47908f19118a467c04780b3028a045c2058ed714770e5401b84b90ef9056602e8159011127f6121919c93cf07742dc805728d126762dc80571479041607b94da800f001c0824993905a1e7404148c5918a393c72482171ca126467778eff042e3bd23c8c54b0a9e1de21d0c0470742443c3c84975a3b2256e11490f683831a540e049599a06221a484c90912292556013840f16e1245648a8eef044e3c5a48ac21504223bd2484c8c50b5635a446ec049038523563c48878918b231478f82151e7d231611691d6917b103c509489b913622f4462822104163c5a462ce4f0412392245ec89b1e22392c10a8f249137226c45e8a3b04122f723bec77d021522f644d8f111dde086c78b489b913601140598cb1196642a244dc0450166226c1048cb7196a42a244dccbd197e42a23e6c7cd11363c7c1048f3e9137088c1068f168f9b3c4479382171e491dee13a877a81d303a45848a2b0f9a30a445e8c27118a226c553812710762fd446a88191086462c3da87dd01fe01bc46e817f248230e42e786bb0e5e1ccc887856129ed235651580e9161209bc53b88d491bb1b8c46ad219172d20ee093850d05ee175424380771076446a462c8bd184e28ac0748b09118a02ec60d93bf17ea1f34614826f278e0c941ea9149154d231645e8c270a9605f40bd804301664adc04c8c88917b1f34515826f01d22c2437e83550aa602dc3bc82811e511f360748b090f9a309c05b8a2b02fa05ec02180b30132027445e88c5256e13946448f350176306a462c54d295e306a45eccd319a24ada3e6ca2b01d22c243b5920f21d22fd45538077024e1f743de87310e5e442490988c5183612642b184df1836169c0748b091326264436688bd24321f32454c6e32a55226e05b81a7184d0f5603b82f7090e17541b088191072462c0a5c3d5223503a685d8aa7145614341aa814b033a309c074855d215a25d42398c2917ea434c60d414b868e4f1a074c873231603a407f814a81d322a45cb80e9113522a6439918b10862f2c2a9850d0dfa549c8cd878722b2500c35d85cf00de03fc5fa817f0e5e1ccc3bc894d29f1226e2a98145293503a6439918b029603fc5e5887b0f6205041a68197016a2d5413a8075266a03a20a5cbcb05ee052c03a8b548fa30cac48647cd98362e5c22e80b51abd1d167a78f4d0cc63d42376c1a711b9134e3e888d50f9a214c05d863709a51ba609192268ceb4a2c27b45b78b6e4d5a30fd0d506c117b69a0940a89db4af46d0412980a204a40a644d5834646ba25fc521062205ba223c76922ad0eb6135922e828738f42ad40efa5d64c0a066c0cd01de1bac5d881430e1a2eac1d68ae3244633245d243ad81de24540a1c0ef019a13841d68ae3028606748d54143819a03bc3758bb102862de45d583ad15c629ec4fe82f70a1a1bc437a86df09ea13844ac895b23be2e9485a887310861c2435d872f0e661d1485f8197172609bc05a8e66875b033407786eb17620eb46368baa875b033407786f509da139c4ac895b0eae1cbc1cc82fb8d5e1cc2077cbb3019a1b7c273814316f225644ad80ef15c60cac17d83ad17621bb437484c7174a14f485a886f22aa533c53d89fd12aa2e7444d86d3022e0c442c4899d0e650eb60a18b7905f633244708df917490bee5d58143019a13b427382fb034e29ec1d68b9301222ec43b392c2875b033430f83ad17610bee5d580cd09da139c27091350aca2ec40048b93257e05f2077c0cd09ea25644ad80ef175606740c7817b023a044498340ef819a03bc5d8861f019a0bec27a80d1068e065a17dc0cd09da139c27a853b068e065c18e80c5106503be2a981430dfa1de4077850502862de406686df188a21cc421872f0d761c2417a8b2881df03bc25f89fc81df03340778b9308fe27f2077c4e70ba103360a18b7913fa09bc0a18b7911522ec47548a7b05ee2f345d585050cea2b8c855886f10e221cc43d92130bce210c8c5881f0f620d841928909174a14f417d8b8713ce1d4431685ed016a033407680ef014a01bc0bf80ff195e4e5425e84d50b9e0e2422383f108a22e72066c67515c62f345d5895912b6118423f80cc8bdb2e940a18b7911522ec47548a7b05ee2f345d5867515c615440cb90c109c6049427484f3027e4fe492f80ff00de05fc2f690a9016245da4f3c14316f222a45d88ea914f62f343bc931910ab47d461c45ed8ea214ec85485ed13ce0fba17dc2fb10aa04949654909a15621ec3d88bcd17563aa453d92cf253e02945c38077121142ae5e68bab216a25d45d2929f170d3aa633a90bb15c5033625f80cd1725340609a8a55048649b2454c67515c634040cc88a89a03050c5bc8a7b098e2e94855887b103e340475450ab979a42d45d54ea9979a2eac2638ba50a7a19d457189fd02862de453d8507216a)) (q (ReplayFast.packedGroup 6 0x9ec67786790cee24a42e7861526ae10cc21c887b095202943d88d231a15049685d819f0026008400f801b024a02ec89d891b09b2248c0b884ed19e624b2276c50311be21bc909915509da33a449844ed8dce13b226cc19f024a02ec85d80210026006c00f84732276246c2c28581122e24b448c81d504f233a4498865f0c6e1104787867903ce1c9c7998313124105c62a991ff0951049600d801f2176034c0cf8c8b19960494674817112ca322c665847312963afc224832b0c6e250c3b980cc82e3049400d801f2176034c6458ccb033e11cc2c081d51d5e252c1968327058226041898eb0824b006c00f90bb01a6322c1c18eb50a42004c0928d87290e257c48b817112463ae41e6808d1b6d049600d801f2176034c6458ccb0042004c48d812519d2006c00f80d3190e067c2a289310dce257c48b89230752140c26c886510a621bca2b8525111d257e498819f0b0a1604496865f174124be497819f070e12c400f801b1b12339c06988ff00e652ba497c307188e006c00f80d3033e11cc2a980130b0a1604674895f011625ec4d0865f09523adc49749a188e624f449180771b96373c3b986a3124209bc6e3497b8026006c0458ce9033e11cc2a98073035a248c03b897b0ee64d724bdc931033e16142c0865f095224b431b8e3292bf33a40cf85530b0a160448b865f12be01cc0d68931125a18dc6738dab06e609cc6a7495f8b0a33a42c089170cbe006c00f80d3033e24f4497c931125a18dc6678ce6922f127466c44ed8c6e13b247ccaeb19cd0c1e1988307188e24ba183c307033e007c00d818301a623e44d38183122e06b449ed4af19cd245e47c844911f220344d680bb0c6e26ac13f891711f2004c00d893d011201d41358db8860f23e40cf8383188e24bc05d8635134e11cc67789a126ae21bc8848b7514e60c1c4af832d1abe26b4989897a860f18b41a789ad0c6e0cac4d5830712f52ec623988da933340047f7821b1ee5194e0cd865290731ddc5d89204882b11c42828383002612c40108385003e006c677892926ae21cc43a88431072229489c891b11b610549048637124626644984c8984f60d824cdc47308e223d24ccc51f1411265e6f6887487a311c49ab8873107221c4409853d0a060ea41fd838b07a23a924bec12b12f9265609080a089934024815820d2121048609084c8932313ec9484975833e16142c086610c6e197c25390a4837f06fc72b41718a42004c00d870f0be202340b8496d8706144c494494f8ee243a2219c383070e10ca493c07712230e2c716419f833e25b41dec3bd19cd18f605b9148833f067c4cb83318a96339a0cfc3310d7608cc4ca819f12224d1c4a7935326be2662198c19f12224d1c4a7935313320bc4397876f132e339c14f863d1975067e406899b26a626640cf81ab124e265c9ff894f061b0cc4186463f92ea264231ec0550336249a2b8c63d0ae218fa51ec127147931b62c783cd115d30a61fc862d29d9306e09582f127f24634a054bdda2f2502a5eace6d1cf6076472c4bcda42e47f25d9cdd903c23d7a2dbc4710c6e16da5d8c4e3067a2f520a8c12b02a12eae194812b22364dcc3de48a98eae4342184c8a91031054603b850b05d20c240a8472784f60ca43939200917f0bc409586e3065255022fec3a908da18dc9fb92ae829701dc2ea8487235222fc46085fd0f8a052a5d2c1d920292e76632913c972f14ec21192b6972704ac371919b24e21e1a183c27f060d145608c91bf0a2a06648e48d8a970f1f448a54b799986065a5b8c131269a0b2a594c32923820ba49004a5588ea2952393d155242618dc23a872694ab0cac0c444d3826a29520c4c63709a602ec0c44b099b261d42571c30123c5110e1d4844294f702ec23783a9024e4aac88d4a3d8a1601dc968452b8dc6357c098852a93fb006400e80d313f1256e78581f31dd9235646a90131fae075c7c948d591aa3e040ef8f6491ab07640f58fcc918b37f46f381d71bad22ce3699366915700b45b848a79fb207bc7e448a38cde37a2434c07b247920a61c588a2830b141c09581848f7309fc9e2478f892e4c723c6c607287d0f7e21683de8213168c96f40038212000c10b895b0c2a26448868f388d8b13dc16a92a88d8716d42f088d511091b060238c67256d0a1e2ca87b8839b00ec04c942f048e27f490e80b2821318544ad8991118a01140018217041a3c94a6f8c551e7a3d0c0e68ed9050e3cb414e8f2b01ee3cb401b84b90b2a3d141b786c1115e042441446c1878e3cec2eec6a305010a1e7a184b90e060a241dd83cd050e3722144c0370f1d0a1e7a18703011a023c02e805f114e46fc78481e716c1073610b8c551e86537c79e82a905463cb479581cd07760f346e48117011d07363588703042e08347928595039a0a2433082810d823d141b488ab1e6e1fa414342898bca17740f385b51e1209047a041cd8d6216541bf8603036622143f48869050e16d479b82451e81000e4ad86151dde1b141dd8a3d1e32000c78a88c50d860aa476b40038c2a256c77786c5077628f478c859514f63c84462804529be070c78e85770e061b0c76b82a31e261ac436088ab11661e243f4882b039a3c143c68391000600b41448dc5057652a23c6c61512b63bbc36283bb147a3c642ca8a7b1e422314a6f8f1d0e0601143618ed70546) (q (ReplayFast.packedGroup 6 0x5ae652804b19ae177c689910d1a3212e43098c570052139427484db0b9e0f341f9866d028a05ac1b6843518f6532c690829d050e344221ac4af0a7202943e08bed086a318c21c47c181560282336c4e509b6184c2e783f318ae12bc42645df8c26329427484db05ca05bc3098c570292012c66b81b70a7212bc27284e7221a346425c8a6503ca07f467e8d1f0b4a08fc2e2824128c6177c692845f156e2acc31b8aa88c27012c66b81b70a7212bc27384db0c26344c336891d18f61f0465294d129aa44342d585af1a3e1c8468c84391a4234a438184b9082630823e0c66d00b6499c658466d8096335c33682af0d133584a68466d994a323c3098d130096335c29c84af09ca139c27484db29a2535488685af1a3e3464694872109721c0c5b081e719fa090422f823d185e065c05080bb1621184e0258cd7055634a41548ca5221a0a7468c875f1a2117de02091168bc7164c0ee85b90bc1177e34a86890c250f7e2cf86930bed012e695804b07be1aec2ef87330d320a022cdc3cd0f81012e2ef804b0b36344a1efcd2907be1cac695459b86da32c21efc91b1a29012e68a83df009633f411e831c87a3014406d8080873f0f345a3404b863a076425789230fb21e6c1cf859d0b2e166c2c98d191a4234a468f83a5289a31ec62b803100a60f44040807d077605240258ca4873f0c741cf82430bbf0f7c68a439f9a2a0e7c1efc21b1a190e7e0ec8923073e346401c8c8f236e3494122831c873f0e7c49243d181aa038464782431a190e7e3ed886d0fb21e6c0ec84af008e0e7c68d85df1a3e51348f48c57077600ac02983d112410e7e02384af07be10b468f9407073e16e469483bb0e06178a2efc4af074a348402385b90cda17842ef83bb0e064c34694492192423292491c923095e16742cb8d191a420e94492cc7b044e3452491d185006a00c46528c7b124305e4658491d807612c425a809912c5246e114820f1a41246626d936290af076c47f448b8722215c24549178f4202b247fc5bb290223f6771863a8f53015c21f94810fca1ea405f48f9881e278a47ac8f511f223f4111820d1ce923f673b82091d3523e647a82250416088480248f591ea23e473882171cf923e611682191fd923d67438ff3042a4092478c0e9179523a617a82eb1589239e242848917e1236e257853a919f13f48e948c5977a2f0405b8ae8915f22bc240847d143122be509848917dd114e2a684e508a614ea074c0e918551cf61b08e2f0e79229e87d80e8911f15842554865804e038c04048538ef21c4439948519c7e3a02163c32b058d01a627a80688fa30d2c66147c1805a36723c8c59d1f31053e286814e8ebf1664888474381762dca37cc53f132119e60cc8a368bfb166445740a3814620ca0e9c9f903a516160958ca0871f33d41c740bd84e602f22c0c4812505155e09890ce8a07140c85944ed8df244b226cc47f1cb90e6e13d891d06c214a440e917907350f460a48082877b011c1d2843127d64cb2198c1e103be2312183d1330951067e183819f17ce077c0f38f82860f0c1c45381eb03e63f3a183cf5d1eb607e47b3419f83ae07745d2412588ca28c202ad40f137e2ae42408aa2804346b427a9180803f19748c0401b86a61974068865080270cc41de83070042060c092819f003e006c06983d1002625c447380b71279004e009801f27b602cc4c7805502f90f46009801f081602cc1e8876d0026007c20580b319ce05f40bf87c10e62015415788f118f202ec234869b19350f464b880b702f90c1e67483d1060e00840c1819f003e006c069893d11e90f462c285810cbe0c1c0108183033e007c00d8ce7199e18dc06994af11f90c1e67484d9060e0cc44d243078b0a160432f84d9060e04940cf83d10c6e0cc44d443d187a21bf43c88ce689b3008405b8124860f0084092805509b216142c0880d0cbe13b418381a9135113b60d489a4860f0c1c0cf44d98b0a1604406865f0042060c092819f003e006c3b78ce700aa26a44d280d31b1e23c2220c51717b1008662380208867214446785fc882b1b8c095886480430cc40cf8125004224ac5d884150eda23e220ac92b0a0a339c39891531b02367c30a869b124a355c1fd853f1fee08849fd40218042067c49685850b0233a4498865f060f18dc1e84021833e0cc40928021125a24ac20a89188043067c198892d024a1bf41838ce912621de431b934719ce23fc0098021003e006c48d82f1053e358a183c5850b0233a432f418988ea0622092c331024a0ef44b89353060d0f466d58ce6864707e40f98dd482e3512c3e8886e824b04941838c4724b6067c0b884730aa60e0c1c284a7064610cc05d8925125a24844b6852304f60f449ab8931124621d431b851d07da22949a844338aa6129c00d801f01a6067c0b884731936339a191c7690aa6129c00d801f01a6067c0b884730ebe0c8c05d892d12ea24c2191c4731da905c6474817111ea067c23283830a261d943a18013003e1cbc39886bb274e0c8c9054171833e23a423285530706144c3a1852311fa25d40b8876911cd05c623293570c6e265a092c307033e0e0c0928c4711b6144c3a1853d09f64d4c47391ff133623d42ab886f1062148c47e4125860e24bc092807321760494674819f126247fc4968637034a067c2398553125a11041c183871242) (ReplayFast.packedGroup 6 0x7c06884f503291d764c8902a8eb70d4c13047438cba004c8b4472783e23dea352d011203a0b047e5464b89b61742312c6a70ac21a92306c79b0ff513b63f0883e89ab02d4614445f914219da223c47b05890a4609c82908883416c10f8f8c86f70dac1bd41ab8a0a06aa1bdc3732039050e1398142868b16942d7872085230d0414684ed06320814148433f88be004a187c3ff0cba4b9c499430d88e230ea16dd02b06e23c920d1c4e9032d054670984ea82970cfc16d898d1316052c9708b0482970c3c61081a31846052c60e815127fe0c345c741518346052c60e82db18462a840b98150861f0c3c19fcbc505b6192c582898d1316183219dd0c707ad0c3e187844705b7052c60e898d13160cec19f8bc503362c1405b82da867f192c582915f0677068c6118b8f0dce0cec5e2864b06522c141a3926d06360284550828304de04ac174920c86772e3c19d81a31846052c60e8173034a2a8219dc19b1609068e0d18b05068a20345e241ab91be456c64441a38696068c9368aa083470d2c0d1833f033613d43e881928347068c44a8b8e8347068c90f8c1e83472f149448c2105ee052c60e86e323322fb4330854f0346028485688731086462c00d919b0f0e129c41085cf00de136c1fa41a3869613cc27884e51612065a0d0c19d0ad105465718b8e8297052c582837b178a06845508743184605445f681a30eea30820d1c1270dc2490c5a6415182962c141bd8bc50ede11020a5c8b503422a843a18c230a1a1b840d1814b183e1dac90780a117da01dc0d58bc50c4a2e3c6ee83291756173c0a883a904ce4dd460a41ab8346052c41c8c1e8347068455082f705e22f145c7876f03460cea0a5c0a10e86308c37081a11542052c5f6851709aa2f14312827b117e2e3a0d0c743184606ac5e2864b0c4a2c145c7856703420ca43b3876b1842307c17580a104f61c9c9df8bed0a1217544534727983e0284175872718291d0e4068bc50c9603ac582471f82720c2ca2f464b8c9648645c7464b86f630741a28c2327fe308492d83451846470440a832b183e48945a6434586f63074050864b171e0d1405b8deb18410d16050864b171e0d149e3437b8e86307c38f8c210a321dc43ae894f18461bac61880a106f645ac3ad494f8eba2a843a18c1f0e3e30843129297241e2e3c24c8bed05d2028453d8c148ebb1d0c60f871f129e308238fc743183e2c44611871f0ec24d945c747438e8630843ae8a8715411d763a18c211622308c38f91dd171d1d0e3a18c230142192c9598b8e8e8718945c7832b2382205488a8aa101420ba4644471f8142192e38f8aa10c9630845ae8a87183d192e38f8aa105d20c9c3a18c1f0eb6192c60e475b8eb62a846348c1514f62fb424f8c308e871c7c55082e9064e0e6c3ae8c1c8e3f1c3460e8b730e3e3082325d3030c9618b43a18c1496e70c9c4c6898b05d60e6c4bb8c1e96232c4455080a123ba2e3c13788ef85d623ba5aecb5d183a107c5888c22950f028413d8cad1846550c5434b5d91c202dc6118349278d189631280a096231f245a64625a34a2c141378624916b48c46104625916a308465691dd15410b6e6108341060a49fc16d91f10c4a459235ec6bd14c12ade051853a956307747ea4aa99c4a3ea40fa908a954708648044a65868e193c9f84a2d8a0e28b251bca3714ca086c10e8e9c94cb50ec8144a379f4e3e241108e6893332664532820f146d29965328f9e94fb014c2dc93d094e737fc1078df29323264480482211cf129964cc82091f0128de8008207204127e64fc8a37041e086c7884a379de2082477749f99dea3c5c1038f24912322444fc8e35205527e69d482091f1526b61c2838708ae004a476c8ed135a27e410482231ee927e67c282171ed926b647693c10452523a4d5c29306351ae614a86cd0d661ae24d4ce931cfe086c72f48cf8a82233a4d3c0390b3a46da4d2c6cb0e5d26863208434933719048924997871a4d22322c64f002619124c8c20b04123a7a4c7c98f1a6e320410a8d0e931f263c68b822118f9263e105820919090cde05a833693034c1c0c9497b83e23df24bac26701ce036c40149718cb21bd4499495b92e2256c783497192e23cbc0ec8efc92e307740f38ef292db01dc5644965913e19da4b1c96313d611f44f14963891211fc5a846f3a9ce29a235ec6bd14c504de09b86f285b70a340e882da92bf0a5435c494b929607c40fb8f82929740540f68f948b0b462c2c280ff029d250e137826913d924f6495910705e60b9c53e44cf89ce133a498c34d261124be1cc872e925b0d2c18d492b9256297c8838a6a925724ac58e82f1167124ae17491071655245e48b87968aff15dc2bf4929804e54b22fac5a50be9249628e83ee9247004c8e6865e924330fc55884fb0a022aea007c00f0119246e69380129013058404747c196462d741968acc8cdb0aec18a461383c651da2efc2fd100e1f8a2c7c4af09ca136c88b883700820fd221cc5b50b1e07e43818808886b16ec892439f807e34ca0b5d2c70bc1012e68a816b1a1a10d41cf804b2996335a21ac2231a410e7e0b58d0d1a2a088463d416b8096335c0b582af050f31540bf416b8c2634a40b5804b19ae01246948c5709ca139c26d910d0552070c68c8d130b4a347c39083f30e0607f41cf416b8096335c0b5911d1a3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c04984c48ebb1d7474548bd8d024f323aece9f051e42447d48d7d1b02025410890090c1608e40e08ed321161314842869b2585131606c84c487130e242088e9f1c4a22f48158e8b044a42443ae94470cc2255430581b707e217a433e89ad125d22f674f84111afa360457087310b5622f434d8baa917b02547128389077642141f888bd0d2a1664a3586d321292b867128e9f08220eec7d4859d051e424404a88bd210a1a6c10890090472446411a8ed30b3e3f9406a908b155224a245ec0e3081e383a449c23f1da5104645e889308222af601f942895230a948294a89878e0e42208c4111d1525563498681211629e484948bd882240ac74f8e2501f2154c44988bd210a12ac34986810cc2422c849895514f307ec070820b2012009c1e68591290a29f44468fe50f3637941258ed2917b40ac74f80e1117a255683d83cb1d151fae3f5847d29a522f61e488bc91273a7c208902b044a4242208c411011e05f40ad817e898b0f1c4494413848e3b4a208ce9f098a104420990909127103c2c88e0e8827389434d908501c61a5484583cf1426103c83d83cb15522782208c6611c4a104484286a10d1e424c8458e25151218042c6841317a620ac449861a8823038c2088a911425131607c8553098a12ac84244c59d3e29e404a8abd2116389407c80e3079e131423e8a1a898b0f3c071802717e202b433387a32126209c4aa907b0b524ba204ac0950126131255ec59f22324024108857f23223ea253cce251d3e03e453c909095230f24544d07b04560f2c7d44a798aa612ac84280e308221fae513848314251f862d492de8eeb0f3c1e4908b021241ea38fc62b0c162242262c7e11da50a3e1158fa883431044209908507c241ea07cc0f9151246f40d0902b0e3e0a3c3ba94cb098a22423bad02b02fe3a2c3f582a90ee91316874808f1c4a29e49c28043008e05ec262907b0352213435e8ba504de2a4253cc1ed03ee07ec7d4905d2116537ca39471fa12240ac38f84c88343107c87491bd011e3894133827f0e621a6c34a92b1210a30c40d0908b106e0f3c83d8abd155229e43974abd8d7a2d1c5648b49195a2cba3f5d0e90fd52a464f1838b13c12a266108281120e40aa53cd4cb28e11fae74f817d035230a238fc21f044a3ea44b98e9e851f35f46c0871f11220a3c397471f849e094455b84992715194e10f902a8b7b08ec93d45a38b46042487e817e86872a4452740f981f216f486f834324ca44fc6598c87047245922decc7d01f2194c1a3926d2422322c18a8b7715122cd4176905c85bb16f402c81ca81f331f438f902b01f21fac9088c8104de315a07cc3ab0e3e40ac19987b920e21fac16e80f890fb00ec0bf40f9834a21f463d85f1211603e44fd832d148503e65708ed3157a0cb453c80f9164d2af655e8b6701f301d40f78e2501f23ea2570c0bb01be421424b8c37065a2e6a43ecb91065a309a3f5c9d50e3e40ac1358ad08e3f0eac13f8c1d15c21fac8388ca10e3e32041958c268fd719841218245046e08f4769909320123f9404b86050b7608043f5887d0c7610fca8d908495c309fc60e83ab15de2c5c5688ae1068232dc58a871f8e3e0c7265bc2f506064172570cae1107e0b9c838905d046e1cbc150831e994354bc5f1832d16ed31f66be8d81258531ee650808f1c4a31f403a8c7a99672f1c5058b35151201d40558e251d3e32c677591d0994b00eca844ca1811e299c6318e24993742748454479a4d62fe423c8c16991f11e45124a9195222a6a52fc9b5150201e452f496d92da293c03c8a4a94a3294423d8a4e92db01d44b64c8b927a0c5482e4c87a0563216134826f13d131367478b64984f309c0048c4c97232e440048bac99032f1c0048be098fb286403d89e898f701dc5a14c63937e01e454b4c579482311e0048a24987f2a0c0048a8c9877270c00489b8985f084474f4c2b84823f92614c08f1c4a03845d289b4984728a41c58a1c984306a47a24c1f84821cb260ec1ad1e89305656382ef15b12f2e2d48bca97db087477a4be79d1a3e341088ff890733cfc41c8ef497971fd45d54bc59d1a3e34115905a976307847b54bab8d5e18aa14bc32d052d2e965d289df00f6280a5d2c07700ea2cba5d0c36f06da3d125c9d011043a3e325bcc4e909ce2de25c7c6e305d61c2a147c2a5063d043e087828f24ed2dd66ff80d51d8d18e62dd81cb1dc618e25b9c70320450c3631b830c96e30bac0d54b5d8dc60bac42e4b4d8ac20fba588c59d035d0c26095830894db01dc03c8a6c96130cb45b8437b86f63cda582c5bb0c752b8e4d68da68e3f1bbc38f4a6581a2299249ec35512792a8633390c280d313a40344a8783d2369251ec50d172523ae54788ea831b151c0c64959806a2562361c1e90d8502460a28090882b143420a49e78b26279a459c76511650f5613d83d4931b11bc51e48ff8a1e0fd2453c43f11fd0e1e1a991cc870b4a2c453433f870a0e1c19f498b8cba2ab24c0c2e907370c9c1cd494f8e8624ca45ac08f1c49229e1a38a8f2611156e232855b2795027604e94ec8e431bbc18287208ab74bec2ad48a186520cac5724895849e41ba41fc32906562b8241cc22b1c9d101620284a48ff7124493e47e1847240223e8d4370e621cbc3109525246d1dd6838835b20b906561a9819527a6004c4c0419586a6) (ReplayFast.packedGroup 6 0xa040e6836304c906c684980f9006e424414781b1201208641098e9f0d1e3ea20d8d0910c02102c18994d529a208d4886908b0b1616bc7f2907b0b6a08e484a81b106fe3b4c02b83d1081b079c82e82a9053a132477443d18cc61804206947a862742443008fa90b2e08ac74f8239046a3b4c7f283132116198c0ee84c50d4241ea189cfa904563a7c11a8fe50b7608e476985970c02102c358872d06264214332843f0c760f4444b46b18b2e1804350907b098a10b433290848d4300e48db428fa12642443008037081638943c6828f201206cc10c8e9f29be422c2c685b5221a41ec84e86a1005a47b40fe8c5520ba425414e86b120a50a3e71290910c0203e401b840b046a3f943c1908b0b1a198c0f486a1098a3a7c01387eb1da60354049828e8f0703e411a8fe500a606c401b840b29be169474f81c3221a009c024907b1dd20dfc11c8ed301aa024c05687a30f02209c3c19481072a03dc0f2909520a60a8482e478d9c4a3ea43c688651fc913162168239098a4212432d09303b6424410990090056165c3f591b71da51fae11c80f88f1b42447d4821305ba4022350ce250f1a41ea264d05308d70e54358937886271a841f49321298a0c4c04742dd846a03e2000c5b90bc222144438789104a072c000839081f31cc407c8037157a35f46c08c6b1d150a3ea4090630159071e02d808c81f340ac01b840b1c4a0a3c26480f9210a039ca658e9f1322071c84581fb079e095c769824b12523f9212bc0270126245c6f241c79c4a00dc815828f099203e484294cb1d3e009c4c880e7081635ec6bf85cf04ae3f9402981e10fd6424c33e82531da6024c05687a30f3e1e043cc87a505ba071c432807d017e25f4236846b148a4a5c51f47eb83c2014ca658e9f18821f943cd886507921656886907a84af182c2d581b70b8a095c4d682490b120a5418d40f98b5606dc01b840b085610bc83d8e9f132200b4070860b01f2424c34082531da6014404980ad0f461e7c41387a51156422c2df80bf087a094449140f9806e10bc74f80e1085641ec01680f921161a4c2ca8fe500a6078462087e50f36020403e83bb0e5e0abc774814920ba1c5c2fd45958b8a48446e042578cfa16fc30385ab036e096439290d704ae248a264d02b212213241128e9e899342441478e25205613243f590850b2a09347f294df211621e4a338a868b2b424c88685948fd7389401b840b085a41ec2ca9093049a3f942cd94df2115165683d85951c4a00dc20594df211607ec3c6d09d11564b1c1c4440d8fbe0f4643f861a851f389401b878d1d1640ac7d481ed0056102c2178431210a41ec073859d07920e44448882d0f3a0f440408ed300a61032144caa1112506868c885f5038644341dd86fd0da6012483d909505123ba207cc66914f100de07c81a1051e00da3bec03b256d0a3e147803b1afa360495b471fa70a2242147d4cb051d13164538ed2851f3ea4262908b0b262aa438f90851c4a0a3c6be8d810efa0fc402392b68efb0f3c2a9875d0fc222bc341907b212616d42f08887104a22ac3bac47f13c11316262828e80ff1e6403f471f851e1a6c38f85a70e5d195e8c7865718d91c7e6be8d81175513166be8d810d5e0702147d4cb051d0e0e016859107a24f3ca42428f9c4a40ac7d481ed005635f46c0828f210a039c262908b0ce60f3c2c98a7d1fca06e438f83f107060e942d483bd07621abc4d285888e3f422c8158e25210a039c1e7875d14261aac232864f142913162cf84c51122418484c860b0c561cbc2f48398898b40ac84280e71f5207b43ba89e0851f38948158fa903da00ac2a9828f2116164c26283bb035e164c0f6802b0fb21f6c3cd886d07a2521476988bd212513167d485931c4a40ac0f6802b09561a0484987e1213a5214442888d0f121e6c1e88891098a3b4a147c59f0d261c7a01bc1a1051e00ec3f58c550166443484a919f1dd641ec1dd8145022e3ba425c85fd006e1df23f5c7eb1f51215e16a84f68fd7424401d938524f51b160ac808d07b60f9c3624791807652da3c6d0912056087c7d4475d8fd61c7623f88e6851f0684147868f98aa1cd2092c125144d1a1e93f80228ca731047718b04851f42440d080f91f520a3c32944c5988210361258fe4851f3ea471290910426402414781db08190a3e8488fa90426402411d90930b2e38942a9828f0776131484293850086011c774907b0d0e422c4ac83888d0f4e14023907b077608ec84986a1094e10f43008239046a3b4c7f2885729021e443ef44c58776084c804823b212600ac11c8ed300a2037404087950f125204206c2351fc90a3e84885970aa6103484293850956010c0238ee920f62564147440d881a41ec208c047270910363ba9091081a2cf21c4c66329050a3e33086a10d1e422c84983cd2905068620881a120f60a3c1c4929f0bed0e260d0907b08220e2494f804c8713068483d828f08223a2c74f85a907763ea471282110f1a4024849860b047244640e08ed30cc2422c55485930b6a37949e785e0851f42440d0907b1d3e443414741a19d3e0e243ae803f034240ac1129429212106863ae838903422af484841a18eba0e242088e9f0342131484283e907ce422c10c94d1201216bca948235212a052c7f284b91dd20aa482e871d03ce1a1c5a944c584325354804908b0472)) (q (ReplayFast.packedGroup 6 0x150441447eb81c638023ddc0df01ca36b23d9c0e31c711e8e440892a8f3f30fc526479d833a4a142b2478d8f1a01d403c8a9a8f1b287403d89c28f0730ec4d7477f8f7629aa396ca6d16911c9625c8bba8d8b11f450243eb87d61b12169c2d310ad1c8e0928a3e8c0b10bc2554465978e181423b846517711c6e93c8c09184a118c61946c5a0fa38741e6907288f3514423c468f8d8a1a3c38d46c58d8a38ea38dcec701b24082362ce7d01be3a5a358c44f01451a3e07280d71d991a1e6708d35043a320a33ac099258117c62f8808c8cdf390474a84b91d39199e0ef81e320b100be0178dff0c8339f407190208c0b2ef42318bce8c0713a40b745ffa4a61d222f1d21d01a516f64f59475090a1c145a24595922a393a1bfc0af226e05ea084c37f02123f2a2b5cb3513be11fc598455582c24da20b5c16b1ef637fc0fa9022860f01fc1838dfe86c70fa401f94f2842308441b144c99da2083476244c58c823102183c307204107460e88f2480c30174030437f82120dfc7bd446b89521554255445983b23c2221dc5ff20ad084e7fc905b04263e32215c487115d104e20988a31fa9104e20981db0cde3e32209cdd903b23842206c9e3167a01dc53143eb87d641d41e78e1a87d70f1c1e48e1e87bf11ec23f8b4286db0aa41b6818087bb138459b43839ada14ea1bfc1db1bfd0d8e5ba8e7c860f0374763402f851200ba182c5510ce90b76945818e85874a2c0cb429d920a14ea144c0e701c23a5a03fc07f1c3a037c6dd41d183a23aca12bc03f1ad5091e3fd84df2845090606980630f6508662738748805f36c4072802e842308446d880d71b75084606d80e11c75018e03180d28403039c79d41d181b637220d9c1d10d0d06c610f90868343017c01d86c482d705ac6ec81fb1f4105ae0f781ed1c3d04265d981ed03ae37a207ccef5043e3cfa07bc1611e7d025e1e68382812b0eec1e4810920ed01fe07380db1d9900de2dd88fd0579009e07c807f012e1a0c07b8abd0b5638940b5908b004e07a4615402781f201fc04b868301ee16ac0b5908b157a389401b840b29963a7c04a802704823f9402981a10856421407183cf015a551404041a1806e102c07c807f012e03dc55e8e250d0616ac0b5908b048208447f2416b8b7e068207bc07f01f2025c3418d7d1b023ea407b8c1f036238941208fe503ba422c2cf83dd0e4a46541f5870f09ee05ac8048c2f007605620d8cfa903b630aa07bcfa9012e01fc07c803701ee38940d8816b201230bc1208fe51f5210a41238ed30366422c2dc82dd1ab2442a0d9c6070d06167c2df94c307ba203422c865e81ef3ea403f80f9012e00dc07b8fe5036642140b59009185e014c015840b086241ec2ce83c9072220b43ce808101ba104a0d9cfa90363025c01b842f1d3e05aca0f4155a21a10ea04bc03701f201fc84881552116025c0d88e9e812f1634205823b201206cc30185bd1f52025c62a910d212a41ec1bf82411fca16e420640978476402430182191c4a09047f285b904823f9411d9009039a3b4c04b910b0fbe0b0c10042198b7a3ea420582411fca08648428a87110e209445585948433102c21682118b3641ea0aad09100fe03e40aa8e9f01f201fc0d8c23b154505ae07c823b00fd055684894df0b7a3ea207bc07f048203e203fc0f9006e102c84981b104222af4712807f211603dc7f281e902aa3a7c04a80270b360af483d87df08561e8484280e3015905562da8e25081610bc218908520f64274333859102d622aa07bc07f211603e40d88211157a389401b840b2996443474f907b213a02542c88e0f01aa224a03fc0f90362084455e8e250b56424c01b840b29be3a7c0e1910d012a009c024907b1dd20dfc10c90090366181403f8fe50b76014c07b87df057a079482e82ab053a4254829859908d503de0d9837f104a1dfc1ca80f71522425203fc211036203e42d581c300923ba40058abd1c4a537c74f8027012a1a5401b840b047e15ac8d094b31da60c141dd805102aa4174056814900fe1e8a10cc211036203e4a6f8e9f157a389401b840b047208d47698fe52422055439790cb05560eec82e81e504ad08460d8909301f200dc7d4821921160a247f283071da608e480482111d3e10bc21882dd210a41ec4158667078e22342f143079f52086484582891fca07742c981b1212600dca4087df104a0b7474f8031236d0b762c9840b085e10c4842907b00722a22144d0930432422c7d48593036203e401b840b05ba40241088e9f085e10c4842907b00720f1c1c8882310d60a2210ccfa90362424c07c803708161a542cf83631fca0c1c80482111d3e10bc218908520f60f4471283dd24fa0864a61872d039a09947698367087e15a418943d18b3a00e40ed805307923634a3d4307806e03e40d88fa906c63f9434a9093081608e4769805707a23a7c04a803102aa02b43d1879f0f021e94a4080bf0e5a076c21e843f1c4a42141f494c50e360db418341558d2a35f46c080d501b238948428f4507d20f7ca62808f2642058c0aa85c106da1c8a1e8c037036235f46c08c6a86c7167c34a9093081635f46c0823f0b8a468476983bb046a402410880971d3e10bc218908520f610fc01c859d0722208c3d283631c4a0f74a559369027226da1b1c05101ba02fa189cb59051f2d5c24489e48433) (ReplayFast.packedGroup 6 0x5364199901d183e02ac141853b02fa50341668ac5164201cc59342cda03a247c46c876f277a20340be940d034a0dc480886a514ce0b0412588e9059a1a3c2108aca865b2dac066832d281a2b4a5b1c0a5043a2f4c3b4876d0ede4d146048b62983f27bc4ee832d066a271a60ec9ed04e62da2533ca67164e0bc45b24b6396c609cc4f489ed02fa503460cc0b7138d2d8e5b18b6902fa503460bc0b715a5302648f93bd062e3e6c406916304da1db460480cc982b0bbc1768abe981309b41358a47065a0cd44eb4bd3814a2f2e48f8e8a97670ed422e4bb19c4a37ec10a8db4975316ac0e18049299605fa5b9c78d0efd1bfe82d8703210d19be33786ff0442088c7518eab0972390a428c37102f51bfe37f822d10a12a1e5438ba9042e203c5b9901097533fd47f587031fe119bea27866f044a3b9c83b84b9211d2e8e83f8f9f043e40820f8c14903e253240414a27922a3cfc77a821f1e49183e30785889237246c51349d39236274a1c2c91b0709032648d80c89743246c7444b9d92365012043c91b010d17fe48d85fe86ff246c1bf41b3923606ca182c91b06090b7648d82dc8587246c1614655923619521c3c91b070d1f4648d87d08523246c148492f923624ba5cdc91b23112e4648d913c971b246c91d4b7f92362e321ccc91b07312de648d928a8dd3246c3744b7592362e8a5b3c91b1739059648d816496b3246c88944c39236130a156c91b055929be48d8a6e96af246ca924b519236450a4bbc91b12ed0b8648d82e081df246c07746c792361b1a5a2c91b226d048e48d8122966f246c8e24b15923642fa2c4c91b0b11008e48d8022961b08248054a87a08a2a1c80b4b0584522c1470b81d91bdd2c160f881db1fb52ac658281f315612c167af81e71f19288e82c8a231f4106c65828fa10362408a582cb05043608a48224b059f76088c7c14af58412374a568d01715a24112333caf503be199c0f1822320d52bd657a8fe903f23f6a57ac22315df08347e34ae1a08a408c1168e8495a3079c7e84ac39f4e3f041118f88955308a41168e5a954f1ffc5d48a0a954752a40cf4aa1815e02c40c84a219a7a4934653419192364a2c0c849a5934a083c61749a59f5208547354839934a20e2391cceb19da14ea092ca21024a1c8c234847318491c8e3918a219c5628842388475144928867158a210912305a092cc33024a11fc60c49978a0a0cac4cb4321837606f4190456592321592548c1bb036e4ef2544c19d02f504be40c918b102a45548848883025e4882394c91b03764df2329c7290ca52a1e381904a94fb23b453dc3730c7d29e60ce817c94b751540d64a4d84523e2a08cccef023212bc2a78512944f359c08b933b26221f2a36ac6d5068a0ae23fdc17d0e6610bc3fd48eb868245920cac0430329144e360817e897b1b442898551095e326439987651795047e08f84bc853305fc14c8732866b246c19a47fb8852325a32dc65b0ff50a1614288fc8e430ae4a6a8720866b0cd40cd88eb27a91ed6a5187bd0f69288e0ec8fe093a7080c1c24021869600824dbc815103a484c8bc946c935b088c1069003200e1c0c7fc480188ea11bc5df4465900211924d2c9a50452089c72849a59c8a08b477f499d8a0a11c4186916e81f30dbc1b880f9122b245410d91d4922b3bc41118efe918f392c727821b1c8903e607c82da888311048084595922a50742ca475d8e5a27ba38ec8c7157d10ae215875d1432323c51f45f59b7a17d415c45278a4e0a5a215c71d08550b7e255814500ea0b7a215c42b181211ec612499188fe121457b498d88e62c324bec6bb0bd91616196858492b3487496445858b0a3dda4aac2b901f60aca498c25321d90be617c82ed13fd24a629f853d0295248e62389d4922f141c03a925d2159242e28285d72472237a482c6e113a523f648288fd21462ec2443c8871585241647e8de303ae37c247ece0d21463e2a47ccc4d15a123a656b80b716d9239e4b689c691a30ff45a848c787fa2a920a1c53d282504d68c98b52801f005c007410f8912050a043c087021e04d449848019002231a362c4890d8922f62398bd0850b1c641424881892e0fc242bc4830baa3af2416c34b16f1119e499823b09d50b6e5d082da8043008442b84ea817b119c05e47e188d2105a38dc8e9182917fe3aa85fe89df0bc441644b185e6220223cc4790e35025e0fd8096871316341c441c584ce0712034c4ef00d110de21887e081c7038c47c433f896210da0e9c33f03a522be0f48a7c899f1544267455b8a7e156a198c1e3133907160e2833080270344009930686f73cb41bd82c11e11021e28f8086914f11dc50142c786560b1a451caf5016e2fa2163c815058e44248aa85290a4e34123d5d0b515651bfe76f90370972412a1fdc48508fe2eda08dc1470dfe20d2076c35123e502f613980ab01760fec07680bd0f5614a45bf4087860604e408d808702dd1ab686688370d590f4e179807b07a5208e27e8822882f02ec20b87ab0156242a276c27524590f4e28584ed07a514ae28480bb0a55225e53d916d1319224e05992b7013213a40c7488d8902121c5db488794b600245534881828a22041768b7a90cb288c507485784a6064a2a2c54511a10c3e05a830e905b1b8c92b4827904e2afa414c475082d0c861a48320904f295c0048aa49047))) (q (q (ReplayFast.packedGroup 6 0x8a423c0530b963102420cc5b18b214ea298cd3f0a61209e6a28d470a75180e26d86028f7725d43dd460f8b7e183a226c28d06060ac21c0c44d0701122e1e380330b22103c24548038142280c1c58a0481bb037c06c8dae81ab037406a47b39006039c3d9414b88fe052a3d5c94b0f5607d47bc425f84be09823d5c1fb12951c76646847f114d1b1638e86c5154d1c7638e8a0b0902027238ec47f08fa2832362c71d0e7248743628bc88e73133c45e8a0c8e3b02745e3921d099d192e59b89328af715ec244848515fd15ee4e6848313ad14ae0ab81ac899f133c5e784751415133e2448471140d0e1e1a99173070e1d3431484ce84bf0b4412f40d592ea200c06a8e8289fb19eca1e855c8803100429d44eba9ca070a26cc5cd0b1112ee3578c6b288911262c883cd115d086689584ba83172a840be413b8432295c09d8ac112262034545892d09d608cc4e08293156609bc0c589d3023a05fa10cc13b1582244c27e8a8b0a462afc10c85770af61b645d0909b154a027429f85050ab2270443d826f103e29dc4bf42199382244c09d8ac10432112404e8b572135112610c862d02762b04224898a843304ec5608523157e08643ab809d016e13643998a850d762acc8a6889c89b30864395813b1582148c55f8757013a270405b891309b22cdc3158751064a2544556921d153212143fd44d989fa2a2c09d8ac10a462afc04e89c104de02dc30586210c12242455284d9016a02eca768aac843304ec560854f12261d2410c82fb166d13f609d880d158104ee27e852b0276295c38e8a8b243203348e0864b102a06b43b38a75157d13f639b87310c2a1cbc35d852b0276295c39c8a9909fa2a9451c8abf19322acc41b85410716233c37c8d951b2e2184231853b108e11ec96b44fd8e722a6439b872f0d7614ac38e8a8b0276295c1958073013a118c13792b524e62acc55f88f309fa2d7406647398a5604ec52b873900e6434404e47398a5604ec52b8aa51472484455f464b8276295c8e0886f0e3a2a2c39b8463077e1ce2295c52b0c9614ac552813b14ae1c7439b809d0a7e486406691a709f61eaa325c553226a04ec413452b8a5615341ff864b1162136c29d464b8a5602741ff854d0c96236c559464b8276295c38e8a8b170e42d4316886f09a202d4380452b8276295c38e8a8b155a14ac04e8979138114ae55687370aa6492c2318a99226a04ec52b871d15162afc479852b019904ee489813b013a0506544884114f104fe32588b08277265c09f813b068e244c0a08b91023a47aa0a0c141019a13a438e8a8b1382154c2a88737154a503c26580ab10de21c48aa88132586453c3bc931b0c2a522a4cbc3471382065c05a80d1155a11cc4db88f31382033438e8a8b06521dec53447ab91d22aca39ccabf098e1eaa38ec73926a620142a983550e391ce64bf833514ae2014039873927fe2afa479c2bb12fd019e033802291d346cc263877887fb531c31a811707fa1de40bf88c98da60c44474485fa9960ae21fed0e92422027442f83fd0e5e42ec4649149243202dc0668b1b05d6141485d86bb132e4d2458388c10a7e2f72464cc4f21762c648d9921918864dbc06643fd97920ff45f2485fa1761cbc8b089d70d7648645788b1b163209bc066850506522d7226bc4d7216921163b38c9890470fe420dd2330835051e370814688c702749398805141a291c522846311e605f40bd882313ae21061a382e090470274231817b01fe18d419587b51381118e04e819d034e275c4e087c913d5051e231838b0a8212b441190dd108221148e3885f028e2322402c09d03521dbc8d7854b09b61ff68ba92c28b0b1cc4397857f0b06182c2d38588813b0274a638ab9013a4d4c4068335268e31246258b13019a0a7c2c2401380260b72233c7510ef1027690c8bdf013a2c4c1a3926d157228fc13780cd02560ba44d1831b135608cc18e828313a630f408e817f0316312c19480c98ffa03220c5c347063a26ac4e9804701620474999855112e2006c1cc829d09ce119c51040c986524f5a04ec0cd013a2f7c55c82e9064e28fc1378b2906c2312c18483492406312204ec0cd17be062c619809d16c6201440a91092382357c1878c4a813b062c6198c25001231244d186d3022e0c446b387cb0e660ae462885ab008a008c97480c901392d8e6008bde831703340988bdf064e28fc13787e1017630940c59109102a20165ef880514ee312208ad17b0199043608a810d002523a615c94cb0e651a9602586a50412081c67046a59a6a083c66d468f855205ea196cb9707e10b360218c6b256d04d6352891f059a089c1108f7919b60294a6c817d034a06a45e9876d06d63df429d934711d21a3c16682270442247c05288d9101a307c533832d015612247c08421026a298a474c0a5123e1da4745468f859a089c48f8221014a23643478e6517a60ccc3528f7906ea067c0fe8dd500be499c68346a5859a089c48f822117a60dc4778468f923e029446c868f1d161da4a5e468f859a089c48f8221014a23649de8f5b17a61da43b6919528d617ec90e82030666098c0be940d109651940f28dd4859b247c5b18f7b059a029446c868f0ed20b6c80881f303b23994a5e8fca8d1f029474542cda4322d8c166876920550b3648f80a51d160ccc18d891f014a20343b78b630d0e) (ReplayFast.packedGroup 6 0x14663bb81a90f71142e48c856289f32aa474882271f2d13b6739820f1cb505a601d804302d11236153831a88d30ca41b08815103a45548bc93b9229d11263988cd30599110e19591c1102a1dea20dc0a327da23b220bc05b0a7103be3a980ef0e5d0e7629f876281bb04c406e435da56a23a219dc1bb13a50b6e16d8f2c85f700b422442f38372218214bc1bb0c1d09d60228674848f06f435a8588836710dc94f83a4831b06e40d9412f8ac6136c914854b0e5e14ec17d80a3053a479206ec0dd0a5e14b414b40dd8a8e1b9c41a8f7681731dac2b390e92452154c05c80dd24b61e0a06ec12f01721dac87492290aa60374531800924b629aa06ec0b90ed646f42b390e92452154c06e807924b60d0a06ec275025e0cac05c876b21d246f404792291c5238341218dbf01761e0454f8a932a360372097c0b90ed643a48de808f0ace48a44d78a4b14a2293c4b6818d09d902e63b590e9237a023c2b39229017204bc4b6824715962b2492891b3073a244456742478ed643a42b391bd017204bc4b682470a16023c914877f05e62bdc234818c85e71dac2b390e9237a02e4097896d011e1dfc123850b08de0636a8d8e36825f43a48de808f0ace48a44e789cd138e01ec92891b3073a244405040b9848e142c9148553031a02e44f1800924b627b205cc12706561dac8de922905e602e41eb88830a5214cc29a826906c21cf440b8819025e10fc409918b01fe21a40bf8a13014a106a05cc2f32212205405c418d8656091c28580bb07ae442440a818d05e620f20c6c32b048e142c3b591bd0ace43a491485530676146494c818d08c2105c59e433b81760cac24690c9168e110c5a942478ed643a48de808f0ace48a42a9849927264484958856309f21e3c19581270f1a1e4c2468e251c6e091c1ae80df0675091e39b8cad048e11ec5a9479386561dac03a877f1c52090c3c0478d811e02843c989ed18464d0c3c68e2c8f271f2451c89e28f1f1dac24c92b121d246f4047856724521e3c4e789cd0142271c9a1937a8f1f1dac24c856309b6009487491bd011e159c914896d0f1e37ec2a58bb1041e4adc0228de28a171dac8de85672452496c874808f06aa154c285879305e601d470c921906291e4e5668b5b00122d2a285ca3313a21f244f2418d8a16049c44b83a901761b7c0c6478f92da22d23c0c4990c9e4e2a3bfc27500ea38323a0c76b0acf2a2453c8043033a48a489984e325b2063a0a3ca79014a06748778741245228145078a030a121dac2b390f501d650444da8a071422051c050472d94e63752258c7a3127a12c4495402f808a00fc01744b189622a3235ec8db1c051ab6529846f149d19b60368022842f385c10b8df48c772e9452f4213842618ec7b782291ff518ee10782171f2d16ee2b68cdb0b4733c41118ce08adb15b410d82291a9115b66ba821f1a69003e875800f15c515a600480e8888f276c0488a4881bb01e422340d581aa0b1406e87bb1b71033e067903e81ab03543d94539a55a21f4045440d823a04440114025804a1264327876b27150d6670a8ab106b22c140f481fd1eb90d665828e151bae079c6e842ad855a0d643368dd486b3087c1118dd8855b38246f0821b1c41033e1148f80804b1264127824b0472229c94b86ed004a0ab406788d522c60c52156c1a92209033e3278239114e15a406783590a72009424c82c501a2093c24c92970376103493e88af0559103624c86ed252e154c206856d138e00244f645398a961e3c8de87930a721a4436088d88adb02ac24c86ed252e31a42a9896d0e5a15b47d5832b00122ce22b6c6150d224ac4397831b109a1aec150932b20d22cba2b4c239121112364b6840d00121dfa012c239004a2422123cb4915922d1c6568a60838b2cbc23d8b30804b200c4538239049e033c327843d0aa619841ac81c5004a086c10f81d7048e388484680e700a6310401587e50f362164040848d07760f2420585a320ed091e24c86ed252e1a442b481a906361cbc8b182a112564172012c1c50c9e033c11c88a706b2200c24c824f087a19842dd86912562258412386ad06361cbc45882a113561ca4012856d1c1640e4770901900a616741e481f08adb38340ed856c8b77193c0678239114e0d6421e863b0b763824336c2291bfd18ee8138229209116ee0ed802b0cc215b615e80370fbe15b466041c58c9e033c11c88a706b2200c24c86ed252e10f433081c51baa3e1c02985bb1f161ddc3488f850c0218ec01b889903ca1e047bc866d039d071632780cf0472229c1ac8803049e10f433081c51bb23e940f080370c023e8c3488fa886b31264376835911b21a440bf896125590d6601d8959299907161118499038a1aa47d58de10eee0d6407381e113bd071624c86ed252e1a449588961048e1ab42b481a906361cbc8b182a1038a24ac7c88f8f1bae1af41ac8ba49007229c11c824b049e193c24c8913125a252c7af8f5b1ec2088411183591caa3da434892b112c2091c3568569299a3d8c0d48dd101ce200a4a5c94b1f9608a47e886911fa5252e10d821f1fc61a447f2492d9f9e3d9c10d8fe0922708e42e789098ed64dd2479c21b1f5d236e10d8dda918f086c7d648bd917a231c1108bec917b231c79282271de122c6088811d0e5122be1da912e914f093c3b5872f054a0c6a430c09900ca)) (q (ReplayFast.packedGroup 6 0x1aec30a817f119e029420e40338066532c15a437d8966139427386830b9a2e3215ac17f0ace00ce01982a50e6500ce019817f0066335462a82b4842b443410a4287822e12c210ac21505460abc15484e509b60df41f98abd050d0df62d28bcc850f00cc10ac28702fe139426d94df0d120fca0b4c169042a14e21bdcb6500e62b520c0c37b0302000c1be94430e5d0df613f818086e705fc246872e8303247c0c08e8b08760dec30583730c5612040c0817d0b3e169c1b4857f034a20341b58e6506460df4a06846a86df0dbc343446ba2c611aa240c76923ed0dce3b6837288d7116455181c088b329ac5b688f915aa05cc595443b923e06047458181123e0dc445e43a786660c721bdc18106f6247c9de437b8302000c48f942086ef33e467d853a86e70604745436f98fe086c63b4369946e39943818e8b06e20c8e1918b93044e08847bc43239cf63a3410d8e5a85b740841138f80851f086c7304265842e35bc6b686ae83030a7c0c041cf8e5a086c0e741fd99f2086c6aa41cf95ea37520c0c33303fa0604001872e830309940fe837706ea0a3c0c085ab008a4ba40e7428f83fa05e4a2e82b884cb07f41328003051e51741998c74851f099433f800303fa0a3c1b58181008a073a147c2650006226a132c72f03fb1cac0fe9358842f085c3578d430412347210bc04b041235020fec72b20c209fc2c294cb0a5a07f429d8d7d0096083c67c41fd8a9a14dc2a581251a5a35bc391820f1a39073e96c8260839b29f43958180838307f419141818006060453e93bd0d4a31cc39e41938d5e31ac315418180064ef453e86a518e60b34428416d8e0253b20b4c4ed1d1901b610b8e10805b0f34455802d132500ce157873280070da41b98003194605ea001c27f000600cc9a380cc80670dbc1b981690f2619d413f806d0ede000c019816d06d2099c1bd82291dee0b0477641698c1e09fc036876f000600cc33a837306de182c0b4891f038253043b4875907fa05f421491010a76033460a8cb8806702742de81e680071dbc03684610cea09fc1b4837306de1da448f8759000618fc395803303ce11ac3108193030212245a141938c7e16542188705039e0fc40e682650cbe171c0c983ec839f18fc2ca84311b8246542e18265039a0fbc0c9c4db09ba1cf2019c36f06e6247c001863f0e5616543b4806d08c219d413f836912b6530421d8dc1232a47842e18265039a0fbc26d873c80070dcc036891f00061d643b4876f0cea09fc1b4836f04ce08ec11c8481096a0a3c0b6895b0e5610ec6e0946b0b66102c0c9803309be116416d40338776256c7798ef71dda1e047568f030582015c1f18e45039e3be401987df0b320e9a26fc27f00da1dbc11d82390eb2120425a828f0cea0dcc1b78227032639340ec8e4683270dbc1b9867500da247c001827f0ede08ec11c8759090212d4147816d0e561da44ad946b087645f43828369032606ec230809b23c2137c5178c35186e2c2c6838955120a010c5ac8aaa89bf122451a8a330142452490c86e102860be44dd428f88c2079c36e828e896b11d423886371485120611d837300da247c001876f0cea09fc1b78f591e66333c7878f41199a3c0439581d9044e079c07a8e5280071994001823b1e8208a4780416982d2256a0c0c46b13c105b67988f0d02da06040ec94d51dfd11ae241848713d1079e4b1809d169e12044f4406d86e601b40f381698b5605a20f3c06d06d20dcc0f38629278d079e036827f06e611ac1b9806d06d216540f3842f278d05a60b481c288d7446439587fa832708e40c9443b8ed2432a1f4c59d03b246da0f3cf1b1e76083c77d408980c202220e4c553100905b60b68f3083033cc478681e51b9905b678681e71ea905a60248045030101b648f867506d20dcc1b7835514f608ec11c806d0dfa1e4c0b4816d03923bdc7808ead1dda0b042ef948083930d541148f470ec63c320b6c67506d20dcc1b7826706aa3c241bd81c91de905a61b783730f2619d421d836f0cea0dcc4ad84b510720fa4047806d14f606ec1b9836f0efe05a4290878f022e05b2036c37300da20e221dc413160a1e02036ca7b0ef61dbc11c823b0cea09fc1b980b1087601b426f808d08d612d226fc3bb096a10b499084df1dfe3aec7ac8f4b1e1a3d542c886a089bf137c7808ead1dda3bf4a4094670711137e1148f3d1e123d04759866313cd12d677d8f4f04523cea036c67514f606ec11c809b0ef602c425a836f06e610ec49c87a3047609fc0bd806d0a7512d627484e5096a19b2036c0b1013606ec2139345084603ec16283f1004601b45bf87450de501b626f84e300d91e8e058809b047206ec33a827f06e617ec0bd87a30a76109c9a2842301f6008c28793dd28811e8e27484b52882008a3c9cef31e6208a4796478da0ae41941148f92887719d413f837306de1e343c98ab114464c8421d479386de0dcc13f86750f1a1e4c779822920ca3f6c99081dd214d1e4e1b7837304fe19d43c6879312b64c8477d4793845207cc0ec90a726423f9a3c7cd9b06fd1e362098b051de61e0677681e51b851dfe0b493848ef70dcc1b493c68ec70b040e4c1c905f91cf616682b88ceb08d4307c36906390dfe1bf817c8acf16ac46e44f989f22f1229ccf6f1ce6089c7fc4535934a3ff2297c2e1151114b630491c30e5d) (q (ReplayFast.packedGroup 6 0x2844373818302e6282c432823d249628345018545027e281a20ec4090823283c8a481a78332069c4e580b7141510261ef9115141613ec508853d13e242ec8d389ca87bf032c47183df226a282c2919219142227c40b989cb05c30d1c17043dfa4e606b492d915f0da6522c6cc8347075a0a4c18e817f067600ec022800b01620ae42bf89df0502075414243ad9b320d1c07d831d023a0cea091c6c902450dce3ab873086df0f7c143847713d10d6631d80b904ff1d7413f8a1f00ea2a72177c9cb1472283a11bcad516da2ce44f68b6512f22d6a008c011046e23ac00842e38d5e31ac14e428796861dd459e4237846e458a074d2290aa603a43cf8075158e2cc40488b3881d348a42a980b901d2221c03a8ad701222db211ec7412452154c11e427f8eba29b403d80ca847b032c43280b9088e03a2109cb5508f62d220e2c1ad02f9068e5b28ad516564dbc5b0416983760814325415585561cca008c169002205543994197885a10420b4c0110d321cbc0aac2a118dd01b611c81be803b07144ef401184fe01b400e8011036e06ec3fc88b3050e084c9d3816880db22cc177815500da1a6c30e8197047a0dbc2a8834714ca0c7414e82390345065e34c8197046e0dca0cbc1690ace05fa0b4c16917cd01b60aa806d05de065c1d6837c832f13e4109823b046e08e4a66938500860b8c1b78551032e13a439882050d464fc414e42e3842608dc2049207046a08e411d84df1a024bfc39886a30d3e1e3422e83590839055603682ef04fe48a4893862702aa454c34686a3075a084c3c6823704721b741718d01081210ec194832713b62c3c2398b16887711948b0843b1391119641f8bae887745842398ade883b1f0420e89dd08e62c9a20ec329064e2b5a204d05520be08a47c742e38812084a036c2ef04fe0b8c03692290c4e05541d68213046e08e4204c09b081206b43c94409832e02c45bc41558c4e0554351951a80db0b8c177841d0e82154413f806d0d321a5434d86230c3a10ec23294d1011e3bac29a90d3081208dc11c819709d214ea232c4bf07e2443429a82370472065c2719246887701b434d86950d32154413f8cb1097e0fc42c786c080db10ec658847f0e6209fc34686a30d3e0fc4235863b08ca01b411b918288ff443402393850425107617182ef06df09fc1b786990d061a6c20e81ad025e00949c5824306390dbe1b7843b89f20df6a38873286df1cc4399876b18aa06b4836821285c70bbc13f84df06de08f439887330d461a7c3e58c5504261e3411a94cd06b215aa11ec7cb0d321cbc20e861d0c461a6c3418695087608dc11e8243063e0df412382e317660a7221dc179063a08e4a6692ff0c060b8c22e829c86df189c4bb8d0105de137c13f91530e660e3c3518155075a084c3c6823706360a9c0bd836f08fe272c4f8843b141511fe1c3813712350eb602284ea82ab055427c42ef84fe22cc25883ad05de2ce426f827f166a09fc58e89771a022cec9ff871a85df09fc45983ad0962488c23f82ef17b625dc6808be915e6137c9b78be088ff09fc45983ad09622dec13f8d0108fe137e3b590e888ff2b6431e8b76875b09fc2589223022e25dc68084df05ce0bd44ff8ae5176a2e9c05c88a1175a25445c390b5173e18b4437887b02fe458426887b1014a2e5405a847f23f60eb45c444dfa446137c1758ad516da2d8405c936f16c9137e5628b2b165a02e431e8b26897f18ec70c446b811e18ec16243fb87f632421c3d1b5090a22e21b7c8a317c50d4e843859b20ed0cd606581270256272214fc36f0d0e08841138cda81970a7c4da80cb138a0cd43aa813b04e21d4c4e18757137e235c1a989af077e26cc1a7885b0c5a26ec23893fd0c2a2d5c3994353853e26d406589c5066a1d5409d82710ea6270c3ab89bf0a0a235c00d89bb08e215744398843018a1aeca9389b30dee12fa062c01b06a6153c399861527fa18b43a8865109ce1bc437a80c50a762e849f642e182fa0b840bd4335853e26d406589c511ae0cd44e1846b137e486c4d983bf135e0e1c398446b866a032c4e288d70aa61f4436d8782866b032c4e288d701dd0a7e065880d1389032e06589af066a26d4235829f016e270c3b4873100e6060214fc335136a0ccc14f837986f2000c1ba429f866a0a7c4da446b866a26d44df854b0ede06a45ec84db0a321ff219ac355019626bc39b8335138611ac2a980b702f603fc240844909be1aec39991f90d3241b444d44df816e22746a580a0889305ec0be8cd1089112063bc8cd119a61ff2235c0cb137e1e0c05c848102750cd606589af24e608cc4df80a10a7a13ec90c91a71365032e19a89b508d613b409d80cb04e226cc19484df138612f405084fb08d20b9c4d844eda4b60cd44da89c309da0ca48af89b289db0cd44da846b0a0a354c1c684df22be26cc1af95270446088435d894d23f208cc53289b90142337c4dd44df866a26d42358d53068e0d841759163136512fe46b835316ae1d42240c9bf11ae12044e284b58eae1f42240c9bf08d626bc93989c304ee26c2235c9bf11ae0502065c0cb234a26fa1aec35d0141032e46b945524ca032c4dd80b5018a11c42db830d014221bc3748c4513850c2e02d80228273148418586ef0daa04e425f94d1089910ee9ff8a0e883b454c9d142b58a82191c397873107f2) (ReplayFast.packedGroup 6 0x4a7c1d282e31232139410a86a529860fb210bc12505022662107c6210302182430e8aeb08560e0c30e8621041e10ac3058033042d083e1b786210c3a18242bc81810c162bac21581930e46083c025436f8c421874304818115d610ac1c1436988b6114c22b428786de0a1c4f18485169d0c4e2648ec68617010c05942f986e201d2176c011144d0a5601d809906150a4e211838084db138498f4209813614ec95f8832839b257c2c440c382f601d41ae80c3144e0abc39980c3a99a10a4a6580c1967e14ec6558cb5043632f2002c0c1000a030a0e4c7770391070634e84a8837b199c568413591da23d4a6e94df0b5e01ea090c099048103e681290870cd2423203dca8700f626b458686fe80f7203c1118209201901d603a805580aa4d1203ac0030d1e35e202ac00301f2015439588d880ab03e4395812103360dc41b581cd013603e40018aed0b76015405885d1257e0a4c0678b6700ea519402f8263026a066c0d4807b0eda067e189947508ea027209ac785033d01d602a80b100062bb409081cd0b76026c07c817905264afc06785d10d8208140d2819b03521ad40de82ad026a01d40018371055a1124287892507e2130c2fa85c507ee2c1442581e51eb504d615680cf034a066c0d4807b01ce514c1e4813507e2130c189947508ea201209ac96d00e62d0a03dc9e900e6271a03ac13500ea01ec50c8073139904d60658c6300e61ab202ac0030b76048457681cd0d8214ec10281a906d603e435a94cd052a04d42d08247052e171413186b1019e000c1b882ad034a06a41b5876d22c60fdc0f38055082601d458282f9109504d607c81210352000c2dd8aed039a1b04a668295055a081414e853b07f20dac7d58179034a066c1b886bb06aa06c40e088f9026a389c1f88881124224a4850855909c221c4a77881304da0a3422c8c1f0bda234405b953915b90a5600187110ee61c4c7dc841084db032c5319539027504d65b988f9016e239a090c00301f21cac51340f9839a03e40018121193a0dd2090c37129d503e662980f90c1604840c094c70ede06f4001829f02fa05fca0687f506d60dc407f828d052a0c8c17689530b3e0a5c2c487690b8a098c05a813506d201cc1bd92630a7a42d4439918b04da10cc5699387027509b6136810f138d0da609a880504da299a176c00301f206040be837106465034a63876f06d21194039876916ca2aec1768bac88cb03e40c094c70ede1da41bdc37b14b20bb4572412181f204840c084af000610c42128c790a7509b61368bd486eb0c5c1ba422984524a0207cc0f908c908a65618229043e40a2232c00311da236418b8c74889311040fb8726888f139425984d88877141c43b441d8e72133c04e4419956a14a429343058d3e1c642fd4067a4ee0b0c033830486770d1c4d5833b06391046977842b019d07060e087aa87ef099c2088aed11b2241c0d4819b07ee027420c841d00e614ec21183ff131a033a20cc43314890fde483819b04e609b41fb8c1918390fde1398907033606a4520892304ce1044576890723de099c2088aed11b20fdc95f80ce87ef099c2088aed0ce610640d885bf101a0fda219c1a90336027405b89d6883b09ac20e890716d206a40cd8c170139107613388d911da533415680e7019e10749c2804705e23ee42b08584883b099c46c88ed299a0ab4137841d08222bb4178843304de09ac4838b6903522342219c5eb0bde14ec3088164883b05e42558cc722ba01dc09d44098812087c1118fa4883319c43358408882315b42d14409a11a086c7df43df8a9653c21aec01105010ce6139827101010bc60db81bb11d90bbe424853a819f2e8c067822304363eda16dc2db1d05069e4008bd1090e2ee2082c74d0e96181c59b4081820a028426381050142283c04081a7228d051e399872f171a1de2082c147083a04120a3c105022e04e40a382e1834e283a0a3c28d06061b3c1a09510825b0b841778553028e04b2177d229025a0b8688a83de8317131c040410587be020611980a10102283c09682e1228204120a3ca0b028e2192096c41105e228141778a0f025a062c170835c85df283c0d382ef033a04b2178ca0f05e2069c040835c85e3283c2088a0d019604b49258a030baa143450886e1027e281c236843312d61fea0c5c553234a219489a8845222a0204050412d941a04b44f886e301960bc40958a0b0466028429e88571406062c0bf80a5216a497c438887300de204c421918b233642f40a785cf0d7612e4399861529f2118421784191409062e50582330142032c178812b0a1a03fc9c1412d825a45ec508412d8dfa283439b87790dc21cdc50580cb11c61cc439786bb025a15448af89f105e233745028d99068e0a9c0c5817f010231ac25780a0825b06b422441059396284437e823d020a282c9ff828d13e104164e586fd0196284411e8a0b025a0c9418d408194220f7c50780cb0812272c0d6823d141a1e2c28082f10672155c58491c101ba040c02c88b70f7a44e485e86310f0e0204306810488130f7c50780cb1422151c256819d141614f485a886f10e6210c8c5840922be27c42f6919b147a053c3c386bb0b9e280c07f806f0e662534a7c817e8813032c1ef8a0f033a282c29e877922be1cbc4be89f085c3107420489f10876272c47182e08877283c06582f10256))))) (q (q (q (ReplayFast.packedGroup 6 0xb6418c408781b200d447a8005007e40940078d751aee45147f1825729e60d8c0d0814507760f84843905b20ee1644a42888b100e0e0c09a82bb05fd01f602d808c80db001430987df0fce1fdc4368439211e0abc77382a520a20afc0da403581b218b400294d501f2421c01f9025001e070c2c585af211e3cfc01a8ed100da3f8c30983310fce1bfc436880907765212036c0d9204a241c00294d50c5a189401f81c30b5e423c00781b71aea017c12b94f307060e7c933816307b6125c390808714121bfc11b403580b61ca46b395088063102c1a9400f81b24094007803108663882018c005001e409401882571fc6078c0364031800a003c01a905b0556423c0a2815f1dce00c44b9910d081628ec83b4031806a416c0b38005001e01140ac9025006218b46ba8d7700fa421c0f18fe300be097c954407d800a537c0074035800a003c81281f900d9003e8128005006a388403e905b03f2003a03ec00500623b448128e9b01ae01f2046c39f1e7d01f615582a9221a19bc4ca403580623b448128e9b01ae23d4002862d03ee07ec0f0905b210e3f8c2d282490552070c88682690556002c33794b301420c043e78303031500c600280311c4200d403e9025082223d203ec0050062388401a823f1fc6079482d800506da0d7201ac07d008a07ec0f090871fc60194a59927f05e500c6002803101b2409404c81b7052a00d4036d4df210d00d601f95090266016c046851f1aea35dc0fc81e320b63f8c12a816125524f4c16983af28c900c600280d9204a23d41258fe303c6003ea6a9086800b3e8c002800f006200d4710805b012a01b446c40959aea35dc3c8908703ba07cc0df8fe2806b07b40ed8034806335dc6ba800f0062236404a8e2101e700ec5cb409581e63f8c002803111b240940078fa30056025462040f3800a00c4056c24b11d902563ef87d5081e022e2168041808e4b62018c0ad001e1774848400f81b200140078e210062236407b8ca4806300147d1905b006207ac0ec8035a04a08fc7f14031800a003c710905b00b63e8c0188ee7006a022c0798095035e167483b83e30082023204ac00504963f8c7d187d30f120252079c08b1f4600c47738035000a003c710805b20fe18b4843896f0b2616d48c387d70fb60ae43db886d0bc20eec1e39077008216b41d192cd0e5212dc0a280f3020d00c682d82670fa6022c0078e21007a001402d824b0e523f8c07980fb20a20afc21a87df00621fdc2b74267800a416c7d187890116092c7f18095915a2252045c0d911d900c602d8fa3035e00c474d8179116218fa007c00f00fb0364812400fa0fe3e8c316826701ce19ac0f6800f0d4e27aa007c00504ce23b41bd826711b23e8c0f6907f01ce00ac6ba8d77108e0f2404a40059f46003c06c902511da022c710802b03da01f4812907f1da2036c6ba8d77000a0dfc82d82cf1fc6211c1e783c9210e025683b8c6701290b3e812907f1da210fc06d862d1aea35dc4f2845d076e092418d86c1059e41dca598097210d001683f866b087e036c028800480fb3b4406c90250116388406d8fa303da00ac028800f11da0c140a2807d0f2e1f540cb840f962241da182ced101b240940458e2101b6003c065837f060a416a1bfc1491dce05e479f430581b24094768808b1c42003c476819720ee025c84380db1f4607b4182841313d50c16330890705f24242045c0d9001e022c01d88ed013635d46bb92bf016506fe0d0905a8117022c007803b01b223b481282f11da218b483f86a701be10fca6686dd245228bc0df85f124b228cc1bf84d3016e27420dfced101b2409483f80df0c5a3e8c00788ed299a1b7421f805f1fc6075c4f2408b801e00ec06c90251da218b40df907f01be10fc3358a3121d6117436e842b076e1bb404541bf837e3e8c06c90251fc6075c768800f11da065c4d39076837f003c01d80d911da026c81282f11aea35dc02f94f324b2008c1f383db02664aa427b86ef07ee3cfa02bc1a91e7d003e7688fa311b206fc00788d900ae02b4a624057837e23647d1908700ae077422b4057837e236411a8fa3210e164c74d803100ad03661ae80ad8006424202bd1b71fc5003e0dd8ed11d3618b483f80d9087e11647108057210e25bc24590770082003c0088a3080af11647108ed11d3641fc06c843f0062024c11a8fe300ae1ea40ec80bf20b61e9c3d0830520ee103c056430587c60c1484844599da241fc74d80d9012641fc22c81db08ad116676887a908af08d47f14453a21a41da224c5a1048d111e0f08846886707ec0f6908729be3e8a209c69d2121001603e87950f361e243d2886b0fe65204002857104fa3f8c195824920dd10460f0837a880b077c16089a0870700fca54857703850e0616085b913350dee1258fe286d3488c05042db85b6506a060c2af01821cac74542db85b6086c1108e628183169c1b480c106eb00cc31540c1855e10a40bc80c086df31cc35282cc86d31cac3138043055e1c7a13ac4e7088d099683d902b1da6422c84980971c4900ce01986210302182c30e8d2d0d5e083c14086a4841f13943038275042a1012019c6210c12181c305861d041e152c1b4836f09760854019910304c90dc60bc856486df181c304820f06d2152c31081810c160b8c1ae86a4841f1824303820f263a18840c0860b15d6) (ReplayFast.packedGroup 6 0x10a41b8407d86ba4ef2027c743009d01ee1ae88ec80eb069c0404013815e02c4009406d8a760c7427293ac80af10bc214850a80a30b4416b82b0809f2cdc3a84031802223b200ece8b1122016c02b83ab293a01440c094cd270a23f4021806d0b4e0adc18b801d0d02098c358804e803b3a2c4489385008e00c41f8801d050e02e4109802c80db2244305872f00da09443248247063501b602888910c163a2c9c2804300b6015c0dd949d0d5601b4158831704c61ac413a853a80db1cbc3698e8b1122014402d86ab00da015ca6688fd075652740c08075005a1d04874849901d231c4171407585ca118439786bb1d1622449c2804302f6527401a84a30a76113c225826303a60d1c29588f923661b7c494886703462db2036ce8b293a125c01a82e280b7015c74588910c1606ec02886930062533447e805b0bd224ba02dc287004a04ba018c0312109015e448860b0376015c2e2892e80af2244125824d1d16014435594cd032e09940288e8b1122093435594cd0496198430a80572076411c7c5904f00da38342ce8039246a16d402d406d91220934745949d0cc2185481d90471aaa3e2c827859d007206842da8e0d03ea016e1e693e480af086c7d98de31f7a3f1404b8ec280a33a2c214949d009f14ec01ac1fd1af900c60c39042805b146431a802d0ec200d2016c731237a18d406587412452187401680810172287c51589db11f6049c0188499014e44840508a490e5e15041c582f70d7644a407f82b5073100c63a080b913b6049c8de8a1f245228ac51a91b301420e2c1e989ee805b1d04634864d0bfe00444fe400fa862408c0eb8fa080070d2c1614001800600040188003005a0d5431a8001001e424401ac771047900b600086610006003c016812d03924242016c02d000300048468035048a40940018553001e0dcc23190910ede0ce2024ca490ad2276a01ac00306e6000c2a9800f000242342318035063a08ec19c9024806b015c00140318ec24242016c0010c9a4232001c02d212201d41b5906f03360be482d800f00fa032c001902506aa00c447688f502f2011477381491c42535412b9087037a3f8c12e83810ce64b6404c92c920fe123ca324031801e00b4848807506d641bc17c905b000640941aa8001211a094c1268ed11fc6077c160947f0fc620444f4832f0002423401682531da2424403a836b20de000c812835505f2416c1268fe303be0b04a3f87e3100e02dc17e402d800242346ba8d7721ce0d7481282f1120e0004846864907321cca007c02d01b24094000908d21221a2c0078906805b0364812907f01ca037c0738e9b1da238840168635194900b606c902504e6000484680d9204a41fc06f8ed101ce388479f825b00b600b41cf802f84a623b2016d05b01b2409483f8f3f01ca3a6c0bc909101be3b4417880e71c420a5402d800f000242346ba8d7720de0d6c0168685210e07e43279479070e49dc1298259077623b47f182c10b7244943f3886d0bca0a9403d402d883a115429d400f81b240941788001211a01f4139800f04a623b447a80991e7e066c0bc802d212241fc17c836b01ce416c8378e2104ae0a54a328fe30c9e0b0409e80cc805b00048468451013201f40cd909128ca1a2c17c8e2102760dfc82d400f81b240946ba8d771da2036c06f80d71c4241fc0798e9a800b18d409d400180020364016400181b2000401790248003000483f800f000a18b435386a929aa537c710910d1d36254c0719076805f000483f866b001e27aa016d025000241fc002862d01ca037c073826f005e3a6c7688e211e7e02644a0805b29aa021c35386c50dda06742f192c88003000471080d9204a00b406d8ed101c23a6c00280351fc64434a6f8031128100d60008e2101b2409401680e11d36036c7688099000a01140e18577031a267a016cf3f00023884230800f000a00d482d949f13d200b40bc8ee70292032c6d189c7016e27b4290816f09ea0d14a6e402d81b2409401a905b001e00b44ef835b20de23d402482491fc501260079091009227ac34e90870002388400282fb08a5012606c9025001e00b413889de806b0554002402d9e7e01f40008e2101b2409400780050336424417c905b006a012402880e11d360264045894106fe41dc205813b0d3a124c84380d3009e00b2028c049006a424417c905b00fa0d540008e2101b2409400780cb098a05247f18ee7049605e447a4049a1220be482d807d0002388406c9025000a18b407c82730b4a032c0a488dd1dcd00d606c90250352424417c905b00fa0d540008e21001e00143168ed101b6032c0a48ee700920abc0bc908f1d3600d413e937701f100d604980011c42036481280db00a2424400787f10fde22243cc87a50872379405f9087077610f40e0400181b24094002803529aa421c0008ed100fa095c7f1909105f201b482d407d834a01d4848400181b218b4002803529aa03e48438355007e409400780871d3623d403e909120b601d40d2824f04ae4b248378fe307760f842029077015616440004087807e06dc04c8941285e4874a32833d0336064201ac08d1fc6021c02d80d9006a23d4002803f001e18b40e3879107760f8484380f920ee1644000840b1281023600281b701b200d447a8087052a016c01f8d751aee095ca79851f02660f6c95484f704aa)) (q (ReplayFast.packedGroup 6 0x45c76e41398a0a1aec09c88c122f242d49118afa8273549c09c416f855e289a0b6c131001202dc0b3c15f02fa05ec0218011270a226a0afc17b0c4e47e415782ec8273486456d41318012304c0988b01143a25e4038813910de47040acd219171104e685a84cb180a174c5f941318262457c85d8b89026b0ba454d4131982600248af823321762e2449081331439002602a8bbd02722bf40988b85064e002454b8135181628641848a74826301545de813915fa45ec0984139827226140aac01b029320b432a8820827304e48af8b848273303402a8bbd00122a5c6cc8283143209bc064400980aa04d46058bbd130a42ec57e8131001219545f7413580aa2ef409a813115fa303485d8a97143236641378283019226f45c240c986520ba409580c8826304e454b8c0d143209bc59481308273303409c8c0b00122fbc50c826f168609dc17a809d212e1f0a09cc117181a04e450c8b8508862d0a09ec32b0f6904d64c280ee826348645c2410d84de09c450d40c580aa0a02038c07117f203149398bfc818b01540388bf90c6a2a4c0628af9024e2ee417b8a15130600245f5922917f609ec46584b517fd031602a807117f218d45498bb905ee28544c1874114f22a242978bfb01fe0c9464488192316053c8d28b8080e301c41198bf680e3015450a8bb9026a2a4c0868bfd0a0a04c457c8543130612b485a886f10e6210c8c5813d1702549c5c781850f0e135c20a86bb0d7e01c45ff9401091209ec062413d8262457c57c4135826242ec57c410d82622be44c181351526134c0868da2826b015450a84c7177224dc0988af925122ffc4de8b8105d204ce1378468826304c4549813517fe05cc099413580aa04c454981271772487c5fd852317fa02dc17b8a1502f603fc21d4131826a2ffc098863d17f904d68b0884f125224dc8d38133a4322e02098c98301dd04b61748468820f04c428382e9127503c6348869301e103e68108dff0792407a01fc03b007e236207bc00f1f9607bc7af40f3a056038474f40f1a0f638941e4908481c701540668489014609e407182f50bae311428281ab121613f44398875064a1b7c30a8843114a218c55786bb0c5a119c39a40e38466033424480a304f22e9c4ae90b510e221ec43a87ed0f62229407180f301ee2ed4192831d03fe19545ca80ab21f2186407881f50461038e02a8233174e42d4438881310de14f44ae80cd0912028c13c84b101c625445cf80f9176a1de45c384d10c5a45843e580b5172a0294411816c81f30d2402a80a3019a09e41198ba712ba038c25890b510f61ec42448055063a0a048b087cb014a25cc4bd80f081c70154258811705ca0c941ab8093050225c4999839901c503de066848906c2254430f881b103a2e7c5c487af114a45e411788bb172903ce19580f281d71d4ca5340a393ba028c0758523165903ae07b80eb068e2b12075c055163a03ac59380a312f22c8c92d84c7019a2c9429e90b5170e21bc438862d09a2204c05a870102da4a9c59040f780aa03dc1ae8b1d04de03ac59380a31a7640c469c87650a7603341fc8489098e522c8168b2521e214f485a8b212a7621c207bc05506ba2c7413780eb164e028c192832b158a12f459290b510ea4844a45833b114a1d94005811d23d6033459081e70afe399ca3781d5066d03ce16383608147015407b80cd165603ac5938b1d04de0d740798055165603ac5938b1d126a25dc0518b2d158a238405b914914b9028e02a855101d62c9c58e8b2b0a0a24d44bb90bb165a0c54698853b04662c9485a887310f6210c40f934906c21aec192894d23f20c7453280a281ef01540758b27163a2cac49a8661091209ec1ae80f703560c9418e8aeb01f22b1493683151a62406c29d87790c2203144b8839881f30c9418e80b70126195483640f780aa03ac5938b1d165603ce49e90bb0c7a2b12075c055163a18d407980f7158a067491880eb062a12c459680b9019a277413d835d1e4503de4ee80f31642154c07b8009165503de02a80f3164218d452e8b1d0a461d9c59680b9019a211452a8b251646258458f808f2686249a079c055163a48a406689dd01e62b1407b8b2b0a464a5c596849114aa2c8a07bc05501e62b1458e9229019a277413d863514ba32b441d8b2d11522c7a079c05513ba48a4066863514ba2c7449a819d14f214bc918924b064a2cac1ea8b1e81d30ed432d40e385724434a2740a782923c940bc8eda8127015419280e300aa029c0c181ad06560c9c19291631402024c9e340a786560c9c1929149030601cc0538303022e47c2049c05504de0c945478183012603a403981ad05223282074c05502f6120431391f900220abc48a409381d201cc04940e980aa0c94071d1631941024e02a848100223c9203dc055036e06ec03d401d803a02c202ac91f00aa024c1b291cb01271cc4049833306f1024e049817f0e5e03041b3848c8127024c1998379123e4d640bc8235047208ec0c0843108520ddc35b8c5318d636a46ca8c9f1aca0fa468440b181c6025604a80b11f51025604a8fc281c740ac04a904c81b303040bf40d7a9961f3205fc27321c502c610f80008127024c0c040a7976a02dc57340979d320894570409584462932049c91f00fb0e9c03dc07d00f60d7421486a518a614ea046c3470639021e5448a79085e) (q (ReplayFast.packedGroup 6 0x4d54438853310264584a9c8bf281c70324009806d2432198453889470e1a002407780e28193004c0c18127010e00244c09219128e01b400980ef017e0bdc5c4408780da0c84082406d800a287c0028013010e01b4581921917160c9c1388009020e2a74330839b16e20b9460986d3291645843e58117057200cca2240878026001490c8b8b00da2c0c19382710c6a2a749398c13061229da036c005002609c490c8b8b019200249188c130dc6001431a8a9d2462304c286898914f214bc1928a89008606742a88013112601b404392f48193001490c8b8b002642ec54e8a1f05d204ac48b8b48817f002402a814529f610ea05ecb991535028e3e580550389001600291491a9602fc54a80bd149e028c00493af0a7a469c4b340a3949e004c051813b000a154c89a8343027e032c52a8070817f004c0648271017a00140769135243202fa076c013019209c405e800502f603fc6a580090a0e48640968adb170625244a2832b024e15d43218c950a7a42d444e8b87029a234c891886f10e218bc319873b02ea05dc26885e70dca04a408f40c9817a028c002817b01fe004c57f813d181e44d490c800902e6033205ec00502f605f4021833a8147028c009400580260014051c0b902710016009810d2432015406480bd035a004c05e8009000a03b4283812d0cc227cc244833b023a47ac16f80a2817b49cc05e40ed817a03245389273002602f426380c9152a00249d7846905ce2982064c0130c6a052a002c013019202e40ce800515fe486459480cc819302f400980090296131c09c8c03027614040969219019902f600980ed026602e431a819d021a02f406488ef12cd02f600980ed026602e40ce810d243202f2076c0550e6e004c07680b9033a18d4607833916022a6c594815881db004c39b8130800b02e400240c98026293c5808635026502fe05e8b0116522e2205ec013195a22fc56d40ab85060322036c2f710b9004e02a801304662eea009c055017a2f043698055017a2f040098009216a21cc8c5886f01562f0c03689690e5e1d945df816d1502280c05f8b6f030a2cba05fd15f00d902f602a8013001242d4439918b00da02f485d8a8114064e1c59740bd80aa01b407f80bd176e47ac19d40bd80aa01b407f80130e3a368c5408009216a21cc42188711026457c5b790bd0d7612e414c40ab80aa02ac036896902f606540be40ab80aa25a405580ef178102ae02a80ab00da004c05e84a900e200243ff819915024a1c43792130aa225a405f8b6f06a203b41a780b50c5a156c2228bb707f214ec259833f0cb22c5205fc05500260024036819915024a1c439918b1086154485e814f0d7603fc399817f086e0b8c8bf87251b2102f600d806c81572334036c06d243e02fc02a80130012280c5db84cb10e2204c29f84ab177e01b457480bd015654e4038810f07f229fa05fc055002600243ff806d0a9e2ba44b480730ff605ec35d80ff113a2eec25781230dae1b2c200902f129d01b602a8ae90026002403687ff017e01cc3fd817b09021aec36880ff113a2eea05fc05515d2004c004806d177e280c5db853f099621c443a8813114a02f419c95390b0201c426a8e6680db496c02a8013118a059a009d27300aa01b45db801315d218d45408091178101b605f83ff0922152c29d806d09ca24c493e40bf80aa004c5748a0324522efc4b48071034e02fc5e1827306e61d5c30a86290c422cdc3a4874f0c5a259205fc05500262ba49148bbf140601c40d38637017e18dc13990e302fa133444f81890cee0c9430a822d04560c741be94a104763e9205fc0a5017d004e91880550e822efc501896914f214bc1928a89008602940ce8bc102221b6c5e186e100262edc44681810f3a063c16e84a509e6436c13986190c5a117a0c0c0b5173a3b24038401380aa25a4009410586921d5c1b9909b0b4e04120a5c181001208cc85d92190295060639b813907fa319409980090a7a13ec85a886f02da045c3e5921911922c048d38b8882db134c063816c8267015439b86fd026619843bc8009030e063405b91490301063633085050dfa27342bd827b11be21d445287310c2a176433d413383021cdc09983fc830f42ec0c0c0550dfa1cdc0048181035a04cc3bc83df030e2384065813b0e6205f424486051ea5061e02a87370dfa04cc3bc8cd1001215ec7a991750955060602a86fd0e6e00240c086610ef2061a0b6c0b502d9061e0c39265016a51544ce8070830f14140c380cb14e209ec1758468830f141417b8187031709c423441878dc227cc8568873108621520c0c6fd0306015439b81330ef22bfc09980090a0a1cdc1fe872f02761aec50d82f7269223041c691790652311406694550c2d05b6186807082972bec0508b83083245840a541398266487c92d81308267002437e921f027204cc85d8a9d05ee457c1198b8b180e04ac13f925e8267487c37e81392176457c09982eb05ee29c2099c0090dfa487c09c816d0466457c2a8850502662e0c85a887300220cec421826f023a4d240bf86bb008e1ccc4a68a2114ca0b8a099c505026505b650f816d2176032a0b6c16d0652457c4f9416d85ee354c1b0826913c1031e26986791b46031c5a2413980aa04c4004816d139a059c0d6801102721cbc39991f9237e09bc34b883713222bec81990410972) (ReplayFast.packedGroup 6 0x290c4fd83290e7e456494e8b5d09de040c223405982561b8c2a182f70a1a028449484ad216a497c60d886f10e600a48e7841510860b2402c8b8f10f207a42e540ab98ca0552049c6fd18ca04540a480ab13aa248c91181171236028427f8093000a04dc18189e9190a27ec53b88ef1032290c421921f22720272049c0ab0dfa248c4ea81150292319432a9223014213fc37e8a43012602dc90c80b505d627ea05bc11723d647e41c786d9145e0ea406e89fb0386113205ac50920ce0272055c11501561bf40a49223014242d44398843016e14144e382f5016a1aec481934913ae487c4ed40b5816e271c91180a10a7a1f2c08b8c650e5e1ccc47294cb074a272415c86b9254205844eb869723722e32055c0b70dfa04540a48005244602844e390b505ea176c439884312ae1c1c48089c8814b11dc37c838b0d760a62043c4ad0a0e150c1e683c5079e086408d911e80e7366413880aa8037006c0398a4911ee0412039c01b0c6a032c016808711ee0444138921913fe2ca40a089d8803704444a1801b148a290490f82331492028429e84fb014a032c85d9149022e1f2c4ec8073234e27fc146844d12e60c7a052ca410222006c11980a109f6291490f8a49028a04b44ff915f051a045418f815f20d9006e52088f70222198405a854f014a032c2838271017227fc1748233014242d4439887b2316207c8ac836101fe0c94193817f12e24ccc4ec8399105a006c1718732817319848bd80b4814b290433080c510e2204c05a8111217604648a4917b0f962764050807313fe029429e84fb145202e423e9536818b140c85a80c8816b031406583691482292406280cb11ee291405a8a33018e276429e84fb234e1f1a05ac0ef13b2134c28a80b50b6e0282077c63708e20444195890d170e05c443780c9814200141ce839714510316524810d14822914088814501920314519847101de4a1c05a886f24ca20c44ec40c5821a05140648a4902220314093832b029e2762093c145021a031409880c91482141c522811128aa276409383c0826329145208a49016a03bc519810d028a03240888131027e3d241218f5682630434064811106ae04fc098414f816a2904522921b1492053c077c471061a03ba0a7c0d1146503264ff80c902ce032c08882e91482141c522818b02a22922064c347064a032c08889ff1482291406489d8818b2914520814f018a05644ff816d068e276420c8349149105b606581111482141c0b3801b031629220b3c111022a27641938f4882b304441a091f3022a27647a4832b243629220a7c47108fa120c519814f145103be4379286818b044406582e913fe03bc1a68111022a03147ab414fa1ae0012077d1f3022a3d241ab8f44817314cc29292932171021e2a984630a462912018c51707d90096012803080eb18d4043403181de02e4018405580aa01d20a6c055042d052e02a83fa82930154170414780aa051a0a1c055070d020602a8080827f015452d413d80aa12c209cc0550d8904d602a8906826701543a3413180aa4392094c05510a5048e02a8b34823f01541ae411580aa06b2088c055141d043e02a8b32821b01543bc410780aa0c52077c0111212169405c8011004a537447a40b980aa126407786910cfa4e2c016802512c2001434a8c6924524a5c2b1851b0e5e105c060817f1282266423d88f101722a0c03b872d039e37641038df681df1dac008937481db091c07e40e381c644340088c7911b20a7c3fa405b8d22016a071c0550862038c075835d0b7503ae25782151015038e21380bf8a7602f602a8aea8123007c253408780aa0d62038c3f1000901b6353872b0d55004e23e946f287a0e72004cc9b0d2e0faa002c087000a04e40094005810e002403680051822024460780bd15fe02fc03980710ea6334205fc06d0122303c0028c110a9e03aa038c06d000a30440488c0f00e2153c3a987fc80e301540368a1b010e002405e8aff000a30440488c0f0dd606b4039811912522d045cc8070817b01b40488c0f000a4a24608409180da001460889870caa024403680051822021c00484a108f202f44168aff016e331205ec09100da001460880bd10422bfa05ec06d000a30442a78087001202dc05e90a902f902460368005182202442e8854f0a76101c05e801b15fd02f60438009016e02ee0bd830b02f902460368005017a3042043c05500da00140438c110e1a148c36d813b181e2bfc05d807101222fc42e880bd89ce2d7a05dc013010e01b40028c110e1a04ec36d8aff0a46303c17b8a1b021a02ec05e8e3107ad02f6043806d0026001460886db15fe0c9c08a4087800a004c914841f17ea021c8779121033a01c45818a1f0fc20c9c90c8b8a810f01549148005083e2fd431a8a9d182602440028741160501b6043832100d9021e05e808700da004c05f870d001242ec08c8afb0a462c0417586e302862b2205fc06d0a4602f4043806d01c603b45278105017a04ac04380bf139903b60aa806c81c7004c1758134817b48640438adb00da006c4a38148810f486405e89f3017a004c04383bf143a148c03640c984e2041a043c087001102f60c1806d002609ec06480e3064e02f4004870d0a462a6c53b8343102a44244148d5f061e01c205ec01301c60c9c4a8807116e203240368b99017a488c60290b50a7a)))) (q (q (ReplayFast.packedGroup 6 0x152c2a68ce31a6e35cc0f7813504de1a5c091810f08e635ba004c00b023e003c00c8009002e006c09a8d3518d5006e08f94cb299a40047f690031ee207bc0f34017885e5334025877c8013006400780a50012006c2178017094e138428f851d003e045200dc11f00a2004a00cc0a502f2047c0098a890abe158400c8009060e09b489880150241006631a9259011e0ecc018954d00c9003e0078697023e004c0388023060d003e05281792996003c0b08d06802b139425783a507d9003e01d8eeb274d002e052811f299607fc00a803b0016136c26e855f02c6329492c8eeb011e045400c851d07ce0b0c9d3813300fa43ac00d400b802a047c00581ff001e50bca8e8015001e023c31a8437000a047c30281350101003e00a811f299607fc007842f0d2e34b4352877c801f02940bc800f075e55341f6806588621cac1d0400f823e532c005800f00ca019c00a803b03fe004c035843107da1a944cc84f1033e18d4044406b823e532c005800f00ca019c00a806b0c6a496477583b30062163c00d406ba99607fc0a640678026152c2a6819f1add019608f94cb00ca338c1038d3680cb01941f68ca909ca0b8a032c015014a05e421880b70bed00560528009023e0054032401f803e0432032c0090026005c028c30700c2008e04c8431008e02ca00bc179085e1a5c2b080b925dd002e0528179023e008c69b8d3500a2002400b800b27be10c405c401780120056270855f0a3a147c2888115074a0184217869701220432005c0a500121abc0dc80650016005400b83b311fe0fcc27b86970ac216a459b8b9b021901962e480a50012047c35781b902f24aa4032806b033a49941a694550132019c2178697094d019e030826d0862011c1d285a900ce091c2c3406b80260454898856128f20c1a032c17901510146a6580a502f215546834023815607fc08f94cb133202940ff802300be49640cc8163007653cc0bc94cb0026037c0288431015e2df410380d31d81014602f92590c6a00eca79811f299601941f683af00d60494a3c867f00a20982032d2230bed008e0dc80a502f2004c00480b508c2039c03f806118be318404c80650862011c01140b5814a002408f94cb016a2662011c3bd074a16a4357802309e60ec40768586816b05e421780b501730e9405bc72b0b0d02d621786970ac2129c696811f21423ee426d851f021a14ec08a8a17089e1d6a004c005086e0024030842f111d029608f80131e4a02946e4820101571a5c09a40a5823e030c06b89f88143041c035815d0d66055a049c09301421c9c6ff40a183ee07ac6ec40939c223e340f69010811b0ab40d883cd1f39021e1e6901e801f003c07b8fe080e300240384081a042408c1e3901e801303c400440739c4641e41e6908880df37a47ee83cd1fc101861f883eb000900b61e480048037106c29d4013802605ec00d802d054e31ba016c01b002605ec060816e8037004c0bd817d00861cbc399801b0c4e1a649c2836f05460c7a00dc01302fa1ccc0bd80bd059a04d408f8cb4802700b400d927329161b4c0098115022e1f2c188885e8027047c046802d0036522c5d4802d0036522c305915f033248443b292730da602f4030857f0c5616a4037853b06760d1c10193ed00160474068817f057204d40ea8cb104c60a1431689e913d6004c4f1406f805a006c26380a124221d94369829f02f201ba030c02d0036522c26380a124221d943698061053e05e41d2806f826a2882030c0bd01ea0eb40bf4059848208e463c4049879a0012016c0590c6a032c37e8c65020a020417b8553005a06742a58073000a145c037872f0e66158402486210c524864043819308061fd40bf840d07660fbc01880610b820592043cc65020a154c0168463010209c431a811f020e34c2024c463010209c437e804880df1bf46328059020a154c0168463010209c431a80cb033a01bc024c049195a22fc90c89c880df1aec02c8073000a145c37e8c65020a154c0168463010209c431a80cb05ee14340ce854b0936021c384885d11820c943e2831b22c60a9c15083350fba01bc08f92491a62144a039c073010f319402c810524324e92039cc6500b204142a9802d08c617540408271033a021c31a80cb05ee14348d488c111861f1440f8361064a4ad48b1831b01420cd4256882f195e1f741e180ff294a05fc30a80730e65021e2a3854913b501ce2ea83bb054a0a849878073294a185439885610f1901ce1e483c31aba20ba02cc0930332032c02c80ab000a02048af93a5010e290c4fd807322be001404389fb065204ac11980a1095a0bdc286809d014a1aec9a4929d16ba22dc8e79155238e0b2c8a786530e7d02968af89fb065208cc05080050aa21ccc8fc894d106e28941c58347011a080c5328d8305dd021e11980a1095a0bdc2868543233214f485a886f10e221cc4098843231630e43858a3d0d76021c0668a2d23f203fc05289f480b3032c05580b5016e032c055808105ee154437e872f0e660434119915f00b2290c4fd8329068e023419d820321a60c243d682ef06be0d8410d8ce480b3028430a8081077602e487080588173457c4fa833b21a604744fb8bd702fd02de05586fd016e1cbc8fc810c816f032c05580b587761aec04082f70a1a08cc8af80a1274a1c2445b88c1239e45548bc87c5216a) (ReplayFast.packedGroup 6 0xe644b8810d0c8a003c00c801703610066178869d098600b406740178b9e0f3403680050846082435891fa8023003401f80110676045451340118b7623b446c80bd299a00fc006801305e242ec8a4891b022e02140b0844d285e53cc00282b10a760c5c95f83ff1f56098c0678485090e11bc0a1883f0f7e30da006ca27017a23b446c85bb05e205e410287330e621b4c28992150732005c2af856107ee0ee40679453002201749d981b10062003200bc0bd11da236404d85bb144e0bc420686350e661cc43698513242a157c2b083f728a64964008c0cf055a0f249248004801f514c111945304363ec2006c3c700090026206817e800f40cc1e6903c8003047c00780010366001c03080010b3e004c0048001001e00440068d37002d0046000800f18be31840c9400d81ce35bc6b681928013004c0008691205642140738e24800f004c000800f085e006400d8009203e001c00780010036408c7bd8dff02d610bc019862b0b4e40a400680b30086195c76d400d8002003c69a800d0021006e217859f0d260dd200cc001001e10bc02285ab016602f400c86930c56083c85440198002003c05e842f008a02cc00980091a6a42a2003c6970031000600d801f001e000405e800729be00bc00280450659007e88680008037003c00094df0046004c004808b085a065c18980db003d001e0008013001e34d407594df0011000601180130002003c15688ed032e001c139826b043e036c0048a271d82094c204860104963d7c02986390e6e025434e85610251001e00788ed055a2bb42dd802300260bc401480370b8a006c003809300f2092c034800503a24ed41ec870f05aa011c05086fb0caa314200dc029006e008c1f287330b8a168438a85f8800f16ec57688ed0052006c76d8037055a3dec015800f0046065c00980410fae1edc399804d201e42bc03b800507b2001a026c5c50892012e308853a8037003c009817904960742003c0011ef6165c015901f15da16ec76d80410fae1f643db882b0722001c2058c51008d001e0008f7b0b2e00ac220801b000e07c2023c2d32965010600084c11ef500de00088ed001e00a412690270046065c7bd8597055a00ac01781b102d64f8c1c44029801e008c47681970052001401782ad1f96042457685bb006e010c5cb40378026001403b8edb1ef600ac476800121e61f4c3eb87890f6e042c857944f201e168435a8297057a409a014c2ad1f96014c08480011ef6165c015800f004623b40cb901f01360eec01480b300863b6c01b85fd072608a487981f10fa61f6422087890fd21e6c1508083201e04041458573039500de0008f7b0b2e00aca8a4029801e00dc011c00f00260c1c011804102f2000402382ad11da039c1298edb1ef6409c12580290b2e04247e58cf70579011e00794df221a0182020cdc901ce3c92011c0230776003c00983070002408470e80cf04d6083480082532102092c7ef8c410fce21b41c494df20f9008e0078013060e00040028023041a01046b78d6d1c3a033c79d9001128205e4129840b1dca4204125824f1fbe31043ef88250a2641cc18d8395054a420a020c0230026003c0738c5f18c20ab400f94df0a76109c03040238026008c183800f204203e46ff8485008201dc071813b0c6a0272011c273090e408200dc0a72021003e009800f0046009c210801b008e02fa011c023004f0df446c40238026006c0238211001e009c9de8c790045009e009801b004e011e69a80e11905009e00985ab008e263c5d5801b004e003a023c013001e006ca2380278d2e03ca00dc211001e37fc62f8c611b62006c10580011bee43c4011c6b10a7500260048134803f0004156820d12e637da004c0610012317c6308e250d2e0ab40228b96801309ac03080db004e002434b8001043e0834011801f128202b200fc49d0496007c00240239d963b3c1898ec1079a25cc24e80048033004c8158e25003a036c4a08ed2802310bc69692b68013004400486970d460064011803788462bb42dd853a80470024351801900221a5c476800115da06c415685bb032e081414e8881000a02341e6821f203d006600480192452158424f80050796372479e83cd1e71006600880090d460064216849d000a008c017cdff010e408a011c0090d16004400c842d093a0014039806f0846102c34b86610046317c630853a804700043008c410fbe21fc0118d731ae214ea011c58d0c35007e80183cd1ffd0066008804500121a5c000868b0d4619844b9801f077600640118aef1f95008e0119023204e16343614023841a004c06d92d91d89007e00283cb094601bc039843d0c0200dc00ccdff041a37da008c0090d2e1a8c0008019000a006c00986a30d2e000404b83cd003e03840088e94803f004480f40198002025c2c686610776004c00c85b90bc222143c48879003737fc1128db0803337a47e580e11cdd004688688d8801300440308013060e003c0238099001206cc0db85b10d4e00641e5804d0a220fd447f84f30766044c07e8b750d6a191200cc0e300c100260088013060e003c004802f0d4d003e00782890c81003e6ff8e1d01ca36c2005c55f1699002605280090d22002c2cf811f001e005e69a8192801f002434881348017047c00985510a96153c69b8d2d022a0ff413c80668013047ca6580130012)) (q (ReplayFast.packedGroup 5 0x400394cd08522464218842f023e02fc00a800b0009001e00394cb00f9002e69e8d41078e209a003c001007602cc08f94cb0055000608f8007123e0074007802d006600041ba859f0b5200a42b0889b001e00b408f891f003a00cc003800106ea167c2d480290ac2026c05d4001805a00cc395800f0eae1d9c2a5801d123e001c0008013023e10bc21884290052356c00580050be603a429d8371006a121c02a846f04de288461640359a82086c675400b80660074218842f005a003c2a592d3001613946354033923e047c006402d8e62003c00e80070e5e169c02b8374801f007448f8007023e003c0588035293a1cbc2d38192801f007448f8007023e003c0168033081601ec314842f086210a401480bd16a2064c2e285bf026a336c42085311a8233fc1e88d4c80670dd42cf85a90052129c8508fb9007d00b6019801c801f247c08f85bb11da2bb4025801d123e047c476809b15da16ec3998007005a14ec360802908460a4c8508fb909c224cc007402d825225c41a484490635007648f8007023e23649de860b005a18ac2cf85a9005200748508fb9094e3a2c01fc4e116be043200ec11f123e23649de860b000e00b4315859f0b5200a400e856102f900b608f891f11b200b4013c421004d00de2b088bc805b047c48f88d90c524ef4003800100260b6c06a8253049e05a40168425005200dc00e8139021a09bc38c832306ae1fac4d44037823e247c46c802d084a00a49de801301aa027c01b862918f20a7c0039297002e05f453c855f00c601641ee909e806f0ffc016c91f023e009e63c829f0a75007608f8bca800f001c49f801c800f047c003800c803b001c00dc11f004d001e08f86271752006c00e86910d2e00b400392cf277605fa016c11f29f210dc014401b817a483c012801b14de18d4939921905c601d4083813d18b9006e3b5872f023e0362003c00100260fc4003826f0442052c00d400787e200140168037000e381201bc3c7079e380a016c3f1005a0012014c3f1000a000401b8029007e0f24703821b1bbd00fe4799034806f0fc40028001006e00fc1e788c7000d00fe35e8000806f0f1c1e682c4803300dc00c828f1d0100de74a8f9d043a407a017c03d0492017c18d80fb16cd00b681e8e07079240d2015cc730d4a42a2014cfb5043640f2011c15b007a0e1408a4009817a0ecc2018008803f15f42bf8583075e43ac97490c50cba16a42d3954d006214740a3401b9d4236cc75383f10091006611082271efd005e06c872e80231b1c5cd81cc801f0434058400d817a23b446c85bb0e661b4c36686d90e6200441568001001a0bc429d82050d82) (q (ReplayFast.packedGroup 4 0x182c00582db001e0044004862b0b52169c00c8d5b078e001424a8ab68013001c08f8a910022002c16d80031cca0a7c05f842500320f1c002800900610046007811f000e002c16d93bd0406182c548800100263a2c6cc8347002a18a4008810d009e008414d802302fd00460058007023e0b6c0078013002a000c732829f18f24ef43fa8019078e0014314860b152214741f683b100210056215812501a2007a007c11f000e002c9de820318f20a7c313800f00260d1c53282ee801f1dac012812e8017001c08f800b0d2e3a2a005c007023e4ef41018a910002002c00784a700260d1c06882c3007a05fa009c0070145003e003811f277a182c005862b0b4e00dc397400b800e047c0134003823e001c000859f29aa0a7c63c93bd0c16000c34990f10c55000e08f800129aa016c003811f000253549de860b02fa05fc01e80c102b6167c315829f1522005c101802f0ba2002c12981530eae000c08a400b8002542408f800129aa4ef40e98263062e0d1c08a9297020e0aca003c0010026047c00381bb299a182c314842f086210a400594d5001e14c405e8b510a7617142df891d19fe324c66d82631a9a074c01c859d062e32d46978179194e46dc3af81d91aa2243c0b08717020d003e0008007299a189c09a400b8002001ca668627026a) (ReplayFast.packedGroup 1 0x30002006a001c11f000224fc006400180022af4001811f000e0a7c63c93bd1cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33964 : (runProg 6 (evenMask 217) (s33964,get4 s33964 0) p33964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z7599 u94 94),(R u1 Z3 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4848 u72 72),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u109 Z1924 109),Z5802,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6821,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z164,Z3773,(R Z7784 u94 94),Z164⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5012,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2065,Z6056,Z2065,Z2065⟩,⟨Z2869,Z6975,Z2869,Z2869⟩⟩,⟨⟨Z463,Z4074,Z463,Z463⟩,⟨(R u90 Z1440 90),Z5282,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2246 43),Z6356,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3056,(R Z7304 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4588,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5673,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7428,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7654 u94 94),(R u65 Z32 65)⟩,⟨(R u22 Z1109 22),(R Z4876 u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1972,Z5825,Z1972,Z1972⟩,⟨(R u126 Z2768 126),(R Z6852 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7836 u64 64),(R u65 Z233 65)⟩,⟨(R u90 Z1337 90),Z5030,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2096,(R Z6168 u64 64),Z2096,Z2096⟩,⟨Z2885,Z7016,Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4216,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),(R Z5355 u84 84),(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,⟨(R u107 Z2278 107),Z6434,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,(R Z7330 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z810,Z4684,Z810,Z810⟩,⟨Z1780,Z5692,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z6688 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,(R Z7456 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z7676,(R u65 Z65 65)⟩,⟨(R u87 Z1181 87),(R Z4895 u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,Z5856,Z2017,Z2017⟩,⟨(R Z2813 u23 23),(R Z6908 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z324 u23 23),Z3863,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1365,Z5053,Z1365,Z1365⟩,⟨Z2201,(R Z6262 u16 16),Z2201,Z2201⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7073 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4474,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z5384 u84 84),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 Z2334 45),Z6470,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R (R Z7367 u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z907 u26 26),(R Z4747 u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1843,Z5758,Z1843,Z1843⟩,⟨(R u113 Z2603 113),Z6758,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,Z7484,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,Z7748,(R u65 Z118 65)⟩,⟨(R u87 Z1198 87),(R Z4943 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2049,(R Z5996 u94 94),Z2049,Z2049⟩,⟨Z2840,Z6939,Z2840,Z2840⟩⟩,⟨⟨Z365,(R Z4009 u72 72),Z365,Z365⟩,⟨Z1411,Z5253,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z6314 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),Z7235,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z608,Z4509,Z608,Z608⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5405 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2481,Z6552,Z2481,Z2481⟩,⟨Z3298,Z7403,Z3298,Z3298⟩⟩,⟨⟨Z995,(R (R Z4790 u72 72) u84 84),Z995,Z995⟩,⟨Z1876,Z5780,Z1876,Z1876⟩,⟨Z2651,Z6789,Z2651,Z2651⟩,⟨Z3501,(R Z7534 u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R (R Z7604 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u22 Z1097 22),(R Z4862 u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1939,Z5807,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z6825,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3795,(R Z7788 u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1278 u26 26),Z5016,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2069,(R Z6106 u16 16),Z2069,Z2069⟩,⟨Z2873,Z6980,Z2873,Z2873⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4083,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1446,Z5291,Z1446,Z1446⟩,⟨(R u43 Z2250 43),(R Z6398 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3075 u64 64),(R (R Z7311 u16 16) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4618,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,Z5677,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6616,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,Z7432,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7658 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1113 22),(R Z4880 u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1979,Z5834,Z1979,Z1979⟩,⟨(R u126 Z2777 126),(R Z6862 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z260,Z3831,Z260,Z260⟩,⟨(R u90 Z1347 90),Z5036,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u72 72),Z6188,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2890,(R Z7026 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u43 Z521 43),Z4232,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1579,(R Z5359 u84 84),Z1579,Z1579⟩,⟨(R u45 Z2301 45),Z6442,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3119 45),(R (R Z7342 u16 16) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u78 Z819 78),Z4708,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u43 Z1789 43),Z5697,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z6706 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3388,(R (R Z7460 u64 64) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7682,(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),(R Z4902 u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,Z5863,Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R Z6919 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z3875,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,(R Z5199 u84 84),Z1384,Z1384⟩,⟨(R Z2206 u110 110),(R Z6276 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u90 Z2976 90),Z7112,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z579,Z4479,Z579,Z579⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5389 u84 84),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6478,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3258 u125 125),(R (R Z7376 u16 16) u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4772 u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,Z5764,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z7502,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R Z7758 u64 64),(R u65 Z128 65)⟩,⟨(R u22 Z1212 22),(R Z4948 u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2053,Z6006,Z2053,Z2053⟩,⟨Z2847,Z6944,Z2847,Z2847⟩⟩,⟨⟨(R Z374 u16 16),(R Z4020 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1419,Z5268,Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z6324,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z612,Z4554,Z612,Z612⟩,⟨Z1660,(R Z5412 u84 84),Z1660,Z1660⟩,⟨(R Z2485 u110 110),(R Z6572 u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u126 Z3303 126),Z7407,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z999,(R (R Z4794 u72 72) u84 84),Z999,Z999⟩,⟨Z1882,Z5787,Z1882,Z1882⟩,⟨Z2660,(R Z6797 u94 94),Z2660,Z2660⟩,⟨Z3519,Z7557,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7643 u94 94),(R u65 Z22 65)⟩,⟨(R u22 Z1101 22),(R Z4867 u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1959,Z5813,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z6839 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3811,(R (R Z7793 u64 64) u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),Z5021,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2077,Z6120,Z2077,Z2077⟩,⟨Z2877,Z6997,Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4096,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1455 90),Z5300,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,(R Z7320 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R Z773 u77 77),Z4646,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6630,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,Z7446,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z7666 u64 64),(R u1 Z41 1)⟩,⟨(R u22 Z1118 22),(R Z4885 u72 72),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1988,Z5842,Z1988,Z1988⟩,⟨Z2790,Z6870,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z291 78),Z3847,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5042,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7058 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4252,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1599 93),(R Z5374 u84 84),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2309 45),Z6454,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z7358 u16 16),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4735 u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z5702,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z6722 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3399,Z7470,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R Z7701 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),Z4929,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R Z5968 u16 16),Z2032,Z2032⟩,⟨Z2827,(R Z6928 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z346 87),Z3884,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1391,(R Z5203 u84 84),Z1391,Z1391⟩,⟨(R u43 Z2221 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2984 126),(R Z7141 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4489,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,(R Z5393 u84 84),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6486,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3263 u125 125),(R Z7385 u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4777 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,Z5770,Z1858,Z1858⟩,⟨Z2633,Z6779,Z2633,Z2633⟩,⟨Z3467,Z7508,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3759,(R (R Z7775 u64 64) u94 94),Z146⟩,⟨(R u22 Z1216 22),Z4993,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2057,(R Z6026 u64 64),Z2057,Z2057⟩,⟨Z2856,Z6959,Z2856,Z2856⟩⟩,⟨⟨(R Z379 u16 16),(R Z4032 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1423,Z5273,Z1423,Z1423⟩,⟨(R u107 Z2238 107),Z6334,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),(R Z7295 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z616,Z4572,Z616,Z616⟩,⟨Z1670,Z5664,Z1670,Z1670⟩,⟨(R u49 Z2495 49),(R Z6582 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3307,(R Z7414 u94 94),Z3307,Z3307⟩⟩,⟨⟨Z1003,(R Z4839 u72 72),Z1003,Z1003⟩,⟨Z1886,Z5792,Z1886,Z1886⟩,⟨Z2671,(R Z6805 u64 64),Z2671,Z2671⟩,⟨Z3547,Z7573,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z7649,(R u65 Z26 65)⟩,⟨(R u22 Z1105 22),(R Z4871 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨(R u22 Z2750 22),(R Z6847 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R Z7807 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z5025,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨Z2881,(R Z7004 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z498 78),(R Z4192 u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5307,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u107 Z2274 107),Z6422,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3096,(R Z7325 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z804 78),Z4664,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z7452 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,Z7670,(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),(R Z4890 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1994 u110 110),Z5849,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2809 u23 23),Z6889,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z305,Z3859,Z305,Z305⟩,⟨(R (R u90 Z1359 90) u94 94),Z5047,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2175,(R Z6254 u16 16),Z2175,Z2175⟩,⟨(R Z2942 u125 125),(R Z7063 u16 16),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4268 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1603 87),(R Z5379 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2322 109),Z6462,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R (R Z7363 u16 16) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4743 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),Z5754,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6736,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,(R Z7478 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R Z7736 u94 94),(R u1 Z104 1)⟩,⟨(R u87 Z1193 87),Z4934,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨(R u87 Z2831 87),Z6934,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z357,(R Z3976 u72 72),Z357,Z357⟩,⟨Z1401,Z5248,Z1401,Z1401⟩,⟨(R u43 Z2225 43),Z6300,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7179 u16 16) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨Z1627,(R Z5399 u84 84),Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6536 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3294 126),(R Z7392 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z991,(R Z4781 u72 72),Z991,Z991⟩,⟨Z1869,Z5775,Z1869,Z1869⟩,⟨Z2647,(R Z6784 u94 94),Z2647,Z2647⟩,⟨Z3495,Z7526,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7779 u94 94),Z160⟩,⟨Z1220,Z4997,Z1220,Z1220⟩,⟨Z2061,Z6044,Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R Z6970 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4040 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,Z5278,Z1433,Z1433⟩,⟨Z2242,(R Z6346 u64 64),Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R Z7300 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4576,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1674 u94 94),Z5668,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2507 113),(R Z6592 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3315,Z7424,Z3315,Z3315⟩⟩,⟨⟨Z1007,(R Z4843 u72 72),Z1007,Z1007⟩,⟨Z1890,Z5797,Z1890,Z1890⟩,⟨(R Z2678 u84 84),Z6812,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3559,(R Z7588 u94 94),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7600 u94 94),(R u1 Z5 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4859 u72 72),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u109 Z1925 109),Z5803,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),Z6822,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z165,Z3774,(R Z7785 u94 94),Z165⟩,⟨Z1254,Z5013,Z1254,Z1254⟩,⟨Z2066,(R Z6066 u94 94),Z2066,Z2066⟩,⟨Z2870,Z6976,Z2870,Z2870⟩⟩,⟨⟨Z474,Z4076,Z474,Z474⟩,⟨(R u90 Z1442 90),Z5284,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),Z6364,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,(R Z7305 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z724,Z4594,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5674,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z6602,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7655 u94 94),(R u65 Z34 65)⟩,⟨(R u22 Z1110 22),(R Z4877 u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1973,Z5827,Z1973,Z1973⟩,⟨(R u126 Z2771 126),(R Z6853 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R Z7839 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1341 90),Z5031,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2097 u72 72),Z6176,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2886,Z7018,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z505 90),Z4220,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R Z5356 u84 84),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3103,(R Z7333 u16 16),Z3103,Z3103⟩⟩,⟨⟨Z813,Z4694,Z813,Z813⟩,⟨Z1781,Z5693,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R Z7457 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7677 u64 64),(R u65 Z66 65)⟩,⟨(R u87 Z1182 87),(R Z4897 u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z5857,Z2018,Z2018⟩,⟨Z2816,Z6913,Z2816,Z2816⟩⟩,⟨⟨(R Z325 u23 23),Z3864,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1368,Z5055,Z1368,Z1368⟩,⟨(R Z2202 u110 110),(R Z6264 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7081 u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1610 93),(R Z5385 u84 84),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6472,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3242,(R (R Z7368 u16 16) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4748 u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1844,Z5760,Z1844,Z1844⟩,⟨(R u113 Z2604 113),(R Z6764 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R Z7485 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R Z7753 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1199 87),(R Z4944 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨Z2841,Z6940,Z2841,Z2841⟩⟩,⟨⟨Z366,(R Z4010 u72 72),Z366,Z366⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6316 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),Z7251,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z609,Z4511,Z609,Z609⟩,⟨Z1656,(R Z5408 u84 84),Z1656,Z1656⟩,⟨(R Z2482 u110 110),Z6560,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3299,Z7404,Z3299,Z3299⟩⟩,⟨⟨Z996,(R (R Z4791 u72 72) u84 84),Z996,Z996⟩,⟨Z1879,Z5782,Z1879,Z1879⟩,⟨Z2652,(R Z6792 u64 64),Z2652,Z2652⟩,⟨Z3503,(R Z7535 u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,Z7623,(R u65 Z19 65)⟩,⟨(R u22 Z1098 22),(R Z4863 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1943,Z5808,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6826,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3797,(R (R Z7790 u64 64) u94 94),(R Z189 u72 72)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5017,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2072,(R Z6108 u16 16),Z2072,Z2072⟩,⟨Z2874,(R Z6981 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4084,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1449,Z5293,Z1449,Z1449⟩,⟨(R u43 Z2251 43),(R Z6400 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3077 u64 64),(R Z7315 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4626,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,Z5679,Z1742,Z1742⟩,⟨Z2522,Z6620,Z2522,Z2522⟩,⟨Z3325,(R Z7433 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7659 u64 64) u94 94),(R u1 Z38 1)⟩,⟨(R u22 Z1114 22),(R Z4882 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1981,Z5836,Z1981,Z1981⟩,⟨(R Z2783 u86 86),Z6863,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u22 Z263 22),Z3842,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1348 90),Z5037,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),(R Z6234 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2891,Z7032,Z2891,Z2891⟩⟩,⟨⟨(R u43 Z522 43),Z4236,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1582,(R Z5360 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2306 45),(R Z6446 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3195 126),(R (R Z7344 u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z822,Z4712,Z822,Z822⟩,⟨(R u43 Z1802 43),Z5698,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2555 113),(R Z6708 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,Z7464,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,Z7683,(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),(R Z4921 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2023,Z5865,Z2023,Z2023⟩,⟨Z2821,(R Z6920 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z3880,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,(R Z5200 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2212 43),(R Z6280 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2978 126),(R Z7138 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4485,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1614 93),(R Z5390 u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6480,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3260 u125 125),(R Z7379 u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4774 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1851,Z5767,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z6773 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,(R Z7503 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7759,(R u65 Z130 65)⟩,⟨(R u22 Z1213 22),(R Z4949 u84 84),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2054,Z6007,Z2054,Z2054⟩,⟨Z2850,(R Z6945 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z375 u16 16),(R Z4026 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1420,Z5270,Z1420,Z1420⟩,⟨(R u107 Z2235 107),Z6326,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),(R Z7277 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z613,Z4555,Z613,Z613⟩,⟨Z1661,(R Z5414 u84 84),Z1661,Z1661⟩,⟨(R u49 Z2490 49),(R Z6576 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u126 Z3304 126),(R Z7410 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1000,(R (R Z4795 u72 72) u84 84),Z1000,Z1000⟩,⟨Z1883,Z5789,Z1883,Z1883⟩,⟨Z2662,Z6800,Z2662,Z2662⟩,⟨Z3525,Z7568,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7646,(R u65 Z23 65)⟩,⟨(R u22 Z1102 22),(R Z4868 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1962,Z5815,Z1962,Z1962⟩,⟨(R Z2731 u125 125),Z6842,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R (R Z7795 u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5022,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2078,Z6122,Z2078,Z2078⟩,⟨Z2878,(R Z7001 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z492 78),Z4106,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1458,Z5303,Z1458,Z1458⟩,⟨(R u107 Z2271 107),Z6410,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3090,(R Z7321 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R Z774 u77 77),Z4648,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1755,Z5683,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6648,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7667,(R u1 Z42 1)⟩,⟨(R u22 Z1120 22),(R Z4886 u72 72),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R Z1990 u110 110),Z5843,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2792,Z6871,Z2792,Z2792⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3848,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5043,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4265 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5375 u84 84),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2310 45),Z6456,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7359 u16 16),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4739 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z5704,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6725,Z2575,Z2575⟩,⟨Z3412,(R Z7473 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R (R Z7704 u64 64) u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),Z4930,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2035,Z5972,Z2035,Z2035⟩,⟨(R u87 Z2828 87),(R Z6929 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R Z5204 u84 84),Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7144 u64 64) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4491,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5394 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,Z6488,Z2435,Z2435⟩,⟨(R u126 Z3291 126),(R (R Z7387 u16 16) u64 64),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4778 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,Z5771,Z1859,Z1859⟩,⟨Z2639,Z6780,Z2639,Z2639⟩,⟨Z3488,(R Z7511 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R Z7776 u94 94),Z152⟩,⟨(R u22 Z1217 22),Z4994,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2058,(R Z6028 u64 64),Z2058,Z2058⟩,⟨Z2859,Z6961,Z2859,Z2859⟩⟩,⟨⟨Z406,(R Z4034 u72 72),Z406,Z406⟩,⟨Z1430,Z5274,Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6336,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),(R Z7297 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z617,Z4573,Z617,Z617⟩,⟨Z1671,Z5665,Z1671,Z1671⟩,⟨(R u49 Z2496 49),(R Z6584 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3308,Z7417,Z3308,Z3308⟩⟩,⟨⟨Z1004,(R Z4840 u72 72),Z1004,Z1004⟩,⟨Z1887,Z5793,Z1887,Z1887⟩,⟨Z2675,Z6806,Z2675,Z2675⟩,⟨Z3550,Z7574,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7651 u64 64),(R u65 Z27 65)⟩,⟨(R u22 Z1106 22),(R Z4872 u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1967,Z5822,Z1967,Z1967⟩,⟨(R Z2755 u62 62),(R Z6849 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7818,(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z5026,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2086,Z6148,Z2086,Z2086⟩,⟨Z2882,(R Z7005 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u90 Z499 90),Z4206,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z5309,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2275 107),Z6426,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3098,(R Z7326 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z806 78),Z4672,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,Z5688,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6664,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z7453 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R Z7672 u64 64),(R u65 Z62 65)⟩,⟨(R u87 Z1178 87),(R Z4891 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1995 u110 110),Z5851,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2810 u23 23),(R Z6892 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,⟨Z1360,Z5048,Z1360,Z1360⟩,⟨Z2176,(R Z6256 u16 16),Z2176,Z2176⟩,⟨Z2946,(R Z7064 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),(R Z4296 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R Z5381 u84 84),Z1604,Z1604⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z6464,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨(R Z3234 u64 64),(R (R Z7364 u16 16) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4744 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z5755,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6739 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3420,Z7479,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R Z7737 u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1194 87),Z4936,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R u87 Z2832 87),Z6936,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z359,(R Z3984 u72 72),Z359,Z359⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u107 Z2226 107),Z6302,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7229 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z602,Z4500,Z602,Z602⟩,⟨Z1630,(R Z5400 u84 84),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z6540,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3295,Z7399,Z3295,Z3295⟩⟩,⟨⟨Z992,(R Z4783 u72 72),Z992,Z992⟩,⟨Z1870,Z5776,Z1870,Z1870⟩,⟨Z2648,Z6786,Z2648,Z2648⟩,⟨Z3496,Z7527,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R (R Z7781 u64 64) u94 94),Z161⟩,⟨Z1221,Z4998,Z1221,Z1221⟩,⟨Z2062,Z6050,Z2062,Z2062⟩,⟨(R Z2866 u64 64),Z6972,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4046 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u26 26),Z5279,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6348 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3047,(R Z7301 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4580,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R Z1675 u94 94),Z5669,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z7425 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1008,(R Z4844 u72 72),Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5798,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2679 u84 84),(R Z6817 u64 64),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3560,Z7593,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R Z7601 u94 94),(R u1 Z8 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4860 u72 72),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u109 Z1930 109),Z5804,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z176,Z3793,(R (R Z7786 u64 64) u94 94),Z176⟩,⟨(R (R Z1275 u26 26) u29 29),Z5014,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2067,(R Z6068 u94 94),Z2067,Z2067⟩,⟨Z2871,Z6977,Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4081,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5286,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),Z6372,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R Z7307 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4602,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5675,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z7430,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7656 u94 94),Z35⟩,⟨(R u22 Z1111 22),(R Z4878 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨Z2772,(R (R Z6855 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z247,Z3829,(R Z7841 u64 64),Z247⟩,⟨(R u90 Z1342 90),Z5032,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),Z6182,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2888,(R Z7021 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨Z1572,(R Z5357 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2299 45),Z6438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3104,(R (R Z7334 u16 16) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z815 78),Z4696,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1782,Z5694,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z6698 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,(R Z7458 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,Z7678,(R u65 Z67 65)⟩,⟨(R u87 Z1183 87),(R Z4898 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,Z5859,Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R Z6917 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z340 87),Z3866,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1369,(R Z5196 u84 84),Z1369,Z1369⟩,⟨(R Z2203 u110 110),(R Z6270 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7098 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z565,Z4477,Z565,Z565⟩,⟨(R u93 Z1611 93),(R Z5386 u84 84),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6474,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3244,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3244,Z3244⟩⟩,⟨⟨Z936,(R Z4750 u72 72),Z936,Z936⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z6766 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R Z7487 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7755,(R u65 Z126 65)⟩,⟨(R u87 Z1200 87),(R Z4946 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2051,Z6004,Z2051,Z2051⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨Z369,(R Z4011 u72 72),Z369,Z369⟩,⟨Z1413,Z5255,Z1413,Z1413⟩,⟨(R u107 Z2232 107),Z6318,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),(R Z7259 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z610,Z4512,Z610,Z610⟩,⟨Z1657,(R Z5409 u84 84),Z1657,Z1657⟩,⟨(R Z2483 u110 110),(R Z6566 u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u126 Z3301 126),Z7405,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z997,(R (R Z4792 u72 72) u84 84),Z997,Z997⟩,⟨Z1880,Z5783,Z1880,Z1880⟩,⟨Z2653,Z6794,Z2653,Z2653⟩,⟨Z3505,(R (R Z7538 u64 64) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,Z7628,(R u65 Z20 65)⟩,⟨(R u22 Z1099 22),(R Z4864 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1955,Z5810,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z6828 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3799,(R Z7791 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5018,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2073,Z6112,Z2073,Z2073⟩,⟨Z2875,(R Z6992 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z486 78),Z4086,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1451 90),Z5294,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),Z6402,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3078 u64 64),(R Z7316 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z750,Z4628,Z750,Z750⟩,⟨Z1744,Z5680,Z1744,Z1744⟩,⟨(R u49 Z2523 49),(R Z6626 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z7444 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7661,(R u1 Z39 1)⟩,⟨(R u22 Z1115 22),(R Z4883 u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1982,Z5839,Z1982,Z1982⟩,⟨Z2787,(R Z6868 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u14 14),Z3843,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1349 90),Z5038,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2892,(R Z7053 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u43 Z525 43),Z4240,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R Z5362 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2307 45),(R Z6448 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7353 u16 16) u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z828 u72 72),Z4728,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1807,Z5699,Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3394,Z7468,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7684 u64 64),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),Z4927,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R u87 Z2822 87),(R Z6922 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨Z1386,(R Z5201 u84 84),Z1386,Z1386⟩,⟨(R u43 Z2213 43),(R Z6282 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7139 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4487,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1615 87),(R Z5391 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6482,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u125 125),(R Z7383 u16 16),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z960,(R Z4775 u72 72),Z960,Z960⟩,⟨Z1853,Z5768,Z1853,Z1853⟩,⟨Z2626,(R Z6775 u16 16),Z2626,Z2626⟩,⟨Z3464,Z7506,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7765 u64 64),Z139⟩,⟨(R u22 Z1214 22),(R Z4951 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2055,Z6008,Z2055,Z2055⟩,⟨Z2852,Z6947,Z2852,Z2852⟩⟩,⟨⟨(R Z377 u16 16),(R Z4028 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1421,Z5271,Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6328,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R Z7293 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z614,Z4564,Z614,Z614⟩,⟨Z1668,(R Z5416 u84 84),Z1668,Z1668⟩,⟨(R u49 Z2491 49),(R Z6578 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u126 Z3305 126),Z7411,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1001,(R (R Z4796 u72 72) u84 84),Z1001,Z1001⟩,⟨Z1884,Z5790,Z1884,Z1884⟩,⟨Z2666,Z6801,Z2666,Z2666⟩,⟨Z3528,(R Z7569 u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7647,(R u65 Z24 65)⟩,⟨(R u22 Z1103 22),(R Z4869 u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1964,Z5817,Z1964,Z1964⟩,⟨Z2734,Z6843,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R (R Z7796 u64 64) u94 94),(R u1 Z200 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5023,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2080,Z6124,Z2080,Z2080⟩,⟨Z2879,(R Z7002 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),Z4108,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1464 u84 84),Z5304,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2272 107),(R Z6414 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3092,(R Z7322 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z775,Z4652,Z775,Z775⟩,⟨Z1756,Z5684,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z6650 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z7448,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7668,(R u1 Z43 1)⟩,⟨(R u87 Z1175 87),(R Z4888 u72 72),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u110 110),Z5844,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2793,Z6872,Z2793,Z2793⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R (R u90 Z1356 90) u94 94),Z5044,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6246 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7061 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4266 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1601 93),(R Z5377 u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2311 45),(R Z6458 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7361 u16 16) u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4741 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z5706,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R Z6730 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,Z7474,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z7733 u94 94),(R u1 Z92 1)⟩,⟨(R u87 Z1191 87),Z4932,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2038,Z5976,Z2038,Z2038⟩,⟨(R u87 Z2829 87),Z6932,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨Z1395,(R Z5205 u84 84),Z1395,Z1395⟩,⟨(R u43 Z2223 43),Z6296,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),(R Z7162 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z596,Z4494,Z596,Z596⟩,⟨Z1625,(R Z5396 u84 84),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R Z6490 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 Z3292 126),(R Z7388 u16 16),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4779 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,Z5773,Z1862,Z1862⟩,⟨Z2645,Z6781,Z2645,Z2645⟩,⟨Z3489,(R Z7522 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7777 u94 94),Z158⟩,⟨Z1218,Z4995,Z1218,Z1218⟩,⟨Z2059,(R Z6040 u16 16),Z2059,Z2059⟩,⟨(R Z2861 u64 64),(R Z6962 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1431,Z5276,Z1431,Z1431⟩,⟨(R u107 Z2240 107),Z6340,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4574,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1672 u94 94),Z5666,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2505 49),(R Z6586 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,Z7419,Z3309,Z3309⟩⟩,⟨⟨Z1005,(R Z4841 u72 72),Z1005,Z1005⟩,⟨Z1888,Z5795,Z1888,Z1888⟩,⟨(R Z2676 u84 84),Z6808,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3553,Z7576,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7652 u94 94),(R u65 Z29 65)⟩,⟨(R u22 Z1107 22),(R Z4873 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1968,Z5823,Z1968,Z1968⟩,⟨(R u126 Z2762 126),(R Z6850 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R Z7822 u64 64),(R u65 Z227 65)⟩,⟨(R u90 Z1335 90),Z5028,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2087,Z6160,Z2087,Z2087⟩,⟨Z2883,(R Z7007 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4208,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R Z5353 u84 84),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2276 107),Z6428,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3100,(R Z7327 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z807 78),Z4674,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1778,Z5689,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R Z6670 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R Z7454 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7673,(R u65 Z63 65)⟩,⟨(R u87 Z1179 87),(R Z4893 u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,Z5853,Z1996,Z1996⟩,⟨(R Z2811 u23 23),Z6895,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,⟨Z1361,Z5050,Z1361,Z1361⟩,⟨Z2177,(R (R Z6258 u16 16) u94 94),Z2177,Z2177⟩,⟨Z2949,(R Z7065 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z554 107),(R Z4304 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),(R Z5382 u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z6466,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R (R Z7365 u16 16) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4745 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,Z5756,Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z6742,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3432,(R Z7482 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7740 u64 64) u94 94),(R u65 Z116 65)⟩,⟨(R u87 Z1195 87),(R Z4940 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2047,Z5990,Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R Z6937 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z360,(R Z4001 u72 72),Z360,Z360⟩,⟨Z1408,Z5250,Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z6304,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2992 90),Z7232,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z603,Z4502,Z603,Z603⟩,⟨Z1636,(R Z5402 u84 84),Z1636,Z1636⟩,⟨(R (R Z2460 u16 16) u64 64),Z6543,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3296,Z7401,Z3296,Z3296⟩⟩,⟨⟨Z993,(R (R Z4787 u72 72) u84 84),Z993,Z993⟩,⟨Z1873,Z5778,Z1873,Z1873⟩,⟨Z2649,Z6787,Z2649,Z2649⟩,⟨Z3498,(R Z7532 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3765,(R Z7782 u94 94),Z162⟩,⟨(R Z1226 u23 23),Z4999,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2063,Z6052,Z2063,Z2063⟩,⟨Z2867,(R Z6973 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u77 77),(R Z4048 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1435 u26 26),Z5280,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7302 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4585,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨(R Z1677 u94 94),Z5671,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z7426,Z3318,Z3318⟩⟩,⟨⟨Z1009,(R Z4845 u72 72),Z1009,Z1009⟩,⟨(R u45 Z1898 45),Z5799,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2680 u84 84),Z6819,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3572,(R Z7596 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7603 u94 94),(R u1 Z9 1)⟩,⟨(R u22 Z1096 22),(R Z4861 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1931 109),Z5806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6824,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z3794,(R Z7787 u94 94),Z182⟩,⟨(R (R Z1276 u26 26) u29 29),Z5015,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2068,(R Z6105 u16 16),Z2068,Z2068⟩,⟨Z2872,Z6978,Z2872,Z2872⟩⟩,⟨⟨(R Z483 u26 26),Z4082,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1445,Z5288,Z1445,Z1445⟩,⟨(R u43 Z2249 43),Z6384,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3074 u64 64),(R Z7310 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4606,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5676,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z6612,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,Z7431,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7657 u94 94),(R u1 Z36 1)⟩,⟨(R u22 Z1112 22),(R Z4879 u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨(R u126 Z2774 126),Z6857,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z251,Z3830,(R Z7848 u64 64),Z251⟩,⟨(R u90 Z1343 90),Z5035,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u72 72),Z6186,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2889,Z7022,Z2889,Z2889⟩⟩,⟨⟨(R u43 Z519 43),Z4228,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R Z5358 u84 84),Z1578,Z1578⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),(R Z7339 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u78 Z816 78),Z4700,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1784,Z5695,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3384,(R Z7459 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7681 u64 64),(R u65 Z68 65)⟩,⟨(R u87 Z1184 87),(R Z4900 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,Z5861,Z2021,Z2021⟩,⟨Z2819,(R Z6918 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨Z1383,(R Z5198 u84 84),Z1383,Z1383⟩,⟨(R Z2204 u110 110),(R Z6272 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z2973 126),(R Z7109 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z567,Z4478,Z567,Z567⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5387 u84 84),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3246,(R Z7373 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4768 u72 72) u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1849,Z5763,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z6767 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3439,(R Z7492 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7757,(R u65 Z127 65)⟩,⟨Z1201,(R Z4947 u84 84),Z1201,Z1201⟩,⟨Z2052,Z6005,Z2052,Z2052⟩,⟨Z2846,Z6942,Z2846,Z2846⟩⟩,⟨⟨Z372,(R Z4012 u72 72),Z372,Z372⟩,⟨Z1418,Z5257,Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6320,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R Z7261 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z611,Z4553,Z611,Z611⟩,⟨Z1659,(R Z5411 u84 84),Z1659,Z1659⟩,⟨(R Z2484 u110 110),(R Z6568 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u126 Z3302 126),Z7406,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z998,(R (R Z4793 u72 72) u84 84),Z998,Z998⟩,⟨Z1881,Z5785,Z1881,Z1881⟩,⟨Z2654,Z6796,Z2654,Z2654⟩,⟨Z3506,Z7553,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R Z7634 u94 94),(R u65 Z21 65)⟩,⟨(R u22 Z1100 22),(R Z4865 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1956,Z5811,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3800,(R Z7792 u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1283 90),Z5020,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨Z2876,Z6995,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z488 90),Z4088,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1452 90),Z5297,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),Z6404,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3087,(R Z7317 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R Z772 u77 77),Z4632,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1749,Z5681,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R Z6628 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7445,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7663,(R u1 Z40 1)⟩,⟨(R u22 Z1116 22),(R Z4884 u72 72),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1985,Z5840,Z1985,Z1985⟩,⟨Z2789,Z6869,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z282 78),Z3845,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1353 90),Z5041,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7054 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4244,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1593 u23 23) u29 29),(R Z5373 u84 84),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2308 45),Z6450,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7357 u16 16),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4734 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z5701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,Z7469,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7686 u64 64),Z88⟩,⟨(R u87 Z1188 87),Z4928,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,Z5870,Z2026,Z2026⟩,⟨(R u87 Z2823 87),(R (R Z6923 u16 16) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),Z3883,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1388,(R Z5202 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2214 43),(R Z6284 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2983 126),(R Z7140 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4488,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5392 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6484,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3262,(R Z7384 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R Z962 u23 23),(R Z4776 u72 72),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1856,Z5769,Z1856,Z1856⟩,⟨Z2628,(R (R Z6778 u16 16) u64 64),Z2628,Z2628⟩,⟨Z3465,Z7507,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7772 u94 94),Z141⟩,⟨(R u22 Z1215 22),Z4992,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2056,Z6012,Z2056,Z2056⟩,⟨Z2853,(R Z6950 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z378 u16 16),(R Z4030 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1422,Z5272,Z1422,Z1422⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),(R Z7294 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z615,Z4570,Z615,Z615⟩,⟨Z1669,Z5663,Z1669,Z1669⟩,⟨(R u49 Z2492 49),(R Z6580 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u126 Z3306 126),Z7413,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1002,(R (R Z4798 u72 72) u84 84),Z1002,Z1002⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨Z2668,Z6802,Z2668,Z2668⟩,⟨Z3545,Z7572,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7648,(R u65 Z25 65)⟩,⟨(R u22 Z1104 22),(R Z4870 u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1965,Z5818,Z1965,Z1965⟩,⟨Z2737,Z6844,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z206 1),Z3820,(R Z7802 u64 64),(R u1 Z206 1)⟩,⟨(R u93 Z1292 93),Z5024,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2081,Z6130,Z2081,Z2081⟩,⟨Z2880,(R Z7003 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4112,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u93 Z1503 93),Z5306,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2273 107),(R Z6416 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,(R (R Z7323 u16 16) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z776 u77 77),Z4656,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1768,Z5686,Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z6652 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z7449,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,Z7669,(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),(R Z4889 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1993 u110 110),Z5846,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2795,(R Z6873 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z302,Z3858,Z302,Z302⟩,⟨(R (R u90 Z1358 90) u94 94),Z5046,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2155,(R Z6248 u16 16),Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z7062 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4267 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1602 93),(R Z5378 u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2319 109),(R Z6460 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R (R Z7362 u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4742 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z5753,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),(R Z6732 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3417,Z7475,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R Z7735 u94 94),(R u1 Z100 1)⟩,⟨(R u87 Z1192 87),Z4933,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨Z2830,Z6933,Z2830,Z2830⟩⟩,⟨⟨Z356,(R Z3974 u72 72),Z356,Z356⟩,⟨Z1397,(R Z5207 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z6298,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2989 126),(R Z7175 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z597,Z4496,Z597,Z597⟩,⟨Z1626,(R Z5398 u84 84),Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R Z6492 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3293 126),(R (R Z7391 u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z990,(R Z4780 u72 72),Z990,Z990⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨Z2646,Z6783,Z2646,Z2646⟩,⟨Z3493,Z7525,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7778 u94 94),Z159⟩,⟨Z1219,Z4996,Z1219,Z1219⟩,⟨Z2060,Z6042,Z2060,Z2060⟩,⟨(R Z2864 u64 64),Z6967,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4038 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,Z5277,Z1432,Z1432⟩,⟨(R u107 Z2241 107),Z6344,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),(R Z7299 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4575,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1673 u94 94),Z5667,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2506 113),(R Z6588 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3310,(R Z7422 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z1006,(R Z4842 u72 72),Z1006,Z1006⟩,⟨Z1889,Z5796,Z1889,Z1889⟩,⟨(R Z2677 u84 84),(R Z6809 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3555,(R Z7577 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7653 u94 94),(R u65 Z30 65)⟩,⟨(R u22 Z1108 22),(R Z4875 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨Z2763,(R Z6851 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7826 u64 64),(R u65 Z232 65)⟩,⟨(R u90 Z1336 90),Z5029,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2092,(R Z6166 u64 64),Z2092,Z2092⟩,⟨Z2884,(R (R Z7008 u64 64) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),Z4214,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R Z5354 u84 84),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2277 107),Z6430,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3101,(R Z7328 u16 16),Z3101,Z3101⟩⟩,⟨⟨Z809,Z4676,Z809,Z809⟩,⟨Z1779,Z5690,Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6672 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R Z7455 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,Z7674,(R u65 Z64 65)⟩,⟨(R u87 Z1180 87),(R Z4894 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,Z5854,Z2006,Z2006⟩,⟨(R Z2812 u23 23),Z6905,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),Z3862,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1362,Z5051,Z1362,Z1362⟩,⟨Z2178,(R (R Z6260 u16 16) u94 94),Z2178,Z2178⟩,⟨Z2960,(R (R Z7067 u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z556 107),(R Z4312 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z5383 u84 84),Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z6468,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),(R (R Z7366 u16 16) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z883,(R Z4746 u72 72),Z883,Z883⟩,⟨Z1841,Z5757,Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z6747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,Z7483,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7744,(R u65 Z117 65)⟩,⟨(R u87 Z1197 87),(R Z4942 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,(R Z5994 u94 94),Z2048,Z2048⟩,⟨Z2834,Z6938,Z2834,Z2834⟩⟩,⟨⟨Z363,(R Z4003 u72 72),Z363,Z363⟩,⟨Z1409,Z5251,Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z6312,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7234,Z2999,Z2999⟩⟩,⟨⟨Z605,Z4504,Z605,Z605⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5403 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2480,Z6546,Z2480,Z2480⟩,⟨Z3297,(R Z7402 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z994,(R (R Z4789 u72 72) u84 84),Z994,Z994⟩,⟨Z1875,Z5779,Z1875,Z1875⟩,⟨Z2650,Z6788,Z2650,Z2650⟩,⟨Z3500,(R Z7533 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3771,(R Z7783 u94 94),Z163⟩,⟨(R u87 Z1236 87),Z5001,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2064,Z6054,Z2064,Z2064⟩,⟨Z2868,Z6974,Z2868,Z2868⟩⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,⟨(R Z1437 u26 26),Z5281,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2245 43),Z6354,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3054,(R Z7303 u16 16),Z3054,Z3054⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4587,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5672,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z7427,Z3319,Z3319⟩⟩,⟨⟨Z1042,(R Z4846 u72 72),Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z5801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z6820 u94 94),Z2681,Z2681⟩,⟨Z3575,(R Z7598 u94 94),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33964 ok33964)
