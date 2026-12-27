import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s36594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 855774099891798052) (lf 57349)) (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 109963645616186) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 1044951123972915250) (lf 8120901657) (lf 8120901657))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 8560118002699601379364) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738222010417) (lf 139652204838996) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 1098953083653816328) (lf 876645) (lf 876645))) (node (node (lf 26939175854089) (lf 3359063) (lf 1071950177185005610) (lf 26939175854089)) (node (lf 129754184655012) (lf 9371873817837565493278) (lf 129754184655012) (lf 129754184655012)) (node (lf 128107668906121) (lf 122608700391436) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 7674728314962298044424) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330428896601853558792) (lf 1008889885857701912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16443138213) (lf 819749698234925100) (lf 16443138213) (lf 16443138213)) (node (lf 114912858316945) (lf 1044957720103157796) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727597867093) (lf 936845484885409804) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597575) (lf 3227907) (lf 101165807665208) (lf 1597575)) (node (lf 125905692598437) (lf 6862945479326081286160) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126002723126591642) (lf 1144016568390189114) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 1071972722139840568) (lf 2056413) (lf 2056413))) (node (node (lf 6198790635083801870468) (lf 3260721) (lf 6494019617145101828134) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 7822284261949826400280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 122604673400840) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1062937482117349384) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3228003) (lf 936845484885508144) (lf 114910844559503)) (node (lf 16040419471) (lf 94569274638376) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162629) (lf 1004399483456716814) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1062927584632881164) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822190145161576584) (lf 11275624488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 950367284655325222) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 134148203708428) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 127005875314855) (lf 102264245534736) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956063) (lf 1144019866925072448) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 134154579509308) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740152582155) (lf 3178813) (lf 882796790993616934) (lf 24740152582155)) (node (lf 15771984011) (lf 138548666662936) (lf 15771984011) (lf 15771984011)) (node (lf 8412634141899923931268) (lf 950367282642059272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 7674593206973476683784) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 3244399) (lf 8560226096787239862322) (lf 12013756563)) (node (lf 11215908654132547092496) (lf 9371783751342576058408) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1062970472298815684) (lf 1004403881905946644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 765702099425329164) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14765211796) (lf 13087719478) (lf 14765211796) (lf 14765211796)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 950367284923760682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980598971) (lf 6272631653468280750094) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8781415881189735350308) (lf 13355786375)) (node (lf 31339370061861) (lf 9664659472) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325111) (lf 138552156323916) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 1071986467847127148) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431691) (lf 3375433) (lf 8781442906086034505770) (lf 113809185431691)) (node (lf 33538393350157) (lf 7084369466302363254814) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877828) (lf 116009617113100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 7010564463514253410312) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408773) (lf 3219847) (lf 1062957271447273532) (lf 14295408773)) (node (lf 63225878470707) (lf 927833890268758056) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092566125265038) (lf 127558315409512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 792726996127137804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805829785) (lf 13423370312) (lf 10805829785) (lf 10805829785)) (node (lf 11511308765289750265880) (lf 9371954895824997842998) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023647) (lf 1004407182319927344) (lf 2023647) (lf 2023647)) (node (lf 139105000128732) (lf 765699907515662356) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 155655) (lf 8523817057) (lf 801734202898137130) (lf 155655)) (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 34638576115755) (lf 113262180548666) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 1098994319501459506) (lf 15101272265) (lf 15101272265))) (node (node (lf 92918464454791) (lf 3326247) (lf 882795691481989156) (lf 92918464454791)) (node (lf 128104447402121) (lf 94568200896536) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806208975238779568176) (lf 138553498501216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 7674485120582419595272) (lf 942183) (lf 942183))) (node (node (lf 44531361882121) (lf 3391835) (lf 8707718980185845383210) (lf 44531361882121)) (node (lf 16040468651) (lf 1008893186003435550) (lf 16040468651) (lf 16040468651)) (node (lf 8560262138234951729288) (lf 127558314950668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 8707800026287440527368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560988168) (lf 1134990677303123992) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16443187349) (lf 105564659515436) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556937) (lf 765703201688469542) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936103172250566740) (lf 97860561813516) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1062950677867495480) (lf 1335443)) (node (lf 15369347237) (lf 92368640737296) (lf 15369347237) (lf 15369347237)) (node (lf 68723839311917) (lf 9298077853035035983936) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 116011227922492) (lf 2056415) (lf 2056415))) (node (node (lf 7379454317793767399558) (lf 3195187) (lf 8560054953404329705510) (lf 7379454317793767399558)) (node (lf 1400875) (lf 900803496411463704) (lf 1400875) (lf 1400875)) (node (lf 46734143692805) (lf 1004393985495842824) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 6789140484234552836104) (lf 1597603) (lf 1597603))) (node (node (lf 114910844690577) (lf 3228009) (lf 1098975073886765104) (lf 114910844690577)) (node (lf 16040583311) (lf 8264961092519480180776) (lf 16040583311) (lf 16040583311)) (node (lf 100344827939109294114947140) (lf 116008006680590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 81367887151116) (lf 16846250155) (lf 16846250155))) (node (node (lf 1302683) (lf 837764099630121004) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 139649520484396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1062972118746890278) (lf 1744981) (lf 1744981)) (node (lf 1144050111280365750) (lf 1071961172301299724) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 7010510435711887654948) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 105562780467216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 927851482454802504) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1062965523287736382) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797105876965343236) (lf 3326269) (lf 1071947978161750054) (lf 9887797105876965343236)) (node (lf 33538393350187) (lf 6715371534432717832222) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 1004417075240370184) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 6567806576947399835656) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243006692703223812) (lf 3482023) (lf 1044936275599523896) (lf 1243006692703223812)) (node (lf 1369129474381381648) (lf 7822284270745919422504) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028197556239) (lf 122606687879206) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 90163980304396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399830) (lf 12483584058) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 7527172402059630149686) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 1044957720505810986) (lf 974919) (lf 974919)) (node (lf 16846315707) (lf 8707601871202370748430) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 7010555471708161441828) (lf 11208417415)) (node (lf 57728185999397) (lf 1143993478646005776) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292319) (lf 116562057658446) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 639585914816921608) (lf 2089183) (lf 2089183))) (node (node (lf 13892722831) (lf 3375437) (lf 8560090984400371990570) (lf 13892722831)) (node (lf 59927477723173) (lf 9297978755151535980574) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 116010288283660) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 7010591485112017682440) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691241495) (lf 3408255) (lf 1062963868517138492) (lf 3691241495)) (node (lf 11289920813158002606098) (lf 123156577386536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 950352990869733412) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 855777391849848844) (lf 16040911055) (lf 16040911055))) (node (node (lf 123708011454623) (lf 13825761358) (lf 123708011454623) (lf 123708011454623)) (node (lf 12416639129) (lf 1135007169977974838) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 1044957720908464176) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 6567806583544469602324) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 8389599297) (lf 1044928582776586282) (lf 1106053)) (node (lf 55528357437477) (lf 8264825971336519286800) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 1004407182856798264) (lf 761931) (lf 761931))) (node (node (lf 110512261111943) (lf 3244331) (lf 1071946878650122276) (lf 110512261111943)) (node (lf 101716168319113) (lf 7084369463003828371480) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 9372081019704308629600) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 738678308946083848) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 8707800044979138199594) (lf 10035389090457605750796)) (node (lf 12819243151) (lf 138549069316126) (lf 12819243151) (lf 12819243151)) (node (lf 5302231115) (lf 134154579509260) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 9003056017858387312648) (lf 1925227) (lf 1925227))) (node (node (lf 88520954912905) (lf 10940039198) (lf 88520954912905) (lf 88520954912905)) (node (lf 134152768077972) (lf 112161729380396) (lf 134152768077972) (lf 134152768077972)) (node (lf 1008921229322191048) (lf 1004399485067329574) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549845) (lf 1062950674377408524) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 872488965) (lf 3211529) (lf 114359947362364) (lf 872488965)) (node (lf 10847144912192706764834) (lf 7379472327789397770256) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1423205656064114732) (lf 123158187999296) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728667) (lf 116012436029500) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3359031) (lf 6789203551122010554406) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 8265096191712208519192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115943859833552900) (lf 1004399483054063624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845490254913678) (lf 3178861) (lf 9003074054247129382960) (lf 936845490254913678)) (node (lf 1071961176731369614) (lf 7084387486198430908456) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306155323589) (lf 1062965520066510862) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 96767761055756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671579283) (lf 13087637548) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 1004399485335765034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121032761) (lf 1062963868517138444) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3178773) (lf 6494019616045590200356) (lf 1105927)) (node (lf 22542605918217) (lf 900799098364952592) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405471) (lf 13422755912) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 1062965523690389572) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797121270329483268) (lf 3506497) (lf 8560226090190170095654) (lf 9887797121270329483268)) (node (lf 24741897609229) (lf 8264898036627138740254) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 1098994316682887176) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 7231889363602151653384) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268876947) (lf 3277173) (lf 8560172056890246201400) (lf 10268876947)) (node (lf 12953460905) (lf 9298023796645367906344) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929465358) (lf 122607493185586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 1044925280483049484) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521357615247) (lf 954870336271843392) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136297) (lf 9298077847537477845046) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 1098994318964588586) (lf 1827033) (lf 1827033)) (node (lf 8389566573) (lf 7674638246268285353998) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 22541129293831) (lf 3522847) (lf 8781442902787499622436) (lf 22541129293831)) (node (lf 57727649128457) (lf 7379409281792660979736) (lf 57727649128457) (lf 57727649128457)) (node (lf 9371810785588751548574) (lf 138552290541646) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709890896033) (lf 765686706262343688) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10671480967) (lf 3457359) (lf 8560118005998136262698) (lf 10671480967)) (node (lf 97318390292645) (lf 837756400163045406) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 116010825220108) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 855758700152324104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546515) (lf 878304191582781456) (lf 1071984262045827132) (lf 10671546515)) (node (lf 16308953267) (lf 11275272232) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 1004403882979688484) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1062942977795899404) (lf 7852679219) (lf 7852679219))) (node (node (lf 12953329809) (lf 15033720928) (lf 12953329809) (lf 12953329809)) (node (lf 12953526425) (lf 7527136375461634375738) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1071979318672736304) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 8707655917696434176020) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 855780696961564720) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7084261372214724771856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855786745484361882) (lf 12483231802) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 1044951124375568440) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261111941) (lf 3506477) (lf 8560172045895129923620) (lf 110512261111941)) (node (lf 128105521225897) (lf 819738703118647320) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115624206496) (lf 1144052852273938552) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876131) (lf 855771899257929736) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3514795) (lf 8560118009296671146032) (lf 97316511015049)) (node (lf 11476983951) (lf 9372080983420424912926) (lf 11476983951) (lf 11476983951)) (node (lf 15772278987) (lf 1004393985898496014) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 792711602964119564) (lf 7181262891) (lf 7181262891))) (node (node (lf 119307817394313) (lf 837761900606865448) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930803) (lf 116559775957036) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322158224) (lf 1004403883113906214) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 114354578489356) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 1044942876427747396) (lf 1409392645)) (node (lf 12282306727) (lf 100065222246416) (lf 12282306727) (lf 12282306727)) (node (lf 35738356244511) (lf 12885884992) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 129756532932668) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624270987) (lf 3211577) (lf 828753594928267302) (lf 13624270987)) (node (lf 11611234443) (lf 1008889887468552216) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 1004403881100640264) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 6567788562548890320904) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3309933) (lf 1062947375842558002) (lf 10134659219)) (node (lf 35737416605737) (lf 8264979106917989695528) (lf 35737416605737) (lf 35737416605737)) (node (lf 990906280989769924) (lf 1004392886789505044) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788191944442740780) (lf 107762877497356) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10738679956) (lf 107213927415852) (lf 10738679956) (lf 10738679956)) (node (lf 105015642841255) (lf 837769594302578742) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 116009885728810) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 828750301896310798) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2617434119) (lf 3293461) (lf 7010528450110397169700) (lf 2617434119)) (node (lf 57727649128487) (lf 123154966773776) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 113263388508236) (lf 140200686117047) (lf 140200686117047)) (node (lf 2072797) (lf 1062977070374420584) (lf 2072797) (lf 2072797))) (node (node (lf 9961376916589078724614) (lf 3227973) (lf 7231916403891613597738) (lf 9961376916589078724614)) (node (lf 59926403964941) (lf 9371702681051725103134) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874309) (lf 14161281036) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 792708305234821128) (lf 7449944167) (lf 7449944167))) (node (node (lf 1253525) (lf 3408249) (lf 1062953972912341052) (lf 1253525)) (node (lf 106114751766673) (lf 112161460944936) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717199) (lf 14966587452) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648378493627318350) (lf 765703198936973324) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 8191210140627843104918) (lf 107215269593152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023577) (lf 954863184614424630) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 1004403883784994864) (lf 1728711) (lf 1728711)) (node (lf 139105067245805) (lf 936826793187835918) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 7674647265562168016932) (lf 40134926082057)) (node (lf 101716168335525) (lf 6715371531134182948888) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592317) (lf 1008922872817385556) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764448) (lf 74770817318920) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1187857) (lf 3391829) (lf 882798990016872490) (lf 1187857)) (node (lf 96768634470564) (lf 9371810767442782191646) (lf 96768634470564) (lf 96768634470564)) (node (lf 128106595131529) (lf 14965768204) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1062924286098374664) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282159239) (lf 9664225296) (lf 8560172060188781084734) (lf 12282159239)) (node (lf 12416606373) (lf 1144006672785539112) (lf 12416606373) (lf 12416606373)) (node (lf 53331750363153) (lf 1004407181514620964) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 828759092217905164) (lf 16846315699) (lf 16846315699))) (node (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638710399027) (lf 105565599039546) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 1004403883919212594) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443678942) (lf 1062930883168141332) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 8523849849) (lf 1062939682751217700) (lf 90117)) (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 33539064487963) (lf 9298059835337991585850) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 1044957721042681906) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 8707691955289546227748) (lf 79791760605869320014209030)) (node (lf 128104984289447) (lf 756688308335345688) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575929) (lf 1135023662652391508) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 720654014831771656) (lf 942181) (lf 942181))) (node (node (lf 44531361898505) (lf 3424599) (lf 1098971775351881770) (lf 44531361898505)) (node (lf 11879669927) (lf 116558836432926) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769540) (lf 116012436029452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 8560172030501967134728) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573011789929414664) (lf 1008913529116033048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443138197) (lf 7084387488397454164012) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573321) (lf 1062972118612672548) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936103172250681444) (lf 1044931877552914444) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1204363) (lf 3252619) (lf 855785095008075832) (lf 1204363)) (node (lf 11342749829) (lf 7084306408210998558736) (lf 11342749829) (lf 11342749829)) (node (lf 35738222026797) (lf 9372080998813587701818) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810587) (lf 1071979319209607224) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3309873) (lf 765703200144965670) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 116009215262728) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1098966279136378888) (lf 1925315) (lf 1925315))) (node (node (lf 97317584773257) (lf 3342691) (lf 1044931877553012784) (lf 97317584773257)) (node (lf 12819161231) (lf 6863008542915004121128) (lf 12819161231) (lf 12819161231)) (node (lf 44535388872717) (lf 950357387439915022) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 765693303332175884) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822190145161560200) (lf 13087604776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680295) (lf 9371954890327439704108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 1004410480183771174) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 936853181466918924) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3326221) (lf 6567788577942053109796) (lf 4630814725)) (node (lf 12282290311) (lf 9371783738148436525072) (lf 12282290311) (lf 12282290311)) (node (lf 34638576148511) (lf 9372081002112122585152) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 134155384815676) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740152582149) (lf 3195197) (lf 936839987327369254) (lf 24740152582149)) (node (lf 8633913990596238000266) (lf 139648178307096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 936823494854443016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 855785088431390776) (lf 7748434236364146507923)) (node (lf 1369129474381414440) (lf 7379562412976084877352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695823) (lf 1004407180440879124) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 792723697592205324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14765260948) (lf 100066497855542) (lf 14765260948) (lf 14765260948)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 950373881993625642) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 6493992582353198022670) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 6567833613938326896676) (lf 10134610055)) (node (lf 26940786647049) (lf 138548129792016) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866551) (lf 139651667968076) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 1071986468652433516) (lf 778271) (lf 778271))) (node (node (lf 87420906365063) (lf 3408201) (lf 9002803834970951778346) (lf 87420906365063)) (node (lf 59927477755949) (lf 7600878300367170224158) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 122606686879756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7674647250169005228040) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3416479) (lf 1071964470836232252) (lf 1237015)) (node (lf 63225878437907) (lf 9371873823335123632168) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 130856850292846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 801734195516096524) (lf 17114718443) (lf 17114718443))) (node (node (lf 10805829777) (lf 13691805772) (lf 10805829777) (lf 10805829777)) (node (lf 11511308769138242289688) (lf 12214796342) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1826967) (lf 950367285326413872) (lf 1826967) (lf 1826967)) (node (lf 139105000063196) (lf 738671706776043540) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 155659) (lf 8523817025) (lf 828755800662409258) (lf 155659)) (node (lf 1400995) (lf 139651063988344) (lf 1400995) (lf 1400995)) (node (lf 67623924949035) (lf 9371873833230728282170) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101272217) (lf 1099000916571226162) (lf 15101272217) (lf 15101272217))) (node (node (lf 110510650499207) (lf 3457321) (lf 936838887815741476) (lf 110510650499207)) (node (lf 101716705222821) (lf 774702706844860440) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691389105) (lf 139653010145376) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 6272559592575707807752) (lf 942187) (lf 942187))) (node (node (lf 44533509398541) (lf 3440987) (lf 7674728333653995716650) (lf 44533509398541)) (node (lf 12819243175) (lf 9298167906335885885470) (lf 12819243175) (lf 12819243175)) (node (lf 8560262142083443769480) (lf 129756532932620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 8781587002582412951560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560971784) (lf 878304192522305566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16443023509) (lf 864785694508711980) (lf 16443023509) (lf 16443023509)) (node (lf 114912724066449) (lf 950352991003951142) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549875) (lf 101159096745996) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1098979474886524984) (lf 1597587)) (node (lf 8412490009117514285188) (lf 756683910288834576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1423172670715281452) (lf 113262583201856) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826971) (lf 122608297689148) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793767399556) (lf 3227955) (lf 6789194543922755797030) (lf 7379454317793767399556)) (node (lf 58827831877675) (lf 112160387203096) (lf 58827831877675) (lf 58827831877675)) (node (lf 55531042086981) (lf 950352988990685192) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 738665109706276872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 792721505079378056) (lf 3260777) (lf 8560145030894435418160) (lf 792721505079378056)) (node (lf 855780697633505422) (lf 100066832859176) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114897932) (lf 122605076447246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1062930883167813644) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269907) (lf 878304193461829676) (lf 1269907) (lf 1269907)) (node (lf 105015777091763) (lf 1135001672419835948) (lf 105015777091763) (lf 105015777091763)) (node (lf 51132995510293) (lf 1098994318696153126) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131113) (lf 936856480001851404) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 7674593222366639472676) (lf 11074183301)) (node (lf 1384489) (lf 864770301345923088) (lf 1384489) (lf 1384489)) (node (lf 11732696719620923932726) (lf 116561655005256) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16980386013) (lf 1099000917376532542) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000834017446539126980612) (lf 3244351) (lf 1098969576328626214) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 6862945487022662680606) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 1044957718224109576) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 6789167505832317108232) (lf 16443613413) (lf 16443613413))) (node (node (lf 10182981044251920580612) (lf 3178869) (lf 1062950674377441336) (lf 10182981044251920580612)) (node (lf 11879686313) (lf 8265006128515753967656) (lf 11879686313) (lf 11879686313)) (node (lf 61028197523471) (lf 116009886548010) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 855774093314916364) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10551960982613777399822) (lf 13087752250) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 109963377180726) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 1062965521945559082) (lf 581655) (lf 581655)) (node (lf 16846250171) (lf 747675607495917582) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7674638258362913259556) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 9372080975723843518480) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325175) (lf 123159127523406) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 666607512983797768) (lf 1826975) (lf 1826975))) (node (node (lf 10671480971) (lf 3457357) (lf 8707664936990316838954) (lf 10671480971)) (node (lf 59926403915789) (lf 9371765731446508404766) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 122607358050316) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893331) (lf 3539327) (lf 1071971067906097212) (lf 10268893331)) (node (lf 11289920815357025861650) (lf 1008898683561574440) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523155985) (lf 950356289404665892) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 882798990016725004) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780625) (lf 13826023502) (lf 10805780625) (lf 10805780625)) (node (lf 106115288719529) (lf 1144014369366933558) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002143725928598) (lf 1062965522348212272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833455) (lf 765693304540315668) (lf 8523833455) (lf 8523833455))))) (node (node (node (node (lf 1138821) (lf 8389402689) (lf 1062942981286101034) (lf 1138821)) (node (lf 55528088969221) (lf 83572547584016) (lf 55528088969221) (lf 55528088969221)) (node (lf 105015911211163) (lf 1008908579166224442) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 950367285863284792) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3260715) (lf 1098968476816998436) (lf 84122371432581)) (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 869299194036617376) (lf 16912449656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925349) (lf 792721504474628104) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 801737494722134064) (lf 10035389090457605750792)) (node (lf 16040583345) (lf 139648580960286) (lf 16040583345) (lf 16040583345)) (node (lf 13893214411) (lf 134155384815628) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 87970459795468) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715631349909) (lf 13087522846) (lf 101715631349909) (lf 101715631349909)) (node (lf 134152365310100) (lf 918828890037256236) (lf 134152365310100) (lf 134152365310100)) (node (lf 8265082710607389065360) (lf 950357389050527782) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443547861) (lf 1098979471933243404) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 127554087092284) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 94567664025616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1423205656265465900) (lf 1008911877701107776) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056395) (lf 122609505796156) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3408183) (lf 801731997163995174) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 116558433779736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 117111747322053) (lf 950357387037261832) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845490254913672) (lf 3195245) (lf 882803388063383602) (lf 936845490254913672)) (node (lf 1071961176731336846) (lf 7527109343968265453608) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306960662733) (lf 1062972117136277518) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590572) (lf 101165807632396) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671579275) (lf 94566053412899) (lf 10671579275) (lf 10671579275)) (node (lf 105015777091751) (lf 7527109351664846848054) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 950357389318963242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 1099005860212703244) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 57727112241189) (lf 112159850332176) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117051) (lf 138551887888456) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 1098994320709419076) (lf 1810645) (lf 1810645))) (node (node (lf 1171471) (lf 3547567) (lf 6567833617236861780010) (lf 1171471)) (node (lf 59926403964965) (lf 92369580261406) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165191) (lf 116008006303756) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 7674611221371986198536) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220755) (lf 3309941) (lf 882809985133166652) (lf 1220755)) (node (lf 11879653521) (lf 9371810772940340330536) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929432590) (lf 116010826072120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 1062939679260966924) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 105014166282391) (lf 1008913531800387648) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136281) (lf 113261912113206) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 950357389721616432) (lf 1777863) (lf 1777863)) (node (lf 8389566525) (lf 828740400788733966) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 9002803831672416895012) (lf 22541666230281)) (node (lf 57728185999369) (lf 7822131139562495524888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 139651802185806) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 792708304429219848) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13892706439) (lf 3211601) (lf 8707691958588081111082) (lf 13892706439)) (node (lf 130304007577771) (lf 9297996769550045495326) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 122607894986764) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 882780298319200264) (lf 1908841) (lf 1908841))) (node (node (lf 12282159251) (lf 900827137522073616) (lf 1099005860212703292) (lf 12282159251)) (node (lf 12550824083) (lf 138549740404776) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 116009483075620) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1071950177184858124) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100813457) (lf 15033983072) (lf 15100813457) (lf 15100813457)) (node (lf 12416524441) (lf 7600923351756606799930) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1098994319367241776) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 882786895388966932) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1062946279820984368) (lf 1138823)) (node (lf 10773348921001831055364) (lf 86871082516496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1126004372998078634) (lf 138550948364346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827037) (lf 1044957721445335096) (lf 1827037) (lf 1827037))) (node (node (lf 92919001391241) (lf 3178801) (lf 8560226089090658467876) (lf 92919001391241)) (node (lf 128104984289417) (lf 8264979098121896673304) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115221553312) (lf 122606955683882) (lf 106115221553312) (lf 106115221553312)) (node (lf 1925351) (lf 882793497022201864) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 3539297) (lf 8707691961886615994416) (lf 114908697059465)) (node (lf 16040419495) (lf 6862963506918730334248) (lf 16040419495) (lf 16040419495)) (node (lf 13893197963) (lf 950352989393338382) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 78069352218636) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007049) (lf 878304193193394216) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772796967) (lf 954857687056285740) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 116009617293350) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 127550328635404) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 1062957274937262148) (lf 2483134469)) (node (lf 11342766215) (lf 819734305072136208) (lf 11342766215) (lf 11342766215)) (node (lf 69823350956091) (lf 138551351017536) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 129757338239036) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476885643) (lf 3227961) (lf 8560118003799113007142) (lf 11476885643)) (node (lf 15772000427) (lf 9298167903037351002136) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 116007604027400) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403094675) (lf 3342701) (lf 7231979458684443410482) (lf 10403094675)) (node (lf 26941055115281) (lf 102265856147496) (lf 26941055115281) (lf 26941055115281)) (node (lf 1062963875027697860) (lf 1004393986301149204) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127639757) (lf 127554087092236) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 120957017735316) (lf 837769597188259894) (lf 120957017735316) (lf 120957017735316)) (node (lf 7010591510958326464662) (lf 9297996782744185028662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 122606955495466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114833147) (lf 87970460172302) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 7674611236765148987428) (lf 9597689991)) (node (lf 31338833174537) (lf 1008885489422041104) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1071984269629177960) (lf 1826911) (lf 1826911))) (node (node (lf 9961593089371192508422) (lf 3260741) (lf 7674638261661448142890) (lf 9961593089371192508422)) (node (lf 33538393350181) (lf 94568603549726) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 14966587404) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 7674638242969750470664) (lf 7047274535) (lf 7047274535))) (node (node (lf 14295441557) (lf 3424633) (lf 1098982770468175932) (lf 14295441557)) (node (lf 106114751733905) (lf 918826691014000680) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092566125297862) (lf 122608298491966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740300103758) (lf 792724797103849484) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 8191210140627843104910) (lf 1135014321366990912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 66524279021593) (lf 123157516910646) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 116010288382000) (lf 2023635) (lf 2023635)) (node (lf 139104664527069) (lf 1044913185855340558) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 8560090981101837107236) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 6862945483724127797272) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356228145) (lf 9298167936022699835476) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 855758700151930888) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9346855575561) (lf 3473749) (lf 936842186350624810) (lf 9346855575561)) (node (lf 1062946280693907620) (lf 109961766567966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668971721) (lf 116011227922444) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 1071931485487333384) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6715326495144419672198) (lf 13087408144) (lf 8707800055974254477374) (lf 6715326495144419672198)) (node (lf 12416606357) (lf 9372080988917983051816) (lf 12416606357) (lf 12416606357)) (node (lf 12396576851988690042896) (lf 1004410480049553444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 96761050169356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123708011454609) (lf 1335416) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638710399019) (lf 864793391090106426) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 116010422599730) (lf 6510288921) (lf 6510288921)) (node (lf 1148555360443547838) (lf 765702107344224292) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 91270203015206) (lf 155653)) (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 33539064422427) (lf 112162668904506) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368585) (lf 1062965522482430002) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 9002839860469435924516) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 9297915701458217795608) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362575921) (lf 9372081013107238862932) (lf 4362575921) (lf 4362575921)) (node (lf 827427) (lf 6493893499862860808200) (lf 827427) (lf 827427))) (node (node (lf 44533509398543) (lf 3473751) (lf 7231979454286396899370) (lf 44533509398543)) (node (lf 12819243179) (lf 9371900839435329765406) (lf 12819243179) (lf 12819243179)) (node (lf 7969930299079227113608) (lf 122609505796108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 8707745983091911983112) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10330573028832560988180) (lf 10939990040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416491669) (lf 102266124582956) (lf 12416491669) (lf 12416491669)) (node (lf 114912858284177) (lf 1071979317867429924) (lf 114912858284177) (lf 114912858284177)) (node (lf 13724918087124272316500) (lf 1062946276330831884) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1335435) (lf 3285391) (lf 882806692772347960) (lf 1335435)) (node (lf 15369314469) (lf 7600815242275805528080) (lf 15369314469) (lf 15369314469)) (node (lf 68723839311931) (lf 109964048269376) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827027) (lf 1098994319904112696) (lf 1827027) (lf 1827027))) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 7010528451209908797478) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 864774699392434200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 1004392885984198664) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283))) (node (node (lf 114909770817673) (lf 3178857) (lf 1062946276330930224) (lf 114909770817673)) (node (lf 16040583335) (lf 7084369471799921393704) (lf 16040583335) (lf 16040583335)) (node (lf 59928820162573) (lf 950360685974847502) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 792714901499052044) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 92369916461096) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 11543707692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 1044957720237375526) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 1044939574134423564) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 15503646887) (lf 7527136352371890192400) (lf 15503646887) (lf 15503646887)) (node (lf 69823216705591) (lf 112163608428616) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1004410481794383934) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217707533) (lf 3244349) (lf 1044926379994873894) (lf 42334217707533)) (node (lf 1417261) (lf 1134990677303558168) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 950373879711924232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3285391) (lf 882806686598266936) (lf 1220629)) (node (lf 1369121227708629008) (lf 7527136365566029725736) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523139655) (lf 1044957719029415956) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 801730896981164044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 107214598504502) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 864791192066850870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 1004417077522071594) (lf 729111) (lf 729111)) (node (lf 17114816747) (lf 738668408241160206) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 6789194542823244169252) (lf 11208351879)) (node (lf 57727649128485) (lf 139647641436176) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325179) (lf 1135019264605880396) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423))) (node (node (lf 9731956871) (lf 3424585) (lf 6789203553321033809962) (lf 9731956871)) (node (lf 59926672416781) (lf 100066161770526) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 116009885581324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 8560090965708674318344) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080579607) (lf 3359103) (lf 1098986069003108412) (lf 2080579607)) (node (lf 11289668611578869858322) (lf 116559507521576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 134155385176180) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 828755793682972684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12953329823) (lf 112163273244748) (lf 12953329823) (lf 12953329823)) (node (lf 12953526455) (lf 138550679928886) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 1004410480854859824) (lf 2023623) (lf 2023623)) (node (lf 1139548161054703836) (lf 747678906030800916) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548883) (lf 8523620417) (lf 93469226270762) (lf 548883)) (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 116010825252920) (lf 14564270233) (lf 14564270233))) (node (node (lf 92919001325703) (lf 3162411) (lf 1044925280483246116) (lf 92919001325703)) (node (lf 97318121808009) (lf 9297933715856727310360) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691389089) (lf 1135030259722158176) (lf 106115691389089) (lf 106115691389089)) (node (lf 876611) (lf 666607515668217864) (lf 876611) (lf 876611))) (node (node (lf 44533509398537) (lf 3539291) (lf 8560172049193664806954) (lf 44533509398537)) (node (lf 11879637135) (lf 9371954882630858309662) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443753096) (lf 129757338238988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541313192) (lf 9002947931467330224136) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 88520954929289) (lf 878307491057238046) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167016476820) (lf 109962706092076) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556881) (lf 1004396186532397094) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461525) (lf 855785088431357964) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 104464342564924) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9297915697060171284496) (lf 1368103) (lf 1368103)) (node (lf 11658900736126696767532) (lf 9371873836529263165504) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1728715) (lf 116011630624828) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3277107) (lf 792724797909237798) (lf 1138699)) (node (lf 10994520700901422022666) (lf 9298077831044803428376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 97926681079912863791333380) (lf 1004396184519131144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7010501413119470108680) (lf 1876069) (lf 1876069))) (node (node (lf 936836693155233928) (lf 3309929) (lf 8707718983484380266544) (lf 936836693155233928)) (node (lf 1071961176731369638) (lf 819747499211669544) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323595) (lf 1004407180038225934) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 90170691190796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269899) (lf 11544059948) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1144008871808794668) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045589) (lf 1099000915765919782) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 1062957271447273484) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 8560036937906308562980) (lf 13221666949)) (node (lf 26940786663461) (lf 9371810759746200797200) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 123158724870216) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 950373883738456132) (lf 1843421) (lf 1843421))) (node (node (lf 9887797121270329483274) (lf 3350935) (lf 8560145025396877279270) (lf 9887797121270329483274)) (node (lf 59926672416811) (lf 7084306415907579953182) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 1062965519663857672) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 765686707470549000) (lf 15906676933) (lf 15906676933))) (node (node (lf 1243039678052057092) (lf 3195253) (lf 1071957873766400056) (lf 1243039678052057092)) (node (lf 12953460909) (lf 105564391079976) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 122606956314666) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 882795691481792524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023607) (lf 9298059833138968330294) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 1071972721200316458) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372081034555501134010) (lf 765690006005432334) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1122313) (lf 3473695) (lf 8560081973902582349860) (lf 1122313)) (node (lf 31339370061833) (lf 6198817661073102192664) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200551833759) (lf 9371954909019137376334) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 87970057125896) (lf 1843297) (lf 1843297))) (node (node (lf 113810124955787) (lf 3359055) (lf 828755793951522858) (lf 113810124955787)) (node (lf 59927477723149) (lf 7084387480700872769566) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 116010422517772) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893319) (lf 3277185) (lf 1098992666072973372) (lf 10268893319)) (node (lf 12550856883) (lf 9298167911833444024360) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 1004399484933111844) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 936842186350477324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12953329817) (lf 1008922877850550356) (lf 12953329817) (lf 12953329817)) (node (lf 106115288719513) (lf 9372080996614564446262) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 1062972119417978928) (lf 1777753) (lf 1777753)) (node (lf 8523800687) (lf 7010528441314304147476) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204357) (lf 8120967233) (lf 828759099197292592) (lf 1204357)) (node (lf 10773096719422698307588) (lf 684626316250775568) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 138001528610987) (lf 9298167921729048674362) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 1004410481391730744) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3309867) (lf 8560145024297365651492) (lf 92918464454789)) (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115624272048) (lf 17046683768) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 828750301493657608) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605734408) (lf 3440993) (lf 8560090987698906873904) (lf 10035389090457605734408)) (node (lf 16040468623) (lf 1134993975838441502) (lf 16040468623) (lf 16040468623)) (node (lf 15772262603) (lf 122606285078542) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 738668406630367244) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 819747502097350696) (lf 101715094446217) (lf 101715094446217)) (node (lf 134152767963284) (lf 113261241024556) (lf 134152767963284) (lf 134152767963284)) (node (lf 941365585509941392) (lf 1004400584578973734) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1135041812513980628) (lf 104457765879820) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 129753110380604) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 9371720687753653223440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 127557509644348) (lf 1663131) (lf 1663131))) (node (node (lf 10403045515) (lf 3424567) (lf 7674647266661679644710) (lf 10403045515)) (node (lf 10994736881380117200906) (lf 954846691940007960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713432342661) (lf 1004400582565707784) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3244397) (lf 936846584397135922) (lf 1204243)) (node (lf 1071961176328683662) (lf 7600896320263237877800) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306960629957) (lf 1071979316391034894) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 10737909772) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12550660251) (lf 94568939716652) (lf 12550660251) (lf 12550660251)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 950360687853895722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 1099008059235991564) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 6789167521225479897124) (lf 2617319431)) (node (lf 31339370061863) (lf 113259361976336) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1062965524495695952) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204103) (lf 3178821) (lf 6789194546121779052586) (lf 17043571204103)) (node (lf 33538124898317) (lf 756691606870229022) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 122605076070412) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 8560054936911655288840) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408787) (lf 3342709) (lf 936853181466918972) (lf 14295408787)) (node (lf 12953460881) (lf 109962437656616) (lf 12953460881) (lf 12953460881)) (node (lf 114912858300559) (lf 122607895838776) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1071946878649925644) (lf 1957999) (lf 1957999))) (node (node (lf 105014166282383) (lf 12886237248) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953443865) (lf 9371873831031705026614) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 1004400585250062384) (lf 2023641) (lf 2023641)) (node (lf 8389500989) (lf 855761998687207438) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 801730897652367396) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 86871619387416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356260921) (lf 1135020364117508174) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764496) (lf 801715503818178568) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13892837519) (lf 3244369) (lf 9002839863767970807850) (lf 13892837519)) (node (lf 130303739125925) (lf 9371783745845017919518) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 5570527244) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 936823494652952584) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546503) (lf 1008913528579162128) (lf 1071986461069115452) (lf 10671546503)) (node (lf 16308986035) (lf 139649252048936) (lf 16308986035) (lf 16308986035)) (node (lf 44535388905489) (lf 122606552842276) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 1098971775351734284) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075617) (lf 123158389522528) (lf 15101075617) (lf 15101075617)) (node (lf 864792845495894168) (lf 7822284280641524072506) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 1099000916437008432) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 936830091722719252) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 97867272781874) (lf 1204359)) (node (lf 10773348923200854310916) (lf 9371657637358869921808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1126004372998078618) (lf 139650460008506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 1062965522885083192) (lf 1810643) (lf 1810643))) (node (node (lf 110512261177481) (lf 3211569) (lf 8707800041680603316260) (lf 110512261177481)) (node (lf 128105521160329) (lf 102264782405656) (lf 128105521160329) (lf 128105521160329)) (node (lf 565315) (lf 122607358337072) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 936836692550746120) (lf 1990887) (lf 1990887))) (node (node (lf 97317584773263) (lf 3162467) (lf 855780690384879664) (lf 97317584773263)) (node (lf 12819193999) (lf 7084324435803647606824) (lf 12819193999) (lf 12819193999)) (node (lf 8634004080183119200394) (lf 1004396184921784334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 855761998686830604) (lf 16846266603) (lf 16846266603))) (node (node (lf 6789122479188201341064) (lf 1008898686447255592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 65424767508531) (lf 123156845821996) (lf 65424767508531) (lf 65424767508531)) (node (lf 696403) (lf 122606687060006) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 129749620326412) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 1099005863165591656) (lf 4630618117)) (node (lf 15503532199) (lf 9371765723749927010320) (lf 15503532199) (lf 15503532199)) (node (lf 35738356211743) (lf 139650862661696) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 130856044576828) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3277113) (lf 8707691956389057855526) (lf 13624500363)) (node (lf 12550758539) (lf 9371954879332323426328) (lf 12550758539) (lf 12550758539)) (node (lf 8412670172896167502018) (lf 122604673794056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 747672308961034248) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 3162479) (lf 8560145031993947045938) (lf 12013707411)) (node (lf 35737416605713) (lf 837761897721184296) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472298815690) (lf 950352989795991572) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127639725) (lf 129753110380556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120957017735316) (lf 878304194132918326) (lf 120957017735316) (lf 120957017735316)) (node (lf 9076653869361651925158) (lf 9371783759039157452854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 950363986388828202) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599027) (lf 855771899660582926) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 8560054952304818077732) (lf 10134560903)) (node (lf 57728185999399) (lf 9298167898639304491024) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114341567) (lf 123158993305676) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1099005866588143720) (lf 794719) (lf 794719))) (node (node (lf 87420906365067) (lf 3293509) (lf 8560081977201117233194) (lf 87420906365067)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 116009482878988) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220741) (lf 3449251) (lf 936856480001851452) (lf 1220741)) (node (lf 864788446778294416) (lf 9298077839840896450600) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191291231262545068174) (lf 116011631378500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300070990) (lf 91263491948556) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 8191210140627843072142) (lf 1144021520621748288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11511056563710617518104) (lf 1008906380142968886) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728663) (lf 122607358148656) (lf 1728663) (lf 1728663)) (node (lf 1139548161054703836) (lf 1062927584633257998) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 828752495416639524) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592313) (lf 14228062292) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976446263456) (lf 882780298318807048) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 26939175854093) (lf 3490133) (lf 1044928579018129450) (lf 26939175854093)) (node (lf 129754184655018) (lf 112160789856286) (lf 129754184655018) (lf 129754184655018)) (node (lf 119311039013001) (lf 122608297689100) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757367775272) (lf 1098953083654209544) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1253401) (lf 756694357796782104) (lf 8707908145663846449220) (lf 1253401)) (node (lf 16443187379) (lf 7084369473998944649260) (lf 16443187379) (lf 16443187379)) (node (lf 114912858317001) (lf 950373881590972452) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 855780690384781324) (lf 2007157) (lf 2007157))) (node (node (lf 8265006124671624741008) (lf 1597560) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638710399003) (lf 9298023806540972556346) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901705) (lf 1004407182454145074) (lf 8120901705) (lf 8120901705)) (node (lf 1148555359906676926) (lf 792723705108496420) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 90119) (lf 8523849793) (lf 792727003643379754) (lf 90119)) (node (lf 1351843) (lf 138549404860536) (lf 1351843) (lf 1351843)) (node (lf 67624059232299) (lf 9298077849736501100602) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 1071972721737187378) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432583) (lf 3309863) (lf 855774093315112996) (lf 84122371432583)) (node (lf 128105521160359) (lf 8264916047727113371672) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362543153) (lf 15033368672) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 639585917903945736) (lf 876647) (lf 876647))) (node (node (lf 26939175837705) (lf 3359067) (lf 8560145027595900534826) (lf 26939175837705)) (node (lf 11879669903) (lf 123155906297886) (lf 11879669903) (lf 11879669903)) (node (lf 8560226109437932765320) (lf 127557509644300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542568) (lf 8560226073697495678984) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84628054252196339615170568) (lf 13087473688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16443187365) (lf 837764096744439852) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573265) (lf 1099000915631702052) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936101522781798484) (lf 1098975073886666764) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1597579) (lf 3293443) (lf 1044936279357980728) (lf 1597579)) (node (lf 11611185285) (lf 8264898028930557345808) (lf 11611185285) (lf 11611185285)) (node (lf 68723570860077) (lf 112163071557696) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827019) (lf 1099000916973879352) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3162419) (lf 7231889380094826070054) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 109961363914776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 950350789967396872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 6493992579054663139336) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559497) (lf 3211625) (lf 1071953475719888944) (lf 114910844559497)) (node (lf 16040386703) (lf 7527091329569755938856) (lf 16040386703) (lf 16040386703)) (node (lf 59928551661581) (lf 1004403881503293454) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 801722100888010764) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959676955) (lf 1144021519011135528) (lf 3959676955) (lf 3959676955)) (node (lf 93696104703966975552176150) (lf 138550008840236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728659) (lf 1062965521677123622) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 1062953972912341004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 747687702123823140) (lf 11074084997)) (node (lf 15503515783) (lf 8265006115321614434320) (lf 15503515783) (lf 15503515783)) (node (lf 69823216705567) (lf 113263120072776) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 1044957721847988286) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887652990688889487364) (lf 3277117) (lf 1062940778772791334) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 1143997876692516888) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 936823495659749384) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 6494019600652427411464) (lf 15638241477) (lf 15638241477))) (node (node (lf 46730922074131) (lf 3342703) (lf 936849882932019256) (lf 46730922074131)) (node (lf 1369129474381414416) (lf 7600923341861002149928) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028331806735) (lf 122606553661476) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 828752495148040204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551960965571011592206) (lf 878307492936286266) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1515577) (lf 9371810780636921724982) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 1044951123436044330) (lf 680007) (lf 680007)) (node (lf 17114816699) (lf 7010501416418004992014) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 792723698397610020) (lf 13355835527)) (node (lf 31338833158153) (lf 1134986279257047056) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866527) (lf 1144026463994839116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023))) (node (node (lf 113809185431687) (lf 3457353) (lf 801734196187250730) (lf 113809185431687)) (node (lf 33538124849165) (lf 819742001653530654) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 122606955347980) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 828737102253850632) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691192343) (lf 3383707) (lf 1044949469739221052) (lf 3691192343)) (node (lf 11289920815357227327522) (lf 954855488033030184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 93462515236876) (lf 17114718439) (lf 17114718439))) (node (node (lf 15100813471) (lf 1144026468625399884) (lf 15100813471) (lf 15100813471)) (node (lf 12416639145) (lf 139650191573046) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 1044951123838697520) (lf 1630359) (lf 1630359)) (node (lf 139104597410012) (lf 6494019607249497178132) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599329) (lf 855777398426681386) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7526956208386795044880) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550600218) (lf 9298113878533520130106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627771322520) (lf 122607895019576) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110511187370119) (lf 3195179) (lf 1062939679261163556) (lf 110511187370119)) (node (lf 128104984289445) (lf 6863008534118911098904) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691323553) (lf 1144037459111116896) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 7674512142180183867400) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 8560226092389193351210) (lf 10035389073414974177288)) (node (lf 16040468647) (lf 10604183582) (lf 16040468647) (lf 16040468647)) (node (lf 1663051) (lf 130856849883148) (lf 1663051) (lf 1663051)) (node (lf 128108407095464) (lf 8707908112678497615880) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 134152768077988) (lf 7822338316140471222316) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085524113) (lf 950356289538883622) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549861) (lf 1044936275599491084) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1089541) (lf 3178761) (lf 107762877497404) (lf 1089541)) (node (lf 10846928731713944436742) (lf 9371702673355143708688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1423205656265465914) (lf 116561118134336) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056403) (lf 122608700391484) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3309875) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 10994736881380184383522) (lf 113259898847256) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 97926681115941660810297348) (lf 950356287525617672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 7231862342004387381256) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256136) (lf 3342697) (lf 8707746005082144538672) (lf 936845489248256136)) (node (lf 1071953479747289230) (lf 9371765736944066543656) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130305886871749) (lf 1044957718626762766) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 93469226123276) (lf 1941613) (lf 1941613))) (node (node (lf 1532059) (lf 11543273516) (lf 1532059) (lf 1532059)) (node (lf 101717107957911) (lf 9372080991117006307372) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 950356289807319082) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1044949469739221004) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 8707610890496253411364) (lf 13221798021)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575611) (lf 1008916275747618888) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1044951125180874820) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121270128132100) (lf 3375425) (lf 8560172046994641551398) (lf 9887797121270128132100)) (node (lf 33538124898341) (lf 7379454321087469649950) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 1062972116733624328) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 7010528434717234380808) (lf 15906676901) (lf 15906676901))) (node (node (lf 1243039678253408260) (lf 3228021) (lf 1098979471933276216) (lf 1243039678253408260)) (node (lf 11879686289) (lf 864783495485456424) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 122607358967856) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 936838887815544844) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 112162400469046) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 1071979318270083114) (lf 1777875) (lf 1777875)) (node (lf 2072701) (lf 792711603769704462) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 8707655926492527198244) (lf 13745036271623)) (node (lf 57728186064937) (lf 6862900447727854010392) (lf 57728186064937) (lf 57728186064937)) (node (lf 17114325151) (lf 13825409102) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 738665108095467528) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892706443) (lf 3440975) (lf 7010591503803715354666) (lf 13892706443)) (node (lf 90673421238059478307602444) (lf 102265185058846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 122607492284428) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282175639) (lf 774698305241579536) (lf 1062977062656868412) (lf 12282175639)) (node (lf 12282388627) (lf 9371954888128416448552) (lf 12282388627) (lf 12282388627)) (node (lf 44535523123217) (lf 1004400584444756004) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 1044928579017981964) (lf 1990771) (lf 1990771))) (node (node (lf 15100813465) (lf 14228676692) (lf 15100813465) (lf 15100813465)) (node (lf 12953526441) (lf 7379562422871689527354) (lf 12953526441) (lf 12953526441)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981)) (node (lf 8523735103) (lf 792714902304587796) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1335429) (lf 1729451534465302592) (lf 96767761154096) (lf 1335429)) (node (lf 10773348923201055662114) (lf 6862900443329807499280) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 138001260109995) (lf 9371954898024021098554) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1004417078461595704) (lf 614427) (lf 614427))) (node (node (lf 92919001325701) (lf 3326251) (lf 8707718976887310499876) (lf 92919001325701)) (node (lf 101716705222793) (lf 100065759117336) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115624272032) (lf 139654889193596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 87970057519112) (lf 1876163) (lf 1876163))) (node (node (lf 88520417992841) (lf 3473761) (lf 828759092486406192) (lf 88520417992841)) (node (lf 12819194023) (lf 1144001175227400222) (lf 12819194023) (lf 12819194023)) (node (lf 13758980235) (lf 1004392886386851854) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 765690004797243404) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715631349897) (lf 878301994170105896) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 9371873825534146887724) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 950360687585460262) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 107756703416332) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 130852622024764) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 7084369458605781860368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356244535) (lf 9371954901322555981888) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 127558314950716) (lf 2056347) (lf 2056347))) (node (node (lf 11476787339) (lf 3178809) (lf 8560090982201348735014) (lf 11476787339)) (node (lf 12550774955) (lf 123155503644696) (lf 12550774955) (lf 12550774955)) (node (lf 125908377215173) (lf 950360685572194312) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 6494001586253917896712) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 3260781) (lf 1044932977064640562) (lf 3422724115)) (node (lf 1450033) (lf 7822257249148155150376) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 122606285127700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 104464342564876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805797013) (lf 94566053601324) (lf 10805797013) (lf 10805797013)) (node (lf 135802505339063) (lf 102266795671606) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 1004403883382341674) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 792721504877281294) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 765702100633337892) (lf 2617368583)) (node (lf 26940786663433) (lf 116557896908816) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372703) (lf 1135017065582624840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1062977069569114216) (lf 1810637) (lf 1810637))) (node (node (lf 43432789811215) (lf 3195205) (lf 792726996932493354) (lf 43432789811215)) (node (lf 59927477723179) (lf 9297915704756752678942) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646665) (lf 122605478772748) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6789194527430081380360) (lf 1892455) (lf 1892455))) (node (node (lf 10268876933) (lf 3252619) (lf 1044939574134423612) (lf 10268876933)) (node (lf 106114751766697) (lf 900812292504485928) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 14161281084) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 1098968476816801804) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524816023593) (lf 116560447045686) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 950360688256548912) (lf 1777815) (lf 1777815)) (node (lf 68727329366077) (lf 882783596854083598) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 7010564478907416199204) (lf 40134926016521)) (node (lf 97318121824421) (lf 711652312061558808) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260913) (lf 123159530176596) (lf 35738356260913) (lf 35738356260913)) (node (lf 8302034753247350751392) (lf 828737101985054728) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 855777391849996330) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 105563719991326) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 14160461836) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1044909887320457224) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12282224791) (lf 10939924496) (lf 1099008059235991612) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 1134999473396580392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 950363985986175012) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 801737494051029004) (lf 16577880243) (lf 16577880243))) (node (node (lf 106113677861009) (lf 1135030264486920288) (lf 106113677861009) (lf 106113677861009)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 950360688390766642) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 1044916484390223892) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 855781796473192498) (lf 1335431)) (node (lf 11611218085) (lf 6715371526736136437776) (lf 11611218085) (lf 11611218085)) (node (lf 1126004372998013082) (lf 1135009369001230394) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 1062972119954849848) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3244337) (lf 9003056033251550101540) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 837753101628162072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 116007603634184) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1044923083607834632) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817679) (lf 3195235) (lf 882802288551755824) (lf 114909770817679)) (node (lf 16040583339) (lf 7527046293573482151976) (lf 16040583339) (lf 16040583339)) (node (lf 1679437) (lf 950356287928270862) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 936826793187459084) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822186296669536392) (lf 1008913530189774888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930791) (lf 1008900882584829996) (lf 34638441930791) (lf 34638441930791)) (node (lf 679955) (lf 1004407181648838694) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 130849266171916) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483200005) (lf 3260685) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 100616656707719) (lf 7084387473004291375120) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956087) (lf 1135012667536113728) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389402717) (lf 130856849883196) (lf 8389402717) (lf 8389402717))) (node (node (lf 909820593553129611) (lf 3391803) (lf 855775192826740774) (lf 909820593553129611)) (node (lf 15772115115) (lf 10201530392) (lf 15772115115) (lf 15772115115)) (node (lf 7822338331541218279556) (lf 1004407179635572744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 7010510420318724866056) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3211631) (lf 8707718984583891894322) (lf 12013723795)) (node (lf 35737416572945) (lf 9297996775047603634216) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472097464516) (lf 1004399483859370004) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 747687700647411724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14765260954) (lf 12215148598) (lf 14765260954) (lf 14765260954)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 1004407181917274154) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980599019) (lf 1044923084010487822) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 8707628904894762926116) (lf 11208302727)) (node (lf 57727112241161) (lf 9371954874934276915216) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 13691191372) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 1099005867393450088) (lf 778319) (lf 778319))) (node (node (lf 9731956875) (lf 3342661) (lf 8707655929791062081578) (lf 9731956875)) (node (lf 59926672416805) (lf 6863008537417445982238) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 122606552645644) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 801715504489578504) (lf 6912794663) (lf 6912794663))) (node (node (lf 1745045) (lf 3187075) (lf 1044942872669356092) (lf 1745045)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 116012436684880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584176538450182222) (lf 855775192826560524) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 8191210140077751713934) (lf 13423108168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11511308769138242404392) (lf 9298167919530025418806) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827015) (lf 950363986791481392) (lf 1827015) (lf 1827015)) (node (lf 139105000128748) (lf 1071934784022216718) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 7010591500505180471332) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 8264898033328603856920) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362592305) (lf 138552693194836) (lf 4362592305) (lf 4362592305)) (node (lf 843877) (lf 936823494652559368) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 3539285) (lf 1062942977796046890) (lf 44531361898509)) (node (lf 129753983303844) (lf 113260301500446) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107132035209) (lf 116011630624780) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757233557544) (lf 7674701293364533772296) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 31337759285257) (lf 878304192119652376) (lf 9003074065242245660740) (lf 31337759285257)) (node (lf 12013838485) (lf 100067101294636) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573325) (lf 1004417077119418404) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528306159701) (lf 882802288551657484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 67624193466427) (lf 9371810782835944980538) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973286937) (lf 950367285460631602) (lf 5973286937) (lf 5973286937)) (node (lf 1148553160883421374) (lf 90170691387428) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p36594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480e0bc83c2a3bb39fc05882cb055924e6440850d92c2223a225c44b0a1a0c2c77f450d8896477449c850ca3bb080c45c49399172232e1fd8ef48a1b14347478939089609dc8ed8f0111963c342d786bd23ba3bac77a8475171e1b3c3e9842f118a208c4a787890f5e3c1c8fdc6e70e0d232e225850d1d1e24e48ee8eeb070239fc7718ef5026e0fe41cc847506ca229c40d88c108560b5445cc3031da5112e2258ef48a8304dc1b2444b91723bfc2a08f0d08960fe41c08ee2889724e476088b91dfe47ec76991dd1dd611d41cf820106120c1c7858e890dba015c11b88831046232c3f7844aa403209445651ff870247f60d7841ca3f724e48ee8eeb11723bfc23a8ec104020fec73f91f581620b5421582ad23e347cc46048b99dea22e41828ed305aa39fa8ecc3111d1122e649c91dd238647d48ec85411e1a3b0449c91dd1dd60e04771839b08022df42308b828a833b042868e8f1272477410388b90a823c1c14786c923b608ac780802f0b5e47c22a0cef50fa624e48ee8eeb0f5e1ac412e86db0a821bda8fbc49f009e1b54260492b893e013c36a84c28a8324e48ee8eeb0f5e1ac41cf8eff0a823b8c2868e8f040e249c40f88c3126625343c487830b5216bc345876f1e02127c02786d5098a147c77a892b1e121cdc16b91f5860a3b4a495cef5072e39fc8e1842f08660fdc16a83771da6008c39082c291733b042868e8f1272477477591f504960a3c78386b10f5e1b6c45c85a90b5e3c0424f804f0daa130c26b86fb1256209445e91c307bd22e676091f5051e3c1c49c91dd1dd61ebc358824b1dea470c1ef88b9103e25343e98788a3eb24e48ee8eeb23b63c0435e91f51e0e1ebc36d825d23ee47e643f881b124a1bda8fbceeb04ba1b6c42cc201046120a64148858a3eb1434747893923b63c042d7804123ba1b248f8d1f11cfd2e3e73f8f01198a3c2429d852705da2e3c32985c0a3e7257c44651f19dea1af424e8eeb23861f4c3d68789129e25444118825118a236c21984b105da0b5428f8f091da61c843a6454184021434747893923ba3bac09b877107360da4453881b129615048ed8f010d7a16bc3d687848a8324e48ee8eeb073608043b8850d1d1e04dc1b488a9103e2204125828f1e0e1b6c118450d9272081c02585411e121b3c115828f06fe0e2c7838ef51dc63c3435887d30a1947be44091e992c222a258fc205001201441b48397049114363b88205127247742868eea8a8339fc2a08ed3009624e48ee8eeb06fe0e2c77a8ee31e1a0bb43eb82050ee21adc58f91db0a1b092c13b828f1d823c1c1cd87af0f06252c40d887f114e14348f3c00906d12c7e786872f1272477477582071e0214ec2938b1f04560a3c78387af17252c7e49c91dd1dd61b241128f07163e09741818ec08a8302c416c91e71de914ee2a0861f0a7547968d281c09273479478086d505ee3c2477a8e7f05e23b4c11380b10e2a0b148f38e8f23d23b8c1c08f0d0d6e3c343eb8e8f007202c438a82c5198a47bc39b80cf127221064878840a3df127c28f84c1098a47b630291eb8ca616fa8f4c039093e02c41018401026e0acc446881b10722144067814d0a3e16a426251e78e2a080c1c2837f07163bac7718f0d08021adc3eb877105662234448881b104623044a588ab085a1e0c1e68366a3cb39fc1788ed301620bdc784871504063bd416286b90a4e00f48f28ee308020acc8e8d1d11119479601e849d06fe0e047478f0d0b5e033c25891e3907a477e4ab88d8a3a3206c8e851dd8516476c78091df005e012c7478379070e3b8c7868ef5040a04dc3b885af029a477442851e181620b6406751df8516476c780820704560e141bc83870d5a1b3c7478ee31e1a3bd478481370b5e08143b887d70f0e252c8eec81b114e0dac20083f91da60c1477f51db840e013c36a822aa3b3123c74e51d792ae21da8eac6bb007e08728e9c72b017a0b0a8e8c839019d473e39a888d12be24c23a9c6470c0619da3a7c74f0d261d4a8e6c20300ae08ca8e5c84b2393259c43351c78b9a21ac4ae8902a38b2c3c53080d718dd47068e291c114a6159c52a51c5949e31142b58c4694f30f5c1e683d914f12a461e883db1521470e77a84831dd547062ba856f18b146f63d591bca37f015436d8232a37b1f4464951bb854e0a7c3648704a37302f431c470f8e1e2bea473c94911cd46de33286090b1e19da8dac0e303ad1c3e56986f5161d1c3638786910e1946ce12c824d1d6546c6332857f0a2615720ebc1a903ad466e333919a89d713dc27585eaa35f33ec67e85eaa35b1c943b647c98f961f2435541b3836600b2286c6db0469141e28685d30a0d46ae24f85b90da213128d4c6b10f561bea392c7250e4618e28d3c60d033d46960d581ad00591bfe4b188f88dfb1bfc33f86fca347146c2b147f38cd217ac3f98638a343199c26585130afa15728cfc7c1233b0adc20f519b899615828ccc7c70ff9465e33285890c9219d28cac659038523ce0c481a390ce259c42e419d8346175c0ce441b91ae25844794419883618dc20c51938db21c5c3ac51918d8a1c128c7c73b231b1d04355518b8e7a1d0c3555189836a07628c3c5e50baa027c28451858bd2175404f815907e6067a8c1c1a903b1460610183fb055d3d360ff82189cfb3d3401d80351cf93d367a680311d5d) (ReplayFast.packedGroup 6 0x112c76d89371dd61a148f3922d04963b4c76088250e2e490c926c20310fe22341199235800e0ac28f3c44b090e3b6a41dc9611075209677a8ec10dba3c2c34389371da6080c9168825055e0ac446580b3249a3bfa412c44b1db63bac24088250d0a3b0449b8ed30406092c446888f1036207c45b888107be08bc00391e71dc60e043d68f0c904b24dc77586871d821b74785839f1dfe3b4c101922d104a206c44682b10166493241fc6550fc120967758ec107363b8c77a83811e1a2304412482d907e48d4416524b9e121f5c39b482588963b6c240922d104920fe225924b111a206c4608edb1dd648d47718ef509020e04916883ea497492c05689371d823b4c101922d0d0a092c15682b111961a1c38b8eff239a493e785924d86523a22925d2351dc6112c9168edb10fe206c460837907023bac77a8481107d48d605689371da6080c91692351102207c44782ad2493100477a5235815a479c49b844b1d823b4c101922d0d0a092c76d8231239a0e5c1cd83a31d123bac77f80eb06523c2c38b82b1111a223c448881b103e208c44d893f11560d0c3ab84730fd211c41fb9234a3cf24dc7608ed3040648b4342824b0d0e1a2436d82b11e0e223c4488293103e208c775888111560e6c8f3822ea48f224490691cca48b1c5c785521f918210aa40cc819001d24de2258edb126e3bac90f923b89023bd290fd23b1dfe487c100923b1dfe24dc775922d0d0a092c2258edb063a3a244d7887f2487206c44d8342a47724dc7758685049648ec40d887f248648847605243863239fc919922d08963b6c744812f01fa28ca920cef51e1a48fe3e9842ca47b03f41a0523b913648b4342824b08960d0c76d523987ee10ac77a5233843e1a12915c20107360d9a4d7d22100ae3bfc915823292df21fc4af889b068124de49b872712dd24de34282791d8208041498f07245a3c2c10f838706f23bd47868ee30d621dc44b787211e121f5c4d7893692df3bd491983791dc60fe477f83851d1e04dc342821f07ee0a4c78382791d821b6c100922d0496112c76d8207058648c418e80ad11023a240978e7f103e015c07e896f0072207640e800ea46748cc41652378d9e1d2a919d23324693a760ea8e9ca46b1a1413c8ec104020e1c1c28f0d1d1e1dc409b836aa4671a1412582791d820a4c78386db1152207c4409231840208c411983a300ae3bfc917c31d1d1148b622587398e723b6a915c6dd063e3c2a910c201073e08c411786dd00ae3c2c1908e88a43f0c5c760521d92ae24d24a6c94d12c2249a8eed2050691473e2d4814c8963127435e85af0961230e30285be90cb14d429786388d0b112c76d86850e7339fc1708ef48d0b3bd44618f0d0d0a1ce4017804f1e02012c74787d310c92e3e4af88a690cb16bc35e8eeb10ca254c09b882c90cb1dc4416c3791dc51f7e41688648e731a147758ef511863c342258edb0fbe3a3c5c78f090d6e1f5c3c4848506f23b8c3b88137239e39fc01c843312a6232449d8738a39f08a45d349538f0e0534414c82912a51ce65c787df1d1e230c78685a90b5e3c0424f84c50a3e1ce25c7c7df1d1e1a147758ef511863c3410386cf04560bd41bc8ed31dc6080c2008771026e0dac8ee894f9156255c44849378e261b64399868f1262257c48e47e7a43a229a3efc685070a3baa3c4c7df0c421f9a342cef511863c342258edb090239fc49b87890d021a1435e8f0123b60bd476980b10562223440d88c1107f3bd478688258fa610ca3c4cef511863c343e9878880cf019c2f54789926e1b3c73f844b1db63bd424088c31e1a2e3c3c491cf05ea0dfc7698e8f040602c401c843311822314463881b10462094446894f107e0ac4067868b0a3e1e1c2d485af1e02486624f84c48f13112c76d8ef50902230c786804f00963c0474785af08662314411894f0f5a1e225c7c3c711863b8c5c791cf00960e425c7c205126e112c76d8ef509020bd490f8ed2926f4884027849f08963b6c77a848111863c3478487d7171e08a435b89370a3e13148fb85a90c0a48ac1bf8ee30ee248643c3522b998a47aa49bc44b1db63bd424088c31e1a3c243eb86b7086624dc463473991863c3477a8f090fae1adc39c52219dea230c7868f090fae1adc73f8f010a4e488449bc825126e1ce2914c6e10e1148867808e7f1e12230c78686b708963b6c77a84810fae4884747837f1dc61dc44a887ad0f05489e3708706a44b127425887872447236c4a28950a443149c01e849d0fae1adc2d784330962477c4624b8f9dea230c78691db239e3c040258e8f0b5e2e3a90fc40123ba47c4216521d92be230290dc3251dfd48664a792139046231421951cf88963b6c103822b0d923c1c1378b20943f1c5410180b10a4e473a461cef51cfe287c2258edb07160e1c1c08e8f1dd63b8c01c8481040a04dc21588c11186231440d881f1046229c44e88550a820d0c1e78148943f484c73f844b1db60e1c1c08eeb1dc612041fc8eff063a0c5c744812f1d8203f412a839b143e11545115217907648564b0889ca427112c76d8ed304060e1c1c08eeb1dc63bd473f8481080247d28e7d1cf056147468e882b0927720ac49d521192be21fa907c23300ae3a22906c8231105248e347882b1245482e38a82aea4131c74903c71f0c71477622591dd1db5481643f895f1135)) (q (ReplayFast.packedGroup 6 0xfdc02c8935058a0bcc20f8ed31cfe46a42258eb1007607fc448895710ee0df46634935926a1c8402c844b1d6207fc1818309060e3b047858e890dba015c3a686ad0d9a1b0c7808f070086094c10d823323b3484443951a988963ac40ff8313248a0aba663cf0d0d7e08724aac03f06f63a3a4a8c1ff043924d67698e7f0e9e112c758803b1dea0b3c6628cc90f9e24d43a6871f0cb218e249ac13f07ee112c75881ff0d5a087443b8957118a10c2494c4cd0a15232e1298ec08e6f0b4473f44eb88961314758413f88963ac477a813f098b0b9c73f43b180ae08da1d7c3fb055e0ab43438007046d0eb638a8736827f0eb42258eb103fe0df478686bf06f63a3c01f821d10f6243c46e8879128a215c43b8957107a24d4439895f111a3bd41068cc5199239fc46589551d8225441298f07075e0ddc00a802b026a04fc0a685a90b5e3c041d886c7098613ac37186aa87631a4c494851f09890ebe2258eb106fa3c3435f837b1d1e00fc6628cc9075e0ec438684d709d6331a4aac059061e0c2c1818f0b1dfe4604769495186f63a3c2258eb103fe0df478686bf007e0874439895f10fe01644a889550dba0c24785495588963ac40ff8307241d254673f888d10fe3bd42258eb103fe3b4c05882b123ce1a1c1fd91cd23b23bfa494c71108963ac435f80cf01623b4c390924a91970dec74783ad08963ac40ff837d1e1a1afc01f821d10f2251442b8059041a092c14c827f07ce3c1c7608377002a00ac09a814d0b5e3c042d486db08963ac40ff86bf007e087443b8957107a21d44b0892710e6257c43f8951019e147c25f84d723510eb61be8f0d06f63a3c77a8059075a232c14c892892a3112c75881ff12a9232e1bd8e8f1dea0df478683ad119624a63d58f068edf133c01643ad8ede112c75881ff0d7e00fc10e8879128a25441d648cb8d3a1dde34a8706875b1f4c3c14059841a112c75881ff198a332476d8059049609341328ec11e0e0eb4373824900360074034892906ee0dec1be86950d421ddc7478f0d119600fc35f821d10f61c2c48784d709d62374663cf01093a16bc25749299db6112c7588059049a3b0412583ad041a099478386e704920194744802103fe0fdc1ba837b06fa3a3c77a8f0d007e1afc66382db1da6087415f887310ee1aac4af89570d86223446289291e11331e0ff82c701660ab4448840592ae21dc10e40599db601642028edb00b2112c75883171dfe3bd416d8cc691671c5c157889112ae21dc10b44059da63bd42258eb1058e1014439895f111a22cc0598e89064e0c8c7858eff23031c5c8c04cc7880a11dc661c875242a0d0a459c44b1d620b6c0ff82b1104a1c5c1fd921b1e15016676d805912be21cc2028ef48e330b7473f440588963ac416d840506fa3c322d6c44b1d62101e01d8e7e880b07fc35f821680b33b0476d83c706be112c75881ff10fe22341bd837d1d1e3bd478682db245a3b4c8f3840707f610143e9844b1d6207fc01f821510f225144a886bf198e330c91782b10d0e1a2c38c823104661e0c3c380590f3616b41d286191166258c484522f816239fa916c44b1d6207fc76d8ef505b600fc10a887712ae20f443a8961113a39fc9168eff08ee0d0a916c44b1d623b6c77a82db007e48bc8fac0af01fa031a8f3c88d10fe0abc156868712ab001c119492987ee112c75881ff24163b4c2088eff1dea11dc3eb842c9197112c75882c5058e0b0c769482d90ee255c462842a904b07fc16382ac904702c42258eb1007607fc439882305621a0410e482390e6112c758803b1dfe07fc448882311562094760821d042a1a0c35f824f1e1a3bac77a83fb06fa3b8c1d18366904b209478386e710e6112c758803b03fe087410a86ad1057092c383482590e6112c758803b03fe1ad410e47f5809a46aa225c44b1de91a1641589548897112c76d86850fea09e477584810fea209434386810d0a09f478382791dd648b4125844b1db60d0c44f88230f6224a437b48258d0a1fd413e8f07105a1b647858ef5104a232c77f482d9dea1a143fa827d1e0e09e4775922d0496112c76d8481105a0e0478686b10f5e0d0c37b8e9d913e24de4ab892891970c943fa4825926e3b4c4658824905b24dc7698ee308022096342844b1db61fd413c8eeb090224dc7698203245a092c15792431119206e38d874a8feb1fd41bc881a903f080c1fd847723e9206e76086850fea0a4c78386db126e3b4c101824b1dc62094447881f110208c48e683a31d123bfc40d871706523c2a40dcee31d821a1412589371da6080c22587f505263c1c36d8825111e207c440823107463bfc8e68e890466014449f888d1036226c416922d1db60ca478583450eb203e42a18e9d01ed209676086850fea0a4c78386db126e3b4c916824b2492080c15782ad0d16001c005823323de0daa3fac9371d823b4c101922d0d0a092c77588250fea3b8c1cd82311102207c44788a91dea1004915868b055d1fd6342824b126e3b4c1018ec10896209477587f51dfe0e7c118887f1036230476d847b245a0e0446592408feb112c7758edb2476209449b8ec11da648b4342824b1dea0e0478687f51e121c543eb924d1036230421947f59992081c342844b054e1b248f386e10e3648cc3a587f5107e1d323fac6330f7a1fd4355876d09420ca42ae51e79e16) (q (ReplayFast.packedGroup 6 0x1cdc15745ad8d0607fc2d648838426220c2258eb10e720ec435a8f070d763c2406992410669220e39c83b10cfe084c77f80591dc6112c75881ff06120c3c18a8ed31d823a2420483a300ae02cc11b893905691ce61098eff00b23b8c2258eb103fe1a1c2038ec107461ce47858309062a3b4c744840900ae08dc4408961111e255477a473980b23b8c1098eff0e7220ae1fc8ef48e73112c75881ff080e3b0434380591dc6084c77f83a30e2e3b4c1838e8900ae08dc440896111521a2c1b3440786060c3c9228ed28763084c77f80591dc6112c75881ff07621ce41d183991d823bac181830f061a3b4c7858e8908121b640598f07056a224492089571e1221dc16984068e731b5c1098eff00b23b8c2258eb103fe1ce47858309061e0c547698ec11d12102436d805701663c1c15a86c51122255c441882b045d1ce634482131dfe0164771844b1d6207fc36e8ec106060c347698e89081202cc15a889112ae16b6455836689d7220c4ab8941098b1fbc3ab43b18b5a112c7588ef5098a0164771844b1d62084c77f83f903fe0874439895f10fe223415788b31da63b0418383a307623a22118c237000e0ad2109c44b1d6208c47698737042508c6118844b1d620c1418b8edb049a3b02109c23108963ac40ff821312ae224458e8edb049a3b0419283232351101e2258eb103fe13aa109c21310ee101a275c38923aa3a3a203c44b1d6207fc203421391560164771844b1d6207fc34182131d1e04dc924836a8427112c75886bf1e1a1b04780823104261a040ff804d2356147c73f80b123a108c62258eb103fe08c4760830b062e0c941918edb1da63c2c74482c7104622444ab887724350ebe0ff887711060864000822e84630ebc1188ed308963ac490d840510e63a244af832924163c2a1d7c2311da6112c39b8eb084630164771844b1d620c1418f8edb1e161b74918887f12be21cc38c921a80b3112c75881ff00b23bac1d78edb04c21ce4275887312be21fc5c58ec104623bfc8c08ed3063a26bc744518184623bfc5c58ec10e7213ac439895f00b23bac2258eb1075e3b6c130920b080a493a118cb8b1d821ce4275887312be223443f80591dd6112c75883af1db609840ff839f244208c41178ed30d0e48d25c5cb8b1dfe1ce4275887312be22342258eb103fe0c5c192832323523b4a39cc3af0e712e2e02c8eeb075e3b6c23d91811da60c647448e7f00b23bac2258eb1075e3b6c1308b8aa303016477583af1db611ec2258eb104c20b1c66184ea99933a2407e8e7e97170b7407e84eb06822e0e90a887496fb0e7c36e918089d70164775844b1d620ebc76d826124350ebe77a84eb075d22e605d8638875f0ebc1828ed31172486c439895f111a0ebc58ec313248a112c75881ff062248ca58dc6cb0fc10ebe92583ae91670c0c4aa8ed2875f0ebc2398b1b07ee22cc77a882d243522ce1fb80591dd6112c758824f1d820c0c7698b7d111a257c460847324710ebe1d78eff11662e0c58e4b7d80b23bac2258eb103fe093c760830d1d1202cc1564b1d80b23bac77a847516fa2c741e88b8a97070db458d48b396360fdc2258eb103fe092c6648ed311663b0492191e69167092c6648ed316360fdc2258eb103fe0a0c78386b5061e22cc7854b1b9dfe0ebc02c8eeb1636092c77a847509d6486c439895f10fe0d445c183fb24592c6e58d88b980b23bac2258eb1049e3b041348f07117249047844b1b9dfe0ebc9268ed31dea13ac1fd8b1aa49b3324925c4eb1de9490e4af88732435332690d887312be21fc66452418d861b9c1418706a47707fc45b88bd12be251443f8879046208bc33f8001043522e62258eb10d76016477581ff049e3b041868e8911720c0c769871501660ac4448895710ee101e203821c9173112c75882d3117148ce9078e88a45f11f41ee4cc980b23324775522d99923b4a905c717241546a67858e8910471c5c90743af875e3b041868e8923523b4c05983af1d823bd41858822a437112c75881ff2435208e162844b1d6207fc77f83fb055a22344af88231cfd0ebe8d48ed3058a0164775844b1d62093c1d783111d12101602b81ff245a08cc33f8687042e1014907522d83fe21fc440895f12c221cc44782170d02483a1d7c44b1d62093c16281ff1dfe0e7c77a83af12be21cc90dc5ad0429484e9098876918f2514463520f81660ac2905c6dd2499470e32385bea35339fc77a82c505e63c243ea844b1d6207fc35d803b00b23bd410e887712ae23148e18432a30307fc12782309993112c7588303060a3b0477f824f2441331e32c87e0998b19443f043af90fe22341d7495588963ac416781ff23020ab478580b3062a3a2249ac687046d04fe372850480b3112c75880591e1204fc1748ef4827f112c758895500b23c242258eb106fa3c3435f813f07ee07fc10e887712ae231449a8ed308223bd477f87d708f210b249ac87312be223402c8f0908963ac409f83f703fe482a202d1f310e5016609f8059035e101202cc13f07ee01642258eb103fe105c77a8ed306f60df41678e8f1e1a00fc35f821d10e6257c4468e7f198e0ab2202c05908963ac46628cc9126a147c4328f011cfe1b040218cc72352101246ec90f11b946a62258eb105ce3bd2202c44b1d6207fc06784051079331e05880af1da60c1c7444935827e) (ReplayFast.packedGroup 6 0x19ac0ec41db8cd6076a3fdc6690ff51ffe33487fea43b182490e445783ca115a744c79f1d11474e10591d2a32f18248cb44b5896a14e20efc66b03bd49de3108637038149d632b81ba9e13071c30b854e880f17ec32e81891e12101a939c5130a793b060b28ec0a4e30494054526f8d8a1e5434e8706a4db059c1d447398f461ce22dfc6530b42057c2df526b8cce132c2f552699cf23d7412f8f9aa4cf22fc4345265879e059c412521d8cca19242c4867691b31cd490e88d8a4c71b2438440e390561382049c0930f65037606e80e30059498630c88e112ce241a29bc6490afe14da92ec66302ca0722927d25d175123963df87bd0d55220e4ae88e490df21bc4418488946301e45184ba39746493c5cf4ba3902a2e8a455c6650e6d181e4ab88aa8b771bcc3d9415b8c0e056a2d9c59d0b6512de2dd84b3096e1d3292fc71b246949764058ba4a4b71bd45c652598d9e1e2292bc207071d23f61c788fd0721209e007890f104d056e3c8815a923301cc0c440598cd2016247ec04b0455234e48c88fc909f0454469884e91db259c47652558efa1eca929c80b1469062e19f8a328303062c2e281808967168425943b18b420ec2928c6f50bfa01dc264856f09c92e8e4058ba2a49f20345d648c38b4219443c888c282b71684328815a82c319543f1415582c205521dec5130c710eee1dd85e9077949263d2920b8cd2482a2dfc7910b7d2566332924881271bfc4ac40878126021c016524d8cd21eec3d284590ff547b62d091ec917f258c45f524b8b3a129c2d848b192ce22c2924c60b0cf149163b19234a48719640d78eeb24730e240de490192ce24042e652358f3e1e8c355488f83ca223a919c7e10fc61c6c365874c911f19a4447845f0bd21fea918c35f074947ae2d091eaa45b05140de522182b2486e32c81bc91e3252447852158f022092905c7bb0ff547be03a8188998b1e446624ed780ea3b5a8f3c3f1033947561f8849aa31319ac233918882b7056c2df44578352115a8e8c5a50c71470e3738708a36b1ef43f051ab8b96060a8d4c075030517de2fb85790cdd46062d091c290e3234c4384f0d8c92163433b4f0b8c6e1f8245ac95d11693c2648a886192ba21820aac15500593c0632c8eea9dff192c775c7c10fc13b8e334845f03b218dc3fd4edb82ce110c760488f8cd2117c8c14867911e219a760c5fb0cba069c49081c89d1f1f143e186aa9d1316943e1877a99931b0c3844cc38cd21f1c2338800971716842df44b3896616ea58ec6570b02144c29c49af8d861d2a4b2c5a10b7525560f98678926b1c6c11849218346061247cc16510bd02ae26785ea815302a400880aa91c71eec468c64b0fc1233e18783c291671d8c3b386aa915b01d427148a98cb21f8a453c36d0839223e4b3891088af19ac22b817703b122360ba91b4904b17d42ce882491072464468487f92ce2592231c37d083901662318058905f199441748778996142a42fc6630872069c0e4482f8c9a19e2416c4e7105723e44b188e2904b16d40c2875391f2258c42f47398dc21fe239bc64b0cf11c664338967119d16b63328752880f17ec3374219808608621d8c64f096616f21d7c3d90c02062210ec07f10fe257c41742138dde1bb42f540598f8e1e943fd400d8d621eac37b400988963ac40068edb0e320ec40068edb00b23b8c2258eb103fe0ebc0048ec104263c1c132921b10e6257c44688a7043a0dac00588250b5908760068edb08963ac41098f0704ca486c439895f111a002476083af076207fc34582af0b59084e2258eb103fe084c20386ad0d8e08740218f008b5b3b4c18c8cc8880f002476084071dd60a1c8fd421384263bfc0068edb1dea11dc1d8882c880f084c77f800d1db63bd423b844b1d620984661921a875f003476d82131dfe11fc1d74009801a3b6c2258eb1049a016477182131dfe0e8c1d881ff243621cc4af887f114e08bc0048364875f0ec40068edb04263bfc02c8ee308963ac40ff84071d120ebc760832706323c2c7698717055e223c4b0889d068d0ebe1d1824d0682227c4ab85ad075d101e0068edb04263bfc02c8ee308963ac40ff84071d820e8c12680570682481411746bb8d861c1a203c3b1001a3b6c1098eff00b23b8c2258eb10d763c2c18d8ed3016620944478961113a101a35dc1ff0fde0d1c44f889b12ae257c43b88ab127a1aec10e800506d61a2c34487568d7719fc3408756880f00341a38eda8763084c77f805910563b8a118c6c30e9900361098eff00b23b8c41580591dc60ec4786877108963ac435f81ff0d763b4c1188ec1061e0c342038f0b1d1202cc15a889112ae21dc455892106d60014006821d0d1e0b4c36c8f0924823c1a118c6bb1da6016477183b11e1a1dc42258eb104263bfc0ff83a306ce22b44a2888511261cdc74483151e161c5c36e82308e6f02cc02b893505691aee02c8ee307623c343b8844b1d62084c77f81ff060e0c0c1848e891d823c2c1d180570dba0d9c8f782368763084c77f80591dc6112c75881ff0e720ec4356867f0d763c2439b830706060bcc3908e891d821d2c1d180570f9e08dc73f8ef510fe0b9c1fc847912be230421647378e720ec41098eff00b23b8c2258eb11da610244418e89061a3b0439b83a31122255c2d6473784263bfc02c8ee30812112c758873903fe)))) (q (q (ReplayFast.packedGroup 6 0xb3c1699124a6b30b2c1648f48827304e40bd50e3a2523e1c16a90e2a6af110c586534f8bf24d3a9aacbb510122ef29a9c1651242497253bc16902ce29da9a8c1cf0a961fc29a7c5f30c022ac2276c4fb09da17aa372c6e50dc617aa9a5d34b0ab94d3655a85fb18f14d2e194855aa6631b1499853498d82484e9098216a68f059c0c245b3894e16ca9a2c7990f362f829a1c16515cd4d0605982aca67f113c8ce4fb786ae0c02789c50d11393a0e7898e83020e3eda99ec58b025d4cee0d792f0a673219c9864a3180e628c299bc1a325a54cd600980a2a52f17c494b5333816e00b2998c6c30f114cbe2ab8598a65b0fe421652378e4248da993cb8903ea4c9a995d2b90aa54ca630f8674a64f2e249899321a6424c8e9918b9ca64b0f6c48c5323975220245d2532188ba26b498fc9b125f94c7697d86590f761f8c3658669035e114c8cc841f24161c6c10585db246a4c6e2518638a63301b4283531787de0a9a989d31317394c5621a8494a6272e9c4078ba4a623115424a530f889e1252986c63b0c9d4c2e3dd848d24661ff2984c30f09294c1e253915ca60b11743b587fea607090c01652ef872a088c97753019d1e1fe297fc23905411c0e38087030d554bf697d87bb0cb21f8c365920b24be1ff297dc7bb198d4be638d86aaa5ef0d4424a52f580e60f6c20352eb8f4a1d9497552f380264bba978c7c708394bbe32b91e4a5db478c25652d181ae4b442a852eb88b23a3c3fd52cd834e4b32974c01104914a7e46f887c8ec31d943b086aa91d7035c94f452b8b6223ac29552e78f6e241296ad2d5038d4b9636884bca5c71f1c40052e18bca142a96fc4cb0ab51536264854c81cf039c01652dd89861b3429e40f183be03ae07580f10059255e26489568343026c0d052db8daa486296cc5770c9d245e4788916a5af16d437f89130c9d4b562e5854ea5a7110c0d39278a5a3185c0e349618c062582967c7c10fc511b62f2856283b311b40ec482d894e190441685b2a59b111c92e52cb8cb206fa953c861254d4b2632681bea35717a40ec44e58992035c953888309c9139e27384e50b5e46aa963c6090cf106ee02681baa58b18cc29f52c384821e9c37852b5835e1f0495a52c180b6028a95fc16512af035c4ab52bd8f8e1fea95dc7fb0ff210d43aa81cd0aa24ae6478886c8157018c05552b791ca18e295ac7e30fc218e4365871f0e994ace25292b18de61422957c75303014ab63d083710ef54aae2e688e709c94aa602280a2a51f1b148c8869d0f2920ae273882b0b6105ce0b9928ea54f21ac4778956a54b028c02281c08e4b18142df45598e4a156428e52a38a2e14e2950c16707a6062294fc4c90a9d4a7602484bea5371b2c3a5495d82f2257294cc14503814a5e25385b3252b14a4475c8eb11f5038e32084a701c616ca4a2c64d12894a4e0b8802ca523129c81d528f86de050a946c5130ab54a2e325867aa513193433d52878c2e153a942c1a924354a0e0b88142a5031eec3fe527f8c9649f63048674a44b08e41e15203847e480a907c6470c0619d28dfc65302be1e4478581c09033206442851b38f62139a784c7bb0ff11536288854c963f0dfc13e83c095230db41dd4a1f809a13024b6c2390775259e296863892c7192433a49618c8e19e24afc0610bd525760b9802c92b714a42a688ed11d1255e32f8f08896f168425b49558e361d324a4c6bd2449251e1048b1e898b1b64262465d85b2287a0c5c339031517de32e85f684331b0410c49458cca255249ec201241d0f5e1eb8a909267095c8d94541840a1502497c25f237d072e33181ca845f08041174369840a0da21b3c20506cd0dae102836a86cb08141b24233840208ca11bc201046d0ac610182b0855b080c15642b384060aca157c203055d0ad610182b4895b127425644af893a12ba10bc1ff042d153e32f854e8b6b16742da45b18b3a16c20e7c663039d071e33181c6839b198c0e647f18cc21fc22a9c65f0aa5153632f854c8aa3197c2a8421b83fe086a10ac1ff0429003e4ab800e90ab255c42a483392ae20ca45dc957117524264b08908903b258440e48d792c2235a429c96110a521d64b08874923f258449948eb929223aa426c9491099222e4a4888a90432574410491d92ba256a481c963120524164b38904919b23344a3490f919a24ba46fc8cd11bd21264878848906b243c41a490d928a25b245ec9451179215e4a288568d1f257c347481992be2062485c95f127921164af88448d1f24743474909923e1a3a30cc90d0c31241e4858618920b241c30c4903921218622e6c9050b99208648185cc801f2084007527b8db608d61008234a4f305a40e4c663039119be2fd864f8cba19ba259c6050c9e12ca39cc6690e713c363328f0c8e6f19a439b44b1808212c2411c20310452236335888c83af19ac0eb51998cd246628d1c667234512f624f84bc8987127c261477b8b4a1dea0a1c5a7028508ae103822a84930824124467b8cca19ea33cc6650cf119de33286768ceb199433a45c18b4217022dec5a10b791476251851c897f127c25f44c1893e13022aec6670ab919f6332867c8587082c161455f8cce157a2adc6670ab5158633385608ac7199c2b148018cd220023fcc6690ff11ff633487fc9d63112c7584377841a0dda0eec66b03b9460e335918283b3) (ReplayFast.packedGroup 6 0x1ff438d8433074600141af920b0f461e7c92689a507de125444783090e9a10644d5840907f24ed487687b1138627148c649ab937626f48c649a5a41600143dd87fd0e36412421983a306be49344d28309083226ac9da8bb693570e8c5db840907f2415c1298b2a934b10cc1d1924d134a4c745db920b0f761ff400284330e3641241fc89ab2003094c12c9066935710cc1d1924d1655269600287bb10ca482c3fe871b20922694836912305ce3e0a4d2c0050f76219490587fd0e3641244d2908d05c23d424d2c2db05ba3e6a219c00524161e8c3dd87fd0866265438d89ab134a12541f790490d76455c89582db21292696219899513561eec3fe871b000a482c3d18309134a4e941a89000934b4cc436789a493571eec3fe80050f9e11cc432830913564cc436786cd278e441a4d5d20b0f761ff438d835f083200143d1879f0e9a26ac9da83510d7526ae4d489ab231940069d6822b134b441c84a82cf22ad2676105872727760b0a4cac7bb115121962399327093110ce3dd88a910ca1eec3fe800508661c6c905835120922c8412e825320fe124480048658f761ff400284330e360c24905886506a24124843905905aa3d2a4bec1f51155223e112878f071d2196219835f08320d441aa8865201e0b3c816486584a6083c3dd87fd0e3600141af920b0f461e7c2f285db0baa12441c6838f0f1e1f6c3a693a5132e429c0f681450de61eec9268669111e06dc0fa863910ca128c284918d0e1e25f44ca89a5133a26641e98edaa14f06440504997803e008491a4433a416001424a83ef08e61eec24c84330ffa1c6c4cb90498d9e4e941154997892a126490587a30f3e1eec3fe9049132e196498549979342268c8c644338f120e1c9938433132e425c1719086932f0b6c16f9158886741a489682e92239001690587a30f3e1eec3fe924d0f9e11cc16286590fc61f8438d87430e8e1e449d29219277a4f1435d800504160bcc8c5843313820e8c4cb89a32093094c12c9068932f44ac84a915722f209349a44433a49a482c3cf87a30f7619643f193c527961aec3f093bd0e861d1c3c887fd0e364e9490c82c50f9e11cc21990cd219e431482680430d824f0499644338f7619643f087e3000a0bcc24a838924161e8c3cf820b231649349e293cb277a0b143e784730866412482383f9263a272a219c99710f2231c21990ad04ca268a4cbc6b512a2085c01f803b04ca3c92002d24d24161e7c3d187bb0cb21f8c9e293cb0d761f849de87430e8e1e443fe871b274a486416287cf08e600144cb90a9214a428c81f93c3214d265e1af84190fc60b143e793c9132e416487b86b504a6484a4cbc3a3279a0fe482b8253132a265c8c553c986be106488393b5279d0016926920b0f3e1e8c3dd86590fc64f1435d87e1277a1d0c3a387910ffa1c6c9d2921908e600129e3d3c921294efe2008409217d00161af841927960b143e793bf278e4ed49e693c90746433c00290c4a793455c8bc80058d8200129e3c6b5000a4f24439887523e62e3c44e93c7081242fc12984051faa0c541a1911ca78f0abc34593c6a7931ad44a882170086094c8604005880210b400288c51182475c8f9895100060aca9dfd3cb058a1f3c9e88401085a4f249df53d1a10e411c20493cf87464f364dd89bd23154f2e10482490042462a9e4c68b080210b446288c10c0e47cc9e3c36b00160ab2002c68b0d02100421688c523ae181c4a8800506d54f161f7835709294f0e1fc842d0d6a010c9e0c8c523ae25429dfc8c123e60aba9dec2f7070e12529ddc02724694b5e2f792d6a7730fbc24a53b78f623e2a9dad3b508120fe487e53b5a2ae100488353398bde4ce29d9c35926ed4ec62bf8674a75f07e445553ada6621c1a9d5cf2f059e3cb29d4c2eb20ad4e9e12f9040a74b005c00c9234a7471b8c3d453a183ca06ca9cfc551273b1844327539b9f421eac7cd53998ffa1ffc3d18e8ea72f10d43aa9198a72b06bc0e05393840208141d3461590da23c4435866301ae132441086150a9d4e463b59198a71f06bc0df538da3161f8a9c5c6210c46107a28dc51b00590ec630283b083bb1a6c38241b3835206fa06ec17101ba05d60b881dd03b605d40d95389a46a1ffa9c3c0df01ca00b20e1c1ad03560254044802c837306e431181c2a70b162c09953839d1e49163fd92450ff94e0637c890f10f94dfe0da81daa6fb12b446b8846a6f74764119537986b64dda94fd26708194a160f29284a5074a7c25641b183624a0a0b8c17123054dde0f88498a31b1c6c8c653758caa4dce3a387e2a6e31be403f936f906a24b2642c809158531ee63d880919094db631987fca687059c9a1529382ea4a4a9b2c64926c93b8e8d586790baa175c771536b98aa200c6295369a6d629928d5c6230c42117c8d59368a6d7200c531536988be1fea270c8830f5613829b3c6090b1e19f2955c65f09924aaa049c5f3012616d29b2c58d0cf5471e26491c6a6c71a843a653618356147431c532ba656073a295c641094e14aa9afc1a71243110c0b4892124f14d668eb883c982b4d64611880918294d66401880f182d2bc6222844915e14d5e9ab8c16a0a341449af935921ae0b9c7b0535f858e0b7416d8f66a6b30b3c1688f7aa0a34d648338f4305aa41429acd3591e820b8482b535d858e0b7c16d90fea6b7)) (q (ReplayFast.packedGroup 6 0x87c66d810f05ea48ac67c8a21150a2b6456b8d0f063e0c6c67e844308ee2cbc5a98b3587ca0f0a56bc6690cce2d8c3358ad91a1a33e43898ad719c60c5c18c8cfd19aa0fe406b854719de28bc682812526592b5e334866b15b21b743ab89411216483444d8859261a0d12542c2c5043e043c91582f51a1a288456b85df0bc2178c2e88447235e0c7418b831f19aa338c68780570dba08cc3898889216e233406b87589443043c10f866514420adc59c4a21821e48ac17a8cdb043e0b1415b8a2094f70e2c0e04a2194f62a149968a851942288407c811f19aa014c59a8317063e338c68792fd8dba42da59ac669168219ac56585e10bc633f4220844916622c8c1f283be944319a45a0866b159617842f18a210202335418c831d078a33f4599c44916452a16333866b024a288497e8cd5016e493253dc667166a189c30d8d050a7a2cca087ccdb043e18ac31486690cd6339c542806d19f24e040a2837f03221084677934908022b2c5a08a7b02ca17ec0c18863109a043c510880d03e22cc2087c667166a4bf42b8810ea70318ac984c61b03812a169848ce7043e18ac314866919f20bf49c093a5274e2a141bf842119de4d242008b4110122cf2542ccf32702328431485e30c36174466b819f02fe1f8454253a79a2633e4673821f0452089c31586290c3617441bc8385084233bc66b8b8b08022cdc59f85af0e8e486468053a5a702344c3e98cf8a70333e46508ce70c5618a42f185d1070e0e041c5819f19e610846778cd702fe100453d530999ce087c31586290cd20bdc67c9381265a1084677840126122d02996ccf91a1a328431485e30c3617441bf838106f2335c3f28d13033e4cb4679538199f2343431486650c364d241c087e51a261f5c5b6534999f2339c31586290cca1084677840116712cce2b48b32a65b1f5c0bf8a84a63f0f94988530d8cd219945b792d32392244498685f916f14c36334866516de199c5b185710c52186c327863f0fc62dea985c5ef26194c269848805167d4c26314861b0fc52b5e335866515a219a456c86290c3620143f18ad6a5fb199c3358acb01ae2cd25b0cdb70cce1ec45b052b79066227a92dc6f9121e2222926c05b01ed48ae1788ceaa42f18ac30d81bca427177c2f085e30ba233ac6878313235d46360598f139e260d028bcc1590371450601d8214a25b44b470d8dd904ca35c2896d12d1bd209a46b6512d84c209bc6c0512b807a12b488ad1e301913d3636c8f4ca1cf02c48734f4d8d6a4e0401d8f4ca1d313d48fb50e78e2e0d14789cf130561433602b90cca19f0d1490b80caa19b1b6c85bc345240a08ca41bc8df106d42d60f681b8a16313242b6854ea15317a43fc83250ff542968528c450ada3162852c5690ae6311a84ac71b0e9141fe2ad85630236166a83dc655256d41e627c86c70092130a295c5f10a5504ee09d80b5005941de2e185cb0c9e219c0e450438cae07024e2cf7b20ce0bac892499d8ee248aa4cbc0490d8e13e4260497d8e421b3c17a874c86af049429c40058f7622a432c800503da0fc424b4005932e1eec3f0835725fa482c01580050f461e7c2f285d5249a4c741bb897d0ffa1a8c34b80210e9a4ef49e282490d760d3424f8019004212640f880a10a12166c3b591c1216a41e48a08253134526664cc9081209a096c75949999332093c1338ec293333bb412890ba932f1eec1ab92fd24161a5c3fe8747132e4c744ce49978e8e1eec1ab92fd0fc2006434b899704560e1c97b49978e8e0d5c97e920b005600143cf924d132e270c98e8376932f4c7c1abc005041a081c105899913524ecc162920b0f460d5c9d689969353082c10382f89333270c4d64997800a26641058207132e0cdc4d482f9164126a61038209041a099412c9042932f0014105820d0832081c4d089c520c641d44cb834d135127164cc80170412083400f8253138a09a405083f121612666105820d0832081c104907b216e44dc89e90e9059e0fec4d48999049a0d3488a505f8d9a1b443c44eb79d6e099412c82711d493ade82f826b04a63ada82fd3a71d4d416e83982e71f0d414e7a2908d1f360b748914f459e8a3e0c16d8f509e8b0b9c170906c9dcb19543a087e29d732c8492d8ba4938b271413582531d71271685b82511dc9270e4e189c521ce0b9c7b149c5859e0b447c449c3a0a641d416a8f44937b26f484582d11f3126f616a82cf1e9d26ee87d8f6d05ce416a4d5c395027b04f41bb49a5934a26ac7b382d31e9126ae16c93a8934b3e7484782d121fd266e4cd82d505ce417a4cdcf71059e3d4a4cbd07707f6414a432c253042d10ce16c9168800b482c3d1924d111e0014104824900424bf2002c0050f761ff44ca871b0866082c98e82c3004e4bf2219c7bb0ffa482c3d18995111e1aec002871b2092265c432843306be10644d2899b135630624cdc88f132e266c4cc92fc93571dac38d87a30f3e17942ea87bb0dea30044e589c9246a46343c786cd0fc2140c325859706aa41424d2d0c5209a0b3c85449978f761ff44ca871b0866001490587a3249a0fdc4d58997133a269412483ef261126ae34b869925f921963dd87fd08660014432830913560c3c4d249ab86be1eec3fe800510ca0c2420c8b84934b4efc85283f9214510ce3dd88a924161e8c21986bb111f0fbc97b44338f76) (q (ReplayFast.packedGroup 6 0x100417e89cd1b9e0d0c44d8845113e20cc49b86070806115421a86690cd612346db83e311762b64597839d0a9522ee16280890542043c1a682f9043e10d422a86290c564cfc4e78473114210042018343113e24dc17e848d07c636dc4e68dcf1136211441988bb0c0e199433587ed128e2b444048ad4928f1004332854b277e2ca22a5cc9b0cb605a49698361073621ac6c683230dce251c68e8249015e03f402f80db195a152c018807f00f617fc41043e39b6e326c239865b0cd219ac6e487b107c62d8456a8b2d16f24d0c37e85ff24ba1e748e349cda4560ca41928dc91a3a363407e90cc9143273446388a10685273e2398ddd1b6202c49f18dd508020ab48f889cd8cd2199459c8b41100a10b2150c089069a11cc08782c505720a844e7821f16660c7418b831f16f635b46908d91139a37c2599cb831bc1273e15082b901120d34239810f058a18ac30d89cf166637849f08b829667123418e8317063e34546a48d631666353a4e7c2a1057202241a6810f058a273c5ea8d6d1bc24f1c8a04bd588e62dec5c1c6670cd635e48a08875113a48f41a08d2d01f2041c07b805b197d2dee239831d062e0c7c5c18b7b0686359c44f91d722812e0e6c28d3522822e0c91e4b7b8686227c8eb920d22824f0c68b49cf854202241a68473021e0b1417a8495063a0c5c18f86290c361f8c4e78ddd1bda1f544d349cf8c3618a43f189cf1a66398c6d48b3381fa2b2602b92fc939f0d0c44f920d134e1f546898d2b278634024d3c6690cca2db45bd880916ed101630d85d106fe0e045c542a181120d3421a86290c564cfc1508495075719a433583e516664eec5648447165d0a8621a93c50113269c04483ab06960be4150813d056e0f9c9fb43ab8c5618a41d58435233a4e921d5c9a7058a0a841a793f11ab6351c1888305061634546a684051a910a8604493e9134e043c16286690cd60be415b82a108e20c5c18f831d07564f6c4e78bd5090235d469589cd1a012f566b68bd523b245024e7cd711a4e36644e6d14106af47649e142a1a16e022209eccd71bba11d46ec4089a7aa4fa410689a7021e0b1431586270c360d2c18082f9056e0ae49f293f101f24fcc0e0815d02a6057c09e82a1053e48ac08b809d011241e4199802d06ae4fd44e889cd139e129c6bd413d841a08e411d813d0d4e00b29f9c62b0c360dec0e053e9a7e64fa43328c30a7e74fa433493f318794fee4078c40a7e74fa44048c38a7d318ac31493e527e24fcc9f4841d069e42dc9fbc66b27ee2b7e220843f08762b7a9fbc6690cd64fdc5de843915d54fde334866b086e10f457a50b7a16e37829f9d3e527e20d3c9f293f307ce043c9f880f9134e0be416285e10bc60adc9d293f71af20f146f0803b22820c6443d8d2d27f321048fa53f787660c7c18e93f51ada12146ba53f580764504439887b242221045ea80c723ea001c68c8d0f1a694fce4d385e10bc60efc1e0830b062e0be29f8c62b0c364fac0e053ef91821f4c21853dda7ba21ea9f6c483090a37629f5c6650cd605640fe53e98c5618a4334866b08e24f9e15b8420a7cb186c31581bea7c30e140e049a7934e18ac31493e108424f8e1bf9380a7c30adc4d353df80421aaa9eec841018d4f6e71f8df10902388a4d3c21f134e4f563328b4b0cd22d4c4048b4e934f087c11389a727a94f6670784871bb9021e08b8087057202fa4d3c2070c56189c2f086690cca178c30d81c102a60e141bf83bf07824f4418b8243017e00b44d3880d133d4f569ea821f274a18ac334866b0c3611c471581c1070a0dfc7088dfd090210046f082f11b7d4f5610f86690cca2ce44068b40a74b19a433593a50cd219ac9ea8acd27af111c5a953d58cd219ac21c93d388762b629e8c5e10cd2178c335847106460f02576c449088a2bb29e7c0551a1d2f56334866b08e20c5c1cb8bd51b214f362218bfea79711c418583c0a7530e7c42c53a780aa08d2996c6690cca202c909c8151022324285bc4851c55344e71f831f1c5534066ce83171c55335e23b847b1c1d328638b82b0842f1b6437c410fa426043c1628cf9042e328485b821499431afc68986b51a121b046808035007e32849968cd6842f33e410b90b790ea227485b52138bbe17842f185d1274e33ac9098305235d484e0878ceb274e484c9d4887323e648441628ce70e2e208c15880071a1e4f269e48311061634629e4cd2d061a367a9e3c87324220c7418b831f1a4236446f893c380ae343a9e0c05f00594efe40483dea74f18ac3148435233a4e9a9dec3ef05414e9e08793a719d64ea44399211277a0c0c1838ce319aa015c11753bd872e0c0c1a58ce316660e7c67993bb8cd219ac2228443086e2b641f78af897ab216411786dd00ae37c41908d2095c7199c334866b17aa2c042228ae297ab199c334844708862f529d9c44715912cce334866b15962ccc5a053a7a74e33aa9d4c1ff058a086410a8217006a00fc35a86bf1a1234046508cd7265a344a9d3c6690cd60d2c1a68ce719f20fec9d2cb3115964d262208b40a65b16e483c530d80ae08ca087c10f19bd48ae37086670cd21c6c3b650b7890a0d0a687c6dd046534360ac81ed242d341639f86aa87c71ec41f18343117a2282677c3e725fd2b5e1f39224950b015c36d823294432024644410f858a178433485e30cd6) (ReplayFast.packedGroup 6 0x92c6ee8e0f04de09b412a8e37197a396c6ce436fa622021a09ec6690cca2824506880913ed021e04486690cd604f4505808707d20dbc6f08471072e271c1dc8bff07020e2c18b8325129d0ee64e3866b0cd211c4125912d1cc61b14122870686df30cc044813d14160fa41b7824b077244b47318245062e1aec17d43b99866022409e8a0b07d20dbc1cb808717fe0c5c19283b9129e0e2c4bf494f858a356469b8d511a9a358c09b84010e2e253c1574c33827a021c6ad436f8cd219ac238836f277d2ffe04383e919ae02224e8c80518650fa604383e912ff47c44e78d8287d30e1c043897f141604f404486690cd627441f484711ab5274612583f513a20ecc6ad49d19a9209346a3497f9a9e021e043897f27020e244e3d1f1247d25fe4bf9381010e04f416285df0bc2178c2e8838507124fac07c82f9062e0c646bc8e4b235e34b435f803b015e4f744a8497f810e02249c0838507122ccc8f889c7049a25fc6d649c79b0e25fe3e98d82810f282c09e80890cd219ac9c0808713a211c41b793bf1bc1021e04393810cd605740a98a0b027a022431586270cd208245ff8ddd1bc2376423883b9062e0c8c1218dd51b6202fc200802d12fe0f544e34bff8412021c9c086650cd605740a98145141604f4044862b0c4e17842f18d0116820dbc1218bff077e4f4418b80bf005a350469789871326272c76089f29a030b14044813d2702057c680815d02a634fc02f8209027a359c15c8317005a38442408d409acf18ac31380bf005a344c6a0c6690cca3482680c22d1c1e38ac6808cf904de09b419183251b7638dc65e8d2b1c7e208c83c88951c5e210401e91f4810f344c0434d3f822e4fc2697c48104da32f2689d3ed27b12ffe1bf83b91af238441338cbe93a317842f18e6306fe0f021b7c24b0cd219ac238836f1bc1021e1628089027a282c697824b0cd219ac5ff808708e20dbe708825504da397a043c0891a7e08341b78d131c2209841368d79197e10141c0837f010e41e44e88e4b1a8616bc7224d3f8bc6174469f8159033d34fe2f185e10782082431586690cca06440b980871a4327744e9880913b1344e04485e30ba208341dc836f1ace10141c0837f199e067c71d90791a26385412a8da297ff0b14044813d141634bc33485e30cd617446ee8de108e22ffc10683b906de398c202838106fe37d40cf8d3f20f23794689c5af13a2021a5ffc66b0cd2378423885e10cca178c1e093d11baa0c5c1928d211b6237c4689840117ee20145ff4d2f8cd219ac6978ddd1bc237646f4847104ba09cc1cb8d9119620c8c18b8325077206446908db11be2375470d8d3e9a5f19a43358b4103224efc23883971b4a0c8c18b83250772382c6a0826f1c6e380c6e48d451c3634ba6a0ce0f1a82349c6db8df91c3704dc4118401129f253c1b24da59b4a366412c8e1a9b4b09541378da4a77f38441378e46810f021c9f84cd799ae353a123c69f048e00b29ddcd6d196209ac6f4532d9aea1f4c6c35303a456263419792fd8dce092291fc54b1b05282e314862b056e10849c0837f05f1263602f805b065d262e3348665265a360c4098807191d04f63158629086a4674789898d027a10d4335923f247a47c450584410876262a505c669265a282a4c6cf13086a18ac2f085e30c36263491f83c3077e0824121836f03820dfc0ae802d05720be291fc5e10bc64e041c2837b02ba054c17c83c504160ae4981523d87124e028f8c6290c361f82043c62b0c4e021a4c6c6690cd6271c4ee84471319287650e84391485471e06b8d149e2719a433593f71e262bb485bd3cd15f13c4e9fb86690cd62b845e38e67888e2ec2731cd671bb235b41278d909acf398c6b382611b31398e12a824d1ae1197635c865c9cbf367c65f8e5b8dce390e02f82489c77350412a8d3a9c17396c1378e229b0b09c46524d838cd219946c1932d193220346464d838cd219946218c35101230fa6bdc401056647c42184d658cd219945f48bdf10122fb26aac80918dd34ce2468d4e9a27208c44988c7085a0fec2008de10772375266bcd4904aa355259ac5e10bc62cd2667ce2704aa36b25eac38709352d065ea8b4119952f56138826d1c352e0e5bd8d91196209446b64b7b96f6093412b8ca496f732a41318d6696c31c4c39a4b4184de09c465c48a78c5618a44534b339aea37741268d9c96530e240e04ad59cb21f5c72f49cd939a32f2568cd750faa360a4e7cd590fa635924e6c7d5199d251e4a38e430fa238ea4a3c7d50fa6399a45dc7d51bd9152e2a58ddc914338dc3e98e5e908b21144508d6704ca3692450c259049a3602422cd6d1bd2094c6c8454b8fa637d2201c403100a200c5b5440396ee20245b643e381f6031a150c8c7247d043e07d805300f50226044834d05420be4087839d8c56186c9f0410f821e02241a0c34d0929043e0878089069a0a8417c821f044e18a4315933f08e60b144e7839d1b7602c41f18f1306821a1c38b889f1c7e483419483251a5647346ce43e38c56186c07c80fd020e35646958cbd00b6429c0e0439d81120d3415082f9043e0e7431586290c3606fc0e0848d07160dfc3f08df91c161f4c3d68b76873b0b140878089069a18a4315933f05420be410f89cf08e622842008d4d058a022423986290c564cfc087834d05420be410f89cf1142))))) (q (q (q (ReplayFast.packedGroup 6 0x353c6ac82db1a8d24be100892e958f177c2f18a0d847601aa505d1d90435271e02f80a0880b10146a74135826a4eea4c5d2251e260f9c9d2498985c237824bfc31d0841253e4648ceb19f20b6c66f48c9929e35b41708d74885b2324216494f85ba0b9c6ee48c98c56186c0e084730c52186c1c488c8885b10b4689468f90662242216c473085a18a430d93810d1e0e0c464468f88e618ac314868e91931f844c5468f8d1e0c1421048a1834e4972422c6c9052a207e023822a8e670a2472d46c58c5218ac18f84208d1f178433485e30cd64f2a342c90b1249152e43d883500f515164298830885b10b471584831c2110b623c847d1c1d0fa6384839d8d361d321b7c3870fc1060616590e681bf0a6c1ae4087a7ca021c1a6834f27e1021e315861b03022ca40434089997a098c6ba4087810e06041f286290c564cfc8f880891a6637842a583e88113037c044824b073a0c045bd813502871b9c35d413d85760ae412393df049104d609a8ccb04c6360209ac2651b09037e043818107ca18a4315933f085a037c09a8d4f0c52186c2468de10fc20fa209ac42d0a96037e21681810c56186c34280df27c24cb206fc0890496021c0c083e501be1a1421686290c564cfc33486650c3617443f083e9026a12346bc8e4b070a2e2c6a185451c8a16bc63d8c82826b021c0c083e5011210141c2921681bf04f421680df026a186c3148181010e1f8424683e50c564cfc04484051ab2353434783790802354209ec089049610b40c0808701be123409e83e500be092419181350d0a4cb41c282090c56189c2f1822706f2050c05f8246827b02246a482591ac104d630d862903021f8404485df0bc2082c15d8317063e2114378822906f20bd43bd8947027a1aaa06fc685085a021c0c083f107ca0224125862b0bc60dbc12c86c5026a35e406f8d9e8d8b021c0c083f107ca0224125862b0bc635d46ce80df840e089c1bc838500be050c12480df0572091a35bc05f07731bac1244135811210b4342836f04b2021c0c083e508e6092c16286b704160ae41ce884519be017c18c82491a2e1a7c07e8347113e2274303883b026a0dec1dc803923e904d66c383931ade01143b883f9005a04d41b5439d873a060235bc08703020fc41f28089049618ac2f182f9040e089c1bc83850286037c671881f1b19037e02f824901421bac12380df06610dbe043818107ca18a4315933f1b0238dc72386b705ea0dba342c42d010e06041f286290c564cfc044861b04ca1a14362848d1c8e1f8445083e88d8b083c20246b78c52186c56a87e507d11a16044808703020f9410782650d0a093421686290c564cfc1258e5b080a36b4314861b091a367c3f087d307d11a161258b331cb638da216d23d030110161258d47049a09946a48e5b1ac10ee61258d39049a099469d8e5b1a890dbe6e4881f1a110a86333866509fe046c2cc4181810e02241258181225a398c37382a100be4c4412442a185420dbc6b6826719610dbe136826119490a866ec8d7104c632e20c0c08708e6022412582c5044e0dbc1dc818105ea0a842028db719e602c42168da51682017c12486eb1c161c5c15891f311360d1c07e8d270646207c9df442d9b6e02c4239922b1c461c5c15891f311360d1c07c80fd020e042c6938cb91c2e016c27f80a4880b4e0404482a104aa09b4137818105ea0dbc1dc808706fe1a141e893150c5218ac043933f0112092c3348665085a101420093548d0b0dfc04482a104aa09b4137818105ea0dbc1dc86290c56021c99f824b0cd219ac3428bb915ce2fac223842d08021012342c37f01120a8412a826d04de060417a836f077218a43158087267e19a433583cf0d0a10d41cc8af1092632d40c88ac68d0b02241e786290c56021c99f824b085a10142008d0d153d10166fe8cb51c0610146ca442d9b7e32b46c68dc9080b0c8c98142a183020bd4044836f0772021c23982c51b6233ac058938106fe0e2c6ea8df508020ab4150889283030604315838b26110606044836f0452081c043861b0ba206042028965085a1254342831705f91a161258da50d0a366412b854519711a16125826d04aa32a42a2c4f90e1910b62e8861b12ca127c2f086290ef62e2c2d487e501120ee43158087267e11cc1628dd91bea37b46ea87d70d6e1dc41f487871bc2252c3429211119210b42008db105760ae418b86ab02aa364436b8051073608da0c0c089010e08a41b78495086a18a430d87e5077218ac99f897f129e1b146b280890c5218ac043933f0c361f942a281810d1f19a43328c15183d060670f808709361b5c314861b0fca19a464b86650cd606045858809162906063ce87b91c4e1adc04482c502d24b4c435887110c222d44b583a507524e4c3f8835f0ee2095c389839119721ccc0a28191126206044c4868e8a8b199c32d86690cca19ac1e88c1f19322c546468c7519064b4c3dc879d034e05a431d85ef0b3a15124bfc4350cce196c33486650cd632746ec8df51bda1f5c3d68d65183e326458a8c8d18ea320c96987b90f3a069c0b4863b0bde1516434886b120620842a29076929f092c3838da51c862d02362c6c50fae387c137825515aa1b9c6d446c59c4e333c13786e715a90fa6334866b07d22eec611844915e50fa6334866b07d22fb42218b1887d3111c2228ae88773) (ReplayFast.packedGroup 6 0x18242c785030a0a02743834b018b1a14e2571c7cd0c712b6624f84a30a7d2b56333861a937b0a3411549338c6e1f8a45dceb7117624cc82682631d8526ee4de89ba95a30d34988440780e6101a4e6c637198d269e1678e709313083c4d282e91335104e2098638928f1ec482e47238cd2168c25087a50e45186e32c84a30b46186a47ec567260d22ee75b8edd20da094485748a7851e23f23bdc459092d1c8e0b785ea8d8b4ce40e4462b8cb2186a313c2f30e99186e3e085e3835e18e22dcc45d000910b62c381f30cf5101632385bc880716e426143ab88ca4af2150c6e10e461aaa09ac64d12b1022604485490542126c0438627085a4c9a044c0890a920a8404383ef164204d42468ad4826b186c31480890a920fbc1508087164204d43f0837d0c56178c20e83aa826b19a43328403134e2de44078b6e81130a844a78087054202242a48e6307ca2e0c21684048113092c15086c5026a1b9c9d682a10d8a092c09a86e70c4e021c3bd86bb01111dee3348665175e2eac4048ba08113022456889cd04c622ea044c0891bb91b162a486c507ca189c150842d010e101699384048d8b1524150912d26221cca313c2a1129d1526150842d010e2e242a4894e8bc735e471582db1bc11526315861b27c24e044a388a7044a021c2168b8905424fac1bf838b0bc6189c10389890c5218ac20e86c5093e17843bd85490e421aac390849f040e177c2f08317063a1bc44228703025e2b1e29891f68bc7021c2168b890c5618a42f085e308422b1c1df8f1315b12b1e2f086690bc619ac23889cf84720f02313c38b06fe229c1128207010e10b45c482a10c4e26264c482c30e4215224c4c5e10c521dec33485e30cd6009c2a487210d5608f41e084711e2638ac4c48cfc8c4f0e2c2a482bd0c4d1526314861b0fca1522313c37f0c5218ac20e8947114e1c8418e861b27d6088c1128207085a021c3138153139e14e43a649cf8cd219940928ac71a4200b24a3c087085a2e241508d4f1ab20b8466d48a7810e251c11586cf114d251e0259380914f186c31487e30da615264a38d8287ff2d3c5a4878116a10a861ff82a106aa273a150c2a106220c140438ae3091e2c043338d150a92229a580c2a115c6123c18280870cd6152456d4ae3810e0a84182842d17124fc42a44a3d89f214e2150c2a107fe273e21686651872262e4048c308ba30b548d742a18542021c33583511316273c7088bff0ba2367c1818ad915b5262e1a883550542021c4c58ad9060e0c0c6968d9f147a199c51480d716bd2b667158dbf05aa33f24c5c351010e2c844c58a3d8ba238444e7c4911ab5262e1aa86672792229e5ca865b81ae28ca1ffc3ff06aa0a84043865b091e0c4463d8d148cb7196c1a883550cce19a43358dbf1c5633f416a8b2115ba28d45cb80d71ab64f2424885d11c21196e1a883550cce19a43358305060e0c0c6968d9f1ab6124470885d1145e2d8c06b8ad88ba30974127825b1c8e35e44228cbe87ff10b41ff4549966635321fec3810fc10a8621682a107fa0ffe3348c3c87fb0a84216866b15ee0a8421a842d0cca111c1fe88a716f50ff62248bc28543262c21a8b0d139e0a841fe8b351682111c2248bb687fb0c3c18187ef1b9d0a864e78b0d06aa262c04386670cb619a433585d105420c3c18683031b76326c6e78d1d18662bd45808add07fa0ffc21385490a8e2c642df8b050c76240c489930a85430d5421a8669166a2fec5718a3d0ae22e2c2488c0906a219a41838dc51b6e36341cf8b2f04b6097465682a11b9128f6521844314792e2e8e383071a992b8e333866915c6302a4e7c6690cd62e2c5898bf7171618ac3148435083e0c0c183841d114e0d54334861b181212441be91c71dd6273c5354c098cd22f9c6198d19073e349a5fbcc23171718ac3148435083e0c1c18488a7161a0d545a084490cce1fbc69a8bd301ae28e25a0c66b165320245874b0d86aa262c21a862b0c5219943358b29114e107c1838303161a2c1c332844917b52c3633386690cca19ac5868a5f18da2f8406b8d19073e349c2488d1496530d5421a86670cd219943358b29161a297c9ab8c6d17c2035c59a830d06063472594c6650cd62c1c33284471821262e3158629086a0aa420f898b07f619a460e898b010e18ac31484350552107c594835507f62e2c5c28bf71682290433380d718112fde2248435061a2cd45db4b8b8cd62bba4c5cb2917162fdc6958b2906aa383c4c58c7b97f630ce3348c2301ae2992611c6670cd231ca5fdc6690cd62c4a4c5cb290c5618a421a82a9083e262c5fd830f0fde38fa5ffc66b15a52fee21a80870cd62cd46ce839f17f64ecc5914bf7965218ac31484350552107c4c58087061a2cd46ce8bf71c1e0e7c5958bfb84b6093c12e8cbd1aea211471b4bf796522e2e2488d58965318ac31484350552107c21680870bc2178c5c48f1316520f0c1e28379171635d41688cf897170b3c16a8cde96f72fdc4048bfa9653021c2168b890c5618a421a82a9083e0c3c1868b4117f20fec71f8b290fde199c334866b15f230b406b8a4c9653199c3348b7b165230b25bdc66b088e2bda5a0cd2b05aa33524c5c4350bc2178c125835113163c4a599ccdb05aa3562594c5471ab204a47194af3990e2bc6649880519292ba6106820b08411cb639686aa95ab)) (q (ReplayFast.packedGroup 6 0x1964663877d0b6216d425281452137384429c491383e2244c84d4db7998a18dc6db509b902a2a864048c3c922707c440a880f172e30ea2b9c63d0bf215cc32789111226472437f8f0b154222845fa4f079e0e426c12890d0a43b1b943835219869e2e2290bcbc325a62fe28f8c6cd243147b60d78ae8a323326c8f642d385a640323eec7391c4646443ee51ed8b1a2e2c31a90cca3cf14fc201c04d080508fe11f806a89ab135403551d9919a22228e5c4392691247e48f893ea38f219c45051b982d210f40e651b1825604cc06985650a9d2bae2208aeaa35f1cdc2ea920aa347095c9e74d9d82f2367269ccd1d1a71467e106820b08314676264856709c546060328248a2cb1b343658964a27f1b343a5512d87620e2425951098d361d2a875c1592169439e31a81be8d4b1a943a54f0d82ca23cc0e3440fa4ce103a607c4d32361300e6018c0f180d025690e864d1e1a16345c58603026618d404a90cda5ba14e22d6c58d0b593e1e8e581129c5f38bc0e54d3788ca3e1a0c5c18b1a6e28a26fec4a71bfa15362b3854ca14f311437a8b58a0ef0f649a94fb78c1619da25cc4b90c8d36763d28d9c9f0f0adc9c54f13887a2eda733c4491ccd37f66fe8eec9e17129c776c5f30c8216c2705ce0b24691cae39586389dc71b3425e4edd8cb24e52761c78f0f161aaa722d20d1079038e26480e29c4f18247134d45a3ee3914260472b8f8e351420f851d8e561472760d15d0a4e3e6275bc5db0ff1398e32681f3271d397e30191809cb7182426585830a09392e10f83f48edf12843b74e478aea0452722c6cd05f538fe3e0841f233e0afc3a64831907620c2607c4a7181d38ee0f981b89c5f472c0884cef869633ba68cc34b1a31171e33185c69a6b1e943fc45c78a22035c2b58d35038e171c715c90310d1389e2c186749c471b0c3824e1f8a22021270dc92f00aa087270bc83500fd346611c8d189c2b057c7054e118c6a0702707c78f0f1622ca705c79323d5380e2c2919a9bfb23c447d4213842609226fcc6970d3e1c1a6c8c6911b212b8e35386a309462b8a6fac6970d3e1c126f8c2f30e9d37b61f7835b1bb137a602792da9bcb454494e8eec920f20844834de1a0be12f26ecc1f50935375639c93ac88c706bc32c87c1248612342318eea9b9f06b49654dc98d96189a6e2c145232936fe27f870c935726ac1c747cd8d261a543e64db78ca607026d6c6990d4a1d326d4c69526c5305e39082c2976b2ed4223844317c12ed660b84491769369610f82f89b4717542eb83c09a9b114c6a686789b3f087c7db4d9d84860f126ccc1af0f8e107a6cac7210e91364634d8748899f133c04885089b1b016c0504d878d261a843ca4d8595860f6c5ba4d799b0235e26a0c653070e35026c1c7a50ffd360634a86a10e91333e2138a9a81cf198c66740e181c2039a6a0d1ed1a8135e636587949ae321ac4308c089adf134c2b14d6da66e30226b3c7bb0fc53596074855e8a571cbc2954d63816e0cca6b0c0f30059170632985c09ab7114c8cc4d5983e206e20b9c1ab02e53546229849699df087c6774a439486035c6054d4f894a1bcc98c4d4d8baa4af26a4c1ed02b2479a48dc05f0149213e48d8577109d351e2af85630996166a6a2c6690f8e46e420f4d43945201d45aa4d41a3ee170269fc207071934ee2b98a4e9a73469496544b78c0a12da5decd1d097d2bae21e843917792b7e56f8aeb15e921de304858310ed34b6692864d0cca34b269bc18b067a2c8269ac51101ae071c95c854e9a6706bc3e093e69a5f19343dd87e3198e1cf43a1878b246a22cc3fc4d2d88ca4ad42ed92bc88c306bc230919e875f10e40b288a103460eba5cbc46b249128d656e8b9701ae28d2693c6030b7d349623287c71a4306bc8ce4d1d82ba06e268cc3e7043e0a7a68bcd17221244fc20091589a2f345c87f83f921d5345e20483fb2271345625085a30bd5344e01185a726c1343635d86c307393426187830b100134067c385af1e4933f60b6806a941b133c5064cf38da61f72671c20d04120f0266fd11f225216bc7f74cdb899e01aa575c43915d5335e28585050d8e486266acd271a4a17aa042c59d0c82240a041c08300020212667c1a725cd0e561ca838d0eea0dda665c0ef234532fe3dd846f0ff506f60af81bc8b6719042d94aeb886e10ec5754cb984b24332604c601264920b62f8882c81c717c40714aed8c023022313c7210c4d091e104824681bf049c06f443f887e2bb265ac045214d32c631d92d690cb1ad443242c7858e4d6a656d34f269932a630092a0885b193421644038da2100a652c6e10d75327632493b0843319649c741d982ee07620ffc1ff0431326e3268c22880b180c202413583de04d263dc60b275d07a60f48ee2911b078c4464c6d86ea3a2228dc5610abe134c28d4c3383f225822acc63901721562611c1f3236d256e288895a98131e6c1e987b28b7b127c329815f0b79276e4ed8813101e27624edc9db102a28225ffd14b1f16149c8a24bfb83e20d5424d4bf7901228125d7c1f122f12e2e32b81be97070d641804b7b966628025bcc19509352dbe32c8b639e1606fa5a0d16522ee149c7d04b3588ba1262599c9e30e6226c2597c1af08a64bc229bc49f094614da323c6030c8e2592586c4a30942161c074855c960b127c250869f0d2e) (q (ReplayFast.packedGroup 6 0x1ee40d382750cc605942fd92cd10d221ac8e4887110c224444b5861718fa167431d930b120617dc2b285710a1e314463783a709961d543f8879d17c60dcc9a58775092a2dc41e389188c2f09d430b872518a1185e966886b10c217ec0b28075030605146db45c384ea2bc22a7c57901ae153a2a8d277198d12ce15e827518310af613a82bd03d629840d785c30f822ba432b82750c2e19a430d8ee50fc61cec91a87f90eaa154463786690965185e15e81ed04ea468461c45c592fe10722e1c275057a07b46498813187115463fd843501ae15c42a885c50b864aec30b932a8a9f13242a751e78ed2158a64ccc3f101a3262665c46525c513462688cca9fa30b947a44f1f9e3e041c7e84d61945601d45ab42bd857a11cc0d7865704ea15248f387c715d2358440987c708ca49147728c92a3cf0af413a91a1901a325215ec2bd03e209d461c519fa33e4fec621519f900a30ea2e4cc41100a30fa15ec1af0cae19b40e281fd057a1f1c229933b083e172424a891586f64e5215ec275057a2afa489cac1100a2b0a15ec1c50cda07f413a82bc86e7468418a83a6857b0af43e08af0857b2984227919f035e195c20e841f06e60db415e89150382244c0ae837b07060dfc24a8eeb01120c1c1848c831ac219bc016857118de35be2898d6e922b17ec0b2844f111e245443091e6990718fc31d8c82a3cf29845f18b7123a301cc1e78188839b23b48e480d7039a072c2e59286a34f05940e650d18bce0f0a858c15d03811c8e367821f0e99183630687229c1717542de8e0a9c7f145c05f4d858e8e0bfa6b0c5a32635044619e81109a7f06441534cfd81f63e6a4ffc53f0a76144c2cc4917841a34fa46dc08f234d160607485811117144c2af48578e8e1f923b2c85711b5193e19e8b7e8bf315c45e9423b847633f21dec667077903be0778d608b930c243fe455381ae154a2bec95d078505ce0a981728aa74b442e58552874f144c2be92de84eb205440489ff0cb209d44eb89d5187a1eec1d38f010fc61b2c2b9c465248912ce289876523a10e9e4ff8809102a09d461e87bb0ae629242fc8bf9034e0e9c613863d0aee42c43278c2b1222472490b87a509650e9e2b9881504ea29244048c3d13fe17246158571074d17263dd89d513ae19643f18ee50e7648d4259c76b0ff10e9e3dd89d513ae19642fc80d70aa21e7c3d1918f0fc509d64ff857310120e9c48b8a6504ea1f040d78f01096615942bb857918c6315428985c923424b7c5d483210842107c1c0848f20a112ce32c87c10fc63c0436581af0966113c71f44b38efa06bc3e086670cb2144c31c85a1190232c40a28edc84eb20240f68917158605942b98a65074e30740d382750aca15dc2bc8c6318aa144c8d084cb25be034c0e3886b10c230245ba83ef26960c5424a42759012245c60e81ed158605942b98a6513fe12cc5f3827518c618f497a877516e909d648b880913fe07b4561857314ca30742598be7034e05941d385f90b922ea43ba8b751b0a01cc604833b1e1a218c069888b109a468408a8c5501521c3437a8ef705ce09d23bac45507d64bda2e4c5130cb21d1c3f187890a7a15f486844b3834e0594404844325a61b144358c8110c21c94654807518a90e9e4ff81ed0cb215cc40485f9122e28145018ac314ca31cc0b2857101ae12cc0d28613034e193c97a8c1d122224545ba87c11e02472445888ed10c21f8c0e692bf12ae4b443658435098e172462a8755083a107c3ba87210e061aac961835f02ca2f9c1c083d319520e9c036822d06a20a8a259c0d70ae205942fc90b1038e318c8e4854f122213249858c5519021e44259454f90da47244788911273a153a868c6370c66479c0e049178b7227fa2a8c7f90ff61d5421a90d10396184c30b864f122e1542858c5710c7a193c48891c911da48aa4ffc5731012205440785f91876298c64b81ed158205944ff8c1b1ab61d5491f876b18e127fe4078815187607b45608809192e15cc53185f9034e42c46389203239224444ff8c610c7a4b624ffc80f1012325c40a8c3b03da2b042b98a63034e42c4638920310d621840b285f92542499c96a8c5318fe01d44ff5203a5a622845f28435257127fe50089ff181232a40c4818316e62f941e381450f4a11643ff920325de1e4c97552d5834e0594362843508862f9495cc76b1b05499e289857d24cd4a86407857314c6205461d81ed1582069c8588c710a26202464b85650af2314c933c76b25bd42c60b2880f0bf215c406b81c710da472447889112616193c63f86110c7a42c463083b118a5474635587c923a148fe2b880d7247e434448881c70c26193a91fc0d7239223b40e6939725a148f63d284590ffd48ae28880d725a948963798aec8763057c1d850d190da47244788911273d15ce40a880f03e215cc61d4aa18ca6244e0af93948ae7244c0f881eb101220542b98aa3187a309c3dd8aa1198a30ba550c81517860f4c0b2863b15423c0476e877d1a9f05144124aa18c76202440a8c3d0f762f0c2fc921717f221a40d384430dfe1b142b290d08ae746fc55087bb0c7a244c0f881eb102a30bc5518bc302ca0f4c663877d104a051476e881517861e6c55183d302ca30bc2fc921717f221a443581a708861bfc48e88610ae61b1477687b3031230942b28d4e954320540f88aa0a1a3) (ReplayFast.packedGroup 6 0x2f945f180dd178626fc4e0880b17ce1eec95087f8979f2f9c06e8bc310162f8a5e5c15f23d52cae2538731207513b60b283d511e5058e06e8bc310222f8a06ec16317ca03745ed880f17c5058e5f180dd26962f6a06ec4ed147207c432691b717c62f2c06e8be526ca320c5e78de117ae37b42538b2b0e1a1bd481c40dd89da28e40f8864d236e2f2c5f180dd15ca058c5f38d4d01da2edc5eb9365085a16743218781179e2f4c785851101ce23da276c0dd15ca43ac54b84ed25b62f9c9ab886b10c24d529abd2cd089e2eda9aad0eb152e4d545ed864d03ea4b1c5e58be301ba2b940b28c0923de2cac1e3835109354d5696d8be710122f8a96dc45d09d93f4619b92da89db2f8c7e88be5000a2f9c32c90eb152e03e44048bdb0cca13b27e8d0eb152e03e40b18be70cd22f8c7e8864d09db07d433d8679258e125c2e785d50bae2f2c1f78075165613b405481bd8dea3a7a0b1c80317c503b60fa896081bb079422d918303b64bd45ed90eb152e06f424b8bd7078e0fbc31d8b2b1a3a058c4df89c101ba4a4c51c80ed0bf2101a9a6c5d725cd4d2e40485b917cd4d2640a8bc2896b18d4311858b09694d1e32b90e70a7d4cfe32c8a0ca43b1b2490e5339841a08241dd49578d66255a0dac1b50f8e119c20f52af8dba1c5c957493da42247cc8e6868712794cde2ef85d30bce1764372829b09e21c228fcc2990e11412e8fc904b04be3c1a8fcc20f04d63c1a885d1f904653b4e88584dd1da539f601b8e7c952329a44028a5a8927414417c8b88889b30e44078c3a86db0db42268a9108320c0c24948b9a3a61c8445c82c283b306a40ec532d8c2a073a995ca01264b20444fe51e3867a25ea0c5c18b17122d3419d8a489d273cc407d8e929e2710e478940cfa3c6033a884c69122114c6e6c3929aa63301d41d7531588fe40b2163d31526ba0b1c86b5315a0ce423c166905691e701cc2fa88f311414c4612d8e96a60f1ec4983530b84ce096c8235309a186093c8454dd58f763752983c7ad22e5153e253854e8ab306540228297023236320ebc7bb0cb206a433581e70e6e173c2ea85d70ff215640eb4d3983c6223469c53038e622e6297ac64d27414bc6227888ea5d70d3497551ab83ca46ac9d052ef88b6079424952eb83ea126292fc8e30c961f043f186cb2416497c8cc52e78c9a079c33c52e383ce1cda0c2c16707a60612499c65912654b7691a8f08a5b70f1c24d52d98686227c90693c2a5af113c1615247a48e24f2396c5a30b4a18b4317872ca5ab148426d84ac8cfb182c33e51a1858a1d32807c5470af513b6276870c92a71dc409b895293ef27d481683f9081240324c5c98b234127d61fc8401201d276e38a82b293a7276c4e989f7102227d21abc35704352af617a884494d72af455d88031571297652e8809101e29aa52eca5f100629724d2c01b002602823bbc3b7053a26943bb83f4934b065c0ca81b8933726944cd82ed05ae3d023bbc29d076e1b8c22e877727454b4688f9089049a43020cdc19b0a0202a295fc4fb0e194af6059882301b6212444a52b980260ae411552b78d6a086a95ac24f04354abe119800705614a8670788e2a50f0f2c9a351ef8bfe47ba8c8c63d0aee19ba2d6c5ad2321499e22f80049d3706a40ef45a98a3e16a42538bbd1d3525660fc895890534abc2d9478783d645e20a5c1370b5e1dc40a588290f0d052609b8148a47f133428445198a32158a8d0cc392342321a4c5d23f131630f291fc80b102a322a915d20316d1485e6c886baa4072dc44078b72a27f203c5884b17962e201458a506fa56e020a7e8c80f17b53d4e5b88e0b96d220245ba4db788ce06d495e91990bd20c840ef4d638d120da241bc8370959326640788031915320e0f9896098eb014c01880fb00fd315e359892f095a235c4404c49832e0282574c1071d2d0b7e16f8ae88e571f1c334872a985b358c16141bd83ca06a432981bc981709549d447298e520b0a259c57109652fce1f28496963f193433a4af1815e032a575c05f04f6029a4e2d0652102096482241db8352076a16fc2df138a0b6c16e8f9c938b0b7c7c282e713890b7e17482eb05be3dea574cae915d63d0c17689c495d70b8c7e84ae9a0de3d4c170908e95bf19649674a0da4ee1f8a503c7a5100125fe32681f50cf125ae0f3918292af137425641cb834e10e40e544cb84ea132c0f68c3890af195c42b49198f4a1dac23587fe922324442238439185924465f984411815154e47691c90aa517262e488131931071e33681c501f205f40fe84cb0b72071a481c091141920ae5758ade8b6717c42d9413d841204f2273c5ff09cd18fe32c92b48c2b15bc30a461785262c7a2fbc56f12ad153e2f8882a896715e462343b1a27e14e20e3c4cb038e499c0e384b304ea153c1d8857118dd0ec68e489110cde0ec4641454f834e059407c81c50bed071e25985fb02ca132c0e2866d01f207f413a854f1206071c43591c910c22444337863f1906281c62b80750306051422e876b0ffa1ffc3e28e0a838f144c0d381651142071c21a80d30c2d153e0d3816501f207142a785f7a38a071a2a7d1c91222153c6248c750c7e17da2a7d1c9122217ec2b8854f0cde18fc62b49038af2314230bc76b0b8711b43ff44cb899609d464a44cb84ea2afc0e2866d01f207f42e184b3088e)))) (q (q (ReplayFast.packedGroup 6 0xdb204dc4ab01362e94467880b171206845c6409b8136493c25589b901362ea45d2880b1712200c4ac85fd095604d4326867b1512258426b836114662e645d38b9500ea37642bf8de11722129c2d4861501520a6c3d890388bfb12ac09a865b0bfa2a2232dc4ab0c9a15942b7865b0cf517f62fe865b0eca2e2451989598956193433d8961026a135c9b28b991bda3ae45cd48cf81362ea23b2c09b249d196e5d2809b095607d40f99253171117f65d2809b095613943b281e703ea196a272c0750bfa059427287b103ed1d9656d84ab0c9a19e42eb809b12d6116c9278b888ea746740368ae48cb72e244058adc8bef035c54b41638bfe46a204dc09b1712058c4d941f781ae15bc2648165254e47ba0cec16525a6068c8f7409b974a07dc25581e915b6026c519865b171a0674544816523de21748e488ed0bee2e5498285d512fd196e25581a18c1225fa0cecb8d095607dc1b081f912b230cc3248b991722129c30a409b89560d840fd936526ce25845c88b8d1732129c32d8a890c162564310819d0e1a1ce41ad809b034242a48dd419d86c212ac0fd936526ce25840ce89590c42182c0fb91511d720d6c04d81a121520a9a0cec753253a067232dc4ab03f64d9c5c6896117324d945c884a703ee0d8432d8b210e1a3ae403c8de48cb712ac0fd83611755185681292e5097a1b1c3b241f7895607d430a84ab0cb6182c54581f706c2233c5c083cf06a22c82467c5d70baa11644678d828cb725fc255461586c218543bd80dc8c2b12ac1e98135151107de25581f506c2126a0b1c1f70f7612ac3258163128a07cc2ea936524663c220b1c4ab03662e94255813502c618544d689b1151228cc56d8075075e2e14232925e8c2b12ac32584ab171a389c5ca41638956185456d865b171a465c5198b910a2212ac09a8a8902ca26c44d687bb0cca15ac95d85db0f4a18fc8df81631731185630a8a3301ae2b6a30aca330bfa2e5c06e8adb0f3646e40b486149d3f13fc2cd4bad83e2126a453c8a7071d12ae2559322907f1ef441f8da891df115424b44aba62612ac0fb44e189c223ba4abc03712ad07de2dc8b88834307dc0d04bab86b6126a5d1d0bb04ca42aa5d0d30b1d7928c62c5853c936b069c9a94753809a12fa36fc16723a10d861b086df06c24c845d38361174a203c5ce43618ea60d844da8473026a0fd24dac9b506c22c845c481350c9a25fc963867b257e3ae45d0936501522a245188e9e974325845cc864d258e2e3475c867b026a2e6e5908a89172201e45cd4b9f871206e25cdc565105a2a360a281b8936f129c78149b5936a26dc4dcc1f5171126de4da875306c211cc0f783f4936b26e45cd89b7136a1b7c543c48d000926de4db8b8903da2a2c4078a86936b2a344da8b9e93731d4c1b089b917120fd40f78ba2973f07b45c44b9b82fa0d843a983f5137311cc993475387ca2e244dc846b249d061e3a98186972715949444b8780e6069c78649b99366492492749b3a55a2e9a1b0d2db07de2e2492789b30c960d8490587bb0f461ff43f1871b135a26c47618cc6936f204c4088b9e936b2e8440a8baa86c30d844d9c3ef0dbf2e24255cba5102a2e721b0c3ef06c22e945c4880b1dc506ce32581e703650d8696d83e707de192c0e2836125c60fbc3dd8465198a2e641f383f3171226c44d6816391c61e2c3be87bb0c961f8c9508f091512058c5c285d50bca1e8c47c83af128a463c434886b00da28cc5c886ff123a01d47768aed25662e321b0c663038a4b6c1f383f307de2e24325843504960f1c4da89b7137226cc5458b8126864ca45d687bb08ca2e1c47c886910d61bfc43088b5198a2e6c2ce85f50312331c3f192a10efa1e3c78492350f2e1c4439d83a5075220845c9836100aa1b7c32082330b6222042558908a6530f9c0e283ef0c961fa4971c4711dfe0e249ca4ee395b611bc5d448fd89ae3b8c47e52db974e0fbc5c492ad90222e9292dc05309ba01fc9b786fca3f313cc8fc51ad8c721eec8d6510b8db6097402b910aa40f05fc0198080a3d70e6c42c51c384be1b6c26e86b924b624ba8d8c72f179d053e25880410b5e053a815ca0b0465409e02e818f0141404e14191c2979f2f3c79a8f2f05ae3cf27fdcffb20060b5c7ff501186263c22169d01105d20b4a808d013059e40d2789c1350b353c2e36d910a937b011c4de4d8f8df2249c43a92b697cb2f947fd82e720192f9616a82d11ffd2f8e1c281b897a7404416a9032979f2f3c80982d520692f3e17682d920191d963b2902b0f6240f23b2c7ad0f56409a350c6a10ea1053e3b2814e978716bc02089528cfb07bc33e4bb78c12160c99492de96ff10e41e6886f25a52b96264851123612a5e0b4879d08924cb251ccdd71ba60e6c6c749c19bb61f5c6f94737887a110c5fc47198f7a4ab22e1d36d0b85193e32886388bc30b9477c40dd97c603745e18163026a47aa0b1cbcf17a617540b18be50bc22b949718f0a8bc303745e18a970e6e28e45e98bcf17c60f643cf87a302c62f943dd85e10bb619644df89c1198e1f8c761918b17ce2dfc3278bb71e26108c244c4890e3223e25f3c659035e481c56f4737979e2f4c2ea816317ca2f9c5ed81f30e6d47ae40a8bdaa36f01d48f78487022540ee3dd8cc497a72f4c785cbdb17cf2f8c06e934897af19640d94bd382c6) (ReplayFast.packedGroup 6 0xddc6dc83f710f2231c215454b8af608bc1cd8db30b4a0e5c2d383771b720fdc43c88c70a9610ae6d7848105b610aa2a5c24f0af6152c6e080431a360d5c6e68313078508be2bd887324220f0c1278859045e1b7402b8dcd0652346a2a5c87d121e21ec41a88410786093c10785a119ca00ec2a58db905ce2fec655805517ee01fc26b84bf0a3e03425fdc5a120f2371c36d8bfb0cfe135c37c467f8c5a168430e867e97f7168427a84bf0a620bfc04d4bf781f62fda2a5c3c3049e01240268cab1a7a01540bf854b021e2fde0838d1b062236ba33fd0cd097d15ee127857a8787093c1e1888110ea15ee672914105ce36e21e1cdbd073e093c2d083c3171e21cc2bd927b046a371c33f92b5008600d46e09079195515ee12785a10002015495a92b719561b046e390791b810f0e6dc8dbd073e176c1e385dd045a0f0c12786310c5e16942d3841f06ee36cc42c83f90d120d9a2a5c251006a05fc2a592b4883712b420d857a97a7151c5e1d3c3110e212406d4bab85923e725d4cba917563d8416b8f7a97570bb416c90d697533e1486f82d5224916c61c585b0974f149c7264b998a4a39425c2c579188917262e48b8510122e625d2d18b259d2e8e2f8924a973732544acc80719250ede1da83b712b127465c28c4113a230fa5ccc80318692e5632b90cc971b20446284b8790222c3a5c2c5c9101a202c4038c8c927330942ba8a48882b1c5c9e789390561104e20a841296f73e7c84882eb22e92d8e6808f7e961b137425745738f8e15ca582c03718ad26e602189b8821f00c4087499f8592267a0c2c601030908ee35e8bc2811b023411d45ad8d724b52242c4852629009e32485ac804b009c0124b0185ea48da575c71b135d2b8e0f88d1c95b701b473e419b853a066a54bc04715d528ce2358d9c93f32c34015451d817a147229bc537005516b60f985ac812b07cc04a49f58c824a5a012c02525e527b62208e6693d7057c6a049e785be0c0404d49dd88fe0d0a4e2c0b1019d26e6360928303fd268e84087ab210917f6840825f2089098613085fd138a095412e906c84c3268c5d1826104d242ba4d1d045208209bc82645fd849a094c2fe45698ad229524cfc71708020aba30dd1890bd2330a2ddc44f06aa1262015c99f13fa00ac30d85ba805727cc01581f5035e4b224cfc61b1465260e16590ec8c3700ac4fe861b13064c7454b89f29307186c4fe8bf713e5186e30d802b8056272a4bac80313b925ce2d78ff8805700ac4fe496b83f62582479c80313cd19ae0b288f282ef035c4dc402b805605dc2dd89f282ef00ac0bb845793e620242dc8a04805705dc0fa864d258e00ac22b866b0f6225ac1f789e10dea268a4b5c1c513d6127c00c802700422fec81280f701463ee474a80d709ba25ca335c1770b7a00ac0fa864d258e37d433581c513d6009c010903d173e2fec07b8fbf01ae25ea335c64d03ea1df45b1860c8cb718dc0df460d93de1e0450045bb901e280222bd0eb02ed076e1f7865a8057264c0bb91ab02ee00ac32c93a0805705dc22b83f700561a9c1bb81e5035219ac35185a30d2e2b8c32b87490b76076c24c834d060e2dec68b45bb88b605da202c45b2305072e1f7849a82ef2b6c4fe896b13ae27ac2dd897501f2260c0e284391016072c0bb860d13f1072e06b81cb10e2202c0d384390cbe127c2508609131e07bc50289870f4a18041d7816520ee01b40a28505080a15942c489ef13c6167432085110c321ed495d498f8c9a4b1a4bacadb12ea25aa2ddcadb13fa25ac4eb89eb130625d424f84a101ae072c435891d101603744f98a050f360f344088609026a28044c387bb0c020ebc663806d0efa16ec284498395b625ac4c989f513e525d64bd8b0513e505de4b581770c0a27b44eb898312ea27f41ec89eb004e00844c781fd01ee035c2768fb907ce267a0bbc9d7130625d44fe83d913d6009c010880b13f219a43d281771a2a263c0fe80f70872035c7dc83b51f792b9603692b095b727f454bc81513ad25ae4b58a8b93ae27f440a89f293630f2c8f7496b92d6275c4fe880b140925ae4f089d712d607cc4d891af26552a26326849f09461a8c34b8b010e9126c64eb896b03e6193434b89b114661eec455867b26ca17540938f09063e1f8c4aa8b6f232a0e2c17c4a33a656275a4d8c9d712d64cac0f988ab0baa3c241898329025525ae4d8846f269a25aa4d8c13513d6261c4c988f910d621b4430884d12f615bc4d845c182be17024fac60925cd26e630083db170d26ce202838b0c8d16f630185bc933740b44fa901e931311741a048e98b62026a2e3c45d092916c64c4899a81cf159c073452982ca171a073c6450b3a129c2f880e711d223dc29487d10b6126c60b280d7236d26b60d784708c37199430d42d385a63fea0bbc66b02ee34524acc62f0c5217aa3aec23906b91d6e5328b1301ae31ca343c75b0d0e1d722e4c9590b92323a4b2c439183925669098c43101e30da328c65112c9248e7c987b11f652406325867491e348244d748cf863a12523afc7170ebd22b65e98f3a830f17c40c385b28ea703f473645cd8cbe13242ce84a71202173447088f10ea51f761c3925904551d9610086dd12451c667558257208d0ef632a83bc8cb70d446ec46158f761f722fec24f223112ae3c5871886db129c456436187ca)) (q (ReplayFast.packedGroup 6 0x363210ac05f005a028408b80be832b05641fb407b807e35a40ca821f021e00fc6b4819505ee372c6dc8ce500f632ac318862f0c5a187410a8dd10fca1f5c21583f706fe36cc2108b3f07f236f45fb8a2d1a9604a46e1853d0a4a2d72215c03f1ad236d403d8cab04b609cc6c58dc7046b1b9c117c6c90e0d085601f8d6903bf18c430e8a7a832b00fc6b486310c3a29ec03d803f1ad216842ec85cf1ba20fdc0ca824b04ee0a2c1478d8b1b6a371c35887af03be37a4495850b0a6236e46e58ce505da026a0efcdc70db632ac02a803f1ad2370426e86fb124a484411a839b06fe36ca0cac03f1ad2012c6e88cab0bb2173c8ed8385045637046da86c91b8e14243d78273045d01ee1fb803f1ad201ec02d828d023232d46a5407b821e36d401f8d69051a18c4317861d07ee0e2c6e8807b137a211434886cf06fe371c6dc87e51b9636cc21087af0fae2ddc60f809b04ba108c1fc8d8b187e36f402f8455049101ee01f8d6907ee0e2c6e8810f008e081c318862f0c5a168c2d085a70c3a0bdc05f8db90fca372c01687d700be01ec6c58dcb19ca36d401f8d690c5a176c2ee861d1b8214fc293837f078236cc1cd8bd0821f00fc6b480cb870a0fda03dcde91256010e27a853c807f01ec6da86bf058a032c0218dc7007e34f40ca804506f636cc21582970ab2274468d8d8b04a6015c4328873242249ec1cb83a31b7a122c1fa403f9a96043c68d803f0086371c21581df1b16094c36d805726f608520efc0cb024618b42ec830f1b9a158c68d86310c5e176c2ee830b1a1236f40ef84798fde1d6a087c6bf041e352c17c807b1b6a032c0cb820f0d7e043c0218dc7058a0a5c05484d719ca0c541868dcd1b16094c7a6410f82320be2021c04308f234f2021c10f0196168483c8dc10d82010c03d8db5053a1afc16281950152135c27f89511b8621ec46e84ad0a46339223cc14507ef18c430e81c0821f352c10786bf0196048c17c40cb819615ec2ab8daf0d7e0d3408740cb8af60fdc6e18cab0a96346c08180530bb218b42ae85571b5e01ec6da80cb053211e401a8215144a289c43d856d1c2d15ee35f8557069e36ba2a5ccab0aae36bc1868d8b04a200d443a43f78aae36bc655803507ee0c346c5825110e90fde2ab8daf00f636d42a58cab1a36014c06585571b5e01ec6da829908f200d435f82c50c5a176430e83f7021e352c10a887b106a15ec6e086c709ae166c2cc85630dc233244ff46c7806a18c431685d90bba02044dc817d0a3e07f42cb81df0626158a2bdc62d0bb213cc36391f90b321b842b143f78aae0fdc6d7410f9956155c51a8dae8197155c6d78cab006a371c35a826b042a21ec43e8835121e032c4ee84df00ea370c672810f1a361b4436d857a93bb371c655803504d6085443e890f0d6a277410b8dcc93bb371c06580f9195600d4135821510f620d42ab8daf08f201ec6da86310bba277468d80530102352c0be849103fa0c4c0ef49dd8aae36bc6e38cab006a09ac43ac21510e6484452140cb995600d4135821510f620d442085571b5e11e435f82c513ba370c56e8dcd10ea135c6728af90a3e032c0578d1b02424cba57cc4d707ee166a56eccab006a155c6d786b504d6085443d883510fa243c4ee8dc30db21b424eec4df10eb01fc02980551a3615ee1868d8a8aaf32ac01a86bf058a098c10a8875113a155c6e1810d0689155e655803504c6085443a889d0aae346c080857a8aaf2c144ee84d708f2155c57c859893bb32ac56e810113ba346a582ccab006a098c10a887b106a0f0c68d8ce5020e01fc02a8d8b064e277665589dd1b9911e623c842a95f3047c6a54af5800e031a4eec03504c6085443a889d10e6484435f82c5234627746c583231b792b7601a8263042a21d444e857b8d7e0b141a244798d7e01ec6da857b069611e2368c62f0b4a168430e86f9001a135c26e8dd11b821b4497287950a621f8a2bdc61d0b9e124433c4479995615ec23c42158d7e0b1410a4a43862a0c346e693cf1b1511e651a8a2919ca18bc2ed8bf701f636f43fd8d1b062a37343f78b5308f236e223ac6e108e928d631785db04a2362c1868d09061e0c2c68d8dcd1b7a1fbc6dc8ce508f203ec526457b8c3a173c2bd49d18b46169c104805f005a18c431680a1023202fa2e4c5c913a124461288356918f1374582487986261fea35fcdb919ca0b9c04d457b8cf204a433a454b8922352a23ac5a50b461b0c97c407b80f610ae6d78db905b6083c17c809a87ef04a46a5407b80f6362c318862f0c5a17642ed85dd061e3424186830b1b9a158c68d8dbd03be107c1fb835508ea152c2158af48a971fbc521447587ee0d541a686310c5e01ec6c5830b0bba0c340ef8dbd1a361764316830f0ac6176c6848db90a96111c23a8a348a970fdc1a685dd00f6362c18686310616077c2ed862f1a1236e42158add08eb0b9c672442b80f6362c1878dcd06161fbc6de43f79b7201ec6c5830b1b7a11d4318862f083e177418681df1a361764316830f0ac637342ed8d0917f20fdc3f78af887ef24442238d4b0a8e035c6e1812914990f0e029810100fd08be26e8b5680f70f0c12785a10af621ec41a822f0d821afc35a8dc11ba2371c83c8ce5195600ec02a8bf700fe01ec26b817f080634f2117c3c30a960c442bd822f073636cc2d283970b4e) (q (ReplayFast.packedGroup 6 0x128c6654bf797ee4912772cc5d102631826dec4731b7a31da771c55d005539b601593869ccf39b47334ebb81f63e2a75cc2eb1e69020e37e936f01053ade8b3908b04a6430a6d2c5190b2934de2bf928c981f0d2c6d240f381e6303a682c64905fe14fc29e8589125531b636190128e8b1d146824ba598da335c69b8ba49d3b19543dd8ee50fc61f8439d8e0f25b931b63c58c6c969f2d3c5b84e7d8c9215fc9394e6d890e11f480c4e67a02a11fc811409981320a8a72fcf090e7a48d272ec2fd013539563598b209c9b4084243901691671dac01588b29c3f0d2c04d4e1b80b20372089c0750ade044a70bd22505450dbe151836f054d1e86126908a877f1e841df4e0ba60631fa08ac84d02291dee1f2877a9beb351c2cb4de58c6618d420e4dd18c3e373631987e09b97200c6404dc78c4218cc29c4dc3820e40526e0cc81101231f2665c563005511b6289876b08da332a39fc73f05770aec17e4db79b6e06d26decc7f102630ba6dcc64d03ce19ea272c56f09c936d61298eba9b670c0417c91651b2901a603481388fef070c0df47a98f521fdc16d82dd1f411fde82d91288f53424c83982e11ead1dce3fb87730f5136c68ee8a849b5f015436d93709b3b1ac43d58b209b17174c2ea86f09ad33c94739817f1ef1357e3e084209abb00dc92d4d57a23e3dfc16a90d89a973a741a44d439d9a44048d190a29a8339e47cf91a31eb9228e13e86e72301212642488a28ab71284251855b00550b36166809a9a7b34f46a08f7905c63e426a0c2ed05c2446a69ed1171f160b948a54d1b8e521f8a68acf951efa0b6c7a54ba38c822e8a684c6c106ad1b1e8ee86c699d7197c70f4baba1c62eac7d082cb22052eae17082c91ee92ea65d48ddd19d60b546d84ba9975236ec1708ce697530b2c1648cf8859b2ea41668d0905962eaa684c2cd21fe0b847b842cd85c60b941668f668c9f1684327417581d605d2385c6e50e15103e0d3840f25a534062ee85db077d27d628889f499cb0cdc08681011e3d336615b809a99af1d9c3d18cca959f01d456747c38f861dcc4004b99971618dc311937293ef28a42bb8b589337266c4fb8b9907f64022664cd431501330e5b48b73100a2dd2656cb711c16001491546918d221a6c9c448db87e20fbc054416d82da236a5a7c33f14c129e633f8a79169d32ae87a87ab21e12d3e1ea83c915312c9676188e5198d287e3238a1f1cbd29f635c803d095919fe33f8a7d14f22a0a33fc67f164a0f4c5a7467f879629e459641bb8d9e0bdc4de8531037504662f5867f0231312641d80c88cff04743188b8a83770bdc49591db051e142a08cc5eb18920474318861d024204640dd85a119ae19fa651c2d105aa35ca624c11d024217ac6248d5e873b1a441ce4c4384be310a624c5eb18920484316861d0a720464282811d1946357426d8c578a463112624c11d19b1310e0188e1a988343ac6c64c378d920a3c3834c358caa14e2619c02b27061db22f7ccad269e17bc2fa8ab897f73bc476684091dbd2fde3e187c511664e225d3cefd0fa23be25ccc9f7203929ee53d8ebc89270aa4168921909252e2605088ba970300540524b5381f63af25a5c6af0e261bdc342c6850ead2c8602b8f0a94f729ec8624b05a76a44da57cc6210cf12b7617c82fba0a2026a163c2fb058e026a1d8c3b10e9d2b5676c825f224529ee135904694872b5401547e78fce2e9c72a4a35832e02a2513cc3d1876200c61c49ff81fa0d124acc80b12b127761728e3893a3395c73287af1c3926e624380dd15460f4c61c496f85c2366a4a8c2f501351cd638985270e69237e3eb8e5c90fb18b42d0861d1bd224ac279853c8b47082c2d285a30e421b3c35548758576026a432c25915091f9e2918b988da31b64358826f0f5e1bda363c6dd10b11afe12a91ea8af723343ab456d99424fe444a45598c5e3ada2abc229013511de12d841487671f5c65d42158322355a0cac04705223122087c8df1086034203dc7e70a8100fe01f8d690c6218749f086310c3a070401f8d69040e01ec6d78db919ca0b8408783b31b6a11dc17e819508ea0ecc01f8d69021e011c03d82070c6218740ac81bf0856085419741959b6a0ecc01f8d69021e011c0ca8ce500f636bc6e3826f07ee0e2c6e887af1a96064421581f11a3603f4515447780f636bc01f8d69108a2c841378dc68767043c0ca807b1b5e36e467282e1007e35a4318861d043e0fbc13d82950382371c6c58db5007e35a42ed85dd07160dfc6e88db307821ebc1cd8b80821f01ec6d78db919ca0b8401f8d69021e078e10f809a821f3394655807b1b5e041c0ca84731b720b8401f8d6903c60bf40878db504da0fdc1c58dd10766371c3d78d4b03e228aa1d9c07b1b5e09b401f8d69045201ec6d78ca523f637346c5896f2345089e8d1825712dd078e03d8daf007e35a4590827104ae09b46e38d8b1b6a1b2437383e525d208aa0cac07b1b5e36e467282e1007e35a40ca8011044e011c1118b21171232ac1388257090211dc6e38d8b1b6a36f41d992fc832b01ec6d78db919ca0b8401f8d69040e18c430e819507ee0dfc1c28db5037e12045c4821f0aae0854655810704da288c0f981e316962b3413a8b4e842b18c431685a30b4e08522abcdb51b6601ec6d785db0bba362c1e0854b84aa0e6c592442b822e) (ReplayFast.packedGroup 6 0x459c8ae8f9922d2112c26e921285fb0b3415392330632481211dc2790bc207e652481999e1a2982071c9e701c607e456489e701c607e44228087058a265c14a80470d9206640c6870d0e0e135c280823b0dc9063602e90270142063424d423b99ee38e47168e310d7240f20fcc1f9052a36fc36487070e1a326c4c58dd50e7248941c2927683f30a546df870d2496140458f419989fe40e446d80a50152126c030805d033207e42c985630c5a1c2a071c9e705fa2b2407182fd13ce1b24386870719361b9c371898b123e375439c8b7724ee08ec0af8de895932eb40f88be28af715ec2d78b4091b33e5c8b18ef322c23f5c172825715911cd67c58d3d1dce45348a58bff228a00c406886b9108624ec39a457b9ff23ca42938ff281c70bf44f38293175a038c38089e7052609f417e80f90d92081c8f58c9b0b0a13cc015857b1152121c22640e393ce0a4c17e8bad05fa03e44f3827d052647dc2bd84870d921bcc3828c27184a1b8c8f5856511b2051448f842d190630ac0718c2e923f262c784844c91b306e499f81f3089915ee7738f8b1a7a45345ff90b909ef00c48d18e4501a10bf64f384f705fa27ac6f442fd93ce0bf427b838517ce135c90c82cd11b215ec4f386c90e0e28a4373891e8af7481408383191f3e3e7479a8f5d0e26468c36e848d111215ec7ca44f797ce48644f382cd092a42bc6f484f7249e0c7490285bf232942be90c849517ce135c17e82cd11b2494c922826d14512f9e17e870c941f07d40dc491f84ae3d7486390c1021e149c03c90b5141d17868578e791df23bec2f08ef31d7a1c4c35c8be7123e1cd2929c31d24093f9686590c10b5e3f9290cc2fd13ce1b24166870d0e0e1b9c9258bb7249e48641c38789047646c2927cde909e6483a90cc70d0c12199490c9233240a041c05b8cf71e6a079c031921ca49746dc924cdd51315236673c8ef91df617847798a7d0e26149c35c88d8a48b3e2c8a5810f228948de73c810b089548ce5298a49090e2ffa90cce791df23b9c77984870a4e309a857c1071f3e3e748578f5ca40b481473c80fd1d0d0bf64f38293059a0bf48f581cb092a47e48ca821f01360c7490285e085fb279c14982cd2432072c24a91d10cb21f8c319831d1be90b3617e82cca3d747e414992250c9a19d49078609251e087c04d8d3d23d6121c3d68c38a44b11342438ee51f16452c2929146a433279c8fc89e70526087c04d8d3d0bc2121c5248fb923f5484e083810e8bc3178473c4a918ba6158a52eca5d1522299a902c101020e3c6a8fdc1071f3947e63c4838b267d361e103838b1b0e47949ca801b058547ae7d082e522ed476609a81a10151474622e8a20a36f48ac8ca833f089946c65b98b4d10222dc28d7c23d1d1d46ae0f9898a889b11346184ba792a63bdc12c8ebc92a709c412b90c480c7018c07b423b92a63af477982551dce0e1c1c28379174e3bf4746823b1dbd254e12b826d218e430485c80370d720e1c1c2837921963f9485985af0fa2254a8d4c3870f11326613a880916252bce52c8a6110122992510caf31932288464b519594c629644078a60a3131234196511b83aa07f25bbd11b16d6204c5bb486790ce46428c1c207093e1c0c8fb51519d9a3bec75e8343113e226c9068243a3e64aba0b9c24302e545068a08ef704da45228a0c27104de3b9a88dc811102a2db288cc3230929098e1318eab04e24232131c26504c63bda38cc71904c6093475e5103863a456287ad3c31fad43c636c86dd21893c4e78980a2a1c7481468750df86ae431a85dc319218d416e26e905a8af71fbc2bd47c984161f2439450af8e264132855c17f029122a647288a8a10300c407d9080a10b014c08180daa1034f0c72280c8a073016c81c502389fe408a83bc325186541ce6628de8a0db13cc8fb505b806e1acc1e1936f042d2b3e27f8ace9a7734ec5c2c577170915a62b48a5282e705cc016504da34647645f3504b82020d12418c03107c620c41e150458d9e0bdc4de503d807a042c29192ed01a1033e01e80cf0959043e01e82e50a4e043c53e503982360292811c6e1052a498a69dcd3b14a52b3e093859a87c702bc1f141cb83ea072a2e6c5f10b9929c6162835c94db192c6b34a17942e29c403b8a6c942f01cc567443b8876285a4b2d0392046259461e503995ee2c4c21d8aeea04711042238bf89c57069c7154b9d973a32227dfc6af1e152e767df8b9ca03f1cc4631501da36240d280ac51523a64b5c6f2501385ba3ffa804cf8b20fa0b448764eb9a06a3ae47ff4ffb9f1641f4175914a9f7f1cc462e46a18d2a1a827decac10e622aaa7dccc3b0e62309a7c9cc25094e309a7bfd0911f3e0b448804ae995d23cd27bad11705ba41f27b8c3811abd3d5e08b83329e9b3b6407d8fce9d271c5c6fec0551a7f1b7411991d90ead2a5631b87f88327064c69f454d90223222270cdfd09c21532549ca93094e2a52741c70d224514ae3be852a97cf1b743ac414b8082052a28dc55b0a351dce374877296c31abc5b04a7988e629e2586c6b3161929f62938a7c8b5b00dc2d640258036009247ec51f11f916a626b85a882971af40a5483f907e1e223e5c06d20951d4e3e58be689db10e427643bb9d063a4c0808752848309041dd4f3b88d625b2786c81114c51e4e2378bf689731e4c25c4ccb8942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdda033c0d107a2019c4f391970806465c892870b03960faa385c70b1d050fae89291270b261fa4125873f224646f4894873507d51cfe12587e9224a449c389829504fa3b646fe90ac87a3019c4f391f907a115365798473040e445c24d81ed03ca12143d88c99224627cc55b82950e063b6403a8c4c87a31134510923d01ba153491588d9222e126c1e883cf03da2afa2a6c44d07de28842e3844c89ef011c4e343eb8db22d2a068c067224a279c068912307d613dc09a870b2352445c6ec87b10a9a2dc2385c135237a44a438581f517a91c2e8d8870b0a9b1ec461c83d5157d13de892844d0a9a2b7c8d484f68a9b28848de8d5b22520e1c27b43eba24644941f5854d0f120e1c3c486d3039604d48918207222e1ec44fe8c39157e22a41e580dd0702240a2a6d1bd2252153439ac7b10e170e1c88b454d98be324c39881e287d711342a689330f122b7c965933f09ee12341c1827907d6447488990ad0cdf0e8c06e454d9442356c1f784f7a22e2eb424d84950f6229840f681e5086a317c6438c190aee2afc587863d238e19ba226c98b132a088622681eb89ee321c4098c9281a3019c89289e7044204d432680d10e1a326c0d086090cea36fc76c8f7b23f207ac8d881f900e62aaa068c06713ce09f485682951db20a4c88b82210396092c3269125224e1c4c6fe87e90b261e243f187bd0f7e460c88f8037279e2204429838107160342110c067224a08844f344e998be31744078c60889725741e042219ef607ac62f8c5d1012203c631899518c107ae2938525223e41b489040d19fde42ac88940cd815e4202053c381222501a669b85d31939019e4f380a700ce01a2001c0cd00060342033c1eb00ce465c0fa896112564d1a033c1eb23f2236a031c0f700c6019a0f5c1eb04420bf60f99364844307ac09a91970a9a088405487f2844307ac29b919705220b34201859303f2481405b831d040e46643fe939904421ca20f5c1eb131626543c38225131626540f5878704f20a4416689d30a9a195c10382fd2732088c10f8385070e4e545e5831d23a614fc99e84c283d7081c27481eb0522026c110844b05991536149870d232e0e1c92587890f0d01a64f38069093612540fa8734890b321c2658b0e812b32641e98ab680d3029c4f384850a9a465c2018095044a01a204ac135232e1c2c0238027015101a68cb84030b2615642a681350cca195c56c8207012a1cfc319863724ee14f45c5867303ce46bc03482a700c24aa239fd1970806164c09a865715b2081c3fc8d35246a1cfc04d89b91a7915368cb84030cae2b6416686c9232e081c3868705012a0a542a644038cae1e2499f87e308064b122a6c69b0b264e2418e920503f11216053851f090a262c3f48995089a121c69e9149229a452c5b087130db224c4485875689ef20542a6448593ce1b2405382cd0cae147c4c58995089a121c69e914d090a1c1c274870d0e7218cc51844859316265422684871f161b24103829504fa112c77390b901f213da0f5c98b132a07aa11dd1e313ad07ae8ca833d0899038e4048b18814f279c07181eb008e121411d81350c9a1fd44a28c9b03e617542eb80a7152e06e49c781bf00b622341bf8637070a0f043fc849b08e20cca3fac23b0c9a04d424291f923b202a4304867521d246c42c9857b07ea48cc19f8c27154630e41ed8bfe847712143fa8ac923f208ec3c3c5c90af61e1c1fa47f5890a47e43fa87f711b7288446cc385106306e493b848d0ff91fde8e884948feb47e48db4485840e0a443fa8bad090a10b40f9864d00561fda3fac29104f6011c16682070fea072c09a864d11b623644998789267e2b7c96589950fc61b4c1c181e711ca20c4199847112071e9c96185e7139d236e010802b0ab6160c78948d98fea072c2c9864d052209ec02382cd040e089410f82fd013619d469e90e9090e48cc4d98c271872361c062939a906302dc02d92c1176e03da3fac291090a125439ad1f923a1121614891f90477113491284871dca43a45ff41eb81c6279c11d87f5159247e439a91f9059a1c2c22681eb02560c7424247f58476038c16689e70fe61fd40fa81b9070a126a3fad1f9232a481418c8ba724551fce8fc84e90e6b04d4385c593236245041fa838524ee34d2274d1b7132a262a11dc23b09d20fbc5d645e1806201fa274c9e723f208ec0e580e313ce4654902931704f2446211dc23b0496279c38585e109ae326c2748de913d61c2c2268487244a393469e8ee71f16047c4188fd289d308ec38585e11936113424380f9059a13a44f3470b92664b2c4ca91aa8bc308ec16685930bc225140f985d502560c743ff45e193ce47dc11d80f9059a113424384e989d21cd22bdc46b1b0513a613c844d1dca164c1c2838713d649dc6de87fd0af63f9418e88d885fb174c2ea86f1260108ee4f382250476038c16689e7040e112c3048bb700560bf43c4933f11521fd491f42fd859a08ec4f3820701c6112c5db851d00561934304867525ce263c09a866505fa37a402784e90b42164c034927723ca1fe43fe85e9063a240a034c1b70c721f147479389246a4b0c3f980690de1164e51389591736204464b42fd8c9a182410384cf05fa088c1c291e48897262c4ca919513a6481418e8bf68477038c4f3844b0a8647dc8fc823b05f9112e8fb91c10b2a) (ReplayFast.packedGroup 6 0x2dc206fcb4d16d220345ba405d81be017452340df866a037c02ec19b00b9074e36193370eb1066e92481ea80bb0cd402e8a7b144e037e54b8a7b1972065c0fe846907e9017619a80670d86037c0cd8e83219242447cf9337049e03fc02e914d206e065c8c1419b80ce037c07c83e906b9017607c8ee51c6638c40cd87770bd640c402e9027031e0ed40e9801502f50fa607c86c3066a0fa499b85810eb32b3c27f852d19f9160607c856122ae30ac7728e331c62035c0cd877715ee17ac0e9903087d303e4705849307d22c647a4449396a63d721f4cc31058a1b741288ecd163e1c5c44b88cd0eae1d643f48543233e1d1c2cb40df9492037c848910109263e7a06fc06714920d3c1f4809b22ae26ec06f8a4a87d31b0c2c08e0307d146367e68fc505a23c6a8c1c4ff24e1455e2a38c2aa28f1b9c9d6514186320c5c44684950932017c0ca511da282448c88b82731db1098e13190671db209ac8914d5d9db23f3c88b911f22461ec46ae508b84fa13fc023891aa103422c74b4e0ba102382a75dc2732116124475d8fd2911b48144465119a3ba468a7ddc0fd1f7539567cd8f1b276e3952219d0fb08663e62885c7bb26e942be35780570f623c2a845cf3501f63eea840d07d1f3203ec7ec507d8212040c78d4101820246324afc05d12bd41b65a6903d9ade3d4a81cd22b1baa3d4a56acad504b2095c77b4ffb9ff6095c12a8ee69ff73b6412d911691531c6445490669e2701542f04d6f88ba32b22e1c5c320090296023902309fe166405290391add3a3e864914d04b63bea722c48f200a4c448104b6196c21f8a6fecf5d1f16096c73c4cfd8ac616625ffccfd1eb92f5662f8c5d1012318a5d3cfff200a093c8104b7b860a2f3a5b0c6212589292e0948e8e948f29ec513c123197126e685190ed04b63b32474ca4b149a202452345c3a066097c74b44e9952e124465c4459a186451c12e9166889b16646b7859a80cf019c22c844d04ee2f52226c06709d20d5422644e991d247e422c8067089a28842748657061e2d82274c8e923f22884226845909d2019c187830b061a0d342e189b891d3391422c47878d9248a232ececd1df20b6473c4459889a23a4033865d06b20d6c0f88bb723b647e49158497268e288422c84e921d603745ff83cf1fc91976226806706a2289c22688e900ce47e4184922b0f0e0d3404d8bb723b637f432e825d174d26e62cb91db1371289e226806706a21134474806723f22884513865716c311741a687fd23b64b12513c44d11d247e451091952456019c27485590cd211741a687ff01362edc8ed85d50bd203145ff921d1eba09747cd48e980ce0bfc184844d05fe019c1a6830501362d844748b7b0fde289c5108c951916196449992cb04ea4e845894a27869a026c17f830516c248f451387fd01ba02ec310839f1e2606fa7f2cabf1e9b2b044078ab69e2712447fd4f0d9b3638341cd8dfa944f356c5134ee5a612451a760cba109223a3e8028e9704a23ffa5d0ce8f174242e2747ce8f04a24c2c83e4e8f9d56093c7734e83a19242441288efa9c8b019c5eac30305fd2a5e54b8bd52292093c8464e119f8a09447e54e0b9dea39e407f8e86963f2c7c77d4dfda2de36f687e82d91f35361e6c1915f09be3bca6c1c4d909b63bda69ec9c719fa03fc7ed82531f8933f67a482531f3532e67ff900504a640ca64cc30905fd2f565ea8a9697cf2f9c8468eab04e641f25f3cbe704ce09a477b4be7a29209ac7734bd584ba094c83e4bcb8c3e38425dbc385092206e24e9c0471881196e310865a937326e48b489d31f39197685190c71eba19748604ba7a1da3e2c8a5865d22892e6e77b8cfd1fb52c6607d8eaa94f72c6453d4b779fba3c6c1758fc496c3421c8ac8b4b85d63e52474c8e9218d1a462bd830b0d22092258ccb1904a6097c7554b4184ba097c7734b1f9d9a208c7434b19a11a3bdc12890c495b3457c779825f21812a5e862904704d242e2518d157217e097c7784a278e521ff24e9c52322c123a67ae82eb208d0bfe17f88e8939f45a484582eb1f31271e7ae80ff1f9526e676085250a423e5a150c7bd26620a824acc31f17ed24c618d90ad20022c8248fce0b18b5236e88b849504ba0c9485647638a4e033a163c6db0ded05de7e78b212159019e0bb806713ce47e44f3844d224a0b1c510876708ba1dac3b18c330d921b4c89191bd2251236624690169153094476c488d9e9a3dea409d117215a0e6c88947f7a22e12543d88325221642b2163c20704160b1a3fac403246d05de3c9817686530ca44474793a3f2279a224c9fd193227ca1e8cb7110162dd20fcc1f9049a096484641f9a08e099486241778892019c4f382cd03f21e4c32683d102ee07cc4a281bf0baa18dc18f87fa8f271e1c91582210f262b248ca479386360c8438541f980ce11244f382cd0e4e081c18f876b0ece08946194177826a081c8d8818b03f20cfc4eb8c3915461dac6928c2b17f208a43c981768fe707c459a417782ee2bda224c067059a164c1e88a20888b11142248aee8f0f1b24913477983e204aa39fc70b01fa3e6c7d08d9d1eb91cd68af8fd719724302385c73501fa1c2a39acf9b04b23d72385cfdb04b23f2a20bc80518cd100e08681071f310fae19082cc87a307d418f84988397411c7e2908d1b3a424a068c4170ef2)) (q (ReplayFast.packedGroup 6 0x419c0538fcf223e00ec0ff935915e10fa608580fd1fb10e9e7bd8f9f1eba093496c8f1a86e71c8496b8f5709310cd632b93a1066a42d40f68b78866b1c844d280a925ae0e9c9268332853f4b2c10c80bb058509367bd8f5d049a3d2211dcd731bb60b7467b408d931608ec1f4808d1ea508ee4c583511d823d4a0eac1d5047644842018ef4847704240858ed883ab3dec2018e7883271c8496b80b71119063e534880d14b5052e56a83732159047e32c818f0371029e88f85232241017632a8dcd1869005600a81d5053e029c0ea805d023e011c00a80670d9e081c19782210742045c08d87bb1e1208ac2ad85e50f3e1e8c91a8291013a33148c7871f20fe39346158c27184a23f461740a783aa005414f81d50fd20cd402e811f008e005403386cf040e0cbc110898d25021eec69a83a1013608ac1258291014e08ec0a540a7a15a435c89391170e2e064c06e91290736029a1d0c221040e2a2c0f541d580ba00544c58ac900ba005408f833513160cbc02d84590522126c24a81d507420a440238af30892087c04d898b08e6288410380670cb247941c58cc70e3a1c8c242939b260e0b2c65543a1886a262c85691272246445c3d88455089e037464a8c19161e0e6c1d087eb034e4a7c0e4445980ba005408f898b13a60cba19ac11f00ba019c14a86bb0e1a36fc27c83351baa1ce46e39216866b047c02e8295108a021c0338047002a262c1978ac91b1a06348ea819107ee1d6208fc015066a0a7c08f8015066a1fa422c83730442066c3dd865906dd116685690d7224e3b6456a8e92866b047c00a898b066a0dcc98b8f5286e72b544a94335931642b456a8f53065a2364153411f802a017419a83730d0a047c5189038823f017400a833506e61a1422c80f9040e019c197822103361eec1498739237612cc2c2811f005639340f5893f01351a1603386cf040e092c3fa86bb0e1a37e46ea8d9127320884246938488b30dcc19a80f9002a019c02e86cf040e42b486b91271db23dec0588459049610549e782c5110e20d478984d71c461a6c3718f09135d11666fc8ace86e7017400a898b15920cd600a8459053e11643f4805d0ebe0a4c1258015066a17ac1b981071d9a3b9c165848722a112ce784879f0bca17543dd82070ab614148c7907288b31d7c4c5877515b2017400a8af30ebe1164510824b00ce28f43a3873b01361a142594ae985963b32259c0dd0526081c7ae8f8b09660e6c2a18f89005616641c0883f0e0528f64c5847315e6165c2a184b3020e28f48a84ad980ba00543af832f0526262c24a849b03aa092c85690d7224e3b647bd9117016210543ba817b95e6262c23980dd02f628f23afc01500ce017436782071bf21d7c567cdd527321174110475f931611cc836898b15e61fd43af898b2312405a4a9c9531d7928c61498bac93733ca47cb85af1f4124fe1a4889f241a35041658d428feb3fec75e90b904da42b23afc32d091a2ba2342c2cb020e3b32259cf9f1eba3d9c73c8717209911663fa8ed91ef6042489043739f3e3d747b38e931cf10cd656790ac832742b489391230dba1a14006414b8cb246948f292cb0326446a00ac33506aa0cd400a81210ab6019c02e86cf040e262c1889398802b017419a83551996019c82282f70d9e081c4c582210af615cc3e78f0906a617542f290490f3e08ac8ed819b1baa1cec28c80150096142456c83770b2211641c383f502fa49a41b9916d1fea052c89a44599bfa11641b9cd8318ad0cd602e833506a2019c82282f70d9e081c4c5822125023c24188879f0f46332c8c784b31c1617aa19ac06700ba0bdc82286cf040e08ac1ae8019009640f419a8311273206e424889b91bfa3a3c38b80b11442019c17b831106ba40f4367822b009600640098011208a081c93b8b19198e03dc1c0878b0a862c6c8c783730dae1c3451887ef0ebe250449f920d0a1a0ad420490b31dbe24bc89b4b1b947a026a19ac3350916391258cc1e503712b3e86b91271d263b6214fc45d065905ee0f68095090900a6935817b00522c9202ec05d15b902361f7829e80bb01741a9808c947b2bcc0628bd4811b01741a8808d062228f4525d281044128f602e83511315289e01f8ca319ed025e6fa84b30cb218cc58d408d866a01741a5809b06a2019c4c5846f04421eec78485e50f4602343bb81fd0cb21f843658097096614b42988563230e1662259c74d0e3e37d204bd1851c4502361108ccb0ac226ec2f58e0b0eee07f4046809f0322025c32c84b313e247922f5ca4914c2205452c405d80ba17ac81e48a9a11a3e6c16890fc912f421c87b82d11f2917ae2f58adc8eb31aec38685010dc917ae2f5805d06b2026c3ac87a189221dde5f28f348eb32e840918ba68e874324848824f229917ae02e84e900ba019c35d869b0bd60d344d747199b7e28f22f5c06700ba37547608dbf0e1a0d3404d8d0d1efe26ec1d38af308d2322c3f785eb0922122c81645eb974e123c2c0d143217e093c84344698ae2355463943b5990a2afa17cd1210f42430a0fcc1f9215a4004891405d80ba0be41da43e991521c6485643b580ba0bea0f5c7431cbd017602e822106224a044c5418f838206a40fe405d80ce066c02e8d2b1f9634a47e28e11049e094c7438fd31fb61c3435d898b0a021b942bd818f07e9066e5a68b69102a) (q (ReplayFast.packedGroup 6 0x54014809d1e121bb41048ccb0f3e463c0f585e50baa1eec69a928101f20c5c232817b0e9a146456e824b002a09f413d90730a1235740a585911dea45747ec916720b645aa0bdc6cf0d9626aa053c015064a4dda04fc6eb04121dac83b409d8052005437580670ed60c6c192809c805300540148add062e4ee44c540299316005413c8bac802b027c11080290f7605ec04f801500ce029c0e5824d06ba066c3b58dd5062a1d1c2cb85eb1a7a3ada126c067002a00a404f817b0f76029c0e59249148e066a0e5c71b05ee412443c409d813a2b720bdc09f0442029c01487bb013e0054033876b0ece0d4c18a830906260d2c2f587fb013a026c2ea85e50f4a1e7c44b817b039626ec70589c7052e402423e839f0bf22f020e5c02b0b2e1664298918f0a12083414b89c320120e644df417b80ce027444b871b0d860a64619900908fa27520bbc76b0056082c4ac414ba14a313462e856718d5049632c81ab0c71029e00a80290ed600ac3b387bb00ce1c6c05387fb013a1e7c56e820b064230cc8c593310d96072c04d40a78ed600ac3b3871b063e112456e409f8052019c00a85b908ba1dac3b3809d013e0d441a68aeb09d235ba04fc067002a00a422e876b0ece02744478334813b1c6c10386cf186500a6014898b02960ca400a402993160fa40a58493013e0a4424d8495008e00a42398a2104960054033831f02f603e404e8125049a05dc16287471a8a2f5405383490e6a227c291920d21863f64432916682ef05dc04d417b8296027c10f83e915e602340338015013e1b3c4aa85310136262c0a584930522125422d831f0eea126c014824b074e029c0bd8982813f262c0a583e900524ef204ac5e3117100a624983e91442262c0a58067002a1c6c36186e1053a1dd43b68e23092a027c048850109e213fc22d80950aba18b46e887730051124e1f4898b111a1de457943e993160d440a54347a2ce3bd426e915c86573b341688eaa85e73d747cd8e79118e3e5a0fcd0fd05a242320a5c067002a32947a983e903f2262c5648067002a32947a983e903f21b3c0a5804704560bd44c58af31882262c00a870b1ef60cac179848d068d0fa64c583551ea6262c6528af307d20bdc27443e981360c5418483e9208a49a42e1849109462d042498fca89473bdc07d8fda87d32a5c5ff849117c9029e7e79123223e1acc3fb408d811a0fa405342f391b6448a0bbc24d05e642b47e7912321ae445c36d91cd0f6222140bb88bd0d620f7c894838110250bce23482cb214636c47e6424d9ef63d741268f9a8397414c82881f905e61ea40e587ab0d6224c47e7448585963e62234d0fd05963e6a22cc65721351126367820716490bce0fc844920a507fe0d489ac812b12842518ee2811b116478d401580ce0054390808d012a07fc6ad82f305ea11744c487ff0f460fbc19accad0d7607e2179c45d185907fe04685590cd2005403381ff05ea292c4be8b010caa1eec23288b883ff023400a8a4b063a023404a8067002a0bcc110824b19961c841058f0903d648d404d933103fd0bce1108095249207e40cd41ffa0a61b2c19a87ab0f51074e105831d2731029e7e780ff224102560468067002a1c8410582f3060e332c04a81d30d9e029c2dc8d5b058602ec1a88d6f1be22a5c2488b8a83a70c1c665820b060a4e62053c015011a0c1452540958d864b744d7408d80ce005423486cf014e262c580897d0caa07fc1f7808d014e2eb44c5408d80ce0054234898b160225f432a82f50e42023405b92d7182e1f048ff8eea811b005423480a71316023466580670d9e2c044be865503fe0bd4579888d052212540e9845b00ce1c8417a86cf160225f432a81ff15e62234148849508aa037496b801b0936011c239820b164a4794242869d071602542a6873f1fa511a64c580a7011a4ef404680a703f23d4a19ad0530d5a1b2c3d4833502ee072e16e81ca88b33dec0828f9888930cd43d440a7944211244c5835100ce005436782f3014d11264c583511316023423984e920d9100e1c383850aa1074e033872103a50e9e7ae8e551f2d0dce00d9334868f3eec80b43359eba367478d42f9891a0a7a126cdb11e35074e0f6829e832718ac068c5550a39023600a8067011a2af406886c303a62c0432a898b03fe0a4c17a849503262eb457941ff85ea1c84115801325ae305c24a83871dd5074e00a806712fa02320c7c8e9031e202c40a8a5e81a30054033808d05ea1b0c1478b01014f08ac009804b1dba305a046c06701a20be44c581d3011a093414e849b002a233c12580d1058a11cc4cb80a701f204940ff83a6814f02344cb801503a6262c126829d119e034416284731d3e0e9c5798bd507d2029a126c0d100ce093417cc7471441093604681d3132e36fc7a98bd5049a0be429192d081a3019c00a808d1316074c361872101361d2c3a6894f0476195419a829d092a4b5c22a8023017a02ec31c87d901a20e3a19ac0670d860054390874d0e9619540e9808d13160cd41b980bd0e321c3219ac0670d860054390874d03a6023419a898a83a7262c1aa801500ce0bcc046829b060a0c1c390823103a6222c4c586c30e961c347a98af309f2017461a8517202a0df42c08ee50e8611a43f78c8a83ff100c1a3889f23ae483422481ff208e42449e18fc48893430487a91628807) (ReplayFast.packedGroup 6 0x283c55b45cb87e20fbc15b866d0b9617c42fcc35903e22cd451045f18cda17bc901845b01ba46542f192d3161d178e336886b10c21b7c7f245cb8cda0fc41f782b7078e172c6ac8145101e116c06e8fe51db62c422e5c66d2406203c22d80dd1fca46545888c7f0b93110c33545c7a59a05946b845c3982a304a2c2c3b5156d0c063c4838706011606321921488331f5475042b7889e0adc9c58915083115ee2fa85b48abb1f4c932440782ca18f42bb84068ab7156c5ee4417882e31922adcbe110062f7a2a7c6f5154d08a611483008a2f2ca4589434188aa2fca00ec01d17010aee2278340845308a415d86aa81c72c5c40780e289fb1794784420d841a495a22dcc19101e306a0dac66d182a06d460f43bf877e203c1df880517d505c622d8170877f13f45f643938726392c1c8437186e20efa0dac805184105d630d81750369128e320854e84cb159c25141118ad604420e5c2650395098e162826288fb145c80a43e38ace11f2143c3d3050d0cae1ea832a824b169c092423f80620f8a0bcc179047d13de13d84f68aab0dec0dc455384be36ba2a6c2d9138914a607c8b4e837706ec6f440f584b22c82075c0f5005603aa28ed051182e0b7a28ccc1d10123062280c7471b3d13f64048be889e3057493a44e99fe244bc2d79130881f110c20744498892246401542a3847a0a8a270c33d16fd122621c848889671eb474044a3894e17c426484e088fb129c320847c89273c24189920a839b11949c84033806642aa088c0d7039a212c062811088fb13244ad40e78a22039a23cc80318c111a62e591ee889701d472343d787ae2afa1d3c3a7161d11262358bf6887f1dac034443b902230621f4cb871621044e06b83e902250a76415829c8227212c089441f984a0fb64058c5087d3154c3f781cc87af2b044018ac2877331c44018c72874f2c4c4018b10831b190c0c643a199c64f04225435d84262b021a5c58d0a750d1e3228335834e14a2198caa307a60372195c17d07ae0f3c5e241dd8d2607720c3c079030d0ca680c8f37020e3a62193cacd27ae2cc218fce951b863cca14ec29d216e2f1a17aca4d0397072c50c429d93da0a720bac32126fd05c60b88174853b10fc57042878f3649b2132c4410875098e529833d1721084e4088abe8397111c51f418d8c8a316a08bc105021639a206fc1091e31027e1eb867e812b025403980771551025652880791429019e6b08a8280530bd48ed4015802a00a418680150052019c06f8323064e025452585c8812b027c03380150052025406fc323063201940c68495022e065456e4067802a00a419380670af6072c4c5406780ce00a400a831915ba1b3c19181cb013e08248c0869f17ee1724014801506322b7404f80670d9e019497e91810d3e08241918bf70806072c04f911d01bd072e0e580150052027c193820900ce0c641918add0d9e28842bd8bf70d3e46020e5c01500520c641918add080612520c6c323093105ee6c38346813f00540148323064e027c00a80290646223a0a1d0b11729021e0d7841e805300a400a8087061e0c2c04fca4b131500a600a8087061e08241a88ccb0052017c3488067208a0d3404d83030616050c45488971efe1fbc3d090090f62325204bc717098900a604b808706a200541878ccb0616050c014820900ce40f48ca8a2121024e6424886cf17cd025e2dc8087069a026c1a88015061e332c181830b028600a41048067013e1b3c115804b207a2bcc70580970e7614b45cd8b19164a1bbc2b18ebb1df63a1c23c8ef0813f093445488971efe1fbc5ba8ebb14c9021e04382210052021c2f5888d0396025600a8067131605ec367881f0e7a027c1d04087839600a400a808714420a7422e805f092a126465a82871061021e00a80670286072c23985b920da00a4579888d00be0234143808704ca2b7418b8495093232d40cb89a5031a19543a3852d0136305c11d87c1012906365e58df4810f023402f80670d9e4504023833112360634115845509fa021c3a3826304250a1e02f831b064a0ee456e849507da13da0e5c287044200540e58287053b00a44469194850f0054143827b053a262c56e831b062e4a0214ec01503960a1e0148287005216e44468af284cb38dc6ee82651ae9098e3168df483970a1413d81ca8287098c033814300290a262b48a5884c7098c00a8289050600a4143c88d0bd5098e00a828704fa0a0c0e5c1cb092905ee33480150b721eec854817b0ab215ec784819b24921754131805f042505ee3dd85b9002a019c38d8325013e1fec998819b0f4a1adc13140a795d239e2014c0a7002a00a40bd83550616292a0bdc98b06aa00a614e80a700520054033831f149615ec18b8add02f60e8411087dd1e120044376824882f7019c00a80a7053a0c7c525831715ba1b3c2bd802901f20e840bd431f93160a7600a829d062e4dda14ecac915b905ee56e809b0456476c008804725fa44740bd40a7802a0c3c00a8067014e0c6c56e86cf0e36027c4c5402986a600a2126c32b1cf105ee6ae846902f609343d884871a961acc37e86f709ba1b6477d417b82f63e5a126d14d1f160604876417ba2c6060487c409d806e2c32014c029013a05ec00a82790fe6292c0e5c31715b905ee0bd80290b8e08820bdc029013a0054940831702f609e456e417b80ce)))) (q (q (ReplayFast.packedGroup 6 0x64010c0211401006624f8019012a278c0158468812b11a401086a30d2e025425080270e9614da250c8f313c902564ba89d88033275c34b80210a3e1a8c3a486a70f2a009c04d8b3322ee109c34b80210a3e1a8c3a4846913f2009c04d86a70d2e00843ca80191f6a0254062822b25e225c224fc0210c1a27f2234c02113e6280440789fc88af06a40f392c8805700ac35386a909421a5c4598d3686db192c7134021804227f44f1836d08ae2a2a1b6ca431396127c0158b1d12f627f42bf9197026a0db46dc89e1130e275c98c899286db00ac3518697004e07d4944857f0e9a24cc96440218a3e18ec01589f313de192c71389e1094e1a5c34f870513fa17cc015849f00320084216813512f6028c4c3857500ea3c0c3d587b11dda23ec47f88e70fbe11a41b6463b8d461a5c3368a8b13fa009c404874d132a281204ac09b05fe025416f462397ea2fbc2538bf0825718d431185890a7103a6074812a8bdf482439145c38ed234da0f0c1a903c24882233c1e708ce05d2163c25d058d16a62b78c248afb1f2c78388cb1d61146628c8f1505da3f2228cc2e905ce3c8228bc51705d20b9c79e45179e5a0bb4801450185923c8c2d78f6a88bf0b8416a8fe70b5e4362203cf411eca09a47b743599e623cd416d8f2c869b2f949d58776812b0c241838cca804f02541ac802717590aee30f90e681d303a473641bd8afa34ec52c41a389ce2e8a04ac5c3069a009c568845f056e02540f6858502ca16a48df8af303460aec23980dd037a4f142808435190e14646e081a70d8a15dc62f41bd8b0a0adc5798f53079e101c0de421f863a0b320d1c5c30346117c1a682b68347170c22f82bb0b52009c57991bf012a07b413a85850bde30440b281a715a22ed49a28bdb034622841e98f5310d64d4c10f85168c53192c94592c70b29068e0d181a71821186e35c8762880f132c20345fb8c5e18a437288e48bf323949c645f1a36a26aa2becb850af9178e7c391a682e74ce40b945cb838e31922becc4d0aea317219acc1118d60cd462e417382e615f22d4c5a90b8707d404a45a988be28821a6c027069a4bba28bc145116a48c41c644a38cc638ac45042bb804e0aea22fc027131110669b48a60812b0d3424d8027812a009c0f88d5907e30e245b74095812a07945eb8026860318f431d8c5a812b0fbc04a42b78a2e2c1a04ac3f1004e0c0404a82b703ea2584455928b0c124afc8ec8de10e1e286c50b8f0315f62bf42538b02856f025458385c30a2e025618085c307e2009c15b84a308be07d44b088ab2516182495f91d90b9602545b2841916b102560138de10bc6025462f8c7d0b5231422f1c5e30b8e01cc62a8c630b5232022f1caab15662a9c03b86f5136d172e59d8a9d181a301460080730b51117e2e18f5307e2170c25182b70a9e172c01383c708be323c55c844702ca4b34039866b10d631e443081890bda16fa22fc3f10b86128c15b854f0b96069c22f85848b970c041e38f53080f0ed42038bd489470fc401385e303ea2584455928b0b96295c30492bf0aca47646f08a611452284c52984a3149e1eac03c89b68bc7170c5794301804e1d1c2e584910601172e5cc80268b8716e4013454f8a3230420dac1b50b85117e1f28bb50347059460481a30391024e54f827514dd009e01392f5004e0794510845f0a9d009e1f280270b96037401380ed01262c3c15b83f101262afc53b80270ca60f1c2f892d307de21ac43085e314b62dac8f786df189e17b489689eb069a36ca2f1d2d30bf6480c2f18a608be3116c6094093804e024c2e5c15f1ab1024e06e802701da172c58383ef0b96024c0b382b714b22da46b68c108b97009c89f82750b03057c0dc409387e23d32013c3f1078e0fbc2e580930b020d640f88d5915c60e145c18abf0be24d0c0138bdc8be32afc53b8c87004f054c0a289a91936009c5449387025601b42f88b6716ae20a45ad45f198fa31440c38c5e8b03024c2e583f10b020fbc15b83c714762f7454c8bd917722cb4573866b086a4baa2c0c09307e2160458745c98c6e48e22c0c3ef056e0f1c5308b71157e30642e48c7c837b296c55c8c7916d6304c2e48b08812703740de809307e235641ac814515c607c41f783c70932160464d802708ba0f5c1d3816916e631fc630818718a516062fc8092837b024c1ac81f1037a2cd41d341bd81260d6457181f1056e200c24c91d11936009c216845d077232046318c1d01ce3152049c0dd0b960fc40498b1107de286c5818b0715a629d4039878103ea193433c867b131e476495f870f173e3c42049c3c7056e0fbc1f885cb0f36024c0de861a8a9f0d3424c41bd8be205141f885cb0f36024c30083ef056e0f1c2c081bd03ea30442a78a588b034d7c59d41bd8be205141f885cb0f36024c30082b7078e06f45c581a50b022484606458182d2160230dca6318fe306c2e48b728be30fc42e5879b01260fbc15b83c7037207d46088a5916d2153e2e48c76883333242d48b54837b0fc42e5879b01260fbc20c8c7714ae193433c867b131e476403992bf037a312a20cc3f10b961e6c04983ef056e0f1c3c0854f0c9a19ec4c791d90aca128c0398ea31d2e35e420c44a394a6293c37a80790945153e60885c914b1024e1f783c70be205145608ab30f02190c55b8a81012607d44c7854e8be3) (ReplayFast.packedGroup 6 0xe9400a848b08021bd2222c66f18222adc38186d3066627c40ae815f18ee16e41a8835502e2322c5b48a59160e11141e7866a8e072adc19980dd07ca23bc369c66f18220ccc0f281f1091e2c1c52c80051916321c2e3835116d119be32a83330f8206bc10c848f198e107420fc38327290cce369841f191619bc199809b13e2265434281ea8da7107c64592fb0cdf3224618866f083e322c199809b1a4a3042337c4250029107e618880b190d0cce6188333191210a400a4333866630c4608842300290df621c886f10bd0cce7808adf0d9627c42b9898a86373c0456f86cb12aa156431f42f99b0a026a150c41f18a9065e54f842715890176038802701360b7c8288721053e07d402e85b91ea5017698f8027013601c402e86d305ce0b84150826111760be40cb8ffc85f30c6c013809b00e20be218dc027013601c482882df0e421b8a150c027013601c482882df0e421b8c013809b00e2414418b849509321b4c17082e7063641c483487ef06323f0c15080fb1d4e065c17cc9a508c61472150c5b914c901768a3870d004e026c36982e700e20b8482082df0d8635ac828872111921d3432a82a1092a4194227825b11723a9c3ec84ff09f20172150c071004e026c16f90510e421b0c3a686550da60b9c170904111920a8428e92d71dd641a41be866f20c50a866b580270136414416f87210d861d3432a82fb017602dc05e863905420be419946e3804e07c414f46d3804e026c038905105be1c8400a8399804e07d414f407b9e620b8c79e4071804e1b8c369822b00260e041c5809b03724cfc76e90b503ea305c00a807b00e20e64049c0931eee0b247b1409385c20b548694071804e1b8c1c581b9250a1b4c1158ae31dba42d40fa807b0126207c00a8013267e305c01784030136081420083990dca1c0c4c08a7f142201c419d90d51fce3d84019813701822062381c6e3071642d403d85b907690e6624780050b09024e0498a9a80f7009c37186d3103e0e2c0dc81f5002a08ac009933f1dba305c1c084030f9e026c376848f000a01ec1cc82d50e0605fc7c683fb0a9d1c0e013809b05aa3c9c200854e8733009c60b870302fe3fa41cc8fec8e07009c60b90ef21ca0e661fc854e80f7009c04d84730e060b547658e8b1d923b3c1cc83f900f51c0e73a8e711cee39ac73d8401073201ee03d842e8ddb1bb4372c6e505c20b2473846ed8e060b8416a86ec8e0735a41648f6502fe3c8a37acfe102fe402a377cc171a351bb686a817f1fcd1b963728e728dd71c348cb8d0c8dcb0b5476346e3804e1e24367822b0096154235bd14b0f5e45ba274c6b709d20b841718fad1f6a16bc795445f9756117c66f89b905963fac2d790f889d313a41768b628a03465c3a6445f88be14045b146c59a8e37d41448fa322aa0bb48bd4243a422090a35bccdf13720b947fc91610b5e45da356c91314d517ee3938186803300642fd45f9803217e20b9c01902e508a600c822881df00640774171803205c21d0c0190741074e00c81d28543006415046ab80324e62354c0190f911a9e00c8ba48d4b00643a246a380323a720f5c01903d51a7e00c8b2481e30064078469d80322fda070c01901c11a6600c8ec28d2f00649494573803215ca348c0191a711a1600c8e0e838700640e1465f803234ba329c01912b9191600c907a8277006409d461980321c0a306c0190ec1173600c88e482ab00640aa4571803248d22b3c01923c911e600c91a483f700648c7418d8032462a0c3c0190d5500b600c802c810b109c00a407988ae326c0fd936512d619945d78027030e197c03c8afb189631545538c51188a05942ce85f50f321904288880312fe314c2e7863f1802111c3dc81a70c320214483887112d24d4203cc1870cbe115c0fd896b19364d945de864d0cca2ebc013818d192a2afc62f8b0f18fa17fc3208511094e167423c88ab1bda173c5b8863f00f230648ce87b9034e498223ccc5f0ace31f4013809b0e9e324c2b887310c1a48b44fa418d83f611e45c9818c88f325ac0fd936508ae19143298187175e325c6308b1115821e640b283550b990636013809b12d607ec9b286450ca6061c0c687810d0a11e463146858a222e8c25387312529194e6e58c7e8c8b19340fd93650cca009c04d88ab0b9e18fc0dc81bf0c6e2734499838b11720d320c3c42d030e115c57f418783f64d94322842d18b225ac6348c6f175e2abc0b28ded16be0f6c54681868c8b326c2168c468ae3324c62f8c7d094e1cc48b042678d321a92127c57105d2099c777824f1d89099e1338251217915c6329857104b6191484145718ae2413a329ceb50ae30bb47378f3f04b63d1a2adc9cf0ae20ba41768f4e877f0efc2ad464585d20bb47a341818216060231ecccf157518ee83082e71ee515de05d8b8a8ae342741738fb08a2f145c75c456b89ba310a2b4cd7d1afe18e2144c569051215ac2b88c5c8ad331ac2b4857718b118a64bf81f5152218a2306cc93084e17ce0d78c188b7b43747b782e121f90bee105820713520bea29bc7c123d91286690809a893f349404d44698032082c999415785ce417204ac019259206e40ab91a480574144010c48f069900660158019012a282200cc021005600644f98a01101240ec5024095a37e0062015c9fd101e27cc010c5bd0033006499280208033)) (q (ReplayFast.packedGroup 6 0x18a6352809a83d707ac04d439d858a0e72309c2c51171184616289ae87630b141d8418b858a062a2fcc2c5182d17de16288f08bdf0b143ae4231858a08c22f6c2c5107d171e16289548b770b144de45b5858a229a2d9c2c5263516ae16292d68abb0b14394452b858a4a6a287cd19013513c6677809a89930b146d444b7858a36b2251cd330135118632f809a8897118404d4445858a211209ec13d01351016162863e87e30b1425b43d7858a476a1dcc2c523a506360c6809a85ef0bdc04d42f185e2026a15cc2b9013508ae162822a869f0d3c04d43a7858a1d3a1a0c2c50ea10b0e16282c286670b143a542df90ae026a114c7470135073e2fc809a8393417c3c68646830b01e40428185187a2994326813503e64d9464d8c831586164c64a8c63177a315464083d9037e129c81281a1973e27320c2c1851492202c530418583e64d9464d8c83085a164c326867b0aca4b240dc8933028a1cbc0c2880b18be314463e89f518dd06166138c25185627d461740e181c2146a0b1c5110945044e114809a80f3021403c81150832045404281f5004e026c09a81a1251225841eb856525ea0e9c089857f0e9e2ef40b18c5318fe318425380c51e71058e0b1880318c6407c62a92911901058e62f8c51165631f2089c185192a314463781f71fa2044a08ac08503ea08640d08c7b05be073c08a8aa718a2315460085c703b62d5208ac085039e0b7c01381f504324a2c0768c7b013604546408ab318fa303427285c7259a31a45b2886d0afe0fbc4268c5b1bb2031419b844a822b02140e782df03ea086463d8115157e32540b28c19259a21ac4308340822b073c16f81f500f2058c8e481c9022a069496541c980f20b7c0e78163039207d445585ed18f60ee447d88e70666101410c81a715390cce0fa928b0aca009c199809a839323b48e481f52516159463d86130c22190408a8aab0afe23ac557411583ea4a2c2b281a118f6009c04d816500ea072421a849709320f1c1f78be3066e47bc0548e9110c63a5c173811482c7073c16f81f52516159445585ed11c221741f886130c8210140b2807502c647bc2d591b2880b073c16f81f5115617b49458c7b15862aac2bf8aaf24a217dc540877501b90fc647b81f5115617b41dcc3b90efa2dba1dcca8d0b690d065468162839f0b7c0fa928b115617b42e781a101da31ec03c80270cca29945098a6114ae293c3cc81650b3a0d0431f8a53148219043dc81a7088e073c47b8dc50b65073e33191c910fe24140e787f10a1e034c3aa8628868316740b287990cc615fc10c8a5514821324410886b25990b7e0fa807905be2f5c50d42df83ea4a2c2b281a101da1934013809b05be4e8457e8b0315f60cce06292cb126614ac4e642df83ea22ac2eb8c7b05be101453a42df83ea22ac2eb82df080a2c3a16fc1f51156175c20281f511564a2c2bf85650bda06840768b1316062bec57f87990b3a01d41a080dd02ce4aac0ed870e830b0ee4272936a810b061406e802119120ccc013809b144201640428c10830b0ccc875818516d20ccc1f783330042322416f8c11089e061497b8b68830b00540c28333004e026c52c833b156e0f3c1f88657004232242138c11272a2a840a28c770c8615721f8c18514b200841998027013631743a78b9d018a3e4479e84911f090b7e01380850135061619981f100423224013809b002a109c2dd8c1082e33e547be8d1505c625f47d3402b889e021a010c171004200ac0c282df002906160108659066605c49d08b07030a322c013809b07e237249678c1123a60c241838447060a0d5436243f18666009c0b88659004200ac77587e1139a37443c485510612305c18183070f7e0d441aa92cb1a8e37d400d823116d232d4144857c85bf0ccc0b8802701360b7c390874d26621b2c7a287a90f56321a015c97d23f1008632c833302e24e8458381851916009c04d84631822111c01591bf18ee005416782d50802008456e80931bd20e041bf845e80430ccc013809b06a201c40108f4a866b0d44038402b8666009c0b8865927422c1c2788933139a1b2c4aa83f1088a061464584631822111c3dc8c5d013646fc63b8641002a00ac9bc8f69018a2962015c333160e009c04d802b066643ac55b8635004e026c4f88223071611e40dc81f1091e2964376833500b6351a278c3f1007e06146458659066605c49d08b0708c630442238c5d004e026c96581f114b203146738f69091e2b742f782cc88c706bc7808edd0706357a222c3ef06650fc61998027013601c4828844509220fc40dc444582e20ccc013807105fe2da404d90eb156e321c68683db080e00541739054830b16e41994171866643ac19989f1030a06a40f284f102e10616583846318222adc2228333004e026c8df8c77030a0f1c1f783e508062da406e84430cd629640f88dcf0a39061655b8b0702ca118c60881a7088a0ccc24a8435039221ac48e8861116a061422a80dc830b11141998bad14b2125421a8ab7237e31dc2fa86df16d2321c6548185050e0f4c3cd806d028a08b41d282a706be1bcc92a839088c711141998463261d19be616832c888b0ccc875866f182219541998027156e1b4c381839702ce11148df9285004a486c63b8b070dde06940d589cd0bea110c93c878b10d6321c1bb8861116a1e6c1e9899b0312) (q (ReplayFast.packedGroup 6 0x1a2686d81bd25be0a22217c24b0b3637d4048806507b90ed60028add0c760e2c0dc836b83ea0052020c00515ba18ec013838b037207d402082c900290106381800515ba18ec013838b24ee0e042398f7b1e4a3ddc09b8401074e1f3c0389073085e092c1f78d57118a19fc0208607126e21542a0836b02920f4c3418689076a1bdc2fd4703804e001456e863b071606e40fa82d5002918ee0028add0d9e009c5d4863b074e468432c87030e0e0b541658ddb241206dc80b4707804e0e9c002863b15ba1b3c8d0865917521c1c6749209036e3cc2383c027000a2b7431d86cf0e060e9c8d0865917520b2467b9209036e3cd2381c027074e001431d8add0d9e468432c8ba9007e48240db8f2f000a2b7431d8027074e196436791a1175200fc90481b7200e0b8480646bb8b7a0b5416591228c7749dc0138cc7074d118e5588a7304ea2ad2002c027000a06e4231838b16de0e9a262c70f05ce3f02231c0050ea1101e44b82d50eed001626281f5002a123c248802706a20e9c038800508c61ddc31d8231080d18ee01383a700e21ddc2318005073a1a4c38384078a9e066c1fd8406898b07d400a848f0922009c17382d506a20e9c1ce80710f9e1c6482c87950e221c6c31d86bb0fde009c23981570e0613144a1890d102d1e56247802705aa0b9c82c83a708c600140f881e503ea08c4381854f15e60adc22380c518cd1e366ab82cb05c243e21eecadd004e0b8416a878d0126438485086dd07b91e3617082d521a90f7601386e508e60e6c9d38885117a0f741ef86ed0f5a0e2c5d547798ef23d623bdcd5705923daa2fdcf6f0bf63e6a3bccf5b05923d723bbc8971ed20b3c7a5477389222b72370c6e1092216aa16dcce905b633722d5c5ab0dd60b9c4d187ad0f62427a370c6e1004d1db63b68f7505ce0b84832476d9ef23e2c16d8f468ecf4484173906a871f0e3c20889aa890b43ec24291208ec7009c1f7822a8ec33dfc31dc63b05aa0b3c7aa475f9d660b3c76a475d96da109c59c47599e0211542f847538f4e43443784751869a009a2dac5b51f151d3e84b8fa705ce45623a6d14b05b23e2a1bbcf0f1dee0b5c76a414182820dda3a5c5650512466c0de474993ee02123a3c6cf0e8b1cd4115474380e22c0239fce1d04ba369a39ed14b04ba431a39cd02920420bb47994735809606e2035c5dd0bb2169c0354729a2de3be4139914a8e4f3ec416a911085a70b4c01347238d9e012c115470b8ffe1ff42ea8af882af22a40ab82d50e151c6682a8f6505ce43b2387cf171e2a0b3c78d470b859e3d42381c02705ce0b544a346f5874e1c7c6e886ef8d964682375c6eb1f661eb47c746eb8f56248a370c7a90f56414a352c7210d9e0d0233fcf651ef20b247c545fb85923e0a2e4c7b11edd16d67b282cf1e8d16ae98391490f56453a2a9c6a71c4514ee1a686130a2d093e1278ba082af055c7b745198a322dda28dc33b0a2a3d0c1358e728a2b0b9c7e180fb1d4d13864d38e6e833732b40cd41d7806e075a04ac1ef012911f623e80268837082c20d44438b56009a195c4790c710a5617e8c60814b0a54052420d841a16d204fc09f14f219fc1958aa480d701ac016411789b2137c76882cf1d5d04166d38dab0fae366a081c62f0c5a110c46f8e34803b466c00e851a81bf037c0048105022e3a1206fc10301bd05760ae815300590d66270835905c2404a270c359202e0b9c7fe436582a6057423442b3a3e62e3c1b2836700161a2c15940b38e2e02cc15a445180aa08748d144439cb2395c31c411799ca045a20dc6e10bf50ed61c58445070e35a2086c4d9007a1acc291841a820b041407f8e728207040c1da40df9e3e043406f44378a66259a1dacce51e3e03ec7c043ad8d9e0cca0f4c58d0c9207a2109c6b9075907a629d85390d9e145419941d98de2061a0ebc6b309ba154a0bad165068103b60ba8ac101da009c109417583ae03b60768a7508ae02141da8ac301da29d40ba92670ddd05d60768a75076a2b0c23780ed14ea0d740ba81e7002905d60f48aa306ba03b453a83b5158607640ba844301ba2a741d38fbd086e45620f4c35d01da29d41da8ac303d20052221c1a917150d760768a75076a2b0c1ae84431582109c2148a9d154611440f2817488870d740768a75076a2b0c9338aa3084636dc54e435d804e2a8c1ae81d7804e2a8c0768a75076a2b0c35281d7010a205455f40ed8dd6021437a80ed01ba0ed456181f50ef503b655f83b515861bac04286f5004e1384560864d01da07d44bf8ab31a9a17543c08a9d084e110c22e84970ff617248ad46f589c22b04109c21315451bae3368fe509c30ed456187bb0cb213843c787e089c326141da8ac309c21bac042868511c51bae37586ef957e205455144e1876a2b0c3758abf15461eec33489851a6a2654784855901ba07ac2ea85710ea62a742118815010a25142708a128dd70ed42dc8ac2876b0ed4551880b157d0ed63f483b48dbf08a473e43b5876a01e2337c13521d6262a162c2c50cdd0c6e162831a8a030b1428046d3858a1bba362c2c50dd51aa6162891e8d430b1440d451d858a1a82133c2c504cd026e162851c804f009c04d43938726026a353c2c522110a7e162829e8d4b442c04d447d858a11f2335c2c51269198e16286a88cbf303c04d46479a0a026a31fc6a70135) (ReplayFast.packedGroup 6 0x11d44518e210ada3352157c5d90b9e1424281808b00be32d46a9407d840e02941fb804b070a0e2c1bf817103c6101c21782a91cba155c26b85d90b9e01f415785091b22390a157c62f0c620aa421082070b4a11d437388a325fa1ccc0c380510e220f0c240810108020aba080ccb31a4609b408043c39c5a33dc65d8e3d1a5200f4058826d19421a3c1e142af855e2244419858b19ee32ec902826d0bc1162e013848117f101f610383f700960e141c5837f02e2078c203842f0552397426b8df31bc6376c6e98ce90ee200f4200858b08ea228c97e87331bde347c0288caf01f602cc448860710660d9c2f083cf00f9162e20383f706fe0e2c103804b070a05c40f1842f055217642e7857d8a12140c045815909ed10be013842f04b2153e0ac809e84b318bc31882a9084216847068dd71c4a38646fb8d970802096459b8b3f0f022cf2217c2a91cba11d411382a90c6218741978159085710ac0df42278a9e089c6ed8cf71b3632ec2178e3c8a9f33c46eb8d97196e3884217c0b104ae1052113c027085e089c676442f8c5e18c415484210802153c2408a39085d153e5988bb114720e6c1368ca6844f374c6598d931c0e041c2408226885f2c8c5d883d502b22a3a203c1710aae078c1fb837f07160e1405284d7040e18c431785db0bba187417882f7007e10843f28407085e0f041b28e391c3a38146858da708020e6c5d98b230fce096c27f8ccc885f1b9c187872c86cb10bc716836519ed10be2ed85dd0782153c2be87d70b2e10bc676858b19c1165e6ff8da10b1710041cd8bba8afb394c2178d108a9f33c42178e12880f0fdc1c5862f0c3a05c417b87e50c620dfc1788421007e078c1c280a509ae15f42a784068afb17642e7850907ee05c431882f10096081c31685a700be00b418680be8a9f0f742a6842f1a2233b46788d07023610043d78c1e8a9b176c2ee83c11ca6384c6ff8da11c9e1f5c29cc39b0f5e2fa21eece2d1c82383471a8cf71b36149c3d7825d16b505c61fb837f07160e142ec85cf02e21414284904502e2173c2ec83f7070a0e2c1bf85050a120a3405283dd0a720bb416c8e2d1c82383471a803f0a4e1ebc1818b5b04ba366a29cc3f7070a0e2c1bf81710a0a38e4203851d060600fa282c6c90419101e1fb83851c3a0dfc7028da70736176c2ee83c1071617642e7850913a2395c146873f16590f761fb817106fe0e142ed85dd19ee33b4678851d007e0c0c1e08ce1073603720b8c3f702e21c8c20d8cf71a160b8c67441718bb6173c1fb8385071605c42ec850907b600fc02580a50b4e0894267827b08d20f7420d84070b45106e20d89dd1bb5106e17082ed1bd505c61ed803f07ee0dfc1c5804b014a081c31785a50bb2176c2ee861d0b9e1114364841b0a0a08ac4be827d0c2e18643f2853907b600fc31785db0a9a088422b87f902e20b04035417187b600fc318862f063a171414e8ddf02e20b84714454d8c6218740df862d0b4e07d42cb80ef1be914e6318861d0b1e08840f881be8a3b0b5c16a8d0a8a372dec24b44559bb637ac1768ce8885f00f4293854d14f9101e2e386f087f71bc439643998236149c1c7ce530fae38b208dccf70fae3442045c6310c5a169c045811b017e00b21b2c0b10c350296318861d038218b430e853f06fe0e141cc838b040e16942ec85cf0d9e1c8c05285090c32083439080ad87b600fa052c39907160e14391838f02b20dfc02585890b16147c26b82070b4e029427b8091208a00b405683db007e0d9458087cf07ba0fec6f18df31bae374c6f386bd007a1dc43d784ad24461e0a1fdc2e11c5a390469486bd01fa44aa1eecd1119fe33c46748ce11a0e334c35e87af01e90f6e1ed8cf7059233a21edc2d50596376a1ccc38f0b1218b430e80270a7e08a4110438f8c5a187429c40098012045633685b9022900262dc8008868316d416a871880830b3c66e400980821f640028657004e0224004809b15ba1254012861308aa0c5c00a838305b603741708a38801343ac002865727421cec013847306aa0d441a08009053d0d0600286572742009c2398015056e16142a78af31ea60d3424784cb00ce0fec223871907b6323a033c40720b20b9c3bb40418082009c2f68775135501060028657004e01044a7805d15ba0b6c30987bd092a11544d5404186aa00144e68b8b03ea4bec32b93a108e6002615b8af309960082002c027000a1c84020830704620e9c4be8dc90c4e1bd414f83990dc63c04366830903da12442fc83030e9637d42d58351134a141c004857d00cd0106002897d000a009c3908341008219648d086cb0eb2125216dc2db04750d0602080050e42009c28e83410d9e1b2c24a8455071d01061f783dd085e196402083891dd501060028721085e0e640138041053e00540f686e30b7217e405b89a523421b0c8298f530a362bca217c3a7004d0f760138041129e00141d383b5a4ee196476e81c10c62184a020c0050e42009c3678071068100160028add0c760e1c002802707ba19fc56e863b071649dc1da8041037207c485a82fb074e1964038907304961dec07686ed0446111427b85bd0ace17243bc86b300a23c2a1eec3b50082001456e863b004e0e2c1c081b903e207d436782fb05c20e9c8d085c70cb2017438f824b07de12543448df5085e159c191804707b9))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c3f2813d05da38b465d852717922f4426e8505020504f62d08029125633fc08d8bd1094e2f32052c3f70bb6177406583c10c5a18742d08029125614fc317828d07161f94052844501160f7412282ed0fae04f2052c0cb051a02941c585a1005224ac318862f004e0bc401f842106ca12a42538171021e33b408d8401180d05c62ed85dd078200a47068dfb1b360e6c5938bbf07aa0564549410f8162478441c884323e624ec4ed821308021f5c70440a5871601b40a285db0bba0f042d08029125633fc7168dff1ca6368470982ed0a9a1f5c1cd80270de604045e685251059022e67882ed1c1901f66fd82ed19d9010e6cd82ed19c100a6087808b0f9e01f402785a11bd2081c2ed85dd0c3a010c1eb8027037602942988029007e085427c81df07160dfc1138259078205c404f42278c62169c30e805f005a38fc215861d02e306440b84215808601f40528029007e16846f4820707ae16943148531037618c42ec85cf0a1611d437390430bb617741bf83c1044d029603e804307ae009c04587cf0b4202946f441df80fa16846f48631208506ee03e83d7009e16846f486d5040e18c42d385d90b9e06ec10a82f110fa13d40ef830f061a1cb471f824683bf18c40ef83151c7e01aa0efc5d90bb60fea021c07d009e168436a82070bb2173c0ef804303760a3c14681e30b4a17642ed82ad007e0c1c184806b0de20b040c342ad8a3a38e416c8cf680870ab40ef807d0b4237a4021887d054d010e316861d00850ab60f1808b0f9e2c0405642459a220bb473241df8116168403e8de90bb2173c13b827d04f6142c29881df004e0fdc20d838b0236342a0efc5a100fa37a413e85d90b9e09ec285858901161f3c110408b83be043c04542158b4237a431685d90c3a173c0dd853c82e33edc110410f80fa16846f48631070a410a045c08b019f0dfc1fb408b8b4201f46f486310c5e022c16f80cf12a200fc210810f1c1a37dc2008c1a821f022c087802703c6027c0ac8390821f168403e8de90116033c10385a50c52176c2ee82450781033e2d0807d1bd218bc04582df004e0296316861d0a7a1624110408b81160cdc067841b014a0b8c67b40cf80fa176c1eb808b066e16846f485d90bba173c29883db007e168c380850b04f60f04067810f01ba0e6c6fd82e119d9043e70682e119e1033e4b78ce0814b0cdc20d8d0a811701f431785a10bb2176c2ee861d0b9e022c05283d7019e06ec28282770fca387470289d10782043c6d340cf80fa022c05283d70496135c6f98dd71ba637ac3b883db007e168c36b87011bce1ebc35886fb129a1e0a052c5a11bd218c4317802705be02946eb8ddb1ba637ac4a8803f084210045fe843103c6230459f83c9056502962d08de90c5e0b7c31885d90b9e06ec1788e391c0a21f401f842113a2100460f408b8b4201f46f4862f0c5a187439787e5011638346eb80cf004e0292067c2ed19e1022e317861d0e5e1f942d0807d1bd21b542ec85db0bba173c04583d7019e14142dd82770a160f042c4813d05da005209ecd1119da341c29c8ce0821f0e6c5f440cf8e5e1152045c72f0116009c317861d0fca01f4067887d1be6379c3d78c3e819f009c317861d0fca168403e8de90c5a0292045c0270c5e187439787e500fa16846f4862d0116029617886470441022e2418dda80fb135c05283f7070a0e2c0b8802703c6101c045807d021e033c6f189c10202149c674410198522d741ea81591559033e26b80a507ee0e141c5837f02e2078c203808b00fa043c3978557040e18c42d2861d0202033c137826d04aa040c08286e7030e063409e88750e5906361d98cd0827b1ccc1928d00819f0404045807d02e2078c01383f70716029406783991689033e08084d7014a0fdc1c2838b02e2078c203808b00fa043c397848108f638b471486b91cba0e6408d80cf015e0c74694410189ae02941fb8385071605c40f18407011601f4087802709ae04f42408e2d19ee149c080413d8e5e30a45a8826f04da04f467f8e4f198213fc3f3413d8a42149c6818d0709fe327a087c0271c1a375c7098e250fae33c42938c2902032d7419f810e811705c41fb837f07160e14317861d0f9e1f944a8803f011638346fb8cf1080202c421888c123e60ab2045c3f706fe05c40f183850116176c2ee83c1004e153a045c62f07ee05c41c5861d0fca254410385a5031a012c2ec85cf0dce15f203ec3f706fe0e142ed85dd00fa34041e0808b062e00fa045c5db0bba0fdc1c2837f00fa0f041cb840702e2078c1c5804b040e0aa4080808b1c1a389470e8df70ee21004157836708ea48047108893133d04066f98ddb1ba6100415993ee81170fdc1bf82a90bb617741c2807d078205c40f1838b0096135c10385d90b9e040471c813d0a12140c045821509ed04f615485db0bba0f0468086310c5a169c23a8323017e0e841e14101872e009c02582070b42120409e8e091c0a0404700826f07fd040615485db0bba0f0468086310c5a169c23a8e0706461c5c05f83a1020104f624084010566487a03ec13d00fa00fa09ec40702e2155c0f1802707ee0dfc1c2804b12a238e46f58e1d1c0a120409e854b1b4d04f62d285a7027901f6203817103c60fdc1bf838b070a012c10385d90bb617742e782a91cba10bc03e8cf11bae384c058803d055e) (ReplayFast.packedGroup 6 0x36fa086c2ff13ce423c8b7810d04a60fe2086c2ff13ce0c0c086426987ba476400a410da11e45bc35a8f9d0076437a024c20b1fba3e74057875507ba45a407f854707f63be41ff916f021a45840248407229609a41a490c70502007600e8a24880f01241ee8297003a29521ffc3fb1df23f747ce916901fe151c01d80af0606431c02b80db108e20ec1ff91610a4603221ffc3c920f10fee7ee91691f3a03fc057916907f609441fc43fb9fba0d241fcc303218d0fde26d8523106e31d21e6c05717850d2602b8bd28107037426f8083079a0f4c83783488107020c37e83cb1a950f7681a83db83e60052003d0cf068a001c87143d5870e0e144b991768793483c00a42a780da45bc125822d0db6075c49782a722c222248fb890f09ae0e1c1e2c6f90d6245da1e1c4d709ba13048b043bd84ae42ea1d9c255073e1b1a1d6c20b0f8e192c4688d670d9615ca1ccc38b15ba1c84295825987320e2c56e894f0fb6022c3ec86130c5609641c1847c84b30e2c04587d90732253c56e87db0c2606bc1de84370e421b2c17d8573131619b422b8501026a061407682591872309461584e515ed096619e8259054215bc63783a1901631ca1ccc38b15ba1c8437743918a92193a0ecc5db03b106f650189fb10162752070c14b01c206f21c7c5df024a1dba1b3c1f52591093e4f38491196a093a16fcc5b0d52031416f8f84821f043c4cc83671b6a3aa21b3c26b0bf90d962ea92e0869f1b2c19941278c96049a199c72106650d06370802685db10cc39382ed05ae3db2034c76900d102f63498443017602f4209863908ba1f3219fcde507710cee86d82d51f010c9635d85fa80f701ec81a901b05c23cf203dc32505da01ea192d01705ca3cd2191c1f117150bde52b8463038e2c0a081c6b3020507662ec85a503b1043e4cc8269021d0bd630f86571be90ba614b8a7085c74f4c565423584fa08d216fc33b16c9040e26e86db02061bea0bbc1770ff10b6e365869d0ae2404208ac5dd02290b0632983c48567196420f84a2855f06bc94c8824855b19b407c818484e70d3c074406780ce225a133d1051d9e1374883425d82b2245a12cc7671f01091e2d48c2a848b1c6c2b842278f1a1dea10ac693058502963f180a50f11018e2f280628397072c50e82f484271f042ae41df84ba3c2a0ddc1fd0699063e0ff81c0831b39dc16a8eca82e31d3c0b882ed05d23d2a0b8cb4b210d04f632c812795be1b4a08dc3412011046603e8a4c822b35dc1e2829c821f09741398ea4820b041408782d905da43b2087cf6505ae1d32082d0f31f220b548a5410389ba249c49688d7106a255c0628f1281df1acc35886af22fd033e06780ef02030e1450740ef81de279c07780cf0916124464c870a81df07d400280270202238c32486790baa03bc367845d0ffe1264184834c8203033c01386cb020225842dc85b28203009c543848d01e3099c35086aa81df0ccc35087c50ff1033e22e80cb83ea125a01ac03506ad02961c5927681170b6c11d82e105ce35aa03ec7e900d6063c33687e9030901ae3f484190fd2045457940438086173c4bf86310c5e176c30e8101091e1fec0e0838b0fc22882021c6310c3a070405285a1005224ac021807d0c5a187429f8c5b0116173c035828d024e02a40c8867880d7012c2d080291256010c03e862d0c3a14fc62d808b040e169c08081290b2a03bc316807d0c3a1684014892b0a7e010c62d808b0b2a081c2ec8563061e0c2403540a58bba173c2ec85db0c4a00a42d0892b00fa010c316861d0a7e316c045859b023216442b180290b4224ac045862d0c3a14fc2c882070c5e16944c5822119e61832045c7e719fe342c2908d0280fb176c2ee80cb05ee0fdc391827706fe0f040259045040e18bc03e808b007e01ac1888315014a2004067404387ee010c17b838b0c5e1874078871b0fc20eb2080c6310c3a06fa078c2070086411402582f70e4609dc045806b0622176c02182f70e4609dc2ee8207009601f4045803f01960dfc1e0862f100202941a880cf8c62169c2ee80f1053902962ec85db0bba173c2e88e2880d718c4316806a811709dc14785d90bb6168c18486f080fb0dfc1c586310c5e187421087e11601010e067804280d702fc03540438086381430e86311c7201f401f81c10606369c0658e1d05e20e2c122839b06120c1c7308d310dba015c11b888123d2267418283f91c9101f671c8e05019638742d0802912563944316861d0a7e18c431782a9055a100421080270906188a021c62d0c3a1684014892b0a7e18c43178043060600fc21082ad07ee0e2c3f2807d0162022c38a8e2d1bfe0e3c6bd408b84ee0e2c0138303007e032c01e8527021e383408087d11c8101f62d080291256022a021c0a507ee18b430e85a1005224ac29f86310c5e010c178803f08420e2c3f2807d011733fc67b8ced02361004601407d8c5e18c41788421007e176c2ee80cb078218b430e85a1005224ac29f87e500fa022c71685971c25022e2ed85dd078200f4293810f1e1a2f4203ec62f0c620bc421085a1005224ac065803f0c3a1f941b280b1073204140c68031071e043c03e84771c1901f6018861d0c620bc401f802909ba043c0818e3d051e1e1a021c0a507ee176c2ee80cb078218b430e85a1005224ac29f86310c5e010c03e808b0716)) (q (ReplayFast.packedGroup 6 0xec1ee8a2904f609e413e82391df2452c041916e8007003c8638003224a001c0188ef9223203d402890c70006001c00780311df20f7418e90ff00fa3a4a028d0c70006001c0059169001e3f741a480af1f3900c68638003000e00c4892800100761114148916f229601448ac821f01b23f72028c47b0765001e892800b000e45a2018c003224a002c8b480c7000f042c7ce400380020f740038003003b01ac5384003801645a40018ef900760a3c8b784df000e310c7ce400780063be4005916902123e72001c00100760f74086828d14e100060059169001e00ec1ee8f9d003a00040858109224a3be481a82f104a6016c0ca831121fe452c8ac871701620ac41868891218e48349d44001803a000402890c6800300ec0038ef9008e00747ce800b22d2003c1ee800105e20a3487f8d8d048620e4001867d0a3e1d22000cf9d001e44941a2889f113a483441d8d0f00022bd2003cf9d001645a4007803b00620254863808f224a114400384d709b6147c8fb9160811f00ec178808f21fd025600e805180a20c348924051803a0cdc064401d9f3a002c8b4800f00761d541ee8fdd015e151c07f83cd218e007477c8053257a43fc178912520962124842401d840e011c13d801c8017014477c8095224a47ec00540f588fe4562005c04900160f74524400b8016452c04a84872249032618c82cc8017014477c8095224a003c01d80c7052609e48b790c703ae468c8b08881110e20ec4298835054e3e7428f838500623c4c0648ff909ae002c8e7892a818f003c1ee8a2880a3012404a82cd012a4494007803b018e3e7408190c70dba03d40898fdd261a03f4057888110760142089c3dd00b6072a081c03b1f3a011c04a9125001e0f7413d891b2116135c27a916f22c21acc10b890f114a27fc18c8fdc81eb031c7ce8095224a03d4440883b02063f7407e80af00a1040e04a80c701ea484444d91252296003c18e915908f60d0a07ad1250dba452c0078c0b2786456418e8fdc818f00ec04a9125088a45bc36c80c7052209ec8a590c701b23f7407a91770da224949088c0b220503d601d8047088a45bc148914b04f6431c06c8fdd016e016c23486d907ba0e2c7fc8381227206c435f839b249a2204444831d0a8647a4466915912da1a1c2a0847b088e2b8206cc03b10ca220444491e9121e1b448bb838b1ff20e0489c839b026e0da434187b101e9031e04a83dd0316449204ac03b07ba025417880c71df20a341348a70818f40d401d80950606431c17883dd06d629c4147916f018e458402786d51f3a03641e1810281b302547ce8303218e003c28f830701b1040e1838c4301f63f72063c03b012a0bc41ee836b14e20a3c8b7828b22960c0c863800f1f3a1ec40814095801e00ec87f809505160a34147827722963be48b790c721e201549e78887111220d448780c70226458435984dd0df6481c35b8ff9071645da089c00f0076013c36a83c3240e3fe41c583c4818f00ec87f8095051a3be413b90c7001e4f3c440850d051e0a2c38b851f1f3a02c415a80c7062203660668fdc818f003c9e78885117a452c01d91591a2e0e7c1c0837f22ee3fe435b817f07c10146028803a812b40d41b5800f07ba005433880c71df20254511807d145e359c51588111459031e01d903506d60f745388f9d01621c5c00780c7218e1b749238ca11fba224402d8311241a06548ac8859073e452a063c03b002a0f740f784f6812b40d41b583dd14e23e7404780fb218e0c347ee406b801e0f7400a806b019e28ba047c00f082a02c47ce400f801e40d2028c0c7000600f428f90e922c1003e1d18fdd04960f74007805104d229c401d8f9d05e243fc04a808f22d102564118895108202bc2a380ff018e000495e408f84960f74007805104d229c41d18fdd00760bc487f88231122477c7ce8047040e1d5404a805f011e02a48c184d709ea45bc8b0873d007a1acc050c3d5095d023e09a808f089902560508479012a32d417a81c080a3003c01d805101b20bc487f40d98076003c1d18fdd00a23be47ce8823112a210411f405184960f74538836b176e1d143648728801f449401d820707ba0b3406c8ef9001e452c137825522de431c22284f70e661b9c18b816f06e2044a007c03b01b23be402383a31fba44947ce80fd04960f740e2838506f23fe489c8137040a00e407e8979015e47d441e8855001e0524028817d0141072e0ca9034838b0e1c12583dd070a0f5c27485c114ad03661d18fdd224a3e7407e82cd049600ec3aa83dd00a609b413882570062452c8b790c70d921b9c18b92b9070a036411583390cc6004497e83e5140e046206ccff907463f747ce80af0076081c3aa802719b221d40c3837922b20f744bc9139040a04dc40e884701b207140e587c31d110e8e1fd8ef9074644941de82cc87470fec77c824b061a431c12d914b07ba00ec5db8a711df20c34863805504a63e74183831121fe456438b80b105622244906823707460de489c43fb849600ec1ee80471b1a0fe609a801484a71b7418690c68077094c892803b060e0bfa129c33713cd043600a80798cda033c03c407f8a8e4212024c01503ea40d201dcfdd211e3e744f382ff0092043477c805301f600ec05783dd0606431c12883cd2786150c443883500fe135c2ca851f019904364f3810d0536) (q (ReplayFast.packedGroup 6 0x149c73c4087835e0502042c2b915b9020e0f9827280fb13ec03e816d005901f60b58151033d009e0b291ee80130014004822113161a8c00fc005040e082c00f4009810a009c00280090f76262a013c0090cb21f840028027102a27ec004898b132a005403e8669063601e62118c18804f00140048659010a009c3dd89950fc21b2c3be91bf060201e402e8c2f15ee020c13a85c71a6a03748bc81b902d203b41988d4e8107001400480270cb21eec3f0899513aa01f634281ea80f300140048659004e1eec3f0878b237e02144ea877d132a1b2c0d4869103c201e43068289023e05146588c2e80f319a42ac87f9241215c202ec0051871009e002898a80130884002c08700fa0224248805d13ce1c840028079004e005400481e5035e195c0e083991e021ea430887d30682020a044c0870112023c32c802700121b4c05d8366811f0224921807c8113021c0448009089e12641848d5b144102264bf85cf011100769c7801c81131934332805d004e0d9c9c786370a75021e02e8027069a01743b9807d80fa0224004808715be28842298d98810f024c0448009261e023c043409381120024182930e811f0224004807d15bd02260fa807d00ba0b4c6ec8305019501f603c800900fa113c24b407d801200140138657035e070403e87c11e020e64247838323f901f6004807d165e288203ec00900fa104424a808794420c248cc407d8012001402e8add011206bc043848f171501c612c8edc80bb01f40fa805d00e200240478a2108a646646cc83090929023e02e800900fa01c42468379035e1074044c7c71441020e64682bd162901f602e802700fa1d1c5e7407d80fa040424b8305093501f602e8743004e01c4004836117c635448758739077e330c1e786ac80bb223c22781db001101263248c9d0afe144c30190cc803b15dc2fc4009803a0d44004807d0d9e0074041805d0092411400a8d49000a195c01387452742123c3a180f1011218f43ae8073036a109c5858c91088e3b3c16a8e7a8113195c9d084730996038a041c02715c60d6c115405da32a012600e83350011007603e800500120074201849b03ca07c40f685b90b0a2bcc15b81c70109007603e80090d9e001428f8027002a474424a83ef06f20e1c1c2876307ae009401785f9044e024c5d5845f0ee21f4c4a440098012007456e400980fa001401385f901760c8c32b81bf011200740458613274243ac02487bb00120fbc1f2848d00ba2bcc2c282b71a2a071c5da4049804e01f400e80050bf202ec19180890cae022c009801b21d617dc19986a7017a1254447819b07ca09245c4401d80fa001432b802700921c842fc830321d60d441aa80bb134a06fc00e80150922184408792030eb901261a88027069a02140f281f103da005403e8005004e01242138082809301f40028049002a07940f881ed066e009c588827516e2065c5338b1500e602842e5408381da2bbc0e38a4080fb01f4042802721d6020c1f7808f13ce0e1c1c283d70b8206e458c84e903e2295c17b82de811f020c0138491176e145a041c08306aa020c875807d010a116c1a88337002a009c2398427012a244c52e8cc300e6028406381e5011e038a063c51b004d02868c880c5109d025600a8027084e117424b81e5162209d4649408f89963182041cbad092a126c0f2843521d601f4042847308ba038c0da8a5d122609d426588a110ce105a019c0330a8a481a03ec793004e01f43c485b1267d01f632c89331ace009c09e830306a20d5400d92cb267e01c41278f5280d73c040d78f7080a317340fd816080930cd4015c01f15ba0bfc0158009003a12440d0402b8f8200aa01cc70f231a0b54262401f803e0be417e801513161a8c29b89c90846275200fc01705f22b74538898b0f761a8c00f81bb197e11bc2f487fd062a3a6a00fc3f304b9005e17f80390a5a15fc17c8add14e200c422b866d011204d43158017007e03b40c2803b12ca0f9c033811b0622120c1ec91c52319005e17c8039026a15fc56e8a7108ae465c32a86150d46007c104801701460a941e380ed12ee277c4f481f7132100e617c8add05fe1d0439d89011376174c2ea8493232e19b40de818505421a7c2b785c318e600e44058c6e807703b48cb8c3918563094272803a80830c9c8e582e2807f0a7423880668077115c57b4039848e0462018c03f144e0b54020401d97161244004400f85fa07042b38459096a12ec307400796862d145a483e3168d000e7ae82d9214500061ee8001002a000c0678a49002a000c3268d6700020f740cc4003802a19b40c28001800644940008fdd01fa3e72000c00122ea0fac001c049000245d4003800f1f3a000c863800122ea0f7407f80fb22d240d477c801d05e20a3481190ff22de0c4c018873d146a0e1c26b84f501de458401e80a111aa47cc9a083791a2d00c68ac800122ea408c8b786db21fe02bc02b8201127a491c11988b712961a04346868b1102221c28693411a2e0dfc1c08ff922ee00e4413803106f2452a018c39f0f5e1e140a383e0803b000464c9174801f00048ba83dd14e2003c77c828d1931003e7ce800122ea03ec003400b826a03b2003c3151fb9000e000830f22e900061ee803b0002000c005800704ee0124538400b8006000401d83dd001609dc00e400ba24a002c8b48003001e) (ReplayFast.packedGroup 6 0x18e027866b0052121403180d1002e024c098824b0196136c099cf97059643e2098c0d1009e00a456e86cf02570e7438440d18066020c05cc64b002902ae32c832a80c700a456e91f70e4a37a2027c033025e00a456e86cf015a2ea417d817b009e018c8fb8de906ca181449480ab01a204ac461813b02aa02e40d8412b80c60e9a068c6210e3a17340ba406382f600a456e80330a6a0054041920f125500a6019872100c603440bd812f0d9a02dc8d083330bf214bc08c80290475041e297811881a31c8401980f9002a19b42c691a1074e1b2c4718184816b1954041cc23002901f68d0806f8b1a0052031c03300c60f6c099406585fa0052031c0330d861c848d0858d001100ce0718083002a07540198589002e0fe408f403381c6020c446803300020b34190806302de0cf47bd9127018a1c4c00a8135063231840768065100e01cc0378d3e80c7038c4468033059a02dc09380148067038c0418063111a07540198add129e1c8405b80d1058618ac1d3403381c6020c0318033074d018e6ed810719ed00ce36780e312fa468438e839d175207542e38083111a0bec00a90730c9623444d9920907320e0405a838700c608bc38282350496088c26b8e5b258e01f403281d100aa06bc196843500660cf4083806b01ea0364080810d01da33d47c48f670c82102c0b140339fde444c019911680c700545d480e3010622340ea8457026a06e4339811f002e21dc0318508823f01d4076411982c218aa041c88d03aa3b6465d8cbd1cf2020c16e82cb00023aac7668721016e0b0c08c81930d490466296862b160103fe3dd866e81533a5c81984dd205d027e76c81c92245020e76c82e51cf1019675e90ad020e3d7202fcfdb09ba3f5a022cef7215e3a1a003c009000e4b2403289e70106193409a82fb0372011423c805b00be027c08f8d810d9603fc96380a881ff4b240d781ad026a03fc519846b0f4a155408c40a9810604d415680a8813f04d4298812b05fa02a2003c64d026a020c96482fb0372011423c805b00be076c03289e704521184003405f826219dc30480a8800f4b2403281b902be020c17d804508f2018402d805f15ba279c390872f0c9a18dc15d8dbf0fc21a641c48383131e19e48f382611b46362c0c587551cce001a041d2c9035a0bec0dc815d2592076c0d7863700ca2b744f381ab026a115c17d80110106038c1dd831906420c74194809f0d2a1b2c36188bb0082281c07fc0ff1355027e17d92c903b606ac008808301c6019456e81af0c9a0eec18e83290642115c18c81ad037219e40e985d5032e04641bd82c080cb01940dc92c903b60e2c2ab82fb0e6a11e431b81350cda20bc2ea8609015203e417e89cd013e05dc0c2409f859a42544c6406583721cd496481db070a0bec23c837f0356020c071831f0776019409a864d0cf2368c04f41db835e06b40dc809b0e6a1c8c11582150599075e7fb915f0b5e45ca0e5ce111d0d072626e911e83673bec8b184dd22e1067e75e90c109ba43120bdc50702f6005a0ccc129037105061998edd0585043e26e801681c7067c0a0810f12ee038c0e2414182822bca0b9c22913cd05063368184821f0664087411f93ce365456e41199a3a05ca089c609002d038e21a8a6101c611ac232811281c711940d98a1b01c62984520843508d604d40768165075e217c434886b0dfe247445a813501da0f64471877d0f76180434286a308c2349c3fc826314ae1e5c06e8eed0f66075c1d440e3836610d4530846b08ca044c50d80dd1482038c5bf411391c61df40d987bb026a03b40898141023e1a143518d270ff2046452b85d50bca2284434886b0dfe24744308ba31dda2bb46548017094a2b920e3c321062a2b72075c15902a603ac0a341c594da238c365920b048a4a020dece1f0205001600282e8800f0014003403b800a00ea0ddc0050b2500fe002803e836b00140de41b1800a0e420c7c005031d0456002811483430014551419f800a17aa04fc005013d066e0028392832f001414e4041800a01020cac0050661062e00281fe830300144b2417f800a3e4a0b7c0051f7105b6002893882d700142f74167800a1cda0b0c0050a91054600289d4829300145384147800a07f20a0c005146d047e0028a3e823300145224113800a2862087c005149104360028c2a8217001461d4103800a2d32080c00515ed03fe00283f481fb001423840f5800a30ba078c005187903660028bf881971b9473c8ed91d9a060477d40c79b1624a2014c5a1005224aa035c005184d005e62880cb002e2bec00481b300d5005e00b8c53171a032a00bc0171802032c21c89df018e1eec32c8009026a238c62880ed0efa18541ec83af02ca23e4036886b123a22d406c80dd050e2bb4116825f16aa0dbc19b80e306f903665cb80c781b2315200bc017001102f61d384290179005e7318017188e036462a8c51019603c4332881118a610fc18d406b9022314a00bc0050196036462a80f108ce2bec6288a4f018e31144088c53075a01ac00b40c78196031c08840f181b2127c62a40ef88ae0022071c42308c103661f680ca819f199420240cb800a3092064c1c9241e180c32887890a62287a063c441087210f462a8e1b180102f63988000814319b4004409582ce26c2049d1211db2136c88f408f8a4e13747cd40899de6)))) (q (q (ReplayFast.packedGroup 6 0x43e418a8311119a06cc04b915280ff01fc0a4828b0292092c07180c50182020c8608fcb218a42e43598315060e0c444ab90c9214642fc46a88dd0db21c5c8f9892d056a1bec20487af21660e0486540838292092c07180c100aa020c02b8fdb229243f418a831122e21c5c9e78881110e143441a82b5240e2c141bf8ff6810701540a4824b01c60314060892f118e2204443808f1fae4514286883521f20c54188920722c6454c7f9871706fe0ad4204913280ff03e40908fd71fb615ac7e54045801a00f4008800f01f6038c03f804502f604a4041900501f6310c4564083801e038c008808302f5027e00786cf051e018c037812a81130a3c00ac6c5002901fe00186cf0022003c580862701720c141a9822b0026084c0378c3507fa0cfa001c015002201140bd8003000200f4006800f00fe005c2c780e30292092c183809300ae03ec0628fd7118e3f2a03fc0450006003c006801100fe3e5c044808f81c603ec1838fd6811300440bd800f010704a4054407f807a0044022819f136605ec0018001001a003c26e808f1f36015c090834b1fb6316c03f825b22920e141c381d680ff00440078309019a06ca02bc0e301f60c1c7ed4045801e0a3c0a4801100530054147870d186e163c304813e8007003c001828f02921b2401481290e8900a60078003051e0524008800d0002011417684db0052005a001c0110002011401e8003001a470c6de40459f2e0b6487c403d801e09dc1818149008a00f4094901c809b136c9be807e808b003c13b87230292066401ec01100990036008800f001a0934022803d1d7a3a5c094804d846a05ea01ec045001a3b34101865d049a1b3c0088ef3093a39e400780831dbe015c77e86bd0ee200f47468723070a08341258ee702f63bdc09086db1d0e473444091e912120aac4ce403d9dfa1dc40088ef30d7a1b3c24e803d026e01342d7851f029a171c42d8efb0e2e1d9202bc0831dbe011473c800d1d9a02c4101824d00223bcc24e803d001e0e2c1c38e8d1dce04dc1cd808900ae3a1c08e8e968113209c44388af1ac608da041c00d049a0e04006824d06fe3a340228ecd00223bcc73c800f009a148c0cc8ef4809b00447798efd01f202c401e91150961011673c800d1d9a02c412680111de6003c0718149018a092c147827705163bdc75e8ee70db60134743831506223bec7788717073e2164440850d11ae0ad40228bfa809b003c006824d02920a3c77b82771d7a1b6c0088ef30d660a2c773824b1cf2038c0628ecd0162080c24e803d239a015c44091e911ae20740268efb0626020c76f8bfb133a04dc77e838b1d19020e00880451de5013646b850d04060044779849d0e2e02cc48483631dbe01161bf83811d1a12c477e400d80223bcc73c803d001e0c1c743800d06120c0c77d8ebd008a0524125828f1a123aaa022c00f009a0c1c743800d0e420c0c75e805706123bec118851f1cf202bc0088ef3007a03e40228ef50a8e036c6248846808b020c007400d801e00440bd8089001e0d4c1258ef7009a003c1838e870e42082c181830506123af47788efb0db60114444890f119a00543f7800d08ae1a1c77e8543069e0b6c3ad40898292020e0948e96809b003c73c800105d63aac00880891de600544d9804d051e1b240a4822b0696004c0258c5b024e3a342d7926f1df9013600a801100020224007817b1dee01340a4834b0b1e429c62f404d8002003c73c82eb1d560c0c75e80111de61ae4125828b1dce1ec41638925242201161838a851d0d00460078011000201340a4824b010639e432e82eb1d5609dc145828f1d7a3b9c18380448107003c026814900220004041809f05fe09dc145828f000604147cd892f1112243c35793b7058d027e041800f009a052412580110002024e181830506120c1c7ae8f951f3e3c6c38986dd09d64f0a041c00f009a0524071801100020bac07d8093014e09dc145809f060e3f2c02a8082814f0c1c28c409f860e3f4a041c00f009a0524125801100020c1c7e2828f01063f6a049c04d0022000416c800f0292092c17f827705160a3c001810521fa0154041c7b11f7d01ee094851680cb3e7c1759090809b019402683db0371019603d802900ca12fa03dc3db0b01004603d83a70a620f24008407ba37e004636680111256130c25e8013009a14c429a852f00f61c840a0407b802e26ec015824d09be0ec40ee8156809f428c1688f5c80231b3400784d7009e14c427983a7073a12dc8d0862723e237a40ab80b90b9a1c7c513824d0022004c017807b0c72020c7a4809301c6052407d824b00723ffc18681d1208e03dc49780550b06221c0a3883502fa0202049c00f02523ffa041c4d7001e189c2e3807d82ae093413586b50ec21b646c7407b99f236ec1688d74809f01ec29a804e80f70e9c05c804fa4fa0052019c8dd10f6086a014cc9b0029003e00a800f006607cc03d400f80522b74007807d158e01f400b8029009e0c9404f813309ba029a03ec00f00c600ca027c00f0066013c031c58f0029013e0198029001e2b7436781dd00f9003e0148033025e013c03180930106154c0728add1256056c29a82fb0b7e16dc00740838126018c29a80830065024e014806300662b7404981e90029024e01980630052024c05a801680c7018c1d34093890a024c09984db014d) (q (ReplayFast.packedGroup 6 0x17c40cb829700663d2c7af8fa91f4a3c7473d86b5006900ce00082e71d5a03ec7e340058292017c6fa81fb0a6213442cc8701099a362c28492c3000a17c200ec003002a0c143e087bb02e2002422b81808007005493b838b0f1200543de87c124ee0dfc18283030612084c3dd86370416017c00190450e461b3c4be80e300a2092c147828b02b246fc6c584d104820074298923f002e166422b8041002303b406e8075002100760638142802b00540044003800625f200ac05f002a05240f98dcf04321b4a00ac30504960054000820b038a115c332805f0fc61f8439083b5053e06dc1c586390bb60e0c1c4830323fa010408a82e719f50056332820b00be0a6c1468281002a1f8c3f08721003a0ed43658dc9036e10dc18481d8802b007c02f855b0e420ed414f81b70c720054718402985160a3c189890301f9008e270800080430004010805705aa3b4a010d1671f5e0b54887401f804600a40108665003e05242b280330a2601a407980630056010c112822308f21912031c309060e157a019c063002e008c0718029004204d40768075003e15bc637810d07b200cc18281c5074100ce0148023029200ac145828d031a0002010c063002e008c0718579004100a600485652516079c09a8063002e008c071857500d6317c0768afd00ea0ebc4058c051a5a318a011c56500660c1c037812d005200cc1838003096e018c2b281f30296199c1da830900461584269815c80df00a4019872102460a7a019c0330052018c00b806f0d861b340388123069901c6000807100ee136c84c82cf221901de3af800080e3045c000406f800600a42e3803323421c7c03185651aca052c01bc1f3069900ce1a9802900061b3c8d0871f0b8e018c2b28d65029607cc3a340298006018c00b806f05fe47dc019870d006e00a2019c28f051a00a6000802906ee00cc26d82d7221901be184800300c604f4011c20b0aca004c01180e103e6373a032c7911255018e004856524fd017e325800880af3eac73f8faf0a0e043a02ac583002d013e43a8adc808310d40cb896d0081013689d8ee109ba44f2022c0711e0100f60d78420806f048c5e740339e1e136c8be402989be136478282d71da1005668182e70ad100467708ee907363afa007c15d0acd00361c58cc680070bf40044001802200340018001006600a40268fc501f602bc01e803702f626ec361800f208e01143b0834904960052007c011006e00040bd9241001d00de0268003007a00cc00680291f8a03ec0718037001d00f6019800d0052000c0268fc501f6038c007803d000101360008011001e013c026805500a600540bd4055809a0d4c007404d80aa0134027802900660034008800315b6003c071808f01f60c0c18283090d823f2c7e98fd51fbe282c5be4055809e00a4019800d0022003c02a80e30292023c07d80c5053209fc7e588c71fb50156000804f001e00f601e805382520076390829f074e14cc00e404d8002013c390802900660034008800315b6003c125825104220524181830914f6072c86090c9046202bc28f806f009a430a027c0330002000c006800f00a609ac12881f92482013a029c033001a00a4001918d01f6038c168801121f21b0456d800f07ee26ec01bc12917c900a6019800d0022000c56d800f060e0c340e383110ec2019c014812101c60524125803705a2013c87c93cf0d82282a01bc24b018a030456d908920ae411c38b8055118e4f3c0fc8881110a221c14c850d11ae22f441a811b056a0e7c2049075006e01d49174037895a481c35e8fe30706424a014c0030002003c1838033001a00440bd89bb021200a40714033801e00cc78d830d001a000c7a48f5d04a201540198f1b00223e5c3608adb038e3e7c36e902a806700447cb80031e921b04000800d15b6003c01b80f90292092c019801709ba3e6c3618c6d1eba0d5c7cf8309008b171c01586a08067003c01b80f90292092c00680111f2e000c7a486c100022b6c26b804505063d7401984ad0a3e19ac1ab8f9e808b003c01b80f90292092c00680111f2e000c7a486c115b6086c007800d0022000c56d8f491f3621cc908892f1eba0c0c187807c806f003c071803701c600f60088001001e05ec014c35300290006006801100062b6c007800105fe00a401e855b09b6015c183907d0a32014c022405780020bfc05381090b5a477c47a84db0a42403c1848064807b000c006800f007a01ec17f80e301f6029a022cf4905fe000418183091eba0194128821d279d00f60008011000600a435c800d15b6003c01e81210a323d2417f800106060c247ae891100c900f600182ff0002003c0a4824b012500de0948f3480533e5c17590888007000c008800f00520114044817a8053003c19b820f00061cbc01482ef1132234c006803d1eba015410080111f2e00dc24e86cf0292092c147828b1f363e2c179892f09ba1b6c359851f1102221c44491a111ae20d44878711013a020490386fb121219043bf857a808b000c014800d00223e5c04f8f9b09ba018c00b4029801e0044006803d008a015c14780290291015e008800f02f601fc0cf80570242017a02bc011001e038c03b807501820314041915f00ae3f6c87e8315062206cc38b93cf1102143415a8b0506fe0e047fb814f22e5020e008800f09ba24bc0478fd71112) (ReplayFast.packedGroup 6 0x15443c5878f039e1a6c1e88e1f0c32078c1514015801a002409a80ed00220004471877d172e037400c843d001e27ec4e480150c0226d407181451c750056104820713f627241d788f900da01cc43589a1123a004e70f8e168023000400487c105662342003c685000d00360048991001a003e0008460801b00cc5894007800207ac6b340038b12005a000c00100061e4a000c009000e0004006800f0e420b0c00a86650176004c00d83b90006017c4808135014626942c485830a0213bc4be839d0d96022c8d687e111c6004414282c5076e115c07e4011801e1c8400682c30036004c0008007026a028c0018015120216244be89a500221db497f8018802b18243058372801f0044000800701c6000c02f8add064a011c007801d001219d490786090c16005c960892b09b2089c046400f801e000c56e86cf0002011c11580ad17520bec003805f0fc20e2c00485670372018402d80910ce6257c00f871b0029007e001800105f61a64374898c801f007c0018add0d9e0004023822b04f602b45d482fb00be18dc2e680092596003c339805b12be1ba4197401f80062b743678001000e017c00d801f0c6e1efc00481c1026a1404954401f8036000c56e8001008e0bec02f87e10716159a00ec48506760b841648f6c8033037407683cb07a60172008c00300021b0c222808b129e2b743908011234214b43158011000213fc001844515ba253c045800700be026c30980ff06e500460018001088a2b7439086c32342253c003805f076a0a7c0c8800d01364a8c27c8372801b000c0224005826a0022000c0030022279c56e8721001a468436587a900021b0c7a2805f0fc21eac3e08004801b000c00889e715ba007400487410e42140400b809b016e0064000800701c604d41ae803b00ea0cf4006401d800600444f3801d0a5a022c08c401d800600444f38add000e038c06f80b7008a026a00cc0030022279c3a0805f15ba253c04582fb0a2600242bf8069186a173408386128023004402f801912fa029200cc009232e0044004866500be00641eb8b610e460ed200cc2230092058400b801100be00641c58065076a2d8200cc0110002001c07180030f123bfc2fc8135007600941ae833d09060e1476b40118006002416686cf0002017c00c91a10f7e1f841cc83870dda004400040198006002400086e5000e038c8cb801700ea004609a835c801b145473940078022000c17d800d000e4b2c39a81ab038603a2006c3590007000c004400580f20172001c003003e001401582ff073a12dc01889bb00be115c09a800d01c6033c37a80ed003a005c711859500ea17fc0ab8543003200fc0c0816b00ce0c4418980390ec2158c26384d3004219843f6803302ca035401a925d10d6220c430802309c6062401486b30f62077a011c0e3005e030c0518022806b03b4071801700ea06940d392a5180a0314011402982ca4974014886b10a2208448591931b1100ce587880b020100a60b2925d10d6218441081830b3a167c0a64021983a325458983af01e10066471876b0d9613f400c401d800a000c00e802b05fe1bd40068149049600c406784570cca132425b805f06da00840ab80290fd21eec5cb88e3038a18e404382db06220c4c18581b70e2200e43b08f09071a1b642f482970eae336c00089410156475c906802f256e4f0c79f82d5207d00a6071818100ce0c4401c91c50eb6202c08080d702190086001801f000a007401582ff0dea00c400680cf0292038c22b8665073a12dc19b805f0d860a6c11882990b9a0004904811b024a06940db848302020434035839501ae03145cb81811c5d00760018005069900360018037000b00140dc800d029200460f98008801b0d4c004813501c609dc145824b001a411402f8005038206a40d686351dba49dc10387e1070200742f385e50782008400b80290e760b6c020818f002100a6004800524ee017c0e08635035a0d4c00e80210ba6240410385950446134c0074021840e088c1c7401d80120a3c0069045000a49dc00e8609232e41cc284401d800a3b7493b805f0fc20e041a98009026a038c145828f0496003482280010d9e07040d481ad040e000c00f8337002e01940108019008203b403a818d0446003c241810100ba178c0ca80d302f1006634e82db06220c4c00ac73b1b49003602f8a0d000b0e2c3c4800d0cb618dc319804b040e000c82287230d9e0d4c13b85cd02b2054c00280eb028e02fc34b84d50059001600687bf0e4646fc10386cf0b9a0a2c147824b208a00041c5800506fe1eec00184570a02010401480171256099c02682d508021bac60c400580061f041bf803c8007000c18283b91bca017c31a81c10c660e0c3f04003802a18dc3df87bb0f82196c183830906060c14001801d0fb2001400481f30292038c02f84570cea015c2ea85d70c122b5c0a182310069001600a801d0fb2000c109801b24ee196c18287bf0f820c0c18483070f7a1eec105805301c60524125800508ae04d433980510d860a6c00c82990c3204e400b83970066047c73b84b3008500ce0c0803280af017c1f880c880a3007400a805304161f043de8213060e0c2418180030fb2001422b81490496038c18287bb006a0e5c1f385ab0ea607ec02180c518bd010e0c08f4b1ebe3e347ca923b09060f7a01ac24b00be))) (q (ReplayFast.packedGroup 5 0x19ea005c01b01ba001c00e802101b2059c0058649114221ac43080270047044c00186748043007432481510002042c002805d000e006c06e816908ca335c09a8d99267603b415f8375030e12e407a87810c860aba00ec05d003604d40ca401b803600040858005000e016406c8015003a04d40d040158c9a004433c867b12c2044c00a801701ea0434073806a803b006c002805901b20004085805d000e007408684e50226007c035800312c5007e3db8346803b2464002401b800a1e940008007001a003c64981350c9a03b4300816507b2016460d81a7075e10e49a98075028a044c33a856500aa000c6388c6101ae144493b92ba802f163407140158b0e038a008c1f301c5003e002800f00b2204406e800f000a001c00680f9002246e40e691c48023003c09a80ed000a0034000886b10c2025400b919718be02f424f400f826a03b4003800d001e037400c843b084a20443db8489081e0cf429482a90cbd003e003800f087210ea007c007026a03b44088c19034e10943db88f910d222fc206835f026a03b400289fb001e31f43018e150891003e003800d000a13b45b883e71e7500360718007000a00040048945085a320c3268c9b03e6175400b800d19260a546388c7f04ca06fc3aa8a94801b00240718c9b002e07cc32682fd190610b44088c6f18fa317c0df80e70be5001e080800107d100160dd8001800200140508184800b196400881510012001c4714001800a00440a88001001e0022000c0110012000400686df0075003600e87c1030203e400680ed0022036445087b500ba21a40d3801b001223dc470865902ca005403591bf01ea33ac0868e27002e05b403a91ef17461ec4273401d8022005400680ed02ca006c47b800900ba302408186650cb2054400081bd237e078c07a8085009e05cc03587e10efa1e2c34c8eed047a12940bf86090c320db426780991a2600b200dc0f101da059400091c911624b3406c87c10896128c25080dd06be10d43ce801907490056008800d000221748e488b100ba0054078866f0f3203b40b292cd01b21f0422584a3094203740ca835f086a0e9200ac00501da21748e48011001a005406e87a52416016421a88a101b100560a8800125a618fc06c40118022005400f800d001204d407688f910d6218444188690dfe006c00a81b50cda061400091bf0956007427683d103c6143c70f84f1009e01b40b986f30c320ebc62f80170aea068a00dc00d0022005400d801f983a202c60c401b81ba06d48df801b003b32044058c7c803700243368185026a03b447c886b10c2025400b80010796059432585f509da4a1c0c4814500da) (q (ReplayFast.packedGroup 3 0x306c30083af11f21e6c4da806d00ea01cc435814502262dcc48e88b5050e0e94116835f0cea000c02a8c6118e204440f1819b0efa004a002c0070016003400d80dd02d2000409a800f01da00640088c61000a21ac43091ef0045001600d80dd000e002c21e800d000a00048d380d301ae11b46384011800a147c00b400b8002001c085800b002a1934008938f01b1002e326800b000a017400d80dd000e007409a819501da005c33a80d9033a044a00ec00b00d60004085800500ba006c06e8007026a0654076801701b2059c450801f10d60434430802700a9005e23281af075607342ed872a8017002c32480170022) (ReplayFast.packedGroup 1 0x1de002432680070016003400d80dd087a05a40008005026a003c07680191926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36594 : (runProg 6 (evenMask 217) (s36594,get4 s36594 0) p36594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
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
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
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
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [18, 20] [40] 0 0 (by decide))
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
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have good : Claims4 f s36594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R Z7299 u16 16),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,(R (R Z5721 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z6514,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z165,Z3500,Z7448,Z165⟩,⟨Z1021,(R (R Z4948 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1636,(R (R Z5859 u56 56) u120 120),Z1636,Z1636⟩,⟨(R u49 Z2491 49),(R Z6729 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z359,Z3716,(R Z7602 u94 94),Z359⟩,⟨(R (R Z1147 u70 70) u94 94),Z5297,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1883,(R Z6076 u70 70),Z1883,Z1883⟩,⟨Z2664,Z6863,Z2664,Z2664⟩⟩,⟨⟨(R Z586 u16 16),Z4103,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1342 90),(R Z5451 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2079,Z6332,Z2079,Z2079⟩,⟨Z2958,(R Z6976 u70 70),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,(R (R Z7353 u16 16) u94 94),(R u65 Z27 65)⟩,⟨Z922,Z4788,Z922,Z922⟩,⟨(R Z1517 u94 94),(R Z5751 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z6558,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z188,Z3548,Z7489,Z188⟩,⟨Z1037,Z5015,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6775 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3769,(R Z7654 u94 94),Z389⟩,⟨(R u87 Z1190 87),(R (R Z5323 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1955,Z6124,Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R Z6897 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z616,(R (R Z4298 u56 56) u120 120),Z616,Z616⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6374,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7007 u70 70) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,Z7399,(R u1 Z44 1)⟩,⟨Z971,(R (R Z4855 u56 56) u120 120),Z971,Z971⟩,⟨Z1582,(R Z5787 u124 124),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6594 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z250,Z3598,(R Z7532 u94 94),Z250⟩,⟨(R u87 Z1084 87),(R (R Z5052 u56 56) u120 120),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1780,Z6002,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6800,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3821,Z7718,(R u65 Z449 65)⟩,⟨(R Z1222 u23 23),Z5372,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z1995 u70 70),Z6196,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2777,(R Z6933 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4500 u56 56) u120 120),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1410,Z5667,Z1410,Z1410⟩,⟨Z2206,Z6422,Z2206,Z2206⟩,⟨(R u109 Z3141 109),Z7069,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7420,(R u65 Z118 65)⟩,⟨Z1000,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1000,Z1000⟩,⟨(R u87 Z1609 87),(R (R Z5833 u56 56) u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6690,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z330,Z3652,Z7575,Z330⟩,⟨Z1109,Z5248,Z1109,Z1109⟩,⟨Z1858,(R Z6046 u70 70),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3868,(R Z7778 u94 94),(R u90 Z505 90)⟩,⟨Z1267,(R Z5400 u124 124),Z1267,Z1267⟩,⟨Z2047,(R Z6276 u16 16),Z2047,Z2047⟩,⟨Z2827,(R Z6959 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4608 u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1437 u26 26),Z5701,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2236 107),Z6464,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7175 u16 16),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3270 64),(R Z7321 u16 16),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1477,(R (R Z5734 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6526,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z173,Z3506,(R Z7454 u94 94),Z173⟩,⟨Z1025,(R (R Z4962 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1646 u16 16),(R (R Z5864 u56 56) u120 120),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2496 49),Z6742,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z366,Z3735,Z7608,Z366⟩,⟨(R u87 Z1178 87),(R Z5304 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1887,(R Z6084 u70 70),Z1887,Z1887⟩,⟨(R Z2677 u120 120),Z6870,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4115,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1349 90),(R (R Z5469 u56 56) u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2086,Z6349,Z2086,Z2086⟩,⟨(R Z2972 u26 26),(R (R Z6983 u70 70) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R Z7358 u16 16),(R u65 Z31 65)⟩,⟨(R u90 Z927 90),(R (R Z4795 u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1534,Z5766,Z1534,Z1534⟩,⟨(R u109 Z2320 109),(R Z6570 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z192,Z3555,Z7496,Z192⟩,⟨Z1042,(R Z5026 u124 124),Z1042,Z1042⟩,⟨Z1746,Z5976,Z1746,Z1746⟩,⟨(R u113 Z2520 113),Z6783,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z399,Z3795,(R Z7658 u94 94),Z399⟩,⟨(R u87 Z1194 87),Z5358,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1964,(R Z6134 u94 94),Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R Z6908 u70 70) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4326,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1385,(R (R Z5505 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2155,Z6388,Z2155,Z2155⟩,⟨(R Z3047 u124 124),(R Z7013 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,Z7403,(R u65 Z65 65)⟩,⟨Z986,(R (R Z4864 u56 56) u120 120),Z986,Z986⟩,⟨Z1591,(R Z5799 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6614,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3604,(R Z7536 u94 94),(R Z269 u14 14)⟩,⟨Z1097,Z5196,Z1097,Z1097⟩,⟨(R u43 Z1789 43),Z6008,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z6807,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3830,(R Z7736 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5376,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2012,(R Z6240 u16 16),Z2012,Z2012⟩,⟨(R Z2781 u120 120),(R (R Z6937 u70 70) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4538 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,Z5672,Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z6432,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3150 109),Z7078,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,Z7426,(R u65 Z128 65)⟩,⟨Z1004,(R Z4902 u124 124),Z1004,Z1004⟩,⟨(R u87 Z1615 87),(R (R Z5839 u56 56) u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6713 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3671,Z7583,(R u87 Z336 87)⟩,⟨Z1113,Z5256,Z1113,Z1113⟩,⟨Z1864,(R Z6054 u70 70),Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z6840,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3882,(R Z7783 u94 94),(R u43 Z531 43)⟩,⟨(R Z1278 u26 26),(R (R Z5408 u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,Z6298,Z2051,Z2051⟩,⟨(R u87 Z2832 87),(R Z6963 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z813,(R (R Z4658 u56 56) u120 120),Z813,Z813⟩,⟨(R u90 Z1442 90),(R Z5705 u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2240 107),Z6476,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,Z7216,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3277 64),(R Z7327 u16 16),(R u65 Z19 65)⟩,⟨Z896,Z4746,Z896,Z896⟩,⟨Z1503,(R (R Z5743 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z177,Z3521,(R Z7458 u94 94),Z177⟩,⟨Z1029,Z4992,Z1029,Z1029⟩,⟨Z1668,Z5868,Z1668,Z1668⟩,⟨(R u113 Z2506 113),(R Z6764 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,Z7619,(R Z377 u16 16)⟩,⟨(R u87 Z1182 87),(R (R Z5308 u56 56) u120 120),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z1892 45),(R Z6094 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z6876,Z2681,Z2681⟩⟩,⟨⟨Z602,(R (R Z4238 u56 56) u120 120),Z602,Z602⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5484 u56 56) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2096 u120 120),Z6356,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2991 90),(R Z6997 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7364 u16 16) u94 94),(R u1 Z36 1)⟩,⟨(R Z958 u23 23),Z4804,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5779 u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),(R Z6578 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,Z7512,(R u1 Z200 1)⟩,⟨(R Z1065 u23 23),Z5042,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1756,Z5984,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6787,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z403 u70 70),Z3810,Z7683,(R Z403 u70 70)⟩,⟨(R u87 Z1198 87),Z5363,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1981,Z6154,Z1981,Z1981⟩,⟨Z2754,(R (R Z6920 u16 16) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4356 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨Z2176,Z6404,Z2176,Z2176⟩,⟨(R u64 Z3070 64),(R Z7023 u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7411,Z88⟩,⟨Z992,(R Z4873 u124 124),Z992,Z992⟩,⟨Z1601,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1601,Z1601⟩,⟨(R u109 Z2361 109),Z6638,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3618,Z7552,(R Z273 u14 14)⟩,⟨Z1101,Z5203,Z1101,Z1101⟩,⟨(R u107 Z1827 107),Z6022,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6811,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,Z7749,(R u90 Z488 90)⟩,⟨(R u87 Z1232 87),Z5380,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2020,(R Z6252 u16 16),Z2020,Z2020⟩,⟨Z2785,(R Z6941 u70 70),Z2785,Z2785⟩⟩,⟨⟨Z752,Z4568,Z752,Z752⟩,⟨Z1422,Z5685,Z1422,Z1422⟩,⟨(R u107 Z2227 107),Z6442,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3169 64),Z7112,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z147,Z3467,Z7431,Z147⟩,⟨Z1008,Z4928,Z1008,Z1008⟩,⟨Z1621,(R (R Z5848 u56 56) u120 120),Z1621,Z1621⟩,⟨Z2476,(R Z6718 u70 70),Z2476,Z2476⟩⟩,⟨⟨(R u87 Z343 87),Z3684,Z7592,(R u87 Z343 87)⟩,⟨Z1122,(R Z5265 u124 124),Z1122,Z1122⟩,⟨Z1873,(R Z6062 u70 70),Z1873,Z1873⟩,⟨Z2626,(R Z6848 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z551 107),Z4008,(R Z7788 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1284 90),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2058,Z6312,Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R Z6967 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4694 u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u90 Z1451 90),Z5709,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),Z6484,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3237,Z7234,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z7335 u16 16),(R u65 Z23 65)⟩,⟨Z906,Z4774,Z906,Z906⟩,⟨(R Z1513 u94 94),(R (R (R Z5747 u56 56) u120 120) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z183,Z3533,Z7469,Z183⟩,⟨Z1033,(R Z4999 u124 124),Z1033,Z1033⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5872 u124 124),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6771 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3763,Z7647,Z385⟩,⟨(R u87 Z1186 87),Z5312,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1930 109),Z6116,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),(R Z6889 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z609,Z4270,Z609,Z609⟩,⟨Z1361,(R (R Z5495 u56 56) u120 120),Z1361,Z1361⟩,⟨(R Z2100 u120 120),Z6364,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3005 43),(R (R Z7003 u70 70) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R Z7378 u16 16),(R u1 Z40 1)⟩,⟨(R u87 Z967 87),(R (R Z4845 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1575,(R (R (R Z5783 u56 56) u120 120) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R Z6586 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3582,(R Z7522 u94 94),(R u65 Z233 65)⟩,⟨(R u87 Z1071 87),(R Z5048 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1774,Z5992,Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z6795,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R Z7701 u94 94),(R u65 Z434 65)⟩,⟨Z1212,Z5368,Z1212,Z1212⟩,⟨(R Z1991 u70 70),Z6176,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2760 u56 56),(R (R Z6925 u16 16) u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z4360 u124 124),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1397,(R Z5660 u124 124),Z1397,Z1397⟩,⟨Z2201,(R Z6414 u94 94),Z2201,Z2201⟩,⟨(R u45 Z3121 45),(R Z7058 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3418,Z7415,(R u1 Z102 1)⟩,⟨Z996,(R (R Z4894 u56 56) u120 120),Z996,Z996⟩,⟨Z1605,(R (R Z5819 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6676,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3635,Z7571,(R Z321 u23 23)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨Z1849,(R (R Z6038 u16 16) u70 70),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z6820 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3859,(R Z7772 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1241,(R (R Z5393 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2038,(R (R Z6260 u16 16) u94 94),Z2038,Z2038⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6946 u70 70),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z773,(R Z4580 u124 124),Z773,Z773⟩,⟨Z1432,(R Z5695 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6456,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3189,(R Z7139 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z7438,Z161⟩,⟨Z1017,Z4940,Z1017,Z1017⟩,⟨(R u64 Z1629 64),(R Z5854 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2484 u128 128),(R (R Z6722 u70 70) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z353,Z3708,(R Z7598 u94 94),Z353⟩,⟨(R (R Z1142 u70 70) u94 94),Z5276,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1879,(R (R Z6068 u70 70) u94 94),Z1879,Z1879⟩,⟨(R Z2651 u56 56),(R Z6852 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4035 u56 56) u120 120),Z7798,(R u107 Z558 107)⟩,⟨(R u90 Z1335 90),(R Z5416 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2067,Z6320,Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z6972 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z822,Z4708,Z822,Z822⟩,⟨Z1467,(R (R Z5713 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2248 43),Z6496,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3258 u128 128),(R Z7261 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3265 64),(R Z7303 u16 16),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1472,Z5723,Z1472,Z1472⟩,⟨(R u107 Z2269 107),Z6516,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z166,Z3501,Z7449,Z166⟩,⟨Z1022,(R Z4949 u124 124),Z1022,Z1022⟩,⟨(R u64 Z1638 64),(R Z5860 u124 124),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2492 49),(R Z6732 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z360,Z3719,(R Z7603 u94 94),Z360⟩,⟨(R u87 Z1175 87),(R (R Z5299 u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1884,(R Z6078 u70 70),Z1884,Z1884⟩,⟨Z2670,Z6864,Z2670,Z2670⟩⟩,⟨⟨(R Z587 u16 16),Z4104,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1343 90),Z5454,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2080,Z6336,Z2080,Z2080⟩,⟨(R Z2968 u26 26),(R Z6977 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,(R Z7354 u16 16),(R u65 Z28 65)⟩,⟨(R u90 Z923 90),Z4789,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1521,Z5752,Z1521,Z1521⟩,⟨(R u109 Z2317 109),Z6560,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3550,(R Z7492 u94 94),Z189⟩,⟨Z1038,(R (R Z5017 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5966 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6777 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z396,Z3774,(R Z7655 u94 94),Z396⟩,⟨(R u87 Z1191 87),Z5352,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1956,Z6126,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R Z6904 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z617,(R (R Z4300 u56 56) u120 120),Z617,Z617⟩,⟨Z1371,Z5502,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6376,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7010 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3380,Z7400,(R u1 Z45 1)⟩,⟨(R u87 Z979 87),Z4858,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1584,Z5788,Z1584,Z1584⟩,⟨(R u45 Z2335 45),(R Z6596 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z259,Z3599,(R Z7533 u94 94),Z259⟩,⟨Z1093,(R (R Z5053 u56 56) u120 120),Z1093,Z1093⟩,⟨Z1781,Z6005,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3822,(R Z7733 u94 94),Z455⟩,⟨(R (R Z1223 u23 23) u56 56),Z5373,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1996,Z6204,Z1996,Z1996⟩,⟨Z2778,(R Z6934 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4502 u124 124),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1411,(R (R Z5668 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u43 Z2212 43),Z6426,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),Z7070,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z7423,(R u65 Z125 65)⟩,⟨Z1001,(R (R Z4899 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1611,(R (R Z5834 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6692,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z331,Z3653,Z7576,Z331⟩,⟨Z1110,Z5251,Z1110,Z1110⟩,⟨Z1859,(R Z6048 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3875,(R Z7779 u94 94),Z512⟩,⟨Z1273,Z5402,Z1273,Z1273⟩,⟨Z2048,(R Z6284 u16 16),Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R Z6960 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4636 u56 56) u120 120),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1439 u26 26),(R (R (R Z5702 u56 56) u120 120) u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2237 107),Z6466,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7193 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3271 64),(R Z7322 u16 16),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1484,Z5737,Z1484,Z1484⟩,⟨(R u107 Z2275 107),Z6528,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z174,Z3512,(R Z7455 u94 94),Z174⟩,⟨Z1026,(R Z4963 u124 124),Z1026,Z1026⟩,⟨Z1656,(R (R Z5865 u56 56) u120 120),Z1656,Z1656⟩,⟨(R u49 Z2499 49),Z6751,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z369,Z3737,Z7612,Z369⟩,⟨(R u87 Z1179 87),Z5305,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1888,(R Z6086 u70 70),Z1888,Z1888⟩,⟨(R Z2678 u124 124),Z6871,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4212,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1353 90),(R Z5470 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2088,Z6350,Z2088,Z2088⟩,⟨(R u90 Z2979 90),(R (R Z6992 u70 70) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,(R Z7360 u16 16),(R u65 Z32 65)⟩,⟨Z932,(R Z4796 u124 124),Z932,Z932⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5770 u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R Z6572 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z193,Z3557,Z7502,Z193⟩,⟨Z1051,(R (R Z5032 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1748,Z5978,Z1748,Z1748⟩,⟨(R u113 Z2521 113),(R Z6784 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3797,Z7662,(R Z400 u70 70)⟩,⟨(R u87 Z1195 87),(R (R Z5359 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1969,(R Z6136 u94 94),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z6913 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4328,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1387,(R Z5506 u124 124),Z1387,Z1387⟩,⟨Z2173,Z6394,Z2173,Z2173⟩,⟨(R u64 Z3063 64),(R Z7016 u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7405,(R u65 Z69 65)⟩,⟨Z989,(R Z4865 u124 124),Z989,Z989⟩,⟨(R Z1594 u23 23),(R (R Z5803 u56 56) u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2358 109),Z6624,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z270,Z3609,(R Z7537 u94 94),Z270⟩,⟨Z1098,Z5197,Z1098,Z1098⟩,⟨(R u107 Z1815 107),Z6012,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6808,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3842,(R Z7737 u94 94),(R Z483 u26 26)⟩,⟨(R u87 Z1228 87),Z5377,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2015,(R Z6242 u16 16),Z2015,Z2015⟩,⟨(R Z2782 u120 120),(R Z6938 u70 70),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4540 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R (R Z5676 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u43 Z2223 43),Z6434,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3151 109),(R Z7086 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z7428,Z139⟩,⟨Z1005,Z4903,Z1005,Z1005⟩,⟨(R u87 Z1616 87),(R (R Z5843 u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6714 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3675,Z7584,(R u87 Z340 87)⟩,⟨Z1114,Z5257,Z1114,Z1114⟩,⟨Z1866,(R Z6056 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3886,(R Z7784 u94 94),(R u107 Z542 107)⟩,⟨(R Z1279 u26 26),(R Z5409 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2053,Z6302,Z2053,Z2053⟩,⟨(R u87 Z2833 87),(R Z6964 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4660 u56 56) u120 120),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1444,(R Z5706 u124 124),Z1444,Z1444⟩,⟨(R u107 Z2241 107),Z6478,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3213 64),(R Z7218 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3280 64),(R Z7328 u16 16),(R u65 Z20 65)⟩,⟨Z899,(R (R Z4747 u56 56) u120 120),Z899,Z899⟩,⟨Z1506,(R Z5744 u124 124),Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z6542,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3522,(R Z7459 u94 94),Z178⟩,⟨Z1030,Z4993,Z1030,Z1030⟩,⟨(R Z1672 u94 94),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2507 113),(R Z6767 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,(R Z7634 u94 94),(R Z378 u16 16)⟩,⟨(R u87 Z1183 87),(R (R Z5309 u56 56) u120 120),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1918 109),(R Z6096 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z603,(R (R Z4240 u56 56) u120 120),Z603,Z603⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5485 u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2097,Z6358,Z2097,Z2097⟩,⟨(R u90 Z2992 90),(R Z6999 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R (R Z7365 u16 16) u94 94),(R u1 Z37 1)⟩,⟨(R Z959 u23 23),(R (R Z4809 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5780 u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),(R Z6580 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3574,(R Z7513 u94 94),(R u1 Z206 1)⟩,⟨Z1067,(R (R Z5043 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1768,Z5986,Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z6788,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3811,(R Z7698 u94 94),(R Z405 u70 70)⟩,⟨(R u87 Z1199 87),Z5365,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1983,Z6156,Z1983,Z1983⟩,⟨(R Z2756 u56 56),(R (R Z6922 u16 16) u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4357 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1391,Z5655,Z1391,Z1391⟩,⟨Z2177,Z6406,Z2177,Z2177⟩,⟨Z3076,(R Z7029 u70 70),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,Z7412,(R u1 Z89 1)⟩,⟨Z993,(R (R Z4879 u56 56) u120 120),Z993,Z993⟩,⟨Z1602,(R (R Z5812 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6646,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z300,Z3620,Z7567,Z300⟩,⟨Z1102,(R (R Z5204 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u107 Z1828 107),(R Z6030 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3848,(R Z7769 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1233 87),Z5381,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2021,(R Z6254 u16 16),Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R Z6942 u70 70),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z756,Z4572,Z756,Z756⟩,⟨Z1423,(R (R Z5689 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2228 107),Z6450,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3171 64),(R Z7128 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z158,Z3488,Z7432,Z158⟩,⟨Z1009,Z4931,Z1009,Z1009⟩,⟨Z1625,(R (R Z5849 u56 56) u120 120),Z1625,Z1625⟩,⟨Z2479,(R Z6719 u70 70),Z2479,Z2479⟩⟩,⟨⟨(R u87 Z345 87),Z3690,Z7593,(R u87 Z345 87)⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨Z1875,(R Z6064 u70 70),Z1875,Z1875⟩,⟨Z2628,(R Z6849 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z554 107),Z4016,(R Z7789 u94 94),(R u107 Z554 107)⟩,⟨(R u90 Z1286 90),(R (R Z5413 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,(R Z6314 u94 94),Z2060,Z2060⟩,⟨(R u113 Z2921 113),(R Z6968 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4696 u56 56) u120 120),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u90 Z1453 90),Z5710,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2245 43),Z6486,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3250,(R Z7258 u94 94),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R Z7339 u16 16),(R u65 Z24 65)⟩,⟨(R Z907 u26 26),(R (R Z4780 u56 56) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1514 u94 94),(R (R Z5748 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z184,Z3545,Z7474,Z184⟩,⟨Z1034,Z5007,Z1034,Z1034⟩,⟨(R (R Z1677 u94 94) u128 128),Z5902,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6772 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,Z3764,Z7648,Z386⟩,⟨(R u87 Z1187 87),Z5316,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1931 109),Z6118,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z611,Z4272,Z611,Z611⟩,⟨Z1362,(R Z5496 u124 124),Z1362,Z1362⟩,⟨(R Z2101 u120 120),(R Z6366 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3009 43),(R (R Z7004 u70 70) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R Z7379 u16 16),(R u1 Z41 1)⟩,⟨(R u87 Z968 87),(R Z4846 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1576,(R (R Z5784 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R Z6588 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3583,Z7526,(R u65 Z237 65)⟩,⟨(R u87 Z1072 87),Z5049,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1775,(R Z5994 u94 94),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7705,(R u65 Z437 65)⟩,⟨Z1213,(R (R Z5369 u56 56) u120 120),Z1213,Z1213⟩,⟨(R Z1992 u70 70),Z6180,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2768,(R (R Z6927 u16 16) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4470,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1407,Z5661,Z1407,Z1407⟩,⟨Z2202,(R Z6416 u94 94),Z2202,Z2202⟩,⟨(R u109 Z3134 109),(R (R Z7059 u16 16) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,Z7417,(R u65 Z115 65)⟩,⟨Z997,(R Z4895 u124 124),Z997,Z997⟩,⟨(R u87 Z1606 87),(R (R Z5824 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩⟩,⟨⟨(R Z323 u23 23),Z3637,Z7572,(R Z323 u23 23)⟩,⟨Z1106,(R (R Z5218 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1850,(R (R Z6040 u16 16) u70 70),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6823,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3860,(R Z7774 u94 94),(R u90 Z501 90)⟩,⟨Z1244,(R Z5394 u124 124),Z1244,Z1244⟩,⟨Z2043,(R Z6264 u16 16),Z2043,Z2043⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6947 u70 70),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z774,Z4584,Z774,Z774⟩,⟨Z1433,(R (R Z5698 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u107 Z2233 107),(R Z6458 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3201,(R Z7140 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z162,Z3495,Z7439,Z162⟩,⟨Z1018,Z4941,Z1018,Z1018⟩,⟨Z1630,Z5855,Z1630,Z1630⟩,⟨(R Z2485 u128 128),(R Z6723 u70 70),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z354,Z3712,(R Z7599 u94 94),Z354⟩,⟨(R Z1143 u94 94),(R (R Z5281 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1880,(R Z6070 u70 70),Z1880,Z1880⟩,⟨Z2652,(R Z6853 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z559,(R (R Z4036 u56 56) u120 120),Z7804,Z559⟩,⟨(R u90 Z1336 90),Z5417,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2072 u56 56),Z6324,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R (R Z6973 u70 70) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z823,(R (R (R Z4710 u56 56) u120 120) u124 124),Z823,Z823⟩,⟨Z1468,(R Z5714 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R Z6498 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3260 u128 128),(R Z7294 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),(R (R Z7311 u16 16) u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4720 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1474,(R (R Z5728 u56 56) u120 120),Z1474,Z1474⟩,⟨(R u107 Z2270 107),Z6518,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z167,Z3503,Z7451,Z167⟩,⟨Z1023,Z4950,Z1023,Z1023⟩,⟨(R u64 Z1640 64),Z5862,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2494 49),Z6736,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z363,Z3721,Z7605,Z363⟩,⟨(R u87 Z1176 87),Z5302,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1885,(R Z6080 u70 70),Z1885,Z1885⟩,⟨(R (R Z2675 u120 120) u124 124),Z6865,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4106 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1347 90),(R (R Z5460 u56 56) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2082,Z6340,Z2082,Z2082⟩,⟨(R Z2970 u26 26),(R Z6978 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,(R Z7355 u16 16),(R u65 Z29 65)⟩,⟨(R u90 Z924 90),Z4792,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1523,(R (R Z5757 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u109 Z2318 109),Z6562,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z190,Z3551,Z7493,Z190⟩,⟨Z1039,(R Z5018 u124 124),Z1039,Z1039⟩,⟨Z1731,Z5972,Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z6779,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z397,Z3793,(R Z7656 u94 94),Z397⟩,⟨(R u87 Z1192 87),Z5353,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1959,Z6130,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z6905 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,(R Z4302 u124 124),Z618,Z618⟩,⟨Z1383,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6384,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7011 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7401,(R u65 Z63 65)⟩,⟨(R u87 Z980 87),Z4860,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1585,(R (R Z5792 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u45 Z2337 45),Z6604,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z263,Z3601,(R Z7534 u94 94),Z263⟩,⟨Z1095,(R Z5054 u124 124),Z1095,Z1095⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6802,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3823,(R Z7734 u94 94),Z459⟩,⟨(R (R Z1224 u23 23) u56 56),Z5374,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1997,Z6216,Z1997,Z1997⟩,⟨Z2779,(R Z6935 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z724,(R Z4504 u124 124),Z724,Z724⟩,⟨Z1412,(R Z5669 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6428,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3145 109),(R Z7073 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,Z7424,(R u65 Z126 65)⟩,⟨Z1002,(R (R Z4900 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u87 Z1613 87),(R Z5835 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3654,Z7578,(R u87 Z332 87)⟩,⟨Z1111,(R (R Z5254 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1862,(R Z6050 u70 70),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6834,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3880,(R Z7780 u94 94),(R u43 Z519 43)⟩,⟨(R Z1275 u26 26),(R (R Z5404 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(R Z6288 u16 16),Z2049,Z2049⟩,⟨Z2830,(R Z6961 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z806 78),(R Z4640 u124 124),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u90 Z1440 90),(R (R Z5703 u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),Z6468,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3209 u94 94),(R Z7206 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3274 64),(R (R Z7323 u16 16) u94 94),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1489,(R (R Z5739 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2277 107),(R Z6534 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z175,Z3517,(R Z7456 u94 94),Z175⟩,⟨Z1027,Z4964,Z1027,Z1027⟩,⟨Z1657,(R Z5866 u124 124),Z1657,Z1657⟩,⟨(R u49 Z2500 49),(R Z6755 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z372,Z3741,Z7613,Z372⟩,⟨(R u87 Z1180 87),Z5306,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1889,(R Z6088 u70 70),Z1889,Z1889⟩,⟨(R (R Z2679 u120 120) u124 124),Z6872,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z596,Z4216,Z596,Z596⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5477 u56 56) u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2090,Z6352,Z2090,Z2090⟩,⟨Z2989,(R Z6993 u70 70),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R (R Z7362 u16 16) u94 94),(R u65 Z34 65)⟩,⟨Z936,Z4797,Z936,Z936⟩,⟨(R Z1541 u26 26),Z5773,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2322 109),(R Z6574 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3559,(R Z7503 u94 94),Z194⟩,⟨(R Z1063 u23 23),Z5034,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1754,Z5980,Z1754,Z1754⟩,⟨Z2522,Z6785,Z2522,Z2522⟩⟩,⟨⟨(R Z401 u70 70),Z3799,Z7663,(R Z401 u70 70)⟩,⟨(R u87 Z1196 87),(R Z5360 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨Z2731,(R (R Z6917 u16 16) u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4354 u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1388,(R Z5507 u124 124),Z1388,Z1388⟩,⟨Z2174,Z6396,Z2174,Z2174⟩,⟨(R u64 Z3065 64),(R Z7018 u70 70),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7406,(R u65 Z70 65)⟩,⟨Z990,Z4867,Z990,Z990⟩,⟨Z1599,(R (R Z5807 u56 56) u120 120),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6630,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3613,Z7541,(R Z271 u14 14)⟩,⟨Z1099,Z5198,Z1099,Z1099⟩,⟨(R u107 Z1818 107),Z6014,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6809 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3843,(R Z7738 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u87 Z1229 87),(R (R Z5378 u56 56) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2017,(R Z6244 u16 16),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z6939 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z749 u16 16),Z4556,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,Z5678,Z1420,Z1420⟩,⟨(R u43 Z2225 43),Z6438,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3153,(R Z7098 u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z141,Z3464,Z7429,Z141⟩,⟨Z1006,Z4921,Z1006,Z1006⟩,⟨Z1617,Z5846,Z1617,Z1617⟩,⟨Z2435,(R (R Z6715 u16 16) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z341,Z3680,(R Z7588 u94 94),Z341⟩,⟨Z1115,Z5258,Z1115,Z1115⟩,⟨Z1869,(R Z6058 u70 70),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3890,(R Z7785 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1281 90),Z5410,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,Z6304,Z2054,Z2054⟩,⟨(R Z2834 u120 120),(R Z6965 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 Z815 78),Z4676,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1445,Z5707,Z1445,Z1445⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨(R u64 Z3216 64),Z7219,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3283 64),(R Z7333 u16 16),(R u65 Z21 65)⟩,⟨(R Z904 u26 26),(R Z4748 u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1507,Z5745,Z1507,Z1507⟩,⟨(R u45 Z2306 45),Z6544,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3524,Z7463,Z179⟩,⟨Z1031,Z4994,Z1031,Z1031⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R (R Z5870 u56 56) u120 120) u124 124),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6769 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3760,Z7638,(R Z379 u16 16)⟩,⟨(R u87 Z1184 87),(R Z5310 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1924 109),(R Z6108 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z6886 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,Z4266,Z605,Z605⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5490 u56 56) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2098 u120 120),Z6360,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2993 u124 124),(R (R Z7001 u70 70) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,(R (R Z7366 u16 16) u94 94),(R u1 Z38 1)⟩,⟨Z960,Z4812,Z960,Z960⟩,⟨Z1572,Z5781,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z6582 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3575,Z7516,(R u65 Z231 65)⟩,⟨(R Z1068 u23 23),(R Z5044 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1770,Z5988,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6789,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3813,(R Z7699 u94 94),Z406⟩,⟨(R u87 Z1200 87),Z5366,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨(R Z2757 u56 56),(R (R (R Z6923 u16 16) u70 70) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4358 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1392,Z5658,Z1392,Z1392⟩,⟨Z2178,Z6410,Z2178,Z2178⟩,⟨Z3105,(R Z7032 u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,Z7413,(R u1 Z91 1)⟩,⟨Z994,(R (R Z4885 u56 56) u120 120),Z994,Z994⟩,⟨(R u87 Z1603 87),(R (R Z5813 u56 56) u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2363 109),Z6658,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z305,Z3632,Z7568,Z305⟩,⟨Z1103,(R Z5205 u124 124),Z1103,Z1103⟩,⟨(R u107 Z1830 107),(R Z6032 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z6813,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3849,(R Z7770 u94 94),(R u78 Z492 78)⟩,⟨(R u87 Z1235 87),(R (R Z5386 u56 56) u120 120),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2026,(R Z6256 u16 16),Z2026,Z2026⟩,⟨Z2787,(R Z6943 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z758,(R (R Z4574 u56 56) u120 120),Z758,Z758⟩,⟨Z1430,Z5692,Z1430,Z1430⟩,⟨(R u107 Z2229 107),Z6452,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3173 64),(R Z7137 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z159,Z3489,(R Z7435 u94 94),Z159⟩,⟨Z1015,(R (R Z4933 u56 56) u120 120),Z1015,Z1015⟩,⟨Z1626,(R Z5850 u124 124),Z1626,Z1626⟩,⟨(R Z2482 u128 128),(R Z6720 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u87 Z346 87),Z3691,Z7595,(R u87 Z346 87)⟩,⟨Z1128,Z5267,Z1128,Z1128⟩,⟨Z1876,(R (R Z6065 u70 70) u94 94),Z1876,Z1876⟩,⟨Z2648,(R Z6850 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z556 107),Z4032,(R Z7791 u94 94),(R u107 Z556 107)⟩,⟨(R u90 Z1287 90),(R (R Z5414 u56 56) u120 120),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2062,(R Z6316 u94 94),Z2062,Z2062⟩,⟨(R u113 Z2928 113),(R Z6969 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4700 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1464 u124 124),Z5711,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2246 43),Z6488,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3252,(R Z7259 u94 94),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7344 u16 16) u94 94),(R u65 Z25 65)⟩,⟨(R Z908 u26 26),Z4783,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1515 u94 94),(R (R Z5749 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z186,Z3546,Z7475,Z186⟩,⟨Z1035,(R (R Z5008 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5906,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6773 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z387,Z3765,(R Z7652 u94 94),Z387⟩,⟨(R u87 Z1188 87),Z5317,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1939,Z6120,Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R Z6893 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z612,Z4294,Z612,Z612⟩,⟨Z1364,(R (R Z5499 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6368 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R (R Z7005 u70 70) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R Z7390 u16 16),(R u1 Z42 1)⟩,⟨(R u87 Z969 87),Z4848,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1578,(R (R Z5785 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2331 45),(R Z6590 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7527,(R u65 Z239 65)⟩,⟨(R u87 Z1082 87),Z5050,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1778,(R Z5996 u94 94),Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R Z6797 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,Z7707,(R u65 Z440 65)⟩,⟨Z1215,(R Z5370 u124 124),Z1215,Z1215⟩,⟨(R Z1993 u70 70),Z6182,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2769,(R (R Z6928 u16 16) u70 70),Z2769,Z2769⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4472,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1408,Z5662,Z1408,Z1408⟩,⟨Z2203,Z6418,Z2203,Z2203⟩,⟨(R u109 Z3137 109),(R Z7060 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7418,(R u65 Z116 65)⟩,⟨Z998,Z4896,Z998,Z998⟩,⟨(R u87 Z1607 87),(R (R Z5828 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6682,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z328,Z3639,Z7573,Z328⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨Z1853,(R Z6042 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3861,(R Z7776 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1253 u120 120),Z5395,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2044,(R Z6266 u16 16),Z2044,Z2044⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z6950 u70 70) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z775,Z4588,Z775,Z775⟩,⟨(R Z1434 u26 26),(R Z5699 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2234 107),(R Z6460 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3205 u128 128),(R Z7141 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3496,(R Z7444 u94 94),Z163⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨(R u64 Z1632 64),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2486 u128 128),(R Z6724 u70 70),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z356,Z3713,(R Z7600 u94 94),Z356⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z5288 u56 56) u120 120),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1881,(R Z6072 u70 70),Z1881,Z1881⟩,⟨(R Z2653 u56 56),(R Z6854 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z565,Z4058,Z7823,Z565⟩,⟨(R u90 Z1337 90),Z5444,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2076,Z6326,Z2076,Z2076⟩,⟨Z2946,(R Z6974 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z828,(R (R (R Z4712 u56 56) u120 120) u124 124),Z828,Z828⟩,⟨Z1469,Z5715,Z1469,Z1469⟩,⟨(R u43 Z2250 43),Z6504,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3261 u128 128),(R Z7295 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3268 64),(R Z7320 u16 16),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4722 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1475,Z5730,Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z6522,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z172,Z3505,(R Z7453 u94 94),Z172⟩,⟨Z1024,Z4961,Z1024,Z1024⟩,⟨(R u64 Z1643 64),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2495 49),(R Z6739 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z365,Z3733,Z7607,Z365⟩,⟨(R u87 Z1177 87),(R (R Z5303 u56 56) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1886,(R Z6082 u70 70),Z1886,Z1886⟩,⟨(R (R Z2676 u120 120) u124 124),Z6869,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z589,(R (R Z4108 u56 56) u120 120),Z589,Z589⟩,⟨(R u90 Z1348 90),(R Z5461 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨(R Z2971 u26 26),(R Z6980 u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z7357 u16 16),(R u65 Z30 65)⟩,⟨(R u90 Z926 90),Z4794,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1528,(R (R Z5764 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u109 Z2319 109),Z6564,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3553,Z7494,Z191⟩,⟨Z1040,(R (R Z5025 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1742,Z5974,Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z6781,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z398,Z3794,(R Z7657 u94 94),Z398⟩,⟨(R u87 Z1193 87),Z5355,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1962,Z6132,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6906 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4312,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1384,(R (R Z5504 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6386,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7012 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R Z7402 u94 94),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4863,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1588,(R (R Z5798 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2356 109),Z6612,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3602,(R Z7535 u94 94),(R Z268 u14 14)⟩,⟨Z1096,(R Z5055 u124 124),Z1096,Z1096⟩,⟨Z1784,Z6007,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6806,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z463,Z3825,(R Z7735 u94 94),Z463⟩,⟨(R (R Z1225 u23 23) u56 56),Z5375,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2006,(R Z6236 u16 16),Z2006,Z2006⟩,⟨Z2780,(R Z6936 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R Z746 u16 16),Z4516,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6430,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3147 109),Z7074,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R Z7425 u94 94),(R u65 Z127 65)⟩,⟨Z1003,(R Z4901 u124 124),Z1003,Z1003⟩,⟨Z1614,(R Z5836 u124 124),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6696,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z333,Z3656,(R Z7579 u94 94),Z333⟩,⟨Z1112,(R Z5255 u124 124),Z1112,Z1112⟩,⟨Z1863,(R Z6052 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6839 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3881,(R Z7782 u94 94),(R u43 Z522 43)⟩,⟨(R Z1276 u26 26),(R Z5405 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R (R Z6962 u70 70) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z807 78),Z4648,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1441 90),(R (R Z5704 u56 56) u120 120),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2239 107),Z6474,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7215,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3276 64),(R Z7324 u16 16),(R u1 Z18 1)⟩,⟨Z883,Z4743,Z883,Z883⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨(R Z2294 u124 124),(R Z6536 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z176,Z3519,(R Z7457 u94 94),Z176⟩,⟨Z1028,Z4991,Z1028,Z1028⟩,⟨Z1659,(R Z5867 u124 124),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6758,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3756,Z7618,(R Z375 u16 16)⟩,⟨(R u87 Z1181 87),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1890,(R Z6092 u70 70),Z1890,Z1890⟩,⟨(R (R Z2680 u120 120) u124 124),Z6874,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z599,Z4236,Z599,Z599⟩,⟨(R (R u90 Z1355 90) u94 94),Z5482,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2093,Z6354,Z2093,Z2093⟩,⟨(R u90 Z2990 90),(R Z6996 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R Z7363 u16 16) u94 94),Z35⟩,⟨(R Z957 u23 23),Z4798,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5775 u56 56) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),(R Z6576 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3560,Z7507,(R u1 Z195 1)⟩,⟨(R Z1064 u23 23),(R (R Z5038 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1755,Z5982,Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6786,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3800,Z7669,(R Z402 u70 70)⟩,⟨(R u87 Z1197 87),Z5362,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨Z2734,(R (R Z6919 u16 16) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4355 u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2175,Z6402,Z2175,Z2175⟩,⟨Z3067,(R Z7022 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,Z7407,(R u65 Z71 65)⟩,⟨Z991,(R (R Z4872 u56 56) u120 120),Z991,Z991⟩,⟨(R u87 Z1600 87),(R Z5808 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),Z6634,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3614,Z7547,(R Z272 u14 14)⟩,⟨Z1100,Z5199,Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z6016,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6810,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3845,(R Z7739 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1230 87),(R Z5379 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2018,(R Z6248 u16 16),Z2018,Z2018⟩,⟨(R Z2784 u120 120),(R Z6940 u70 70),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨Z1421,(R (R Z5683 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u107 Z2226 107),Z6440,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3158,(R Z7109 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z146,Z3465,Z7430,Z146⟩,⟨Z1007,Z4926,Z1007,Z1007⟩,⟨(R u87 Z1618 87),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6716 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z342 87),Z3683,Z7589,(R u87 Z342 87)⟩,⟨Z1121,(R (R Z5264 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1870,(R Z6060 u70 70),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6844,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3991,(R Z7787 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1283 90),Z5411,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2056,Z6308,Z2056,Z2056⟩,⟨Z2893,(R Z6966 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4680 u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u90 Z1450 90),Z5708,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3220 64),(R Z7229 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R Z3286 u56 56) 64),(R (R Z7334 u16 16) u94 94),(R u65 Z22 65)⟩,⟨(R Z905 u26 26),Z4773,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6548,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z181,Z3525,Z7464,Z181⟩,⟨Z1032,(R (R Z4998 u56 56) u120 120),Z1032,Z1032⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z5871 u56 56) u120 120),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z384,Z3761,(R Z7643 u94 94),Z384⟩,⟨(R u87 Z1185 87),(R Z5311 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1925 109),Z6112,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R Z6888 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z608,Z4268,Z608,Z608⟩,⟨Z1360,Z5493,Z1360,Z1360⟩,⟨(R Z2099 u120 120),Z6362,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2999,(R (R Z7002 u70 70) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R (R Z7367 u16 16) u94 94),(R u1 Z39 1)⟩,⟨(R Z962 u23 23),Z4839,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1573,Z5782,Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R Z6584 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3581,Z7517,(R u65 Z232 65)⟩,⟨(R u87 Z1070 87),(R (R Z5047 u56 56) u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1771,Z5990,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6794,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R Z7700 u94 94),(R u1 Z414 1)⟩,⟨Z1201,Z5367,Z1201,Z1201⟩,⟨Z1990,(R Z6172 u16 16),Z1990,Z1990⟩,⟨Z2759,(R (R Z6924 u16 16) u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z698 78),(R Z4359 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1393,(R (R Z5659 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2196,Z6412,Z2196,Z2196⟩,⟨(R u45 Z3115 45),(R Z7056 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7414 u94 94),(R u1 Z100 1)⟩,⟨Z995,(R (R Z4890 u56 56) u120 120),Z995,Z995⟩,⟨Z1604,(R Z5814 u124 124),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6674,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z309,Z3633,(R Z7569 u94 94),Z309⟩,⟨Z1104,Z5206,Z1104,Z1104⟩,⟨Z1837,(R Z6036 u70 70),Z1837,Z1837⟩,⟨Z2575,Z6819,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z496 78),Z3854,(R Z7771 u94 94),(R u78 Z496 78)⟩,⟨Z1238,(R Z5387 u124 124),Z1238,Z1238⟩,⟨Z2032,(R (R Z6258 u16 16) u94 94),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6944 u70 70),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z772,(R (R Z4576 u56 56) u120 120),Z772,Z772⟩,⟨Z1431,(R (R Z5694 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2230 107),Z6454,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3176,(R Z7138 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z160,Z3491,Z7436,Z160⟩,⟨Z1016,(R Z4934 u124 124),Z1016,Z1016⟩,⟨Z1627,(R (R Z5853 u56 56) u120 120),Z1627,Z1627⟩,⟨Z2483,(R Z6721 u70 70),Z2483,Z2483⟩⟩,⟨⟨Z348,Z3707,(R Z7597 u94 94),Z348⟩,⟨Z1134,(R (R Z5273 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1877,(R (R Z6066 u70 70) u94 94),Z1877,Z1877⟩,⟨(R Z2650 u56 56),(R Z6851 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4034 u56 56) u120 120),(R Z7792 u94 94),(R u107 Z557 107)⟩,⟨Z1306,(R Z5415 u124 124),Z1306,Z1306⟩,⟨Z2064,Z6318,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z6971 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z820,Z4704,Z820,Z820⟩,⟨Z1466,Z5712,Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6494,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3255,(R Z7260 u94 94),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R Z7345 u16 16),(R u65 Z26 65)⟩,⟨(R u90 Z920 90),Z4787,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1516 u94 94),(R Z5750 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3547,Z7481,Z187⟩,⟨Z1036,(R Z5009 u124 124),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5954 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6774 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z388,Z3767,(R Z7653 u94 94),Z388⟩,⟨(R u87 Z1189 87),Z5319,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1943,Z6122,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6895 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z615,Z4296,Z615,Z615⟩,⟨Z1365,(R Z5500 u124 124),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6372,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),(R (R Z7006 u70 70) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3376,Z7398,(R u1 Z43 1)⟩,⟨Z970,Z4849,Z970,Z970⟩,⟨Z1579,(R Z5786 u124 124),Z1579,Z1579⟩,⟨(R u45 Z2332 45),(R Z6592 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z244 u70 70),Z3591,(R Z7531 u94 94),(R Z244 u70 70)⟩,⟨(R u87 Z1083 87),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1779,Z6000,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6798,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3820,Z7708,(R u65 Z446 65)⟩,⟨Z1218,Z5371,Z1218,Z1218⟩,⟨(R Z1994 u70 70),Z6188,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2770,(R Z6932 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R Z4498 u56 56) u120 120),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1409,Z5664,Z1409,Z1409⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨(R u109 Z3139 109),(R Z7063 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z7419,(R u65 Z117 65)⟩,⟨Z999,Z4897,Z999,Z999⟩,⟨Z1608,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6684,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3641,Z7574,(R u87 Z329 87)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨Z1856,(R Z6044 u70 70),Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z6830 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3866,(R Z7777 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1254,(R (R Z5399 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2046,(R Z6270 u16 16),Z2046,Z2046⟩,⟨(R Z2813 u23 23),(R Z6951 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z776,(R (R Z4606 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1435 u26 26),Z5700,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2235 107),Z6462,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7142 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3498,Z7445,Z164⟩,⟨Z1020,Z4947,Z1020,Z1020⟩,⟨(R u64 Z1634 64),(R (R Z5858 u56 56) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2490 49),(R Z6725 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3715,(R Z7601 u94 94),Z357⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5294 u56 56) u120 120),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1882,(R Z6074 u70 70),Z1882,Z1882⟩,⟨(R Z2654 u56 56),Z6857,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z579,Z4080,Z7828,Z579⟩,⟨(R u90 Z1341 90),(R (R Z5450 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2077,Z6328,Z2077,Z2077⟩,⟨Z2949,(R Z6975 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4714 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1470,Z5716,Z1470,Z1470⟩,⟨(R u43 Z2251 43),Z6506,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3262 u128 128),(R (R Z7298 u16 16) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36594 ok36594)
