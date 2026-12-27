import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s24512 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 26941189316623) (lf 774711503206318120) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 9371900854828492554298) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363561) (lf 9003083042754686468110) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 102265520603188) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 954857684640104492) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002143725928598) (lf 954875279510765644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 9445480653445977653284) (lf 17114816755) (lf 17114816755))) (node (node (lf 122056462221454) (lf 1080987068958376032) (lf 122056462221454) (lf 122056462221454)) (node (lf 137451504287914) (lf 8264961095818015064110) (lf 137451504287914) (lf 137451504287914)) (node (lf 1925315) (lf 1098994318561935396) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 801734196321468458) (lf 3326217) (lf 3326217))) (node (node (lf 92919941079177) (lf 7822239229252087496734) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 123153624596532) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 6789149491433807593480) (lf 16846282987) (lf 16846282987)) (node (lf 3490121) (lf 1098979471933292600) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204363) (lf 878304192522305566) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 819747499211669544) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858317001) (lf 900825486644019264) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464107210014896) (lf 801734195516096532) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 927837191354310794) (lf 1080971125167358006) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325255864341) (lf 8264979109117012951084) (lf 64325255864341) (lf 64325255864341)) (node (lf 761883) (lf 1080980466855444564) (lf 761883) (lf 761883)) (node (lf 115457138711704186634616894) (lf 6789203550022498926628) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414894044227608610) (lf 7379454321087469649950) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148511) (lf 1008901982364893230) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906709733) (lf 1062972119015325738) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 9445777894319919530026) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289417) (lf 7600923336363444011038) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 7600923349557583544374) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823949) (lf 8560117987306438590472) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490135) (lf 1099009158747635774) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 783718705078321192) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 918826691014000680) (lf 4362477615) (lf 4362477615)) (node (lf 1728707) (lf 8855392024062220468288) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 1098975073886666772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122323) (lf 1008911876090232867) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107986675685277846) (lf 8855337969871575646252) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369941) (lf 950352988990685192) (lf 8389369941) (lf 8389369941)) (node (lf 70927023808609) (lf 7674728330355460833316) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88859811120685952352403462) (lf 7822194193255813709854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 1080966172666970164) (lf 4362543153) (lf 4362543153)) (node (lf 15638257831) (lf 950360688390766642) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 8781478938181588418608) (lf 3227955) (lf 3227955))) (node (node (lf 8633913990596238000266) (lf 8265060166213724373022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 8855392018564662329398) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 1152999578522517518) (lf 132507192058063) (lf 132507192058063)) (lf 3211625))) (node (node (node (lf 11342520453) (lf 107213927415852) (lf 11342520453) (lf 11342520453)) (node (lf 132504104607919) (lf 6715398563727063498796) (lf 132504104607919) (lf 132504104607919)) (node (lf 581655) (lf 918844283468480584) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 1098992666072973332) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 954875284275494988) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750364200) (lf 954857687324721196) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1153045214564909264) (lf 1004393987374891044) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358904001) (lf 9445525690541763067942) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727649128487) (lf 837756396002246686) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 1144024264971190324) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388457) (lf 1153051261945249900) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244351) (lf 9445831940813982957616) (lf 3244351) (lf 3244351))) (node (node (lf 15906218155) (lf 8855446048566051340318) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 70926084202605) (lf 8781442890692871716878) (lf 70926084202605) (lf 70926084202605)) (lf 3195253)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 34637770743847) (lf 783718702192640040) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510223439) (lf 9371954898024021098554) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363505) (lf 792723697592205332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5301854223) (lf 116561319460916) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376620322978) (lf 94566321913900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120901717) (lf 112158508515404) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 765702100767555620) (lf 16846250171) (lf 16846250171))) (node (node (lf 794689) (lf 123158389555296) (lf 794689) (lf 794689)) (node (lf 12886425772) (lf 7527136368864564609070) (lf 12886425772) (lf 12886425772)) (node (lf 1597603) (lf 950352991003951142) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 8560118005998136262698) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289447) (lf 819742001921966110) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 1144046255204073524) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 7674611221371986198536) (lf 15772246187) (lf 15772246187)) (node (lf 3490125) (lf 8781695115361749106744) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 9371783751342576058408) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178595529) (lf 8265060184905422045248) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 1044928579017981972) (lf 1990771) (lf 1990771))) (node (node (lf 3288457225) (lf 900827140340645946) (lf 3288457225) (lf 3288457225)) (node (lf 34638441930803) (lf 9371783753541599313964) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007691) (lf 1144030862041350228) (lf 1007691) (lf 1007691)) (node (lf 141304358985967) (lf 9002812838871671652388) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905692598437) (lf 8855193846986918133790) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 95665834098734) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443613413) (lf 1099000916034355242) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 9445831937515448074282) (lf 3326247) (lf 3326247))) (node (node (lf 8560118009301034123400) (lf 864777997927317534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 864791192066850870) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 7674728314962298044424) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375457) (lf 9003056050843736145988) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 900827139132686376) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 954855488033030184) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 8855446067257749012544) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654356) (lf 936846584397053972) (lf 16443654356) (lf 16443654356))) (node (node (lf 10182981059645083369476) (lf 107215269593152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 7600977387255553949740) (lf 35737953558581) (lf 35737953558581)) (node (lf 1040479) (lf 950356287928270862) (lf 1040479) (lf 1040479)) (node (lf 70927023611969) (lf 9002947946860493013028) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6715398561535624495238) (lf 774706005648179230) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559281) (lf 927847081589604404) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266164902) (lf 1153044112099770418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408183) (lf 1044931877553029168) (lf 3408183) (lf 3408183))) (node (node (lf 59926672416811) (lf 9371864810638310735902) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249052440094493458500) (lf 1008906380142968886) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507191861423) (lf 9445471634152094990350) (lf 132507191861423) (lf 132507191861423)) (lf 3244397))) (node (node (node (lf 2885804043) (lf 918841538044854318) (lf 2885804043) (lf 2885804043)) (node (lf 8855301943827497320616) (lf 7600842279266732589100) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1827033) (lf 9371900862525073948744) (lf 1827033) (lf 1827033)) (node (lf 70926621024313) (lf 1099005860212703252) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14496743560) (lf 112163273244748) (lf 14496743560) (lf 14496743560)) (node (lf 12416639145) (lf 1008900882853265452) (lf 12416639145) (lf 12416639145)) (node (lf 876611) (lf 1004399484933111844) (lf 876611) (lf 876611)) (node (lf 141304291786944) (lf 9445561719338782097446) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 31339370061861) (lf 927828389891833886) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 112158239719476) (lf 117111747289221) (lf 117111747289221)) (node (lf 8855486620552901755048) (lf 7674485120582419595272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 9002839868166017318962) (lf 3440961) (lf 3440961))) (node (node (lf 15906250925) (lf 1080950780041494558) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929432590) (lf 9371810782835944980538) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856716849) (lf 8707691943194918322190) (lf 62129856716849) (lf 62129856716849)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 878294296917508126) (lf 1106053) (lf 1106053)) (node (lf 61027123585067) (lf 837761893560385576) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448841) (lf 102262903865402) (lf 5436448841) (lf 5436448841)) (node (lf 132507057856689) (lf 882795691481792532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113811198697611) (lf 13087211572) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339638579237) (lf 7379517379178834346028) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272277) (lf 9371900865823608832078) (lf 15101272277) (lf 15101272277)) (node (lf 14020102025499227619436) (lf 6789194542823244169252) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 417827) (lf 131954482577520) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 8855301942174068244526) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852597349) (lf 1004399485335765034) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1062942977796063274) (lf 3490079) (lf 3490079))) (node (node (lf 101716705222821) (lf 7822257243650597011486) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930637) (lf 792708305369038856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 9445795916415010439224) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 1008895937332641822) (lf 2483200005) (lf 2483200005)) (node (lf 1071953480082866318) (lf 7822284270745919422504) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132506252353737) (lf 9371864829330008408128) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 801737494051029012) (lf 16443662515) (lf 16443662515))) (node (node (lf 401417) (lf 1008913531397734458) (lf 401417) (lf 401417)) (node (lf 93696104730989123407757334) (lf 7822284272944942678060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 9372026976508780085344) (lf 1728715) (lf 1728715)) (node (lf 1153061708850118878) (lf 7674674287159932289060) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8412490009117514285188) (lf 6420241643651337650206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216607263) (lf 1008906378532012084) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547813) (lf 1004410480854859824) (lf 16443547813) (lf 16443547813)) (node (lf 3260715) (lf 8707664940288851722288) (lf 3260715) (lf 3260715))) (node (node (lf 90067113590792198824411146) (lf 7600959365160463040542) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574767) (lf 8781587002582412951560) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 9003074085033454960744) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 92369916461096) (lf 11208417415) (lf 11208417415)) (node (lf 7583703081) (lf 9371954888128416448552) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 1080969471739166784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 101159230963732) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 927851487487967304) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 918828890037256236) (lf 66524816023607) (lf 66524816023607)) (node (lf 2089183) (lf 116010288283668) (lf 2089183) (lf 2089183)) (node (lf 70926889525345) (lf 9445795905419894161444) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8486322024707295297670) (lf 6862972508620426952734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 105561169854516) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 1098994319904112696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211577) (lf 8560172052492199690288) (lf 3211577) (lf 3211577))) (node (node (lf 11879686315) (lf 927828392710619166) (lf 11879686315) (lf 11879686315)) (node (lf 14027432139) (lf 1080963974449463350) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452463) (lf 6494019603950962294798) (lf 140203773452463) (lf 140203773452463)) (lf 3244399))) (node (node (node (lf 11476787339) (lf 1008913530592428078) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 783720901215895596) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 109959485259848) (lf 1728711) (lf 1728711)) (node (lf 113643491687329514818043960) (lf 1153055653616320532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14497022088) (lf 1080977173353726030) (lf 14497022088) (lf 14497022088)) (node (lf 34638576115755) (lf 9372026947921477763116) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990885) (lf 1004403882979688484) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9445831935316424818726) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999397) (lf 86869472083998) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 113258019799092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1152996279987634184) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 8707908135768241799218) (lf 3195205) (lf 3195205))) (node (node (lf 15906218149) (lf 1144001175227400222) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 9371846811632964010042) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1098956382189109262) (lf 62129454063665) (lf 62129454063665)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 89620801290270) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 92367298658344) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 7600959383852160712768) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 1153011673150554132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 113811198828687) (lf 900827140072210486) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412517) (lf 819749698503360556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843417) (lf 1144027563506466894) (lf 1843417) (lf 1843417)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 139651063988348) (lf 1466531) (lf 1466531)) (node (lf 35738356146207) (lf 8265069182209072152622) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693605) (lf 950373881993625642) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 837756400431480862) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 837769594302578742) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 9002803816279254106120) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490133) (lf 1099005860212703294) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 107212987891742) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 864783495753891880) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898670280) (lf 927847084408291392) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 936845484885409812) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 900827140743299136) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 864785694777147436) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 131949717815408) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841393) (lf 9445561718239270469668) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88858040197222780681601030) (lf 7084324430306089467934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 864793387331960884) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449944167) (lf 1071972721602969648) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 828759092620623920) (lf 3178801) (lf 3178801))) (node (node (lf 102816082665643) (lf 900806794946347038) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893214411) (lf 8265069186607118663734) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735787) (lf 9445795890026731372552) (lf 140203907735787) (lf 140203907735787)) (node (lf 3228003) (lf 9445831973799331790956) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4899282953) (lf 927848737165393964) (lf 4899282953) (lf 4899282953)) (node (lf 106114751783085) (lf 92367299215400) (lf 106114751783085) (lf 106114751783085)) (node (lf 729159) (lf 1144019866925072448) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 1153022668266995732) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 109964250021960) (lf 10671546515) (lf 10671546515)) (node (lf 66524279119913) (lf 927836089292013612) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537232) (lf 129757338238996) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926621089857) (lf 6567833615037838524454) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 22542605918217) (lf 8264925058224903012382) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1008916274136809524) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751456828358694338600) (lf 1099005866588143720) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 9003056039848619868208) (lf 3391803) (lf 3391803))) (node (node (lf 11611234469) (lf 8855392005370522796062) (lf 11611234469) (lf 11611234469)) (node (lf 14027432133) (lf 1144014369366966326) (lf 14027432133) (lf 14027432133)) (node (lf 9372026984762365821102) (lf 792711603903922190) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3441009))) (node (node (node (lf 1417349) (lf 107214061633582) (lf 1417349) (lf 1417349)) (node (lf 92487031319406406334308386) (lf 837764092583641132) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1826967) (lf 8855365009061525962828) (lf 1826967) (lf 1826967)) (node (lf 8523849851) (lf 6789149506826970382372) (lf 8523849851) (lf 8523849851))) (node (node (lf 4228112399) (lf 1080980471888609364) (lf 4228112399) (lf 4228112399)) (node (lf 12550824107) (lf 864786790262145070) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 1044957720103157796) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8707655929791062081578) (lf 3285391) (lf 3285391))) (node (node (lf 57727649128457) (lf 7084369466302363254814) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912860231) (lf 116556554731572) (lf 6912860231) (lf 6912860231)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235)) (node (lf 3375433) (lf 9445795913116475555890) (lf 3375433) (lf 3375433))) (node (node (lf 34637904994347) (lf 6862963506918730334248) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 927843785873408058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 9003056021156922195982) (lf 132507192107241) (lf 132507192107241)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 6715398561528040243240) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 8855446063959214129210) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 9445831922122285285390) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080497671) (lf 107214866432052) (lf 2080497671) (lf 2080497671)) (node (lf 133602945163411) (lf 1008900880973856812) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 6494019616045590200356) (lf 17114816747) (lf 17114816747))) (node (node (lf 122056462221454) (lf 123156242038880) (lf 122056462221454) (lf 122056462221454)) (node (lf 1581243) (lf 7084387489496965791790) (lf 1581243) (lf 1581243)) (node (lf 1925283) (lf 1099000915631702052) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 8707664936990316838954) (lf 3195157) (lf 3195157))) (node (node (lf 128104447402149) (lf 8264961087021922041886) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1144037459110920244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 7674593206973476683784) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 1153022668267044920) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 864780749256523806) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 9371765736944066543656) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 900825486912454720) (lf 123709085573325) (lf 123709085573325)) (node (lf 8892402629997261095088) (lf 828755793682972692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 927837191354310790) (lf 100066497855542) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 64324987297813) (lf 8855274919476792344620) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 1080980467123880020) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 801730897786585124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 88255274378863047984037892) (lf 7527028273677414498334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 9371954891426951331886) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 9003074050948594499626) (lf 3211559) (lf 3211559))) (node (node (lf 128105521160329) (lf 7822284265248361283614) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 7822284278442500816950) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152652) (lf 9445561702846107680776) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359067) (lf 1153055653616320574) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 92369915904040) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 918826691282436136) (lf 7583703087) (lf 7583703087)) (node (lf 1990867) (lf 954868682172563520) (lf 1990867) (lf 1990867)) (node (lf 112434676557187076642734132) (lf 1153018270220419092) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801122309) (lf 1008911880586788928) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675685179542) (lf 900814491527741484) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369933) (lf 950373879711924232) (lf 8389369933) (lf 8389369933)) (node (lf 70927023808577) (lf 8560172045895129923620) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 100617059377319) (lf 8264916051025648255006) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492703664705568816) (lf 102262634922036) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040911047) (lf 1062965522482430002) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 9002839867066505691184) (lf 3277107) (lf 3277107))) (node (node (lf 8633913991695749628042) (lf 8855355976573503766558) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710789) (lf 954863184882860086) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192058031) (lf 6493992582353198022670) (lf 132507192058031) (lf 132507192058031)) (lf 3260777))) (node (node (node (lf 13490004101) (lf 95668450787374) (lf 13490004101) (lf 13490004101)) (node (lf 132503030833321) (lf 6862972516317008347180) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 8855365006862502707272) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 1153035862406725652) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 1008918477656555596) (lf 12416376969) (lf 12416376969)) (node (lf 11511308769138242388008) (lf 9371900847131911159852) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 876647) (lf 950352990869733412) (lf 876647) (lf 876647)) (node (lf 141304358772929) (lf 801731997298212902) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31338833174537) (lf 864777994169122846) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 954875276826345524) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789159081) (lf 1153055659186454644) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 828760192132251698) (lf 3350935) (lf 3350935))) (node (node (lf 11879686309) (lf 1008893186003435550) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 8855301948771138011194) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946225) (lf 9002803819577788989454) (lf 62129856946225) (lf 62129856946225)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 25841409253391) (lf 783718702461075496) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 1080966173204283450) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 801730896981164052) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5301985295) (lf 123156241842228) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1144008871808237612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 1144026463994839116) (lf 6510288969) (lf 6510288969)) (node (lf 1144052310303654074) (lf 9002776810074652622884) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 7600923345159537033262) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 1004403883113906214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 8707691958588081111082) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335497) (lf 9371765731446508404766) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 8322482228) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 9002776794681489833992) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 9003056044246666379320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 927848736225869854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 7379562412976084877352) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353743) (lf 8855355995265201438784) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 1062942977795899412) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435940873) (lf 918841538850160698) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930791) (lf 7379562415175108132908) (lf 34638441930791) (lf 34638441930791)) (node (lf 614427) (lf 1144030862041382996) (lf 614427) (lf 614427)) (node (lf 9445881521099734106334) (lf 9445534696641506197540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905424130181) (lf 756691606870229022) (lf 125905424130181) (lf 125905424130181)) (node (lf 34638307647519) (lf 1144009971320422446) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676933) (lf 1153037514493132842) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 6789203556619568693296) (lf 3162411) (lf 3162411))) (node (node (lf 8560118009301034107016) (lf 864777998195752990) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 864791192335286326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080994217999302828) (lf 8781532959386884407304) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408225) (lf 9003074065242245660740) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 927848736896958504) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 8855446054063609479208) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632900) (lf 1008911877701107776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 1062947375842476052) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1243039680132456452) (lf 107215269625920) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 31339772813353) (lf 7822338316140471222316) (lf 31339772813353) (lf 31339772813353)) (node (lf 778271) (lf 116009482878996) (lf 778271) (lf 778271)) (node (lf 70926889590897) (lf 9445669804630327558180) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8486322024707362447522) (lf 9371720695450234617886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197695665) (lf 954868679756480564) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 1044957721445335096) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 1062946276330946608) (lf 3506487) (lf 3506487))) (node (node (lf 59926403964965) (lf 7822347315643144585246) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386436) (lf 1008906380411404342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485263) (lf 747675607630135310) (lf 140203773485263) (lf 140203773485263)) (lf 3342701))) (node (node (node (lf 1171595) (lf 927848737299611694) (lf 1171595) (lf 1171595)) (node (lf 1080969475564880044) (lf 7822203208151649861676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777863) (lf 8855446071655795523656) (lf 1777863) (lf 1777863)) (node (lf 113643749955258445950943320) (lf 1071986461069115412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14497022102) (lf 112163273277516) (lf 14497022102) (lf 14497022102)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 106994141370981130044981282) (lf 950357388916310052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291655872) (lf 1098969576328642598) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 26940786647049) (lf 954849988058710046) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 112158508154932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 9002650693891923230728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522881) (lf 9445561725935851864114) (lf 3522881) (lf 3522881))) (node (node (lf 15906250925) (lf 1080950780309930014) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967755) (lf 7600959380553625829434) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 9002839848374808018958) (lf 62129722695761) (lf 62129722695761)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 774708756708950046) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 864783491727261736) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1144016568390189114) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 936838887815544852) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96217938911367) (lf 10939760692) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 7600878308063751618604) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368585) (lf 8855446074954330406990) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619420) (lf 792723698531827748) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1351843) (lf 1144046259834699888) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 864786794020339758) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258181) (lf 950360687853895722) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1098971775351898154) (lf 3522847) (lf 3522847))) (node (node (lf 97318121808009) (lf 8264979101420431556638) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 7822257256844736544822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 7674638242969750470664) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391829) (lf 9445831945212029468728) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 1008893184392585246) (lf 4630683653) (lf 4630683653)) (node (lf 1071953480082833550) (lf 8265006128515753967656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322191048) (lf 7822347334334842257472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880243) (lf 828759092217905172) (lf 16577880243) (lf 16577880243))) (node (node (lf 663561) (lf 1080971125435793466) (lf 663561) (lf 663561)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056403) (lf 123153624793184) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678942) (lf 8560118002699601379364) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026913085091496068) (lf 774706000816341022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96111964126363120197550110) (lf 1080963973643681844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369543845) (lf 1044951123838697520) (lf 15369543845) (lf 15369543845)) (node (lf 3326251) (lf 8781451916583824146480) (lf 3326251) (lf 3326251))) (node (node (lf 90068884532267570048622626) (lf 7822320294045380313118) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443753096) (lf 8855337975369133785142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856700463) (lf 9002947931467330224136) (lf 62129856700463) (lf 62129856700463)) (node (lf 3514795) (lf 9445795942803289505896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 92369916493864) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 1080956277599633448) (lf 7583834161) (lf 7583834161)) (node (lf 118761551708356) (lf 1080969472007602240) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121147507) (lf 936849882931986452) (lf 8121147507) (lf 8121147507))) (node (node (lf 1302679) (lf 1008916280780783688) (lf 1302679) (lf 1302679)) (node (lf 66524279136297) (lf 918828890305691692) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826975) (lf 122607358050324) (lf 1826975) (lf 1826975)) (node (lf 70926889525313) (lf 9445831934216913190948) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1384489) (lf 7084333437505344225310) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 105561438289972) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 1099000916973879352) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 9002893910262034235440) (lf 3277113) (lf 3277113))) (node (node (lf 11879686315) (lf 927828392979054622) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871749) (lf 9372026953419035902006) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773255855) (lf 6567806580245934718990) (lf 140203773255855) (lf 140203773255855)) (lf 3285391))) (node (node (node (lf 13624500363) (lf 1080959579020197934) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 783720901484331052) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023635) (lf 1144024264971583560) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445145505848) (lf 6272640672762163413028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959676955) (lf 113262784872526) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 94566322470956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 1004410480049553444) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6567833617236861780010) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 86869740519454) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 1008922871206674484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 8781695112063214223410) (lf 3260741) (lf 3260741))) (node (node (lf 1941677) (lf 1144001175227432990) (lf 1941677) (lf 1941677)) (node (lf 131405666967695) (lf 8855355991966666555450) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991998988336) (lf 1152999578522861582) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107212987334686) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 1144006672784982056) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223433) (lf 7822320312737077985344) (lf 6510223433) (lf 6510223433)) (node (lf 141303419314353) (lf 801731996492808212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 783713206178758790) (lf 927848737836482614) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412501) (lf 7379535393577343860780) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777865) (lf 1144027563506499662) (lf 1777865) (lf 1777865)) (node (lf 70927023726655) (lf 8707655926492527198244) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 927837188803641390) (lf 69823350956079) (lf 69823350956079)) (node (lf 7852564549) (lf 1004417077522071594) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 9445615764733333897258) (lf 3260709) (lf 3260709))) (node (node (lf 128104447385737) (lf 9371783745845017919518) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 9371783759039157452854) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630956) (lf 9445525674049088651272) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359063) (lf 1153049056546455614) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 89620801880094) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 8265042157312772997160) (lf 3288719405) (lf 3288719405)) (node (lf 1080987069898653896) (lf 927847084676726848) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727597867093) (lf 1044931877552914452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 918841539252813888) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1144046255204139120) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 1062939679261179940) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88859811120685952419553314) (lf 7379472335485979164702) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592305) (lf 900822184887795764) (lf 4362592305) (lf 4362592305)) (node (lf 7047274535) (lf 1098994319367241776) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 7231952435987167510576) (lf 3211569) (lf 3211569))) (node (node (lf 6862972516324592599178) (lf 900806795214782494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772262603) (lf 8855364996966898057270) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090831) (lf 9445831918823750402056) (lf 132507192090831) (lf 132507192090831)) (node (lf 3309923) (lf 9445831974898843418734) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205152082650513412) (lf 1008900885470511148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030849709) (lf 1144006672785539112) (lf 132503030849709) (lf 132503030849709)) (node (lf 974937) (lf 1144019866925105216) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 127550328651796) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 1144024269602144328) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 8265096202707324796972) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709958062288) (lf 134155384815636) (lf 123709958062288) (lf 123709958062288)) (node (lf 70926620958785) (lf 6789194543922755797030) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 57727112241189) (lf 8855220868584682405918) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1080973869248479284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404873) (lf 1099008065611399276) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 9003074054247129382960) (lf 3440955) (lf 3440955))) (node (node (lf 130303739125925) (lf 954849990474891294) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513101) (lf 7379562422871689527354) (lf 15906513101) (lf 15906513101)) (node (lf 9372026984762097385646) (lf 7231916388498450808846) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3457393))) (node (node (node (lf 1679493) (lf 107214061666350) (lf 1679493) (lf 1679493)) (node (lf 92487031301390908245950482) (lf 864785690750517292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 8265096220299510841420) (lf 2023623) (lf 2023623)) (node (lf 8389615731) (lf 8560036937906308562980) (lf 8389615731) (lf 8389615731))) (node (node (lf 86441664369572064459407374) (lf 116561319755860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845856947) (lf 1008901980485484590) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 1062965521542905892) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 9002803834970951778346) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999369) (lf 7379517371482252951582) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 1144030862041055284) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 9002749773083725561864) (lf 16846266603) (lf 16846266603)) (node (lf 3408201) (lf 9445831941913494585394) (lf 3408201) (lf 3408201))) (node (node (lf 26941189349391) (lf 7084324435803647606824) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 927843786141843514) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 8781713106670514438158) (lf 141303419363565) (lf 141303419363565)) (lf 3441021))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 6862972514117985091624) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465225) (lf 1008908579166224442) (lf 5436465225) (lf 5436465225)) (node (lf 132507192074417) (lf 747687700647411732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5301723143) (lf 105564055535668) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 1080958476085526572) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 1008918475039309900) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 6567806592340562624548) (lf 17114816699) (lf 17114816699))) (node (node (lf 532511) (lf 123158389522528) (lf 532511) (lf 532511)) (node (lf 1532077) (lf 8264979110216524578862) (lf 1532077) (lf 1532077)) (node (lf 1990851) (lf 1153037514090479652) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 9002812842170206535722) (lf 3277077) (lf 3277077))) (node (node (lf 101716705222823) (lf 8855256897381701435422) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 131949449314356) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 9002947957855609290808) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 878307491057238046) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 7084387486198430908456) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595533) (lf 9371846814931498893376) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107209818288) (lf 882798990016725012) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600842271574514024582) (lf 100066497888310) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716797751741530148) (lf 837764096744439852) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1007699) (lf 9372026969911710318676) (lf 1007699) (lf 1007699)) (node (lf 115457138711701987074490430) (lf 7674647265562168016932) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88255274414891845003001860) (lf 7822176178857304195102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 1080959576134516782) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241477) (lf 1071979318270083114) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 9445795908718429044778) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 8265006123018195828766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 8265006136212335362102) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 936823494652968968) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391835) (lf 9002947964452679057476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 2617319431) (lf 2617319431)) (node (lf 3288703017) (lf 927833890268758056) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 954868682440998976) (lf 1728659) (lf 1728659)) (node (lf 134706416615636) (lf 828760191729549332) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1243022085866012676) (lf 1008913531800387648) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1107986125593821334) (lf 900814491796176940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 1004417075240370184) (lf 794719) (lf 794719)) (node (lf 70927023743073) (lf 9002893903664964468772) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 96218610196615) (lf 8855211861385427648542) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953526449) (lf 900825483422728244) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 1098994319501459506) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 9445561724836340236336) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 918821193455861790) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9371900852629469298742) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735759) (lf 7674584203072756809742) (lf 140203907735759) (lf 140203907735759)) (lf 3342697))) (node (node (node (lf 13490266249) (lf 837765199141748782) (lf 13490266249) (lf 13490266249)) (node (lf 132504104607913) (lf 7379481350381815316524) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038938879508502) (lf 8265096218100487585864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621122617) (lf 1062977062656868372) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14564139145) (lf 1008918479804039244) (lf 14564139145) (lf 14564139145)) (node (lf 106115288719529) (lf 8855446056262632734764) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 1004396186398179364) (lf 942183) (lf 942183)) (node (lf 141303419248833) (lf 9002812839971183280166) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57728185999399) (lf 900806791724957726) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1008918473160097844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110461640) (lf 1153055659991761012) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 7674674294856513683506) (lf 3375425) (lf 3375425))) (node (node (lf 11879686309) (lf 1008893186271871006) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 864793391090106426) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 9445534684546878291982) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 61026049810471) (lf 9371729708147047514152) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 1080966173472718906) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 828752495148040212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 123158389325876) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089973376418857106) (lf 6863008545114027376684) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967257) (lf 954876378753957966) (lf 8120967257) (lf 8120967257)) (node (lf 70926889558125) (lf 9445498667844487168036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 7822284274044454305838) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1044957720237375526) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 9002839863767970807850) (lf 3440927) (lf 3440927))) (node (node (lf 128105521160359) (lf 7084387480700872769566) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 139646433427508) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 9445498652451324379144) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408207) (lf 8781713129760258621496) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 2483101701) (lf 2483101701)) (node (lf 792729753094504590) (lf 7527136365566029725736) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085556937) (lf 918839885153534016) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 1098971775351734292) (lf 16577896691) (lf 16577896691))) (node (node (lf 401423) (lf 927848738104918074) (lf 401423) (lf 401423)) (node (lf 34638307680295) (lf 7527136367765052981292) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 1080987063925211232) (lf 1007643) (lf 1007643)) (node (lf 1153061709118619870) (lf 828752495550857252) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 774711505958748292) (lf 756691607138664478) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672815) (lf 1144009971320455214) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 1153044111562899498) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 801737494856351792) (lf 3195179) (lf 3195179))) (node (node (lf 1400875) (lf 9371810767442782191646) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 9371810780636921724982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 9445831951809099235396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 1008898686447255592) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 1008898683561574440) (lf 4362477609) (lf 4362477609)) (node (lf 102762089264516544363790356) (lf 1008911877969543232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1098976173398310932) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8265060173910305767468) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 122606552645652) (lf 1843423) (lf 1843423)) (node (lf 70926889590881) (lf 9445777891021384646692) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8486285992611741450374) (lf 783713200071098398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441873584) (lf 1008911876090232884) (lf 140750441873584) (lf 140750441873584)) (node (lf 66528037642313) (lf 1062965522885083192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 1098975073886781488) (lf 3522871) (lf 3522871))) (node (node (lf 59926672416805) (lf 8265069173412979130398) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802504266) (lf 9371954895824997842998) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773485231) (lf 9002758783581515202574) (lf 140203773485231) (lf 140203773485231)) (lf 3162479))) (node (node (node (lf 1400971) (lf 954870335063883822) (lf 1400971) (lf 1400971)) (node (lf 1080969475564880040) (lf 8264925065921484406828) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 2023641) (lf 1008916276016054344) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445950943288) (lf 1099008059235991572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605059720) (lf 1144026468625399884) (lf 118759605059720) (lf 118759605059720)) (node (lf 105565532897448) (lf 1080958476622889004) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 1004400584444756004) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 1153012772662394918) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57727649128485) (lf 1008893184392462366) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 954876376337989684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110232232) (lf 765686706262409224) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3547567) (lf 1098976173398409266) (lf 3547567) (lf 3547567))) (node (node (lf 1417381) (lf 9372026940224896368670) (lf 1417381) (lf 1417381)) (node (lf 114912858300559) (lf 7822320309438543102010) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 1044913185855356942) (lf 62129722695729) (lf 62129722695729)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 878296495940796446) (lf 1204357) (lf 1204357)) (node (lf 61027123585063) (lf 954855485616848936) (lf 61027123585063) (lf 61027123585063)) (node (lf 6510223437) (lf 1144016568390221882) (lf 6510223437) (lf 6510223437)) (node (lf 141303419347121) (lf 1062939679260966932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124955783) (lf 13087244340) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864371) (lf 8264961094718503436332) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777877) (lf 1080977168588996686) (lf 1777877) (lf 1777877)) (node (lf 14020102025499227553884) (lf 7231916400593078714404) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1368227) (lf 13087244408) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 864786794288775214) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258149) (lf 116009885745194) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 1153014971685650474) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289445) (lf 8855274911780210950174) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 8264979114614571089974) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 8560081958509419560968) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424597) (lf 1098992666072973374) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 8855301938875533361192) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 8265069192104676802624) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846315699) (lf 96761184387092) (lf 16846315699) (lf 16846315699))) (node (node (lf 5436219401) (lf 107214866939962) (lf 5436219401) (lf 5436219401)) (node (lf 101717107957911) (lf 8855301941074556616748) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 1144037459111116896) (lf 2056395) (lf 2056395)) (node (lf 2105473) (lf 8707691955289546227748) (lf 2105473) (lf 2105473))) (node (node (lf 1026915284114751620) (lf 6715389548831227346974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96114251522628260181950494) (lf 100063611633716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041038983332) (lf 1062965522348212272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391789) (lf 9002812845468741419056) (lf 3391789) (lf 3391789))) (node (node (lf 90068884478223274941366282) (lf 8265042151815214858270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 9445669789237164769288) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162467) (lf 9003083092232709718120) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 900827139401121836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91882494649641645491191848) (lf 1080956277868068904) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134154915848402) (lf 9372026958916594040896) (lf 134154915848402) (lf 134154915848402)) (node (lf 8523817079) (lf 1062950674377408532) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237127) (lf 1080973874818842696) (lf 1237127) (lf 1237127)) (node (lf 35737953542185) (lf 9371864818334892130348) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 122607894986772) (lf 1843297) (lf 1843297)) (node (lf 70926889394241) (lf 6567806593440074252326) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 26940786663461) (lf 7379481342685233922078) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 1144019866924613684) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 1153044112502423608) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309881) (lf 9002947953457562779696) (lf 3309881) (lf 3309881))) (node (node (lf 130304007577771) (lf 9371873817837565493278) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980293) (lf 100063880609846) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762366017742) (lf 9002776797980024717326) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375473))) (node (node (node (lf 1417355) (lf 1080959575597277230) (lf 1417355) (lf 1417355)) (node (lf 63225610018867) (lf 9371729710346070769708) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728663) (lf 1144024264971616328) (lf 1728663) (lf 1728663)) (node (lf 113643749955257345633878072) (lf 6494001601647080685604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959644171) (lf 113262784905294) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957843482) (lf 1144008871808794668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 950373881590972452) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 6789194546121779052586) (lf 3219847) (lf 3219847))) (node (node (lf 31339370061833) (lf 1144001175226843166) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 1080980466318344244) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 6493992579054663139336) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 8781713126461723738162) (lf 3293509) (lf 3293509))) (node (node (lf 1433647) (lf 774711498374479912) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 918836586887086138) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 9002947934765865107470) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 131403519221931) (lf 6863008542915004121128) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965257) (lf 8265042170506912530496) (lf 7583965257) (lf 7583965257)) (node (lf 132506789224625) (lf 1098969576328445972) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927828394254614662) (lf 1008906383028650038) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638464533) (lf 7527109346167288709164) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 1008922872817385556) (lf 761931) (lf 761931)) (node (lf 69826975227967) (lf 9002803831672416895012) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 29140078370853) (lf 756691602306826270) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956063) (lf 8855446057362144362542) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564517) (lf 1044951123436044330) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 9002947950159027896362) (lf 3309861) (lf 3309861))) (node (node (lf 101716705222793) (lf 7379562407478526738462) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035271) (lf 7379562420672666271798) (lf 128107132035271) (lf 128107132035271)) (node (lf 110016382146554406048989228) (lf 7674647250169005228040) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408215) (lf 1099008059235991614) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1351813) (lf 107212987924510) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 900812292504485928) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 9371873836529263165504) (lf 696403) (lf 696403)) (node (lf 68727597867061) (lf 1062946276330831892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 927848738507571264) (lf 12013723795) (lf 12013723795)) (node (lf 828762948696850582) (lf 7600959372857044434988) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389402717) (lf 1144046255204171888) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841345) (lf 1098968476817014820) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88859811084653856798556166) (lf 7527046288075924013086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 70922862583857) (lf 918836583665713204) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449927719) (lf 1099000916437008432) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 8560118009296671146032) (lf 3162419) (lf 3162419))) (node (node (lf 8633913991695816810658) (lf 9371846796239801221150) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15772278987) (lf 927841586850152502) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090799) (lf 765690004797292558) (lf 132507192090799) (lf 132507192090799)) (lf 3342691))) (node (node (node (lf 11342520455) (lf 1008913530458210348) (lf 11342520455) (lf 11342520455)) (node (lf 106114751783081) (lf 1144006672785571880) (lf 106114751783081) (lf 106114751783081)) (node (lf 729111) (lf 7600977402648716738632) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 134148203724820) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 927853686511222860) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617616424) (lf 8855392013067104190508) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 140752589668568) (lf 140751649374228) (lf 140752589668568) (lf 140752589668568)) (node (lf 70926084087873) (lf 8560081975002093977638) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 31339370061863) (lf 783713204634501150) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 109959216431156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 1099008066416705644) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 9445795912016963928112) (lf 3522875) (lf 3522875))) (node (node (lf 1417387) (lf 954849990743326750) (lf 1417387) (lf 1417387)) (node (lf 15906480325) (lf 7527136375461634375738) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 8560081961807954444302) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 1679533) (lf 1144021519413788718) (lf 1679533) (lf 1679533)) (node (lf 92487031319405306755432466) (lf 900814488306352172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1630359) (lf 8855392030659290234956) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 8707610890496253411364) (lf 8389615675) (lf 8389615675))) (node (node (lf 14899470486) (lf 116561319788628) (lf 14899470486) (lf 14899470486)) (node (lf 16845856939) (lf 6863008546213539004462) (lf 16845856939) (lf 16845856939)) (node (lf 1892515) (lf 1062972118612672548) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 9445525692740786323498) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824421) (lf 7527091324072197799966) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 1080987063388209204) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 9445471630853560107016) (lf 15906726091) (lf 15906726091)) (node (lf 3424585) (lf 1044936275599540280) (lf 3424585) (lf 3424585))) (node (node (lf 61026184060971) (lf 8264916056523206393896) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 8855392020763685584954) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 9003074035555431710734) (lf 132507192107217) (lf 132507192107217)) (lf 3473789))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 61027123601455) (lf 8264925063722461151272) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192783) (lf 1008908579434659898) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 765702099425329172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3154370575) (lf 113262784528436) (lf 3154370575) (lf 3154370575)) (node (lf 837769598262853778) (lf 94566053478444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385289) (lf 1080976069077368908) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 6789167521225479897124) (lf 16846315707) (lf 16846315707))) (node (node (lf 794655) (lf 123156242071648) (lf 794655) (lf 794655)) (node (lf 1581229) (lf 7379562416274619760686) (lf 1581229) (lf 1581229)) (node (lf 1990819) (lf 1153044111160246308) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 7231952432688632627242) (lf 3293461) (lf 3293461))) (node (node (lf 97318121824393) (lf 819742001653530654) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 131949717749812) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 7231889363602151653384) (lf 16846250155) (lf 16846250155)) (node (lf 3457357) (lf 8707908139066776682552) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 900827138461597726) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 8264979106917989695528) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573321) (lf 7822338327135587500096) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818463007429755056) (lf 936842186350477332) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122889) (lf 878307492936286266) (lf 122889) (lf 122889)) (node (lf 1499191) (lf 837764097012875308) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 116556555026516) (lf 679963) (lf 679963)) (node (lf 141304358985975) (lf 8707664933691781955620) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 88255274414894044026257412) (lf 8264898036627138740254) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705583) (lf 1080959576402952238) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241445) (lf 1098994318964588586) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 9003083058147849257002) (lf 3260711) (lf 3260711))) (node (node (lf 8560081976655523119240) (lf 8855301933377975222302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 8855301946572114755638) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080994218401956012) (lf 1152996279987978248) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 837761900606865448) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 8855392010868080934952) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 16443654372) (lf 97860696031252) (lf 16443654372) (lf 16443654372))) (node (node (lf 10182981059645083369476) (lf 1080971125838446656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 9371846803936382615596) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 950352989393338382) (lf 778319) (lf 778319)) (node (lf 70927023743041) (lf 9445615761434799013924) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 127005875298439) (lf 774706005379743774) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559289) (lf 918839882200645684) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 1153037515030003762) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 882802288551772208) (lf 3359031) (lf 3359031))) (node (node (lf 26941055131685) (lf 918821193724297246) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 8855446061760190873654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735727) (lf 9002749776382260445198) (lf 140203907735727) (lf 140203907735727)) (lf 3178861))) (node (node (node (lf 900812293645844612) (lf 900827139535339566) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 7527055302971760164908) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1777875) (lf 954873080487510088) (lf 1777875) (lf 1777875)) (node (lf 66528306077753) (lf 1071984262045827092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12349259912) (lf 1080976073842098252) (lf 12349259912) (lf 12349259912)) (node (lf 12953526455) (lf 1008900882584829996) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 950356289404665892) (lf 942187) (lf 942187)) (node (lf 141304291786976) (lf 8560118003799113007142) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 57727112241161) (lf 918821190502875166) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1080976068271767604) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992019110461608) (lf 6051171642093026263048) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408193) (lf 8707691962986127622194) (lf 3408193) (lf 3408193))) (node (node (lf 1450157) (lf 9371954882630858309662) (lf 1450157) (lf 1450157)) (node (lf 100949364644900102929465358) (lf 864793391358541882) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084202545) (lf 828740400922951694) (lf 70926084202545) (lf 70926084202545)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 819747494782468136) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 90164114522132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113810124955787) (lf 10939727924) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 7084369473998944649260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901705) (lf 954876379022393422) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 6567833613938326896676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 8265006131814288850990) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 950356289807319082) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 9445561721537805353002) (lf 3473695) (lf 3473695))) (node (node (lf 128104447402121) (lf 7527109338470707314718) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 139646433460276) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 6789194527430081380360) (lf 59930564993069) (lf 59930564993069)) (node (lf 3440975) (lf 9003074058645175894072) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630585349) (lf 1008893184392323102) (lf 4630585349) (lf 4630585349)) (node (lf 1071953480082866342) (lf 7600923341861002149928) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132506252353741) (lf 918839885421969472) (lf 132506252353741) (lf 132506252353741)) (node (lf 16846332147) (lf 1153014971685486612) (lf 16846332147) (lf 16846332147))) (node (node (lf 663567) (lf 1008908582051905594) (lf 663567) (lf 663567)) (node (lf 93696104730989123407855638) (lf 7600923344060025405484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1080987064193646688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153061709118554334) (lf 7231952429390097743908) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1026915284316102818) (lf 9371702681051725103134) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 864791188308672564) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 950367285326413872) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 8560090987698906873904) (lf 3244331) (lf 3244331))) (node (node (lf 32438747504683) (lf 7527172388865490616350) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262138234951729288) (lf 7822320307239519846454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574799) (lf 8707800026287440527368) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 9445831958406169002064) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 1080971124227833896) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 1008898683830009896) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 9371954901322555981888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539668) (lf 1153019369732063252) (lf 16443539668) (lf 16443539668))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 8855355984270085161004) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 116009885581332) (lf 1827023) (lf 1827023)) (node (lf 70926889590849) (lf 9003074047650059616292) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8486322021408760414342) (lf 6715398556030482104350) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 1080969471201902644) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1062972119954849848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178809) (lf 1153018270220533808) (lf 3178809) (lf 3178809))) (node (node (lf 1351139265060642852) (lf 8855364983772758523934) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12249124504285802504260) (lf 1080963974181027894) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203773452495) (lf 9445480641351349747726) (lf 140203773452495) (lf 140203773452495)) (lf 3211631))) (node (node (node (lf 1663115) (lf 1008901984982138926) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863656) (lf 8855220876281263800364) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777815) (lf 1080973870054113352) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445950812216) (lf 1153051255569743892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118759605059720) (lf 954876383787122766) (lf 118759605059720) (lf 118759605059720)) (node (lf 1531963) (lf 1080958476891324460) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 950360687451242532) (lf 1925349) (lf 1925349)) (node (lf 141303352131776) (lf 9445795906519405789222) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31338833158153) (lf 1080950779504132126) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1080977167783411764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992018976014504) (lf 936823494652624904) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178821) (lf 9002947954557074407474) (lf 3178821) (lf 3178821))) (node (node (lf 15906218149) (lf 86869741076510) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967751) (lf 900822188377571386) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084153393) (lf 1071934784022233102) (lf 70926084153393) (lf 70926084153393)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 878297595452440606) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 1008898681950601256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 7527172407557188288576) (lf 7583965261) (lf 7583965261)) (node (lf 132507057660081) (lf 1098968476816801812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113811198697607) (lf 878304194132918326) (lf 113811198697607) (lf 113811198697607)) (node (lf 29140480991253) (lf 819749698234925100) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 113258020143182) (lf 15101272265) (lf 15101272265)) (node (lf 14020102025498824900700) (lf 7674638258362913259556) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1400995) (lf 139651063988344) (lf 1400995) (lf 1400995)) (node (lf 69823350956087) (lf 9371846805035894243374) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315693637) (lf 950367284923760682) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7674728333653995716650) (lf 3195173) (lf 3195173))) (node (node (lf 101716168319113) (lf 837756400163045406) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 8855274924974350483510) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792429613) (lf 8707655911099364409352) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473749) (lf 1062977062656868414) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122437) (lf 1080971123556745246) (lf 1122437) (lf 1122437)) (node (lf 26941189365801) (lf 864783495485456424) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898670284) (lf 8855365002464456196160) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9224480056519836713138) (lf 882802288551657492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 663601) (lf 107214866972730) (lf 663601) (lf 663601)) (node (lf 135802102669491) (lf 864785694508711980) (lf 135802102669491) (lf 135802102669491)) (node (lf 137453853360330) (lf 1144037459111149664) (lf 137453853360330) (lf 137453853360330)) (node (lf 70927023841401) (lf 9002839860469435924516) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 30239724216359) (lf 6862963501421172195358) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 100063880069172) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1062972119417978928) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 9445534703238575964208) (lf 3457327) (lf 3457327))) (node (node (lf 90068884532267569981440010) (lf 8855337962174994251806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 8855355989767643299894) (lf 5302231115) (lf 5302231115)) (node (lf 110621361578709332567834670) (lf 9003056017858387312648) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3195235) (lf 9445831971600308535400) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 97318524526761) (lf 9372026945722454507560) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154714497220) (lf 105561438748736) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121147495) (lf 1098979471933243412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1499287) (lf 109964249989192) (lf 1499287) (lf 1499287)) (node (lf 66524816023605) (lf 7822347323339725979692) (lf 66524816023605) (lf 66524816023605)) (node (lf 8657838161) (lf 129756532932628) (lf 8657838161) (lf 8657838161)) (node (lf 70926621089889) (lf 9445498668943998795814) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 31338833174565) (lf 7822203200455068467230) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 954873077803057204) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 134154579509310) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 8707908134668730171440) (lf 3359035) (lf 3359035))) (node (node (lf 11611234469) (lf 8265096195010743402526) (lf 11611234469) (lf 11611234469)) (node (lf 15906480331) (lf 1144014369366933558) (lf 15906480331) (lf 15906480331)) (node (lf 8855513644349823500462) (lf 6567833601843698991118) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408241))) (node (node (node (lf 1679499) (lf 1080971124630487086) (lf 1679499) (lf 1679499)) (node (lf 92484965266054652776169490) (lf 819749693805723692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023647) (lf 8265069198701746569292) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 6567788577942053109796) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 1144008871808827436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925351) (lf 1004417077119418404) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 792726997066711082) (lf 3252619) (lf 3252619))) (node (node (lf 57728186064937) (lf 6863008537417445982238) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 116556286296116) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 7674584199774221926408) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 9003074055346641010738) (lf 3342661) (lf 3342661))) (node (node (lf 26941189349415) (lf 6715389554328785485864) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 7822347331036307374138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279994892218925104) (lf 8781695092272004923406) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 878301993499017246) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 7084369471799921393704) (lf 97318524477583) (lf 97318524477583)) (node (lf 7584096337) (lf 8855337980866691924032) (lf 7584096337) (lf 7584096337)) (node (lf 141303419117745) (lf 792726996127137812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 927837190347636870) (lf 1008913531129298998) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864357) (lf 7600896322462261133356) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007709) (lf 1008922873085821012) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634747998) (lf 9445525689442251440164) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 88253503491431971867082756) (lf 7084306415907579953182) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 1008901982096457774) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778560549) (lf 1062965521945559082) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 9003056036550084984874) (lf 3326245) (lf 3326245))) (node (node (lf 128105521225897) (lf 7527136360068471586846) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 7674674271766769500168) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424599) (lf 1153051255569743934) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1613957) (lf 1144021518340046878) (lf 1613957) (lf 1613957)) (node (lf 3288719401) (lf 900812292772921384) (lf 3288719401) (lf 3288719401)) (node (lf 1745107) (lf 8265096213702441074752) (lf 1745107) (lf 1745107)) (node (lf 66528305913909) (lf 1071953475719790612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 115460667523219) (lf 954870336271843392) (lf 115460667523219) (lf 115460667523219)) (node (lf 1107986675685277862) (lf 8265042159511796252716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820749) (lf 139646433460344) (lf 6241820749) (lf 6241820749)) (node (lf 70927023808625) (lf 1153011673150767140) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88859811120682653817520134) (lf 7600833264370896437278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8657575999) (lf 1008908577555300404) (lf 8657575999) (lf 8657575999)) (node (lf 15638257863) (lf 1153037514895786032) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 8707691961886615994416) (lf 3195187) (lf 3195187))) (node (node (lf 8633859947400709554314) (lf 7822338308443889827870) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 792711602964168718) (lf 140203907735783) (lf 140203907735783)) (lf 3178857))) (node (node (node (lf 13490004103) (lf 1080971124496269356) (lf 13490004103) (lf 13490004103)) (node (lf 132503030849705) (lf 783720896652492844) (lf 132503030849705) (lf 132503030849705)) (node (lf 974919) (lf 8855355999663247949896) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 140746078797844) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 954875282128011340) (lf 12282224791) (lf 12282224791)) (node (lf 94300641436780481776877608) (lf 954857687056285740) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 140752589668560) (lf 140752454680596) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358904033) (lf 9002803832771928522790) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 26940786663433) (lf 819741997224329246) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 109959484866612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388489) (lf 1153051261139943532) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211583) (lf 9003083061446384140336) (lf 3211583) (lf 3211583))) (node (node (lf 15906218155) (lf 9371900839435329765406) (lf 15906218155) (lf 15906218155)) (node (lf 1062963875027697860) (lf 7822284280641524072506) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946281) (lf 8707655914397899292686) (lf 62129856946281) (lf 62129856946281)) (lf 3178869))) (node (node (node (lf 112161729888388) (lf 100066497314868) (lf 112161729888388) (lf 112161729888388)) (node (lf 92487031319406406267060242) (lf 918828887084269612) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023575) (lf 954875279242330188) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 9002758795676143108132) (lf 8523833403) (lf 8523833403))) (node (node (lf 14899470478) (lf 1144030866671910996) (lf 14899470478) (lf 14899470478)) (node (lf 138001260109995) (lf 7084369475098456277038) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1071972720797663268) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 6789203553321033809962) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 7600878300367170224158) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 123153356161076) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 6494001586253917896712) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 1062950674377457720) (lf 3457353) (lf 3457353))) (node (node (lf 34637904994343) (lf 774711502937882664) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465229) (lf 954865383637680186) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107185) (lf 9445795893325266255886) (lf 132507192107185) (lf 132507192107185)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p24512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c42ed412f8a6204b6089812e800f07b40968195000e0bbc0f6858f1b3e3f946ce87331b660a846b7473382263fb22c7c1ed0c8636cc2c787331b391d56177811300da0702399c1ed032a001c17786ff03da065400382ef05ca0c2237fc11318c51bde37f87ca8cc71fc43904195821e36240eb81111b3a043c0ca8d88800f001c13ac1ed025904a608980410a6604ca003c1291b3a400437b81d9000d05f609e80471ad1001e37b817d033236b40bf8d830a763fd40948d9d02a63624331875504ea1cb437a8723027a001c3998daf0a1e09fa399c1f10def00f40948d9d022604d42988db30b1f0a6c6b745558dee1c9213fc7e10aea1ccc27586ff0f7905f60988d930226071413f817d1b1109fe0e281991b5a05fc6c1853b1fea04a46ce8153022609fc6d8803d026a143429685330a6236bc6d48db30ae60d3c31584eb0f6e369437a82ad0e4604ea13fc06d038a05fc6c18ff5025236740a981130b0a06fc1148d691b4a011c15681390e421c8c37986f50ede1efc39f87b705be06646d6817f1b0614ec0948d9d02a604c46c9850d0a5a14cc2988daf1b5236cc2f6834f0c561554275827f0c7e163c000835e9feb04a46ce81311fea35e40bf90019fca367a7fac1f50262364c0898fe51b3e05fc6c18203040236c46b4858500e207640df4fe5852635ba094c1291add3f8e0e48fc985f236223f0c57503651f7e3238db28f8f15ec2be84b68eab07143ef46639b1207140a981310fc1051e285802b028e142c015866301c20b0a094c1291b12075c0cac11305c213bc27882f9051a00840e0412b85f20652094c1311b26044c094812b02fb07246d7803d200104ae0be82a7025207bc6d982a11b3e06646d681ad026205fc6bc8d9302260b84278812b1fc60a2c1e0802100fd07be08985310c6204d400a828a825306b40a981311b26071409487551b3e05fc0cc8d831af236b429d81ef1b5e15d428785ed03661cac37987bf0f8e15547e4863d0ea505f60d68153026205f40e287551b3e1f860bf81991b0635e46d6853b02761c8c37a872d0fbf06cc3e1c57503e236ba3aac12905421d4e6d986f98c62191a0bec17d1b3e0a8437c417d835a054c0988d93022605fc0cc8d831af236b429d813b0e461bd4396803d026a14b46d78575039206ca098c11303ca3fd46cf8d6f02620a843a94131826205f40f2812d822600f409647539b6614c416f474f817609da381c2090e063622383c113002604d2381c1f5042a084c7f246f99b66190e29882e08b07044c09a4131826236cc2acc53103ca0b8608982df807a04d2134c2df0e7a1fc43a741319b0604c40f28ff51b3e0aac6d2420d86a20104299836e832b15fc0e041319b0635bc0f28ff51b3e04c40a981951b5a1444333853b041a111c2248da906a201042998371070a15643e186f90ea60b82106cd8303ca044c1068da90082160a106c131032a36b429d81e51fea367c333851102a604346b78033041a17742aa87bf0f821bcc37a87210e060ecc00280c8841b35bc0198357069e04c40ca8dad0a7607947fa8d9f0cce14440a9810d04d21bcc390813b05c21d443a986f50df21dc43f087c306ba190c106855485c30b846cf420d83ca3fd46cf8667041a36bc2c98a86841b14b42d285790afe0832134c34f0a221dbc3df87df06be155432183c10e0d04c66b781e51fea367c0988da9069e146c0198449200e36b4333853b02ca402432182690e421bcc3b787bf06be15541e085dd0e0f16442d38dae84d3367c0b2853b021a35bc09d83b303ea001413485dd0aaa1f0437a8703018d09a66b78d9f04d20cdc16f8755018e1bf637e8706a013059429d810d0fbe1f8437986f50e421d443e0813b05be15540fa83370bba09a2803c1e5200b044c293812ea0071fc439550018a5a04d27ffc13b04f23ff639187f30e7d3fee00d81be9ff3124c22a4ff78c620a327fac03d03223fce089812c8263044c020853302613fc628c8031024d3fbe2c4807303813fb62988631051a005409a4feb9ade35dc14b829d1b3a367c17c8fe9868a0c227f3c20104063f966b48db100e216140df4fe38a1a14b46d785750bda06cc2ce872b0fe21f1a631c28705120054278813498bf124426d45ab83e6169e2d384ef0b551c360878047041604f2384c8050e11028e232870d0fd61e7a050c0a10036028a62ecfe318ba317c1ff8c6298bb105c2058c5c9fc71074208840518f136ae022853b0279248603984b68ed31fa43f587688adf15bc49089b90a9e26da6c3c7ed0eff1f743bf4d799b06364c0fb8d889a5f25944b8854d12dd0836697820d1b620e246d54d2f9b120e246c3456f8ade24ac2a689288adf15442a989e88adb15bc276856c874705840aa8d7887330e8c1cc84808d1334c469784808d0f1a24343850a876714ec09f43ad876611ac1d64fe18226160e29981348b03160c2c084b69fbf0ef425b858107f13f7624d80ee9fb71eac7ecc7f90f253f5e3fc87aa9fab0edc1e446a789a2120435384b69fa71a143574fd187720f7a7e7c6850c6a0a327e6cd7f1b1e05946ca45db8b0a070a2ecc5db09ee17627e5c1bf0b0e03c62c484b681cf03c423780e69f9315d42cd4fc785920c2c7e2c273055d3f0e7e18109020a278a7e1c9a9020e312a7e0cdb11b5e178c6c94fbf80de12da7dec10b0245) (q (ReplayFast.packedGroup 6 0x1c143e9871b0262049a095c0071aee042c277850d0a46049c6d687150a76056c3f8872102550a3e0038d7700620464085851d024e1c5438d87f10fa61c8438280c9088e11246d4828f09de14946d6853b02b604ae095813b04123622147c0071aee042c6618cc506e60dc41cc8dad0a76056c09d807d0e0503160fd8119000e35dc0858289050e18c405c8db31ade147401882a3024e1c6c3e98705018907ee005817d838a3fa2095c119000e35dc085812b03860084038828f1ad20a9c023813e8257001c6bb810b03ea086c0be41218bbe15d2063c37d005501461a7844906b9002e6c980071aee002c0aa8d8302a60acc08c816d1b5a15040a7805100a600746618cc5051613c43198481093615aa005cd93018e002c17781210256362409880071aee071c0fa810b03f635bc6d880310456048c6b4871500d21fc439581b082570be4005412185de0acc08c80071aee0484095814902a206342a28dad1b6214547e481fb800e35dc08581c703fa15dc0d9872f0fc61c642ce412b8566046400e828a82430bbc159811909f218c40a88db3009e35a47e480071aee147408581fb038e01a40d8872f0fc61c640908083854635ba005c0c705660464005808309f214fc0a8408382320acc144400b818e0acc08c80830a7e002a041c0c70566046427c82888017364c06382b3025604640038d77021633140a7818d1b5a14543798d89038e0a2414386290c6202e405e8db31ade00c4151811f0e2a1c5c3f887f30de21cac3da873b001636c41158da5020635a403481b50e7213a4007875504aa17bc0418db5068e258a3aac30f0616257a005c5770a72002a379c0c70de60acc08c828909fe1d4e0ee81c08de70acc08c8021050d04ae08c81f50256006c010815109f20a3a095c1f5023204ac0a8801d009e0a3c6b484ff03f61d52095c1f509ee15140e18db103fa3622063cd931b06031c0ff8da4818f364c0038d770216031c3f88715025604c42cec1a9024504ae08c80071aee07140e381cd1b1236bc036812a8b37001c6bb81a9806235ba063cd831b2606a406345758ae6166a0d4c72b0e4204640038d7702160a9c379813909c614f400180471b6235a40d481b51b121614114807105f2070a0d4c119000e35dc0e281c71b1201b417c82290375031e6c18d930232001c6bb80c7050e1f2c0038d7705de042c7e4872b0e4206cc0d884e3000604f2063c72b1b06364c08c80071aee042c0108015005202e405e8d6f006215d43a9828909e213e427f86330c6236cc28e82a3024a1c6438d87e30fa61f243828a77018e07040ef8daf0192001c6bb851d1986331422384491b520dc41b98399078236b42f6859c818f001c6bb810b0e561c846c98d89035206cc0da853b000636b409c80071aee00c408582a30a3a049438d87d30e0a1c5c3f9873b018e09541858da4818f001c6bb82a30062330c66285dd0aca0e646d48449018d29de0038d77038a071c0e08d888ea7001c6bb87530f97071c7e4475385de001c6bb810b03663f222bac0071aee1cac3908d831b26042c271813b027a000c0238d690aea0bbc7e487398216071c0d845759ade02f40108d9302320a2431a86330c6236cc2ba87531b5d15d62b885750e721d560e18d888ea7001c6bb82a3000e35dc0858571198a07846c481c703623694185832106461d4c1a386ad01fa25d23a9c0fd12c507860f081c08e7315d42b98d89045236c2379c0071aee042c15382b31b06055409d453f803a0a1a16fc399090214fc2b541838a461be209ac493090104c60038d770a1a14743a9400783da001a088c06b0135001e13a813502fe367c0988d931b4a0ce40c18d8903f204440038a5f14f6050c53b82a91b3a0c0c37f400b836a002c275413584ea054c08881831b12360c0988d79026a06646d6853b05be06a43798739000e364c0f687cb14f609541a387548f9704c46c9833b1b491f0e2fd85a485bf060c6c485751b5e14b408982df03061f0c6c447558bde36d23a7c52705c106a608787210e5604f400181b4826b07b401e813104ea044c0d48527026909a640287e483df15dc6d841d9840e09520c1c1d90226060c29382de8307060c0ec82691b3e044413a8007026236b40d481431b4a29dc1548d9d03de36cc3338a86830707640888275000e04c408987cb1b06060c03681bf0afe16147e0874e84d3076453c85850eaa09a253cc275033236b40988d931b62179413482ef0222001c08981d9150a188c296857f026a004c0e0426984d23674088800703b20be453c47cb8222001c0988d9302263f9c52f426984ea05fc6c18269055a36923a7c623150909a6134827502fe360c08680070deb1d3c6b7426984ea06646d6817f1b0614ec08681530262364c39f86f50e4636940ff82ad0275044613a8153000e04c46c98113038a1efc27785270a5a14c46d68daf1b6607246c4806d037e07040fa82ef1fc636746d281110c5609a46cf817f1b0614ec1568ffe84d304c46c987bf0a5a36bc0e48d8909de0714089806d038236947f18d9d05de14c46d985271b5a09d40a980070cce1f2c19c82a904d11f2e088862b04f20aa46d247bf838a0b823dec0ad1ad1146e1a883dd06e50d7e1a7851b08920d7a1e9c3d3096d04ce089852702651ede296876f822604ca2edc35106e5163e027814c832b) (ReplayFast.packedGroup 6 0x50439087230fe21fcc38a873f04f60004093812502ae05f46cf40038016367405c8db30c56001c6bb851d053207d408581311b12000c6c18221043e04046d88d6900d206dc39787e30e321d043dc827d0002003409384eb039614e46d782b51b59000e0988d890016367405c8db30c56001c6bb82991b4a07d408582ad04f21d0c3e987270e6204fc6b482231b6215dc29e8002827f01a4023813f036d04c60058d9d017236cc31580071aee0a646d281f50216086c10c821d1ad2360c6d882ad008e14f413c8ffd028102e60038d77026202e428a8dad0a3216746d741319b4a07d40058d9d000e35dc085857109c604046c182ad026236c410e8223029236246b48daf05e2011c03485290bfe050439187f30e5a06c40e285a4826315c42bb85731b1236bc0ea852902620bbc2d2826105b904c60fa80071aee042c0808d8309c6002c6ce8da5055a15dc6c4821b1ad2011c0a087230fe61cfc2b98daf03aa139c19a82788203086411081ef1b1102e66d2800b1b3a04c429b80b9054e0ab41548d831b3e08840c28db10a7236b4291856704c20bb205cc5371b4a07d40058d9d000e35dc08580b91b62087411082231b12360c6b482f10a76011c0348dad036e148c302872f0fc61c9409c81530acd02e627285371b4a07d40058d9d000e35dc0858cc50a7a14e46c18dad0432087c0c485231b1235a41788069036e1cbc39687e30fe61d043af827901720a446cf81e705da0ad42b382b91b5e186c0e58db5020203e419f8938826307a46d78149026236c20a4cda503ea002c6ce80071aee042c10e8221044636246c18d6907660ab4023872f0aaa0502098c1e91b5e36940fa800b1b3a001c6bb810b02921fcc39683b31b12086c10c8d691b06011c15681410e4a1f8c3b087d1051e36d409882ef069207441844335800e3faa098c00b1b3a369410c8d83055a086c6b481f5198a04c434c80f906690ece08582f103961f820a4c1e91b5e36940fa87cf029236d4147c69b0bc216da0a4c7231b4a001c6bb83b31b5a148c30d86291b3e05241478d828c53186c291819f0ace166e27c864687671f3c0f48daf03ea33142ef85b70d3204c61a486eb076613c409843b398be193a0f4cda503ea002c6ce80071aee042c29486f11b5a07a41d98d8905e2166c6c18221043e36c46b48069036e1cb43f987cf0c5236940fa85dd0c2a16dc34d8db48b3736940058d9d0de236b42cd81f5000e35dc08582ad02b604ec39087f10e2a14fc09243b39b4a07d40058d9d000e35dc085821b043208742bf8d691b0636c42d28047055a056c2ee8615076636d4392869b0fc61f442db46f18c2214a40f486298b4a17be27f86468b3b07a430885290b4a15ec2d38cc3198a0a0a001c141000606da2bac00b1b3a001c6bb811f0a7f0a5c6b742dd83be0c220f0c57f00da0782155c7170fe61d4416e4149855614f40a444e98a5216a205cc3370171047e0038d770216166c08f437d8a8a16147fd815086e713fc2d2433383ce0c2215ac6110a420a3e2a081890acd0a1e7f88d6e842b0cdc184400b8016039a105c21f0a8206242c741fb82320a1a0dac7170fe61d420d4c069041606d2029c053029905260858157042a04ea09fc4e3028104c662f8648819301b403f40b981f20cca005c13f0566360c6d280b905020adc15a82ef0016001c6bb810b02620be46c48209035205246d787e10e5e1f8c38c80071aee042c6618cc51ade00c47f882a3024636cc0ad8dad0a4603220a4c0071aee35bc0ca80311b660a8c0a441a9827e02e417c8d8900160d1417d8281056a001c6bb8cc3198a07140e58daf050606547df807f1ade36cc01f8da90892001c6bb82a31986331422b80fd12d604145a5413f8172001c6bb828f1b5e04fc0e58fc8827f001c6bb81a903f60df46d980071aee020c0038d7703f60df46d9851d0172042c0938fc90e2a1fc4395828f1b5e001c6bb80b905de002c08c810b0fc204fc6d2428f86e60a3a1bec1190c620a2a09fc20f041204fc6b4804f1b050dce0fd81190c6a0a2a147ccc3198a0a0c14742df8f4e1dd2147c00b03d607ec08c828b050b13c427f85a883f702e40038d7719863314010801503f6071417c82fb1b12072c6d7807f05070f5c25b41fb800e35dc6b7803101720a1400e82ef00160464085813105f20d146c48da5027e05241518db3032a36bc3f0872f0fc61c64091815305d9065629486468293001c6bb810b024e1c543f8872b0fc206cc0d88daf0aee01a40f48db11ad2088c52f413f83ea08246c18185029103260cf80c8818b148c32340b983f604640038d770216031415382b31b4a360c2cd80b91b5a145429d815b02461c543f88721027e04ec02381f5041208546b48d89032a36c205cc0c5056e0ad40058cc3198a067c05c8db30c62148c064c64b092a0b7c22940b98172001c0418d76817303141598d831b4a0a9c0fd800b0232001c6bb810b01720a347fb8db30a3a03240d4812682570f5425b40c989fe001c6bb810b0e2a1fc439080c91b5a14ec0ad83b30276011c0fa82091ad2362403881c281931c543f887cd09f213c40cf85670bba1814308861b1b6236bc6da853d0ae6085434d85b6817303141598d831b4a0adc15a82a703f6002c0038d770216005401480b9050635bc018828f1b6604ac32684470192))) (q (ReplayFast.packedGroup 6 0x464146428b82320a2a144c11905111ab626886ac8d631344358442d892e10b21ccc65d0731078608b81e08417045410547cb822e3fba3e4c02b01a203a226ec4cd092e13723dec4cd092e10c426d47b98cea1ee455c410389a6040a07fc4d301fd06c626881b08f7318f453d47b588fe03aa3d8c4cf06f61202385c7110e1510b6266842c8f4f09442fa479b8ffe1e263d987888f331d443ff41b786ee3f541c981b70f0910b621684da8f27123436687928f2b108c1ef40bb899a02ea3c9c7410d251e2e3f3866a8ed31da41a1413982720d0a134c2690f151df63f5877c8f2319cc3f28775900a132440186a08ed719fc26483230cb61a823b3c4d10b5a1aca3b2c2d30cb219ca3b0c74d0ef1113621e844c8ebf133426e475986ee0e5237dc5f70fd21fac3ec400f801e1e9c37d400989a200223aac0e701d2035c176445586f611523a9c47d01d11d1e3a387ec8ea31ecc3cc474d900a1e2a13dc11704f5002e21f800a8e93154c247805906ee10141ca47478bea1d0e3ee87da82f73b740bd8fcc856304dc15847378fba1cda3a0c66f057f0afc3fb473f83d21d9a39ec72b0cdd1ce62e386ee8e5b130439642bf8ff21f9a15ec2bd08fe0afa396c6790caa10f4244863b0e591cc633e872f8c7a1a4a274c4e90cd51bc606b849501d516de1f980a08b3b16dc06b86f113fa12642ce89fb05ce03aa396c44f0f261e643fc87b30fce201c3ff866b0d3e177c347472b9fb21f9a393c63f0cdd1c96190872181e60aba38dc43f1ff11c6624d80ea8b6f28042db89ff13ee19642bb891b019e0c0c4fa89f9059a09cc19080f30cfa0abe157871385e61d24388c7f90eb11c0e21e83590895085633c82148deb00dc03f46f3900a1d1a378c577020e246a34dc0d308a118de1398f628b9b173430246298cde09a43a34625900a1e6c23246058cba197c28545e1899a126426e45d18eda1daa2dbc9fb0b3b15dc082891a8aef134c05d4575901615c63ee87908ad719641668fc48aab122c20c84d88a8f110c25b453f9f7e00aa274c45f072903f626980fc88ef11dc23f80fc89cf1db438944e58b223ee209cc139100511562e283f688a3134407e43b38d061a04285439988861a0431b436189a21a14359433f86ea120219cc43f08a90cd629085a485bb10fc22842bb8f661ec215cc4d10b8e1ac215ac5cd0ba2142a155c67d0d250a3e2dc85bf0a150a1e26981b084fb1db43a6427b8afe06fa13cc7a904ef201440142258992196c18b86a0842b132432d832f0d4107be1bd83b083d31fe43fb41d58f2a1a4c3f587fa83a30e5c3c981b78ff21dea0d9c7eb0f2906c606f80fc8313132433c86bd02461a840bec7f70ff2201a0a4c0d301d505067eb87f6827f1ecc388413b8f621ecc3f74139900a1d92098c0d70cc20b02091c6bd023f19e434940bb81a603f205cc4cd18bd01a601a812280a7124c229400b86c2114a004c6850cc21ab2002c11505da0aec240854700a500060058d9d000e35dc0858cc3198a00046c98069000a07140e381cd1b1236bc08b857f03c20bf41418d6f00620a5c05d80090172049438a87f10e7a09f431584e91b6502e66628cc30002364c0038d77000a07346d781c71b12071408b857f03c20bf4141850d0b5100260008d93000e35dc00281cd1b5e05b46d681c5198a330c0e38d89022e15fc0f082fd050614842d4400580d200046c981f5001636740038d77021604e40028d83017236b40b6811f0e2a1fc4395873d027609f40048739026104ee09c80011b26001c6bb80b91b5a05b408f87170fe61cec38a87f10f9a1cf439580051b0601a46d281f50016367408584e709ca06cc6c482271b6217942db8255062e1bd2098cd89044a1ef205cc1390002364c6d2800b1b3a001c6bb80b91b3e0aa40b483390556047a05cc00b1b3a04ec6d9862b000e35dc28e8139000a360c0c68541022a01a40008d93027e06342a0800b1b3a001c6bb810b1986331415382b9057609e405c87431b521f4c01a8130827704e40028d83031a1504034800b1b3a001c6bb8cc3198a148c2b3814105da0ae415d80b91b5200d409d80bb1add050609c80051b0604540008d931b4a33141a38db5015a35a4115804f1b6218940a7869b03e60aec3588a8a827f053c02787bc8273002c6ce80070a7e35da002c0011b26001c6bb8155001636746d282ad00d207d4085811f0e2a1fc4390873d0272001413b413b8a82002c6ce80071aee042c6618cc5054e0ae415d827701721d0c6d487d30a3e04c638d8126820314842b340b98a4a0e642b540699b4a002c6ce82f11b1201a4113811705de00046c981f5000e35dc0f081dd1b5e3f040e681010e2e1fcc39d80b9042a095205ccd93000e35dc08b81e11b5e073400184ff09de3f040ee81690172367c5428309068e1892080c0011b26001c6bb8da5001636741788d89022e0bbc0f08daf039a000c27f84ef02160a1c05cc0071aee002c6ce82990fbd01a66d2800b1b3a0bc46c4811705de00046c981f5000e35dc0858d83055a05540348d69045236c429e813b0e421fc438a81e11b5e07342ba40698002002c6ce8da505e236241778081046600362c28003822e01b43a940019b4a07d40058d9d000e35dc08580b91b660a6428e862b00060bbc1788d890436086410e8d691b0636c402382ad0a7a) (q (ReplayFast.packedGroup 6 0x114a819c6050d61037607e80d908de037407f845300d600fc01541f1807a07c2818c06b013d173635685cd0d5d40be33f8774a05b11bc23e83ae9fdb0734744427d8ed609f47f6502b8cb23faa814c70b05e5036606c80fc95572aac1ad502781e619f438950258642033c2b580f30e9604fc07d50238cde0afc34b502187e610da80fc3b707cd407625a86ae90070374401471384e60c84389856aa037169c7dc50198dc61d7c23784508f431e8433950178b8e188280acb890a9a2d82809c67d0b221a52808c09901fd15ae067856aa01f0efc25b491b897e0d6448d456b864215aa806c6cd097a3faa805c6591fdd402618f81af1e2908a60dd81c104521a0c359500184e64002803c5990d29400618f81af1e013fae31e8fea9fff18f431d8b728a6314c460a86c1180d14c635b86cd18110e9e298858284f309e4262439d874e0e7424047758eea13120f8c52d03e2160a7fecbc313ba0cbc6554ffb9ec202b47014d89891218fc25f8d889ff313042618c7e9fef195432c8bc49feb0aec2624ff18cde04ee09d84c489bf10ac26f427d84fa203a7f7c4890c7613046c44fed864615aa7f5c7410e613fa66dd80b11ec10ec61bd84290761176e03282e901ae3f721b3c36700a50eae2ed83aa9fcf171c35747758eea1ea27f2c63b0cdd3f8e04c83f8837f161411381be9fc3185c2704fdf80da06fa7edc021002a01fa2edc03b0bb53f5e1aa84b69fab1aec57a4fd38b8e1f3a7e2c5c507ed36a632082aa8b630c9c2d84d8387661aaa556c6d715592ae612e814303492ade2bc850a956b174c11944eb89d60b7c1ad4ab387661ab2558c16b1e892abe3658ae8955b1b445794aab8eee1c7a13fcab304fe24e635a85e08b97173c2e5850a84ff2acc13f89390932114c19c852f087e13346c1836714f701fc7e68fbe87070e0c2404939956609fc24c80b907b2114a13fc27f127111363fa868e87c302244fe427f95722ac42268aad097e2acc24c84db07c211642438aab084e09fc55743e19566126426d83fb15722ac453d8641089a2ab425f83e1155e109c2158aab156a0d642c8891b8896246c1e743e19566126426d83fb15722ac453d864101ee113455683e10c922adc1ac8aab08622ad42d380890b2237f4035807f0022027255bc4bf1faa246c225427f876e0fec5598431156a02242c883e504fe0f32547c67d095d1ee63d1877d08ca19cc1ca80cd058e3f12226cab115722acc2168aab0932136c2118aaf06ee131c2178ab5090e0fec21e8a7b0c8224e45598499156e15343dc8a8f01ae03a40758057089a36a23dcc2cd019e19643dc87a18f421fba7e8c0cf042a196c23288089f9f0bcc3aec75d10013f3631786469f9703540334fc9859a19ba7e2c05701dd3f061bd83f69b6b017406a80e89b63153c16c86749b5f0edc2574dad88da11fc0744093807e0db2046c08d012600aa559cab3020e24e62bb89389b5710947e84da9858e19d433785530cb216741748a8e9b4b0b1c0734d9f87d202a42fa47f78cb61fda4fcc77d0f4627e26cec4a907991f2606a87c888f711ec1fc4d93887e12dc229803f07aa2802226cd87072907461ac84bf03a211326c4c73d089d360e2298d79807e0dba6bbc7990d1d35be1f185750d3d35a6035807e998b0f34254868e998719843594c638d9619e453bc65514ed317e34286ac8b6316c43514a7988c619ba53bc5af0d3d297e254869e94033efc03f45bb877a16ec1fb49ff8cf2195434f49fd86ee0f924fdc03b06d927e631d854d09d127de29485a48f8b03843e249f59fb6112a1e3c3c712371e1c3cb48058de615aa401c0d900551fe632a87f78cf21a823f9c5910be51fc6297836e8e571cac225464f87720fda324c64f09e21922007c00f09d51fae33f86a08fd3198435647e382860b0a3f0c66b08be0e423efc3b707c51f761bd83aa8fb700ec22947d381c2013424047c581b600aa13fc74d0f05043e087827e8f2712f43c947bb822e3f2a396c6bf0e591ece2678fde8f4b00f47f0445588521152034c51f00d104862878120835304340d4437d822e0df21d1c15f07451db60b38daa89b3042c7f8413d821a04f21adc34f06b50d761a7835c824f042c09343e5898e0f92227c43d089d112e21e844a898b131426c46a189921a8207dc4cb01f51a8e26486a28d3f132434f43e9898e0fa21f1c4c707c50f9e26383e6824b042c092475d8eda1d723d0c7b30f411e063d987808ee31fcc3b847178fe61c5a3c3c7dd0f0d11963f584648f471fac3f447458fd61d123cfc7f90f3d1e163fc87848e6b1fe439a44af900a12ba3abc8050ead1d8e3b187c48eef1d8c3bb47058fa61c12275c7bb09d512be3d184ae8f3f1e9425744658f3e11923d0c7a108c91e763ce84648aab13142aa47d980420a32352c4c90d49014e21f805286bf00cc1af458f822a163a3e8c1191fed1f3e2688fd28f9b04647e7436b86a20daa1b8c35106e102fe22280be829f04540a74151822a05420ddc1170375137e26684de89b7133426d414d822a05320a5c1150295115e21f845688a710fc22943bf86aa0efa1b6c35106d90dbe1a8836e89c31334270438386a60e0a0e1c117038506f608b81bc8383045c0e041bf822e06fa1fbc4cf07ed0fe626783f88d67134435946ab89a21aaa357c4d10d5d001e0038d76851b) (ReplayFast.packedGroup 6 0x215c2c8859910bd215e473859310ad21862b28b331f61215628284f30c99213e40381e90d1d212628284f30c8e22ac427908f0a0213ec42a88611092164426e86e30baa1b8c01280f7003e0274467889911e6245c04488d0919f37f407c8f9c90c3009407b801f115602741a890a3109e140427d891511fa23d404485e10dc624642ea85af119e380242ac8ab10aa23ac2168d730dc6178242ac02501ee007c455809d109e140427d88611132215421684dd11ba1b8c04488ed0baa16bc7004861804a03dc00f809d109e423c28084fb11d223cc044807d10c217842c986e3122e1754468c5af1bf5215627984fb0aca009407b801f11560274427908f1132235c03e88550112234442c854d0b263ec242acdfd1bf2164c2a6885491af009407b801f013a10d462e88dd011237d2455c84f211e13ec27988a10aca1e5446f88eb11ae226445548df89e613ec450856506a2428c4278849122a236447e854d06b23ea4467c63f112922ae3658351214600640148025003e1e5446f88cf091215347db8fa90dc6236c32a866b0fca0c0c13b88ab06521fe23cac35106aa1e5246bc35106aa1e54474484986a2428c427908f0b22212446b88fb06b23eac32088909093226442448a1892e109c26d489986a2428c31d863d1111212627984fb0aca213c365859109860f041a890a3211e3ee47d88fab0dc615342a788db109219e4175868f1e021fd406b8277042a2262427d08f06a21414279890f1222428432288f90c76126426d884f084e108c46a88e706b23eac2cc830710bd213e2f086e31226126426d86b51222243c85088f90c76122421e84f30a0a19148478501004a13ec00f84cb01ee027447885d5011237f470085b510ee35ac473842d0aca23546fc83770aa63f4442788a104ba050c1194d6b803213cc1e08599086a217c12c8de3016235ac1d480651bf2213c0b6876f1b8d428e24882dca1430d4428284f30922426a84fc63b1f6d42761a8850509e6125484dc64705b935ce27d85010baa009407b801f013a13cc2b28d72a1331a2c25b508f89e614042d2807d0b4535ce48a8911123223d446c854d1ae535de31d8d769caf391472b8df78522385a6b9c5af011237da599cb3312010e8e6b9908f074639ec0b58d849e17425c78581cd1de9425e0e381cb1e7d4256268844106a64236330908ca1271254229509186aa0d4c7e2508f9ae6365474c81591db9422e84586d10a16422448a508d81ae1202845c50b120a422636b86cb121123fe812888c91b723b446d835911fd41ce24284c49aef13046bb844e8fe7105c3f947dd88521f7234bc24b20e51a46348849f0d2d41ce2c985f29a9702240438a689a23134426690731a22296c3668a508b87004400d807e8a3700fc295851a8b7b170c2de850a9633022458c4d1189a2133452ed07314b934366568cb91a171aec65d476d99d234dc0e58d10821b04343b64cf988f211a40744ce19a16338467c81571a1933860b2817119c1342e6858d4b02b633c283fc06d0375063e0c7907e820315043068100a10f11e423480eaa10b15040a7508393460d644ce506da0da26b2840c329172141fe2a0804b029d41f66268107135541ee2a2814a9617022458550798d6e2c7a83bc04b029941d62a0814ca0e741cc35d86b7149941ce52c86c1149d41c652686bb14b541be18e8317062225da29ec32f06462632022c0450a7941b61908be8a0d715140a650698db61b3c65b5067871e155a832c5e50a72155a29ec53d02793e86035809c9e4f1b046574f138aae1ca63b18728840f012404e41f983f23d3477d82111ebd07e60fc8fa103fa3c4a0fcc1f9040e3c9a831c17702e23a72470c02d1f79237e47088df00553d9632a86bf0d3d3c0624c80ea9d4f3a9c7298eb1052e3d92779c29d05263a3a753cea71c920a747524ea785220a4c70945c18b820a741498ea68b833ad414b8f6686ff17041bf83f68ff31adc3fc43a5874a149401d83709237121c48d4ee389163b5625e84c48b6319fc2d84d7f807614941d2836e83ef045c08a811903ee3c0476a81ff1de535ce6bf816d02c205e46b94d7f9dc605cc0ad8d7e9dc73b8c6ba4b358b0a3f7a219c5c50866189a599c9050a9a234a507cb35141e153c5995061950e09cc552505f9e563ce41788ef49db306bc76c4e8b9d163b3c0e48e9ca0bb0a64738505b843a415282ccf151e9e071c0e48ebf03e23e7a09dc13b0ce5415e57d81af167d41562c281bc9ce707247394f0380c201740154ee382ce39d276cc2371d053a860c98ff29d0b3cdc75581cd1ef139367268e851e62071c7534e858392072c7474e4d9e063bcc0e68e8483ef07dc0fc82091db107de79681f71dc539167228e4d1d520a847054e4d853e0a747264e459ed239141518ea0a0a7107c262505192e21b344b9504f97161aec5c645bf8b7e1abc358865f076516fe2dc85bf0c0a2aca1d8c56307611fae32a87eaa09b12ec262504b89ea141c323504989e6141432340958976104c262408f812a023c01541a7822a044c0d3504792e219644af40418082114a822c4a3208702241f25041897a12ec5b54a7fa082164c2c88a7ea0832dac2ca8a88a07f12a41f1439786ae0e5a81ec631032940ee14486350c661ab281cc24b150540de323852f08a5002e249800a8afb15f41df5035807e)))) (q (q (ReplayFast.packedGroup 6 0xb6408e82451d720d1474f5103a20235248498495067214bc3238fcd0c5a1ab26a4c495078243f484983390a5e0c0c18390cf0252191c86a86311b26337e6838cdf052e3522880c6e1092a0ce41818307068e433c07584791b2543fe1a380e6a1fb424c17580e700ca00ec3e4436b9956355c647420d86da0dac106803b0a4a06aa3c8c6550cfe0ca43c850fb875215b27cbc54d1f2d43e627784f10d153a6e2ee83c1060e0d1c1e78ae90b2a3e7c7ae8321048e3a6a87bcfcd096d235e24883390fe2235a6abc0891aad0dbe1d087db06dd3e2e7c78f430bda3e2a87ac52f1af1070e03981c2a1871f2c25b4df99f3203e46fc4e9b97960b9452743cf860e169a1e5c3cb093a0f3a604cb3f1542289c2ca811d048e3a6a5e6cc0906520c845e64c0998120cbc5ca4b9386520cbc5c950bb967e03cc57d90bb216d37ae7c080f91bd53dfe25b85812185207e02b84e9891e153420784e882fb130c40f863b15ba2ff40be8ca495e319f40ea481f8986132c877881f0b322bc455180f31efd207e877881f194a2ff4194884e8bdf13bc2f750cf8c5e1a2c2778fcc909f19e44274f7f86522bc48678adc98d719646354de99efe03e46f450f38caa23a206dc2bd0586036c1464f8d9e7e3e1c2f28f8ca0370c1c7ff901aa1e3092c7ad50ef8cfa19e460750ed8b82395470a90eb8522392a874c24b1529439e33086b0889b19f4314844c909f213c3fc50db83d6169a837c469096d31961258aa0977f14a4295845697731cc42a6906e8c53132c3144bb18912123c63244af9ffe130c2658b951662436c5df80f30cfa1cc421e84890fea1ffc25787511772112c1ac8bb0a1cb43943a090dd05b2289a872caeb14a2047416c8eb6a1c715fc0de50e18a5a160a855d0ab0cdd437e370834ca1bb130c86350db972a2cc48638bcca1b343641948331160943666048325164542ee59f832515f51c6e38d90baa1af14a432250d589862cfc5c18a8302fb0ca40be41b9828606e41175037a06e0ce2395c553097e0d643954bb9876a0edc0858bb8a1a701c411950d18f0a0f22863c63d218e0aaa867c3c3100e1fe2866c75705e91dd61938774a19719f48034433886618820bec7f90cf205f480350bd86521faa826c63b217d3f262cc83cc9ad710a46b542f78aee0bda635c65517a50bde17b8c49020e269a5a0c6790ee91fbe1668b4e85ef42f426182f713c212343f78b41130a0b9c06b86f113b218ec20689b78e3226da3f7c48d209a1fba5a0c659091a25bc31e8fc885ef041c5be90cb05ce1bc4860864907820bdc3738f9305b2292c2ed843b18d610447d742f7820e2df486582e70de2430432483c1026209c418183071682300c2d38ae50fea03cc33e85990eae0bdc7c781af05b22c743f18a4aa197041c5e38b7d204e0c0c601504d8576105482649f58cb23f22336c04b00cd0f0e0f48fd90986122431d844b078619b2206c40d06b227d426250c9856608ba863c7f5065209dc3fc50c38ba60efa5a0c303060e430c5a08aa30c7a43162cc8690a187130c33e87310d2a166454250c18c7618f45ba43c387861a3a85fc1e90f0a130c2cc8cc4a17b32bc08389eaa177083422b456b859a15aa85cc495067142de0d782f4a16b1f24859c7db01d141be15f845a9b3b18ec5474b9b862a0c3c5cd48e7a0de239c4cd473f86861cfc34840118022004c04d41ef892e109c0f746738df619ca24fc49f1b3942c631e85910d2142be2ca8599181942b631e85910cd642ae15f868ea153045c036802aa14f15742b083b2a14b196432a8bac97cf26ac61d8bab16a62f9c0449024a147428c31e863b1695428e5a9863f1889426e0e084ef0b05403e0108445201d069e27a84fd0aca069a395c4890e551f2684984950fe20ce2237c46f0f91423e233847501d13a2e7458f23a11e07340e38f22a11f3d6c0e58efaa0e7034405f47b588ce11d4075475388da1ed202ac0d500a911ae235875291cf0c3c473501f892a23f2809c0491f6300dc033473998be1ce41b04fa9893603a4075806505d93a86082810913ad1c9e24487269c0304146fdc10912d935de24d9093074203a26b9c8070e220bca3cfc75f09b610c4374466d887a12fc3cf445b8cda116c33a41d1881e15340e84d6b8b923f020c4c655098618f40c44d578caa16bc3528575203d2a3e25f8489151d23c631d88f097db0edc1f1901f06ea03e46ab8480849f18fc244824f0a9e1d1e3a38db0975f319c5d7902717d92a3e2a683590e571cac33a462981e62a3a2b5c6590c5215aa62ec2e901dd207e2448d768fc7198406b82e90fc5207640e881f005520ee41d883d0055017e06a805f01d123f684983390a5e40d41b7473d891e12fc1ac863f0e7923d61888655097e18ec0c448f18912408a476c5910b322512474c4c306b22262473c30b0622262a46fc4c320251c4e0798712845301c411441d1890e074229ec3170a79237625c907288ab00e4750410b89a21152034c10b00d10df6113837c91af124422948d185ce035c78048cf8b5e40fc35148ab8caa1a8220cc55508321ebc3a185f6826b10fc09a48998c761cf639e844a8e8319543a0811e912b0d4428284f32135222644486d50d9a2322444c8cb0db6245242fc85f111218ec44a485f8c7e18f447e41d58c820752227cff50ffd07560ea844e90af) (q (ReplayFast.packedGroup 6 0x9443a34135838a2802063c65904a2153c169867280b309446d8854f0df500160be8005174a196402c8c4d118a230c5a6863d059a409c5f0820d018e30fc39387e703d2431446b40c78d0a134424d843f21260ce41b3852f0bde191c302863120e60e5c03a80c70056035409a439787822802106c17d000a2e946268b4d0c7a130c6278215100e06ce0f4811e800b05f45a680d700b2126c0be8c4d01ee18f40d98be1000a1924106866100121ce43778361161e181c2e28087186a02841ff8df4841b05f40028c3f09120164626863d0986313c2ed8a3305b21d02002c17d00b2126c06b81b317c2313421f9093067214bc2ed8647146618c431682d90f6230d4044820d189e134439c8131000a0b12106c3ff076e18f4261820d08b20f943c68391a17e235a106c63d0e8106ce626863d0986431c1558c4f0fea1344330874d036630fc324843d0c520ed41db8c350f62042c3778d62836710fc09a87b106ea319461a405982fa2d340be8c1d091e31341e0863d00b228cc0d98ba50cb20b34474901f187d0166208848f05b201642a9872b0cea30fc3f690930efe0e5a0d9c17d189a18f460e8411091e130c1e082e907222f842318c3f0c920d642258797036615343fd8c49218a09fc131820d1f5a3e94384c6eb0c0e120e330836088c712543e487db18b90e46174863d0822123c261817d05de03cc86382ab189e1fd43ff87fb0fc61c243c087510f462c3c241808701f6118423186f10cde0e4461f4d49896e01bc2374797891e1e5a62ec0d718b933162619006994b130c1554c9f9ffe18fc64f4c6d892a42d21c8c48f097e0d642258667072131961db808917891f8625f83ff076e0d641f090d10f191e4632a80f3065219fc3c888ab100e202438887a30cd60a541794269891e0f84134866e8f2f112c3cb8fd90efe1f9c3f04c098a9e116a5f4c589077d2f6e3d18a78978b0ffc1f243e188220edc1f04baf8ffe1e241e641d183a243045c340c786a6031a50dc63d14352e4e3c281e91989235e182827e892f17241174491892240d446b43ab892e1e7a0f7c42706f6125c1d581ee9677198415c4ac5882e16541e644df8dbe137a542c6610d5528ee5ef8be921e62f6a513cbdf17c636745ed492197be311c86e8b4a8f7724843dd4a1985a23fba508c65905a219ba2b2c5210ac9283e26190ca8f6718ec349465f8cbe1aca396c6610e71166e25b806f077d0d7616f835c895f15c43cb448389060c641878b0489072f841928b0e86d713b42cd41d59f9e0aaa0bec4830bc20d1c181817c83a3430431f8ca282fb0744468849909b60fec2f080eb01ce1ed406880d503f61ecc45083a10752018c84986490dca1b8c26583c1060e0d241e7836b02fa12bc0ea872d14fe153c73241d58c7e0752257ce411cda17b4734436b81ee3e847f98649078228645138a7f06d62cec6f4854f141e199c2578a108f67074424c80eb01aa3ec407347578a0a14041aa909886db13cc27d856486d72dec5b68b931aad07560ea836b0b2218f47ce41d581ee2e4c7fe8bc5204e30020e8c3c121fa23442f086e50932136c07580e70f6a11f4068805700c201940fd84350dca1b8c26683c1060e0d241e78a1907820db432484cb0192280403f867721f201ac2c187b30d1613e42b28a3b03a229fc3ab8e6483a307445d78a850a9a396a0e8c489097e18fc0e881d51d162b12542cb93175e32ac7fb848f0a9a130c8564a3b8c920f045138a7f1bd228ec25f8b3b0a9a40543338a85109e2d7a59dcdf908923e9a542c54d202a0ca459d4a3b96f62e4c7cb8b56944f3914149829b1f1528662668c6b0c920f040648a0100fe43e40358583147628647228a270c7e37dc6c44a3b8c922e1c54290c11d15289e50c8e450c7e0a4c6f54a1b8c762dea50ccca5194643745fe472d943228543968a1a82fb19240be8b8714aa328c6068cbd05b218fc1948f808eaf153480a8b570e5a2d7a27ec4f509fa04540898565034913a606b82c28787132c079867d078512be1908f9c890730241818649090613a417582e7068a12bc64f8c0717022f2c31f83211f4512be19b83c11ffe3d847d18757060e0c0c25783211542091451344e98906302432483c109d2327c5c0863f1f260b641668a4f1796176c63683591f5a0db403080e689d30cdc1e084e90eaf0bdc2c8901a89d30c1c1818fff09861d4c0738e7109d2435459f8a830cfa432c3fa8757057242ea274cfff1f260a7476984550699120e6048649060e0c0c19b83c106920d1c2418c9f15d22e0431f84e90dc20bdc1e7859521e113a66038cb70cfe0ca43898f4d1796091474d8a4e89070d1c1a48c090c920c1c181833707823ffc24182f7079e1b9c2c886911eb61ffc3fd8c6520721e043d1902721d2035c33082c31f1e0b6407380eb1cda015c24d829d09d23b3c0c08a3a89073ffc37090d51a92436406b84c30ea6039c07582c30906126c02580670072439286cd0d51ffe3a6e06b875301ce0b0c0c0814321b23e0472e829d1d7935267ff84af179a0b347c04c0987824404882833705ee43f48498495067214bc1818307079e04a43238fcd0c5a440c1a28c090d5a352474d5103a126125419c852f01d611e48815105a126125419c852f0dce1344881c3071f9a364a880c3c121fa424c8819101149e0c1c5c0812915d2) (ReplayFast.packedGroup 6 0x2eae36988de945f12145174589891a2ec202fc49b00bd070e2c481c28f73123c3dc4ba18816367a4fcc48713f12e762648fd09567198455941b787fa06da23dc47b0d612e6e3208bfe963702240438b1a8abf17142af4b5598ae1b2465f4b538c821c225a2c6790d29233e222844305151a96352845f119d2ce662b86d118a12cbe62c86c518a12c3662c86bb18ad193e32786d11a15193e65c86c5197d173e3708fe68abf133c1dc84250b9e193a076c06501d9127e209849e8ab7157c2ad40ed893640b40764b07864a2e4257ecbdd0e622d1a547c6392172428a53cc4bd0e61156e2ad850a947711047eb42db85b630222ebc4091831150e2a185d6946312f408f47738c7e27d2382c7050ee528be25c844a945719f42c9869480ab051402a436986d2114a3e0c3b91ad5172e1e884b68b771dc43e045478b960fe21bfc593049617da1bdc3b908423f021b1c42507720dfc267837b0b76151c2d083631b55151e28586870a8d1d961dc84251f8910662a684188e8f18fc0be453f88ea035429f428f87320a3a388c54f0ec90bd638882f4825304a422b4315862a1d1a2b5c4890c7e15aa513c31d173528960af8044943f172c3594a13800a30ba490c2690fce07a4858439386ee0ff41c942b1819e0cac15848f18a5614a416e48e98c7a27d23d0c6590f410cc61988b06903f198414783608fdf13dc2d247ed90121e8c335455385b2154a3f0cbdd204e2e7a3aec75d0d291f5e30d86ee8f3f0124015479d89123f923c0c63b02f91dfe1ec80928ecf18ec155474786322bf2395c42f09b51c262c986908ceb050c337c6610585154e2a9845a8c5310bc37445cf88e212da2b2c4c1055512be2608bb887ab0f5484944918846136a22cc49909b510c60cb8274882301f4184440f897a0fbe2468ff0878f002438486ee8787171c661439d896e16041df439188ba29e21bac4d10cc2035c1b083ef090106e622e8bda82fb103c37d40598b8a120a002c00500b20f0424884990782424c26d83390a5e0dbc1a8843f06ce126407484cd06e901660828059000a17840be81b917be2d2c24c8c452146130c490902705561b7c5d187ff0ff6310406b87810f4609a451885db05d2306c40f80ee84d30b6460441b982fa041402c8b4b0c92428c082817d00b23114002849909b60fec0dc8ba30cb20b341348c1b091e19bc1c887e684d3311426187bd1142310461983b7060a09fc562879b218906e6082805902fa3114002849909b6178426683c101ae0e7460d81b90dd2310421a86610a9a16441b083ef07e6173c2408df90aca356a0dcc3fb0dbe10ac30f8607188e30cc32a867907c20edc1bb82690f1a35bc16c90bf0b6a28c413f81b916190e7606b849909b613343de85db0f3e3104518833f0cc209442a78d3b073a3d621bacfcd0c8e141c6a4433f860a09ba0d9c32f2101016602c80050bc205f4374817d020a01641e190a5088e001424c84db086210ac19f90a308b20dd40d98807042a2e843f08b9c836705f4002849909b60164082844721460dd41e190a5067e116425f81b28787001406b8499041a0f0c32a810500b2001424c84db0bc205f4374833f897e122422383fb0862428c33787e71fb210441ac8c23168a3fac19f8a3a8787041402c817d16aa18fc02c817d020a001424c84db0bc21ba41bac4310856309461e835907c212bc20840c786b2104202cc44702fa041485183c300b2041400285e10dbe12fc21e849909b60fec0be84590c52164437d80c706ea0b3459c8b45089a22841db8b4886eb12fc21e8b91173a113445083b71741031e002849909b60fec0be85e10dbe041402c83c30c521bec22c8591097e122421e84cb067e1f9c3c686750cb20b3406780c70cd62d143ce8a130a9622841ba8065075e2d241ab83b7078e104233ac2c7165e2e7416c8675143d1bee25f83590a9a1e5a33ac6850932136c1fd88a100ca2e847ee8089076e0f9c23f87668c531fbc5d3445996a60b345d543c380b2041400285e10dbe12fc244843d0932136c0be83c308b22a3c2c886290cfa113485583b70cb22e842138b9c8c53116454785910c5212fc0be8b910ce719644784629897e001424c84db07f605f419f88f10f1a117c32c8b9d114231945d04463876e2f1222cc489000a126426d83fb02fa2e9c5a78659204e19bc5f1833f0fcd0f0e02c8105000a178436f84bf091205f407b8c5317562a3c32c8c230cde22843f38c3b17ce1e141db8ac511ad0166002849901ae0164106c2c701d501660be8447000a178408290a301ae1b7c25f843d0932136c1fd820d08b22a3c2c8862900b20f0c22687e7076e116c2a780eb05d2118a02cc5910912111c5138b390bb6016451246298cc21a1419f86b30fae16b434b88d688b305f400285e10dbe041410684472146035c25f843d0932136c5a7867317c61cc43fa8629076e03ac17484588ce705f400285e10dbe041410684472146192433080d70932136c1fd84cd0d0a1acc2d6833f0f1a2fb422c8c3705d20fcc6f5433fa09a235a106c4472146198406b84890932136c1fd84cd16a6314c5478c230bb6228451c8c3b041a36c404483b70b5a1f94661874d09660cfc1f24463945622845174459946a30dc3958427183d001608280048823122425f844a876301941d84397993e3ffc5c0420d8a9e))) (q (q (ReplayFast.packedGroup 6 0x1aa47df83eb096d0ebe00b8019007e0ebc29a84350766287a031c0630bc21b8c24c875486bb11d451d853f1f7e12dc28183be859f18ec4b540638bc21b8c36f849908b243ec2c0862b070a0e7c03183a1085a109c029864915fe09d408785ab059e035c33083150d1234ec6738d3503a21a842ca835c859f09d43248fa905da11d406980d115f21f4c53a895f12e625c44b5891d12de258c167863b1f152be626881fb0f9a0c145004a75820a02245a447d39c8a3bcc14b8a5e862b1344846430f861e0c52315d013006e116403380d5020612646fb85e10dbe43ec371862b05da19243e98d3315f234ea2c0c4590bc21b7c87d8b03021e160401b806701aa040c53a8e3a8b0311641d090930c92109c21685e10dbe43ec2688cd11c7639042d581d11c7a177c71f86a90b02166a581c4592026109c57fc06b14892be62b7810514dd29d62b780f91c691fbe27687ee94df428c62b8c430c822d42315c4590932424c3ed83a107b21f222a1c8fb1122190448a43758c7618f44b54233820a25c20e8c1d119722e143208ca084232c0c4a9832115fd070e26880d70cc2120c1ba84810b02150a087ccc90bc21b7c37184590932134411982111f7e12dc1e883eb1bc229bc10881c31ba20c242d58ddf038a07b46e185191bb216b466186b30cba1d4c6d6903705120bb40d186491bae37746f182f10c56043a108cdbf0d061a143548681000615dc6ec8de11ba2084458781ed206e370c3248de305462be4082894c8b570f6c2d5423384661a0c34286a9000608c2119ccc91bb613447df84b707a229d466182329bb701d403e81dd14ea08c229fc0d10a7d29d626886a91efd08ce2688309161e3efc25b83d104660fae2c083eb077d08ce11983610ea636b40c582ec94df0c1434284d1199212dc2f086df08b212646bc8dd107a216ac6c98dbf1402377c324803f007a378c6ed8dc308920a8c0e58a8094db19543934a698c3e09aa427ca6d14d229bc24c875f109e09fc37481050d3624c2534c4990ebe1b94534484f909e1b8c53a4e6985d203aa72dc0090c9a415435547ed8caa1fb485e4deb8d962c826c1c66102621f343564875831a4212087c5df042214e443a810e9af30bf43dd41e383c61152631c2f9051930762d78c1d18c535ce2d7840b0cf21fcc3ea87df8e9a09dc3ef845f0d3d2b762cc859115b932c61398d730ed5315633e90b697b72f6c7c183451e9d2f6e1a383491e712efe32c8a6683ab19f413981d4962b2f6c3d444eb841207fc77d434f869e13aa587c685061113665df845706720f742498d7886bb1464018835d09b11b1e3638cb118aa1b5c35f8c4e86bb1c74224835c89b30a8c26c48899112231448486cf12092bc65788b15163e1b3c5874b158daa1b345894af196522c8436d8b14881f1b34207413b8db604ea524c9e313ca1adc4f34a45809229062bb809c947b147415180310249288628a8124925717143028d828f071304578436f86de37ac52643cb84ee1d342d78bdb01f21a921b7c49914b2178426d85770d6a24ac0828a3706de1b8c5248a5b087a0f2c520842d084628f45228377090e2e7451043cb94b217842bb892b020a28dc3718a5b06de292426086e514a6126426d83fb0d6a164472d8a45114228f41ac83cb0f0609dc10a8a2191a2288272dc59101120edc2d78bdb1c1b1e0c1e64e01809240c21e4c785079137de0758fcb01cd0dbe849836f0aee24ac0838a4d07b202e21b7d0b9212614bc24a8deb149a17846f480b906de0d1c3aa4deb8aee041c4954de9a172424c297849501ce0dbc05c47d389a219843e94db19b620a7414b8f6a9b6339641488e4e9b4f38044b181071699367e012801900fd355e011801700fd2cbe00e8021013d1b1e5978d570d8e1b7465a4d57995a1b2465d4c55996231543608c4899631b0c36c86db19612cbe5978c4a9797355c5e54d9d9b3a1b5c3668a549b3b294c3688a589b1327c435d89ee9ad71b346b5488d9162227c4828909111a409c41a413b891a04ea490c63d124135ae31e840e9aaf1b343658bc69a931b4460541518356069402581509a171b3435b86cb1961327e3ff82bb11b931967a78eed02c2057c0aa8f9b1b4e3afc622c0390265310603881ba98771b043668b8e986712548594c238c620a221e4c359079130762ba83e8983703cc067832101f51dc6287853b071e17ac2ab435b8a2604341ad87710e4530660de90d3038129965328a6c9813161c0e04bed89a628ea5f3c8cf1a8d2f6e3a6827707cd2f1617386f0842f04dc10b4bb9803605325d8c047040204f25aace911d66058473c4a5f9c1a0a6c75b46a188920a8c5b1464d8b0e06f2253ce711f260a747694465887e110c32642b18cb20b4c15843e787d20f9c22f8a5e8147028c3508809101a119409f84a701f5028e25684a5014603ea539c6850d5529c600a801305f2075c0e084ff051929ae1c6835a83b7076c8704a6996aa041413f4a67891a4032532c1071261213e5388a730d7219e426484990caa213c53580b907f6299c216842314ca29a42a685af18c60ddc4048d6f09461ee2533ca730d721354533800516a9213e53984c10c7612244688a61109e2d562bb8930909f195435c832f042a213c40485910f46299c335842d0a9a2992586cb0d0daa2d52513c4bd0da228aa473ca2711cd) (ReplayFast.packedGroup 6 0x11aa16dc95f0bb60cfc48e896105b60afc5d5435d88b2178435a84d5000a0fec06980d706ba25fc4c08989130a0edc25f859112be2ebc858435d81a611642f086b509aa00141fd835d070e27744e5859109860edc1e6896b0f0e1ff485843878cb20b4406980cd097e0e1c4e983b712e61c9c3f287e70de61e147e38ac513320c144a44387897e16443ce863b17261f9a1aec65905a2273c4ec89eb076e122425f863b12de3fac1798995060a0ef20dcc98112f626244c2863b0df501be22c83fb0bc21b8c36f86b509a209440dc842d084e18140378c2d18a2315c61c8c431ff216441db843d05e609fc1828be5089a26a4069824d850e3ea2037c4d50932178422c86df0dc606e4216842704a20fec35a864906ba00140378fa901a626844bc83b712c61f4c24489ab0986196416682f31fd609fc182898c80df1ad426880d70cc2176c07490fb073e15dc240824d00de153c6ac435d893219240dc85e108b21b7c371842d084e094435a8b47185e30ac613848909820d745cf80d70bb603a487d8a2d0aee153c57f8df9133d0d7632c89f5059a3fac3f38bdd03d20fb2179d0c50f363f220dcc4990bc21b8c22c83fb0dbe1354157857705e606e424c85e10d6a1b7c371845907f60bcc26a83bf0a9a0944031835d0c921f4c21e84890df630bc4cf84c109961e5c1f5838700ae27e43fd8afd07db1c2446b43879b6e039c074875518ba0e1c16380cd0f422e7a1f5c56d0343067c0d080e6877f305c002899c86bb134430242f384a230b46288c571842164448d88fd1885075619081d4855f12642f086e300c61b7c22c81fd855e03a4075819d03f90abe23a885e84a318e485c8a6e83fb01f4137418b81ae03aa087cd870e91018e0fe818b00c611641fd85e10dc61b7c35a84d5085a109c2bb8251049a043c00289a112c626ac1db824b0b22130c13f8305131a2ebc398424d985600144d341fd8316018c22c83fb0bc21b8c36f86b509320934211857704a22a3c1ae8b4f186e307c4d38377091e0bcc5d380d703fa1e3c3d185531cd228d20fec377091e0bcc5d3808918a6410c1f484ab095212742d6848317c60abc1558b110fea0c940fe90cc85e7131c32c80cf13ea1f943a690450c490abe1bb808918a60abc1798ba70e921f8c51a435d80fa092c13f42f38ef21dec3a681e907ca127439842af815a4092128cb511352314462b8c390496090c128808904fe2c4c51b83050fc62f945d4867d01e6306c1908273205109360c580630bc21b8c36f86b50aee09345a88c2d1352314462b824b048609442c884c304fe2c4c51b83050fc62f945d4867d01e60c84139875d05e509362f086df0316018c37184d503720934087cb47185e043c4cf824b048628b413f8b090fc60c143f0424d89aa178436f86e3031606e403186b5000a258c4d5899d0496090c12887470986123c13f8953123e268c18287e31bd226344bc82c7205506e635a8c2b000a15dc4d3418b80c6094c12685e10dbe15dc0c583bc834f19f431e82d704e619640dc418b80c6178436f86b5031609040d383050fc60efc082896f07d626544c289eb06ba0b5c33e86590c7a06e60dc84a10e5e3fac3fa845d100906e632c82f3055e06e43ad43bf820a27a21dec10512890d764b7899504e62612126c24900c5069e082895a80df01bc48f418b849a04141298928821f0944615406f946e001451640638932134430283bd0a86178437186df0c92018c22c8db5021e03a4075806100ca065c0d182e90316069c1ae842313f6169c03f8d570a6a01bc5878fbf08e2110c2a3435d8dc61b7c21a885f06122c3c22288cf21520c020d3c45900d601fc2118a408317126408780eb00c603a40d1806509a218141de85e10dbe074422c807d086a0c140c583ed07e60fc435385ab1a6634e42ef8d348317043c0818063093203a403284590bc21b7c03e843509a218141de80eb05d2062c0d181970dc629bc0d38ab50619069e71a8e931e9204141518d2e821f12640318db509a218141de85430bc21b8c53786df08b2034c06b835d0d061a14354800309d60c24071807500f211bc0d38115084e08bc04e830d021e029c6c8435d88fe11d403184d10c0a0ef42a185e10dbe11641ae807b077e1aca27ec0a71b2d0d7629f835d09fa038c0d3435d88b210b4213835c8c0b116424c9093112a42e481a903707b243d4283862f0a7e35da1dec4990c920ef42f086e30d4213ae03185e10dc61b7c24c84d101ce36d4075806100ca034427e853f005601d458743bd8932178437186490d4234ec03186df08b216ac6da885f077e3d3469d885f05d215dc1de86830d021a1458788850512000c03a8079061a41cc117811500550ef67af8f5b05d234ec2688fbf096e1acc23f8dad1f5201840cb81a3031627ec21a807f0a6a3d6476f83bd07da077430285df09d608b443948859c821a043428b0f051201d403c81ed1e6a41cc74e8297110a00aa42fc4d100fa0f4458784b68fa7309c00289a28d434254014850505163cd428084d114761a147a68e41161e000c0f68efb1d3a0bc414b88828d1316044b842cf859e25ca2a1c85f0a8518ae2c0895f208e25cc4b88a1912d516062c089ef0c82276a2c0c63d0c7e2772187c10510710c36187858112ee0c344a7458186160c4c4a843eb930a0c2c4ca43bf89a2)) (q (ReplayFast.packedGroup 6 0x8f6254857712862b9c0e1847b109d070e09781c30da21b54366827f036e2bb20e1c1c308e22b920e1c12f08a209fc0dbc26121bd052e1ac81b6827f09cc390412f895e070c24e8939089a167411e8ae70a9e2b940978a950d6a213c09b857712860ac4195874b027e052c49c847c893b127436684b5820e15dc4a444af825e1134176423d825e113411e82ec88f7021c8128a82847b070c49c812f089a1674163823d095e04dc23d8ae915e6123432c857712920ac437987e50ce218e485c8a890c7e2b82257c57714c911ee49c812f047a11f423d81c3089a167435a84a915ce213c2bb894306560ac43a5813f0297021c60d8aa10d0a1f3c0a585c50142372a254c6cd093b15dc083894688f724e423d41c3927204bc35a847d08e208f424e8af315de173c15c8fd30cee11fc55380fd15121c4c0e1449d927211f4097823d08e20b1c35a849d0b9e0ae47e9867708fe194407e81c309521b345509027150512a60678aa520c21c9224ecaed0d9a2b920e1c9470386250a22ec4291f8108f654b8a950d9a2a62097c23d05ce09fa094c12f025108f622e844d0b3a1ad424e84af16761354427823d066e439c2e2828709520c6405082671a963762257c4af0d7a1b0c579444d92721132257caf50d9e2bda254c9470d9e252224ec49d15de1b64579449d8d9e1b4c576444d889a2b9c57486cf09391136254844d093912a636a849d85d609fa23ec47d093a2bac35b8ae8893b1b343608af688fb2b9c7ea8af288f711c45768ae50d9a2bba238caad155e2b9a22ec44d08a31b543678ae6889b2ba436d8af28443439c330822101b510d6110906a825714ec2ab87290e1900fe01f812b1401109e30f86ee880b012c0a7806707e3035c38c435b82ce14ec1c6802f0a2e0d6c08685951e250146019805087d711241f5405b8eee1c0402d43ed8bde16a21f5c70501950fa631a828c87cf04142bb89c8877f139c407870f0ae202242d783e6877b0b9c33743b586ee10141f443af876e3f221c8cb1511b90d763cd8694867f407423d40a381462e9c19f8109178d0cfe05182f78bc20b6e03186e88147028c5db82f705b615dc4c242f789aa028c5db8337020e2614069845117a62f4435d82f7179d028e0518577130a0cfc127d0b9099a093a051cbd106ba2f042bb8985179e18ec24483af178e1164216842317662eec1bb8089066e01bc6358bd309960c0c5cb90bd0652202405187a3019a0e441638f00875f15dc083898486bb15dc4c286b50bc20cfe0838bc685b72f1c2f086b5000a2f3a15ec119022a0af2167c6bf0d82292a157c51314d506a633190030e1a138c0d4414b829641ec32f42a781321acc25a83f908fa040a10bc23f042d08ce59c86cd0dae314a0fec54f0f4d070e366894880c707f4031806f0aee08ca031c5770932178436f86e300c60a9c03782cf055e1ad40fe81b9038627a44e28235132e237c3fe87430fe6164422c83fb0bee0c243ff878909860b6c4ae85b313a2109c47e89b91236276a16dc9c508b20fec12b856f084e27441db83cc838708d434d89c513d2164426186910ffe1ff440087890e8617443f985ad0906261c16483430626257418281c3128e0ed456242cf83fa01bc082857713dd0a9e31c90b903fa01bc2bb81050d1109a61348b428387134434281c3096d09a65cd8c10849f181432441fd8932178422c86df0dc6018c0fe8090849b160416741c38d0a11cc4678361043a0c02048c1b90122018c2f086e30dbe1ad424c845909a2093c126833f0c0a1a6c4e389670c7a270c32489bf091213040e1897d0cb2408c2c983051279070e06b82e90cea35440e1424d849e1344302824c849f06e4048806f05ae0a9a126c24d03720244134824f054f15dc4b34269837202442bb898e849f06e404885e10dbe1ad412785770c7a270c4df84af135d093e31e81b90122178436f86b50aee270c4df8489098236a47f587fb0cb21e8c4be82690bb6248a126c1b9012215dc4e341b9820a01ba048c4d10c0a178435a84d5000a01bc03184590dc61b7c24c824d084e093c04882da829325941ac896a8123192411a83fb0d6a024453483eb060a05241cf80d701a206e415381fb061a0b441ae819106ea3e647b68ebd052e34ba1aecf7d06ba3e021cfc0e9033a03aa0a4c0d30292067407442a783720b44153438788860a32153c2a70cb218ac7f789d912ae1644189873e812319241e083fb0aee095c3f181b911da0b4412b85a70ba615dc1f58387032206746d6809108d60fe425a86b2812336b42e983f10122087c359854900fe1a041d743879f0e3e3c1aec63d1a5d093e22c824d084e178435a84d5000a1b7c35a8577137627744f5874712e509362f084590dbe1b8c037835d049a0f0421a82a71f5109362f086df0dc601bc1ae83c108b210d4126824f078211642f086df086a1ad426a800500c61b8c4c285db05b7079c137424f8bc21b7c1e08459086a1ad426a8005049e0b6c2bb89810bb625ac490892485b727740d88bc2849f12642f086df00de0d741e08459086a1ad426a800505b60e7c2bb83fb0d6a13444c486610bb624b412785ad0d6612cc1c3439f92e60a1c59b42db8aee18ec2c884bf091212642f086df0dc6018c037835d0782116421a86b509aa0014268864905b60b5c81190db0ca2356c1c3c481073e) (ReplayFast.packedGroup 6 0xc0c41044dd90d20d6443342ef8b5e196c34f422b8d0a134451d41b98aee20e40dc857710720414464847d109106e6083890480df06e40378905020e15dc41c406f837208ac19b82ef0a02141423e806f0d162fb44248838899b18ec47b436d8caa123433f86c10ee90c3e47c863b122106e61b6835121260c3c11581370a02141427d84f30372175442481071202243447b89090c8a1b9c84485af0c763eea0dcc2ef0372127407b82ef020e223224ec50500520b9c146813086db0db4115847d061e04dc0148089093a243437084cd11fe227a266c2e71b051276083830e86db08ac18780f7026e009400f809d020e0224194847d06a2424c28284f311ee1914484863b1be10c3e1158137061e15dc23e883506da20fc204849c86db15dc1a89093061e08ac09b8505004a13cc00f809d107a19141b6449d86a2424c416847d106a1b0441e84e70b550db61a89093105a18ec03186e1106a1b347018ffb0116098440b430f84560bbc220830f099a0db480c875686db08ac18790a1026e140428284fb09e620dc416883d0c8a1b2c31d849d104e0db42a68fb70dc6175441f85af1f69127641b883d0d96137421686e31052127441f41fd880e1b5c2468351003211040148353004a007c849882d11ba1eb43d787a30efa1d0c388881d03fa1d242d788270b0220fa1f2c351212620b400c8029004a007c2ed881d0ee616aa187c1370aee20d441b84070dae123441e84bd098a1eac0f48a7910350b6e03e85a4859f0b3c29a422b845615c408282db0aee20d216dc3e509ba0c3c16d45ab8aee206a2c4c5890ecd124e24982dc8b1f18ec1d54589857e1e722c0c49b06290f961f2830f045604dc28085050a1213ec279909d0b02422c2c48905122a23ec20384e711211626282850909e60f9428084fb026e08ac18786ef213a1604845864506da16245998909213e23da2c4c5050a1213cc1f2850109f604dc115830f0dde42742c0908b0c8a0db42c488d90a9a150c7db4589826e08ac18783e5213a160420385890a0a1424279850109f6422c25e84c50f5607a42a182aa8b0323544878901122223e420086db04b3237431d82590f550f9626682ef0882018c3ab430f84560f9403182ef0a0214142f086b521421a2c5f6856f061e141417785010d162fb426a80190052009400f858111d6001441d45818a0a0bbc280868b17da0414414883f11ea20b22b8c10904550f961158109045615dc1f2456d88820d4c24a831487cb041441a422b8aee232441283e5020e23140dc858104550f9641289390ad90eae34981e90f1508ae09b88c7081623241a888cd0cfe1afc2d78f65101a0aec1d588c511ba08aa1d5c8c7026e232446686bf0b5e19fc7b288090efa202c2b8874307ca0eac45c43e58816123c2a6837707c9160626a8005117615be21784588457424c45f409f8456027a206c4850819151e2a38e45052a0a6452f456d820e23122b2c67f0b5e1a8a2a7c35106aa0f7a2a4c4cd147509660f48564826f04dc45e81050aee20aa09bc303110e04dc84e88ee826f00a4282828d115a23cc00c84fb09e6007c223863f10aa152444d82cd04e63da4175884b029e1dbc7728ea9026e055408e886b1e6a096442c45498052141414682e7088e2154479863f003213cc2a383070b05151e7228e5705260a5c75b419b8336311228bc517161a32d229aca570dae294228bd06918b61b346274511843e163a275c7c706690146288838d00a1139e25e8c9f1b51138e365878087cb2e843ac439386ee0d641db83930ec20f9225ac4b50d821b3459644b596561aec59444af8b823952254c1691dc10e4620385af0721100e1bb84030b5e40fc7b2447182ae3cf21e8c4b707a22802048c091096a2ba2048c4a915a611c413f8af309321354097809108f6001457b80fb1512252432a82d70e7a034c85a8ae0895311c422c842f05ed11c62388a8888fb126423e4471893211c423ec6e50ebd11c657780fb15e615342478337025e01bc2bb8af712921e441818aa688c309dc3a685af08161a9207dc47101f60c0c13f810500c611842bb894a88c310b418187bd114209fc08283bf0aee041423e893c81f711c421680fb09aa04bc3de8aed159e00141dfc577128903ee21688a108b20fec031812f09522a745698ad515922b442bb893d01120ca407983bf183a118407d44a989aa04bc25484af093a2bcc2bb8005129112be03184d5025e2bd42bb80051295127633c849c895313540978ad90aee001449f449d8986164420b83b70b5e1f7c706447d825e094c08289491ae624fa23dc7bd05ed11c656184d5025e17840318459158e0fec238827f0aee1b9449d8ac1000a2aec2118abd077e022446883031522306c54d44719586126426a812f08e22b043958abb000a15dc49d4471866e177417b445193f6039a097c939025d010602083a6889b086c62040f181e20c0209fc0cf027d04be097847c85830cb41918a6285630a34160412f825e12d40978ae8855f1974144423d805e0aba0e1cee702da3b6a097c1c30952213c09786b515ce11c457285771286021c11e8aa100121f3c54a85c5065602846f382cd150508f635a81c30952213c2388ae510b604bc42e85771286021c5738325047a2a5406b86610586439c35685450b8a0ecc0508de70cd219946f685231be1))))) (q (q (q (ReplayFast.packedGroup 6 0x4082027ccc1016a330402780a9198d013e660809f0ba634740278603070a04841f98438809f330404f85d31a3a0e14016816b043e1c5433185cf1a26348c1018d09015206342a08cc704ae013c2f18d1e813f33040b5802d043e02a466387150cc604842e78d13013e34740348101009e180c810404f9a3a0fec660802d02d6087c38b873b0e2a198c090816d038a173c68984b3087e348c10181651a1234ac0c68541009e21d40a68619148e07d46618a4b14ae294c25c8d1504aa1a7409d41018bba408469182030bce178c6848d2b1a3e0634080406982da0714034409f82d600b410f80a9198e1c7c3b187150cc614548328d23013e342429d810d0486155a090c12106963302034c3c107b201a468b434b8162343a0b2c02d02d6087c38b873b02da07140b28d1484af148430785688407080c5124121998200b40b685cf1a2604841a584dd02a6067c12b8185043e3474684871f0a761d8c1e38d190ee2136a1e3c02d043e1c7c3b1851502da07ac68f85d3096612c42ab85df014e348c66383f3078e02821a5c46706961d7a090c02d0bba175468f85190a3634740b9821f0e3e1bdc3b181210c12187c6918d190a72419a090c51b1a3a175468f816d038a10fc2338d2b09c2182c69181210d1a11d228dc4670c36187427044dd998209b426e817302b23474684820b0b651376016821f0e2a198c02285b2843f05b40e2851d1f7901160fa8223043e348c0228d0889b707ac68f416d8a36054c30884dd0bee05b423384db04dd146e2ba84dd0bee146c0b685cf1a26185468e862b04de09ac0ce818503ea3304684810d0e461c5c3028a208c57184426e816d08ce136e30f84da8c2b067c30d826e8ba710fc2e9461182da17dc26e84b308e61bbc37586090d6513762fb8d2b0c221854211c4dd08462c346254615896611cc356461188ce1d7a2fbc16d0b9e0d1468945d588ce18547f0451b9a4e10fc324416d887e05b423ac6491a4d05b668785d5039a347c28d815302da05540b58d1d1a12330408a854120ee15c423a82308a37181421f851b1a2e173c68985f705d610fc50a8449199d18161518cce8bef10fc28d8d17199e11245a5833b1a291756048843f0baa190431e8ade8bab2a1c31d8a8088eb110c2208521156d03be163847508ce03ba2e9c385071a0e3c68b877f1a31173e16387b48b67029c66345ab8a46119205ac0b51a311476286851d08ca349a2c0c51b1a3d15d60188cce8ae300dc220844500d61e7a28bc46720dd0f9e1f38c3089c7187c21d44df8a5211920b3cef11f6e059c6dd44dd8a2e108c36086b7189911c624387028847145c36486c30d7a32ca13cc01d0042026a0b1c18702c502e605c857083df12f424682790999031e31d80c6817301bc1a98355084610ac1fb85ad09be21f427980b910f221ec43686550d6e19e426684890c76130440388091fb207a43d1844b0d1e19ac2c5854b08e207bc26e442380de15c4271886908461162271c57110ee01bc43d88792142228443684e310cd15c643881070aee205a2b6c61121b5027e03583f3009e027a108c30d0421069e36781a6886b130421a4069806a01a21d7c4c3075d152635f8a7680ab017402a43bd81ae0ef229ac6611cb5134e1668bbe881b12ec20644cd8d6e27fa24ec62d018901ce0398be888ef424403744718f2a01ba0a3c2bd028d10d6244889888331b2c4fc44078dae1062200c4890ee50ed635d8a30867b13046d441b3863a06ca0ecc10702f715dc4b741778d3e15d41da4165867a0762034c51f155601a20b1c04b0869058614b829b1da5057e0af816102f605dc0ba8d8482c3057c6c08edb02f23b9a0afc16302ca057c0b08da082cb058c6c781671e79058e0ae816502c636520e1c1c308022d540ae81651d31070e20381c302d205c476e44079cf239d40bb8e7a880305540ad8470825b04b47f984ef002607021f7ced11cde0a5c7bc43e58a3223821d7c3ff075d01c618380ff00e230243e583c789a603f423a84b6854f26ac4d1863b135106e62e982a6826f04dc36686c1123104de48486b712190276266890880df01bc04e40a5800a2392037c30300dd027603780a501ee06e409b8505004a13cc00f83c70802232c462854921421a1432288bf119a18ec35b8005013a22ec0448e030ade1ba2037c0a500de0fbc23b8407093a1b941f2449d90921b9a203c47707de1ad40dc806f026e1b8c37088b11166101c24688b7097a13143d687a3116e127444b88e9110511de03788a70803041405243ef814a01bc2f083e5820e22c21e3c10701490f0e220875683fb1e3c4048402814b15dc052412388ee0d82052c1b9024620d405286cd1079029609b8123106a06e40148019003e0094052881d091a0d448498409105a23743d6881b0f461dca052c123106a06e409b8535104a0f9409b81b900de2084091883503fa14d48248025003e1a141e380090786120c84a856d014a205c304849b049a209c2008f951bea08147aa43e5907e195436d8351212610242b8882d103612e431f83ee83fb04dc09181b900de20841158837211220d42038351212620b446e87ad0f461ea413b874d091a20fc20181fd104e0f944084123907a42840dc8535104a01bc410882d0c76130436785490d0a20fc32a85710f3a1f9c0f481228ae30b5c40d453580de) (q (ReplayFast.packedGroup 6 0x100e2a6840285a30b443b48a108a23107420c44038b5e17d43ea874d04ee100a285c3110311138626084e0827f0c8409f44b18cfe12c2126c24d0d1107be36681ee87db13041f643c786a60f1a1b4c49506d1088e11185b6879312fc1e44405806e1012110c00904410bce26182f289c31b3c2c444dd898219ca09fc67d027d136e1828d78898f11e429f44b1864632c2257c15318c90fb63678766861714a41f641a78616069a1fec63100d10fe61db83fc878f13cc28283c687370d4c1aa83f881c303842e640678736019a078c68701e2142a1fec3fd13f90e4e24383fd072512b64a389d108aa2712255c55114b512a62638dae894f0c4418e89968763126c1d844a5862e0c744c143c7878e0d547f1806e829305244b3446193d62c9c0438cbd192a176405085b51bdd05e620585af08c205e2251c641196511f64f186d513dd0e1e1ac89b8870719843428138837306e406c806f070d06e60dc80990705077e0ef90e2870711fc08140d1803a03441c141c38b2a02420bbc5af02ed05760ae81c288e3072c7ae43f987f201ba233c46708e111d619480f30cfe32c2233c467020e31ea233c46708e315dc4df4467820a309c23e85e1020a309c1838105184e31f46408acb0b4e164c1258c7f19022d8c324863d06923d6a227c4a5089d11561d7879b1989066e0cd8a58889f128c6b7444986521592039c2fd00e612da069c49901a5057e28184f50f8500e60e1815f00721eda164c3170592394475682971ec5110e7198f4305363caa0a0c1411ed63aac14f8f7a88830a8c79a418f999633ac14d8d0082eb33b4666829b1a0505060a08eb905323e4a0aec15d0882063c0ba8f4502aa3ba20bac1570951057675c8e9f02ea05746be818f1d0111062208da302d2366a220c16f15610fde1a9835507ee01ba21cc19920090fce03681c0879b12fc23843c78b9201bc2de4327864e38221d3cefd039a3c921d2ce8d06963a7a196c11d1db1084e1968212870f023407f421384263a420a1c0d702860bd63a982c284db09b417a438586460cbc4b04371807206047f9436f86de388c786829b1dfd0dbe1b78e2d05263c121b7c2a1052a38821aec1bd037613bc38342dd856229c42c1404180820b721a5c1c703923b4217ac2f51d250cb67858e8703923ad2193c2110392385218fd0eb095d04066d881011c310c6e0e68e6e8633302425b430d861a0c6471982971e550c6614e82911c610c367488ef31c110bd67a581cb1ded0b7e14a8cea859f0a8c71981c71c450ad625382b5053e0a8470c42b59cb20a8c75c42b189de13c43ec81c084af095c79c426d84da3aec0e38f1084db07247f642579e9a0a5479641ad8cfe03cc19490bd20b2201c0d682f484ab00e47f94243851207ec27f80210381087e0e58e3c8427425c77a42119c56387c0e68e068417092c04842038d0218b4359419b94aa153451f418d923a041c2f08a1682ff0b3c1b741798faa17ca0b9c48d13e905b620f844e82d70b3431b40db81b61fa20b2c165140628141918a0c82cb0594193831f1445059650e832d1451058e0b18d9d1499058e6ce8a4f0d96292a0adc2eb1e06039a069c0d301d10536342830082830a4414a8ed2827b0c34108813d063e0cac4c6413d960e25e209dc13b06360c744aa413b962e0c644de41398d6618243564133895612b41ae83cc81c31a0434182b52065036e34086850cc2036c8738545029a007407082b0824f0c7c4ac41218d961b345be410d822a045c11741019d720a4c75540ab8156439a077c2e51571032e0a0868e816b23c431085250a460b72055c2e7077a0d340b180e6813f00540334069892a40da028c0a30e263032027c445070d012e09c87f680770e844fd402d805a338c01d819b005a338c01d803903da0e9c693804b1a2e347421f8275032e333c68984490542199c5bb404b805a338c299804a807700b467180ef1a2600ec0cc82748077347401d8d0f198205e40168ce301de344c01e81ed0ba609d40f88583074e1e940bf8d1f199e14346938d171a1217b4028853b0b76155a025c03d03da160a023c199026500ee847802d19c6115401681e519c500b6667802d198e00ec0568d0e8077079c0b6402d8076349c0168443087e02ac325403b82da071401880691a3a145415181270e3e1d8c38a8663005a173c689804f1a2e012c684803b033a011a01dc0691a3a14ec0ad802d00761c7c3b187150cc610fc6878bb1198e02ac1b883850742027c2f88d18815713d42b8404780d2347429d815b0156331c023813d04263452055c02d007601a468e843f0092019c1c283a1013e34642f5858080971104222802d00760454025802b00ea05b204fc51502b614ec2ab404f82da071401880691a3a14540274069805a05b40e2843f074a345c01a851f199e16ac693804f88920a8c093871d0dfa032a022c71d05be0d7a016c02d1a3202cc660402d809e343c2e78d1300d2067c660802d0c3a027c1058d0902b2087c38a8663008a0d14136409f998e029c6604069998234742e98d1d198200b40b9821f0e3e1d8c28a804f1a1e05b404f8d1900d2348c29c85570bbe136a04fccc1005a05cc10f871f0ec614540278d0f02da173c68980ab198e07ac68f85eb0ee2155c6848537030a1442034ccc10b66013c687860b1a3a33040b9812100d2) (ReplayFast.packedGroup 6 0xf3c1f28e8a82fb1ff43a1817d18d215341bf417d8ff610645f88b61137a15ac4688bb481f703ec5548ae3083219f43fd859082f302a418383030dca1b8c1a383490d6a11642bb83fb13e2093c57a824b0b26304c5c68ca90c92146c5a98f4d1eb61ff419283210b4e1d0c5958bd7085a0dfc0a184ab18e502a605483470d6a13542bb817902fa062c6f48467000a27720c5c45907f61264216824f0922319c2278c8e82fb05e422c83fb0aee0c1c054809106061b941a3834901261ad426a84470c92062c1e784550c7e05f403283a91f160b645218005125905f631f848902fa001410f8bf482fb271c0be89ba843f00143c8854d18c1062e24c842d0922092c0c5863f1e9a0e541948bef089e2fea0c5cb71089e2d7a0bcc57701520c0c35a8b8b182227bc07984b111a22f52054c6e50dc60d1c1a486b5060e0c0c26a857702f202a41e78de90c92062c2338add000a09348788940831719e424484c10c76164410f87f50a9a09dc07d84cd0b2617947ad40a988b20fec2bb84990cf210b4248824f095a192405485930496062c31e8f4d0d221fd413e83cb06522fda13ec9cb089e26ca0c5c34f16ad02a607d80a915ad05e62bb8307060605e41e78de90316107456f418b8aee0c0c2c9818b04fa0cbc19488d1173109f6324824d21e1062e1258f4a82f311641fd8577093212440c5824f17fe323456f89db0496164c19481788317126424884c1083a164c0c58b45132e2fe41e587f4831728ac3fa87fd04ee1d0c13e876b0892062c5de441d8982111c468841c895b130433c84890b22087c3fa854d04ee15244d890bd17d509f613e89d087930f2462b441d928e2b7c07d841d150e11d454b445596d600144b9409380c6024a07ec80301f90f8627e8dde868316cc62c41b3836641b45d64093a1fe024a0d9c1b306810dd682580dc869f2dec2278b6c868314f44bc427d8b5e102c34b425197fa11d44ec413f810227f2069c9eb000a321a049c0930dd1033633d834e81270d043728093019a034c4d440cd86821b9436f809318b2315c35a845908f610bc2158c21185a30e426183e10f1a07a4128811e81270d0436f86e50d6a1354049845908f60fec217842b184a16cc6188c3d01fe0edc80f808106ea311a049c3410dca1ad422c842f0c2615dc23d865509aa0f240498305151e11546f48c6d058e033406b813f000a258c4c6827d12f104fe4cf8b4717ba04fc5cf445588aa0014261899d13460ce408f409388f6407c26a847b04fe0f24547864901261154002859909923eaa22acb4708ce36942da43c9942626aa0a5c4bf02950d061a086df0dca0f2422c847b07f610bc2158c73191632641db810513e203fc80f808106ea32a21e4c3c906821ad43de8459085e15dc80f84551ff204144e289db049a047c3cc83cc88ab04144dc44518cf20fe608284ac87930d04372845908f60fec217842b18e2322464b83b7020a27bc07f901f0102329c1bac3f907921e321a0c0d306810bce1db82f286831ef436f86e50d6a13541a0845909320fec217842b07ce00144ba89f3137a275431e83b7021e0bcc497894b060a266c0d38c5d13150d063de85ab0d6a1164217842b0b76407c0a4c1050c920dd422a82c705ae0d0422881491ea5115632a8455060a13842da89910a16119a270c96109c225aa22ac6790b7a16d423389cb08aa25022dec93312ce11544b445bb8caa04144b989bb138e0b5c39e901f13b916de26184668b6b19e453682bf0b2116ce4d68005186116ae30f84588b2313043d94585898218ec24487408a8b13b42a240b588da02d22a2c4f70b51076e05e81fa8027004c0ed43e580da1bd20dfc545177206fa0d4c1cb03521c541f2455794ba41c436686b714a1145628a85568aa716142a945658a7e15922c2c5850c9e32d435c8cb28b0b1afc36b86cb196d15963e785848a2b145458f86d11651145636b8dea84671454119856518961b4c65945658db21592000c0a7015e00022c7ca09140e1b34505458983ca00f412f8ff28b0f1f3c32686ae8b0b302435741bd838a06f2119c6dd046515963658c4c8a6b28cc083891e86fb14d41be4151834a15140a845158aca145465686d5197115462a88a330aa228e43668a368b03108c44485be8a2b1b6c28a45758492231a2b4c6c113e5022604483928aaf155c5934565846631222abcb1d0d9a2c9225ac4b5164641e459045539a1a342c7938cbc8aa3154452686d514b1154636786db149d14fe10e85850a77074c7ef4539838a1d3a29bc1c50f4914ce0e285a6866326741988c248a4b071403f426f838a09ba28ec51d010e2c2a28ec9a10116254a1c3c9c5070e276a201c10518510c461f38403131e0c444cf4403863a0ca45ee41c3880632bc0e18c848807100c572859115990dce2788372864f161c345421f8caa19e42c74211864e08440e3821e8993420c4cf441d8cf2121c5528aa30caa15342c744038b26166464143fd84aa039a020c4950f4a01021cac9bb089e274a19cc799018d07f60fe85930b2a30ba0fecc530b3230aa0bbc5991235020e24a83fd0671001e00380831b65043e087855281531534247841d0caa05dc0fe837708061df40548394889f19542d784c906ee113a264c655099215340fe83770f71146e320863f197d146679b82971d3d145636c86cf195d))) (q (q (ReplayFast.packedGroup 6 0x24d449b876b100e20340f482bb042e24f4005839b1275085e85c863900ae04bc25d82ab01210206040827f03ab042402b408183aa0204143834f12760b9c1f84081860602020e9c93f102624ec40a894506c624f2040c0570102041c2bb89368103074c32d808100ae121425c812f064640bc2048057020e085c2bb893e842f015c25c84850cb604bc191902f082a041c3b588090f460d3c13b82c1042e0efa160c12f14fa100456142778aee24f210bc0570972121432d812f064640bc05781070ed6202c39b837b0b5a1f041d885770b3a085c49841d380ae041c2bb89348103015c24284b9025e074c546841f020e131449a87a904ee16c40408a6083a7024433c81d30cb6015c24284b9025e107c08384c5075224dc3d482c104ee40441778a9e83a7196c02b8485097204bc191841f205d020607f90110102074c549434f83aa15dc4a3857700ae12e40978485083613141a789350f5a1e8c2008932869f15dc02b84b908360c0c02b8937128e19541b6893102861674048834f1265075608380578076015a046c0d9011a03fa02bc3ad00ae15dc4a14057877a2a840978a8315ce02448138a9505ce2f1406b83a1067a1fd43fd827701ce03ac85e805709362bac55f80ab0a221b8457240f381e607521dec30307590ebe1de86e6875b09fc2bb8105128506ae1758065008206aa1d4c4bd16810e861d0803b15b50e86083857712810e6e20d8ee301210e560828830846f07747ef4187869a061c17a4209846e3a4c74182091ce90e4e10e821b07350e46125840685eb035c17a438196fe0e044b643878f4610021c2c08716310e060028b64865f0cbc5c0437f844e0482195c10704990b8e1cb8b7f09463272128c25105c5049e0938993024e2c141958b9486fb126c336434f85b2299a1a0c6b50bc204865c0812116fd049e0938983064a2c02093c321024d0ce61a384ae865f2dfc35b8b82862314c460242f398061b2c60242e3979209445e542d39e86418c7ac409f803a027a167c6cd12e10a9e169879c812f025c15342b99b121b342b442a78702015213ec27d0d9a1b5c606427d9a923042128c0a30da21b5c5ea423189aa14c460886bb1825089e1138b8b0dae2e1a113c6d10d9a2e1210fc46d0cba40da10ac4290759083661d904e83a71b141c841a98d6e16120acc1590351043e0e9810e837f089c1be41b580761bba0d9c227037d066e28483c681a31114068414385d2050a099c4a10265062e14f82ce8133061c202403982a600e2046c09900de02320bed0b91d4105e60da82e2816b098405a41498da20522054c32101e6021c0548c5482db1ffc20d8ff4829312f40b68a26827f1b8405540b58dc2171c15c80b501c1043e0368564817737046f282971b9102a63858c1a812741542c3403b80761782044c63b09821e7415f82aa80a3239c0d9403b80c6043c05d80a90076014435a84d508f629bc2bb83c90682024c08f87f50ffe09dc3a88089027e001418887f8827f30b461083cd188502ee01d8051060a09fc22c80a909321ad426a82f708f629bc215857707920d0433c80930d261fd43ff87fb04ee1e243a887a30112085409f80050176035c5cf413f985a0ebc61c40bb800a19542338b47041a1c9a044c089133d02a6031856f0291024e26085b681130a9c4d183cd133900ee03181490112014404980570d6a1b7c24c845908f6043c39583fb0c3e10ac01d83e7015219240bc84c3017630045bd8ca918d232443988105076e1fd44ef874d027e03fa05dc17d171a31cc64c864106b202ec1c9417d820a15dc4cd89bd06720fb20bcc64918ea32ac64d8b8f06b20e4c28d80bb815a3d4a054c0510dbe022424c872b07ce1164309842b0c3e043c23d809300ae0c1432480a901762b8c5bd8ca90b32092431e8f5a8177024c02b80890dbe014423d810f08b210ac24c872b07ce0c1405483fb0d6a02ec5c68af51932190417940bb8126015c04486df00a211ec08784590856126439583e7060a02a41fd86b50c76041405d894b05e62752054ccbf18ea32ac0548c9a8293014437440d38b2616644e140898d320144374857708b2034c34c809300ae1ad43de842f0c3e10ac087803b01120524253845102f205f40c58241020a25720c5cf471bb22c6c1c3417d8d6a034c2bb87bd08b210bc2158699021e024c02b808908a2187c303817903ba08c20bcc075040d052e082824c8293024c02b80d30aee1ef422c842f08561a6408780890cf21ad418283f8811327bc6388c89192e022465340d38d32034c087c4590932014404990b921261f6c1d086290fe1034e22c84990aee1a6402886b50dd211ec395861f085605242dd40a98912052a028c6b5068e1b8c3728303015205e465e8c0d0cfe2e1c65c84d5093215dc12780d313d60744651842d09220144194848918de325423087ed021e050c0cd417981521b8c37283030aee05e465d8b89181e27b481380fa82f3093c37280a90aee1b8c18190ef0d6a05e40be8b7504a203ea0bec5850b221fd44688277014622ac166838482f31b94054857706061ad45c28c0b13d211d407dc8d1014502a618186e30d6a02a407d8cbf182a2e3c2bb824f13e632ac2b588d117b103ee127845907f615dc0bc80a9060e0c0c37286e30692024c02b86b51436192407d85930d2205f4032842d04aa) (ReplayFast.packedGroup 6 0x113482d81410aa60c1c02b90e70b0e0cfc12e825102c610dc01182cb023a3ac204ec35d04ba04b2037c7cb00da0c62011c06f00460ffc2048c8280df102c20b841f18ed008e649841518f1005e2bb801700de208c083802280fb01f402b406f8212008a01cc0d70589008e08b8119004601bc01c888b120e0414418814d013a22bc44e81a71205027633081150232037c162406f802e230c01cc0630047005c01182c70076230c48589070d7a19e404e803900de2274143839480df0274112880f0ba20d0c03e806e8073241c00b88c30072222a04ec31d062e20c4143889c8073238c0c48902804f058482e8e18804700ec01182bd1139008e00b80230076222a011c113023200ec46182c91215005e01c80190a06009c04e8347002e008c27a8507028e0d241838057022e044c08c86e10b4a191c1098e4d04da3a2c154829510fd00e600c8503004e02741a38017004613d4283814706920c1c08b8113022a046418180b90b4a18340af81a5007208bc4288843108e05940b58844817300642818027013a0d1c00b802309ea141c0a38349060e015c08b81130232084c726826d055221fc052c2930421027601d809d1116224c0528019013a140c01380ed068a005c01184f50a0e051c43f8893060e015c08b811906062204804886304c202442d2859301723e7a076c09d019603b407d83031086045419c888102160b9c43f410b864215dc40c40fb912600ec052888a81db02740658843112600ec4458113022a0af4052815c81970bac1a640a58d9a223a04ec09d05d602941a6409d81960274052803b01da214c4268303108e134c42840ed860e015c08e8119022600ec08b830301da22bc139810b1c9903b60868115022e08b418380570a06044c01184f501da03ec08b8113022a09b41568e7d1ce639d2085c10d022a045c11685030226008c27a80fb8b4a17e42e48a45074503b618380570a06045c08984f5023203b2065c09d014a00ec18380570a06045c089811509ea0464065811d041221bc181886504e603b67268eab0b520f6c26b8ea481970274052884103ee09cc1818846813b029401d830700ae027444e88a50a0e13d432388a3022e044c31e86cd1ec23ca40e38ed281733de41548f90814b412c08983450232151a04ec2e7057901d603a8056812305ec0488105169d02460488b8903b22df45c2849906822e1c0028b67085a12441278b5b16de2dd42438377087a2e7407d409183b2018c5be406f8492015a014cf451e1e07247c84025860a015a00fc2c7123a152c07689648033427401d806f06aa007c4448025003200a446588c9117e22ec31d840d11720274085845d0dd616b4048409d803e00a446588c9117e18ec00c88bb1112141427986450a02168c37784e5118d024600c8025003e222428284f30c8a01bc1a88fad01223ebc0f7842911b5024620a80248053042401240198032074c05c807d00ae08ec0378019084a153c2a180ca8033140427982db0a86007c37788890a0a13cc3228fb9003213cc03e805701223d8413583931e52072c2c18ed2804b007c444850509e619144828909013a009401489010dde029403e8fb90b26015a052c01f11122314014890104a6241404e850509e619143778f610a0207ac2d24029803e0094482809d118a01bc1a8807d03a636ac02b80b90472032a012c01f111223dc482809d118a1414279864500de0d441aa80a511ca00940cd80b90482032c01481370dd6042c23b88d309c60d647a9413780de0d447d683c506b23ebc21488d28197007c444850509e6191406582171ec1032e375861308ed00a600f88890a0a13cc3228fb91eb61bac30f8476804b2394482809d1212007c444850509e6191428089010b461bbc272401f803e00a4482809d060e1414279864500de140427d8277004a16942a7842110c100960378353004900a6484830700ae01bc1a985930b32240447280258eca00a200fc3070a0213cc01285a5003e04dc02b80cb0dce05dc42b81d482ef140427985a50a0a19142a783fb02ee164c489890f11f20c3c46e87ab03d20ed2065c3070a0213cc01285a5003e04dc02b806f04ee153c11583fb0842032c2c9890f11f2096445940cb897a0b0448788f911660c3c46e867d01950b0616088fb025e22d2160c4bd091a13143d581e9144e0e4445441d58a0a13cc32281778a863ee2012c30700de00641a9802502ee00a200fc01f005301bc26781d4803f00640148025003e041c34d883a84ef0c1c6cf4137860e015c28284f300321404284802509f6422c09b82c1122a2444360827700fd0b06183806f00320d4c01286cd0d76243c48b81778eca01fa09bc4fb0a1214142798501211601bc1aa8353120a23dc484809d120204dc085876508ee234c47283fb02ed029648280a5106909fe1088e4d05363a2a13bc06f06a61d9448c42178c2e17fc1fb41d586060f0a0e9c06f084a17241fb41499d1e3a7414d8e08825f12140a44091849615d2040c3bb0f8e0f7a02bc57700ae041c0ea8057128e020449a812f126e134c048412f928e020449a865903aa0b3402b80911ad6105420d841f0812074a040c057021209fc040894b03aa04bc5e2813f07422514048841f09ce0c0c49b41d581022a2c02b81070d3624ca040c1d504fe02041d08057025e15dc5e28303020e)) (q (ReplayFast.packedGroup 6 0x6406e402b803200aa049c9d7000a327200dc0190b7e024c27684ef0b8e30640e0801b029d048603f8119065a12d208cc231062103b60768d5481fb03f46778d510532350207ec0fd05be340207ec291053e3512076cd07053e3592070c30300762cfc5c18329064625b41438b30810300ec17140338066011618181e0806707c401183dd07b60384183808113ee0cd42d2850d006500d603b807b01f900ce01183c1060e015c19b8045006638dc7a98e951ea23cec14e81710cce05e451e4033806a382474880331d3900d601a81191eaa03b471c4119824204647208f59053a04b208cc035031604b408c8e3a824300d47198f4301db062c08c404580460f041838057024204bc0e38137008a3c34784818b01d901160e38169008a38a4716818b0259011601a829d025a04940228f1e826f00d47138f1d05460462097c023078202dc7648e1300663ac2090c1211d8638447628eaf1d8217c415080908243071c7838e251e323c5c14e80ed8be20242040c1f100460f741ed80e1060e0dcc07684ef0782191c01887b5010100c66698ce91a6234f41518031023103b62bd857909de07c401183dd07ae0f6c07083c1060e0dcc02b83030c8e03b408681c71a52346c692818b0bd20242086cccd1a0633cc678803380660a8408c40ed80460c1c02b8081021a00b42a381c7012203b42f48cfe822b34fc0e38d0481c307c41838373022a435c1a480e1056a0c1c1b9811521ae0d24070802307820f6c1ee81211da635946b18f931f5a3ebc09684eb1f6d04b628f803502e20e245558a208243008c08a8091060e015c00b803b060601dc03d8121072e0cac07ec01901f9048601d8b7716fe2e2c097826882330fac1af4115860e0dcc01183dd032a115a086c04f096d03861838373014a0654070854700760c0c183855306e61ad4055828881c3006401d8553060e1ad43f780170a5a16941d985790d5d025609d833080ff08341974023804609d4175807f02320d3203fc07f060e015c09083470606043401d8119022a0254011812d0dfe039c1b883ae81a7034c070412d86de072412b905f05e238c41508f348243008c183811b09de0b8208dc30300050276183809c82330d140648022822b008c183864280ff008c1838643079e008c04a807f060604541a2803b060e015c08c86ff00a6094438d827305d63ddc7988163048e074208cc2e504e9045635a834d0193078c073407f812a0c1c01183cf060601fc0648f9102170bac13a407f860e008c321807e813302640858f6705363e3a03fc023068e0c0c04a8307079e04546a78f8f1caa00f414d807f1ecd04561a38303012a0c1c01183cf021604641508cd902290466181830700460f3c6ae8115807a01fa085c09905420a4c7bb40c981923ee43998e6f05263de2064c2a11cdd02667368e4b052a395204ac307012229fc01183cf05c209d401e84ef02a6029404a834904ba3e7c29d8d691e4a03fc0964095860e015c04c9041004609d417080a50a4e024453f811b012a2dac5b4848d20a61eac0f48a2706062cf204ac091060e104c064810b0f56155404a88dd091a2ddc0d58b5c82171e140f4849f0d290326048830700ae03243d587350416073a064c09108260c1c2aa88dd16be06ac5bc409980760f3c1838057012229fc01182750c860b842938b8105d61e945bf80c90a9a02645ac8f8f09263ffa064c30700ae092c7ab40998cce43c2038c30300e1008e18180990216008c1838057012229fc1e7857701ce00dc0648d6904da092c69b8ef91bbe01fc07c8f3105e2258204cc349079e008c183809114fe04846b08d5f1da2046408581151e4a0d247cf80990aee04b618385c3031a09740888dff01f2083c4a6409982ae05c40b78eef1f6636e42a080988243008c01d81210046089a08cc023060e0f3c0488a7f021604641a48f910076089c0908f9082330c1c02b8a7f1a9e35341098115860e0c0c037410b80460c1c02b809114fe0f3c1a28347014a092c7ae40a580760dfa011c303060e008c0528fdb03f502960858023060e3f6c00c8349068a005c01d828d0fa213c427c80a50569042e1838057022a042c01183cf04220a741518f0b1e460b9c61141158216008c1e7830700ae045408c8213068e0e941a3803b05ce40ec2a94119822a008c183834519e2046208ac023022a0b1c183811981ce00dc03f411785423a2a03fc04f00fe280401083e8822b0b1c843410b80460c1c00184ff18c6005406440a59566154a029c27d05e6301a011c023079e00ec1838057014a1ad402983451c9a084414d8e8b0216154c089c21f0d5a18bc034410b868a0c1c02b83cf053603ee3248e8a8173339467e81c919d1014e1e78023014a00ec18380570a8e03ec05c81130b82042c0e1843f09ae3a9c21d836700a60d9453d41139c0e382c7078e1505e204368578bf30b262fd2085c6490a8d03ee07d8297053a17040e58efe81f70c7c0e58e2305223882052c0fb014a0d2408040a5860e015c72680a5042503ee1838057068a0d1c72683a5052e0c6c72140ed99ea33dc25b40b999e233b41498ccc8047008c2f7800280470c1c01180b881c327ac2ca89c6817305d40c7806e804700641838057079e008c2a38347002e00ec08e907f000613bc07082eb02fe3a140b0905c804700ec18383450692) (ReplayFast.packedGroup 6 0x384c76482a11d61064e0c98e61053e394a0c9c29d05463e120c4c5191c85056e01d80570845009e0138eab02b63dea0c3c1871d7a0a6c751418785460a5c7b641859c8e383c14c8e5c82fb3e8c75f82a31cbd04fe09f8ec91d4a0a6c709413f827e3dbc14b8e6082f33b2c7d782a31cc5056e1518e4e827f0a641518e48826312cc467830080c300ec49381051465004601d84031381000600083450022064c0734011834a00041328023068a0d241818017003600ec03b815b02f2039c3da9073030e04ac81d8130800315dc0bc800101ce1ed40c980610022069202acea11346041c61f4011803605c409590b90a8e04e417c82fb027e3efc25b81f3026a0ee4103801103960a7478640119b8e02bc76440018aee00ec0bc81a1034a06440c2819d211e36b402a8333000204ac85c8139027e00446bd80b31d92088c2138a7308463b4a09fce2d0396385a09cc32b010104ae3248069212618bc01f401180360a8c14b81a5039604fc78280b305f63c740f9813904be0042000c33300aa15dc0ce8dad211e06140bc81a1034a006c09581cb000236f414b82a31ba637540a9c0830c9100060d281cb0076000421381390c1629cc0be41398076109c0d281890466034c0fa8d8d1dae3c841ec835b1e3500060d28153000206940e5803b027205f621180a71b1904e609c81a482a706940e5803b00361bac0f6803f21261924053813e82570ccc02a8577007606746d68185032206840d2817d035a04ac37581390ddd04ae0be803b02a600042ee812b084604e60f6813882573b2c7468e811d9a35f41c7850f025500060008188835b069401d8427035a062411980d303ea3a047668d7d07b20d6c76341ad884e182c5398423014e35f20bec03b1ace02cc6e284271b9208cc211860b03da1aaa0bcc46902f101562bb819d1b5a423c23582e903220694036816f00aa07ac0e8806f0a2e05e623c839e80ab41cc29f801b00760d84375842300aa337c26d405580da005c0d2825f04360154069807b005505be17c820a82db086c07f41439cfe381414d8e76827f362c1518d6c8263154c15a40d383fa0414069411f8d6a2cec11940fb8f06006a070c4830cc204c40a640cb892a074a05ac7c70a5605e2054cfcd0d59029601d801b0c7219040be409180763f0a00dc16d007615dc4b6801b020a2d32043c4c1023d01fe011801f802e00d200dc01f007605b402b8b81003602442c9824b00fe021c5ed82c700663e7a043c07f02da00ec2bb896d06062cfc19080e101562cc203fc057007605b400d809104962e042c9857712da0c0c59f8349068e00cc7a58321064a03e40708b3115f6377c3308143178a07545bf823b072e03ea00dc16d007615dc1818b3f170219f400f8017003603845c1807f068e2dfc1c087eb100e07a42c88b7321720da424a90cf02dd01fe01d816d00362e0c070857712da0c0c00f805700fe0d341308afb20ae021c78a81e71be501fe0b6803b0aee25b41818b3f003e015c1a281ad16fd006e0b6803b0aee25b41818b3f003e015c5c08017027e1b84598832101522bec13081b720b20bac00d401f803e1ad401d816d00ae2e0400b807f16fe02941818b3f027e2cc419080a915f602d413083970c923d3412280cb142d05b6083801f8aee09544b9801f007625b418189610cfa05b45e282e701ae25ac24289710b221ffc15d80eb1daa126c20d896482db25cc01d82cf12d9007e01d896d20a200ec4b6825712e612f418189610366007c85c800b0c722594155848b02d9007e12b8973007625b418189610cfa12f44af896b090a25c412685910ffe1fec15d87510f46237451790470f260eac153841b06ae007a12bc03b1b4d06ce0d9803b00ae369a0d9c255060606ca12ac963007637ea0d9c961007625b44b384bb12e625c424686cd141e1ffc15d8415098904c606b8131058a0ba40d942539c863cdc14d8f60849f00ec37541c5838a0fca037c1c500dd091e0e282dc8037071400d4243838a0a12094c1c5025108ee0e283fc80af0c1c02b4239838a1512118c1c51ad106ce0e281b2845f07142e1422b838a0f920dfc1c5037d08a60e28372808307140204227838a09ea112c1c504a9085e0e28438841f0714158420d838a190a105c1c5048508260e290c283ef071483f41f3838a0f420f7c1c5061500fe0e2803e83db071458741eb838a30220f3c1c5188107960e289f683bb07143dd41d9838a426a0ebc1c5166907560e2822883a707146c941d1838a1f2a0e7c1c50dfd070e0f98056838307b402b41bb83ba015a0d5c1e500ad06960f3805680f301e402b419b83ae015a0c6c1c504cd062e0e281ba83130714135417f84c6015a0bdc25b00ad05e60e285a882ef07140e04171838a0c220b7c14701d5028e0838bcc80c715dc031803b13c1018e03189a70d6a27ac0ec89e902de27640b880a301ae0b9c181899509ce106c4db417189a60c0c4ca416f86062f144ca84d3014505a614d8e4c80c705a419b80630ddd05ae7aa8e3905463a5a0b4c33705ee1bb20b2c2f501ce0df4075408f81b20a1c0fd40198032023a05ac0190169058600c837481e30064078415f80320a3a0adc01902b5057600c85be82af006440141478032131a0a0c019125504ee00c855a826f006440f412f803211ba096c019214d049600c87c481bb)))) (q (q (ReplayFast.packedGroup 6 0x5cc5c840c5803600ec0628be118962e9419e82bf080103c60e183fb034a188a062c4e711ba2f945c883870f5902f66218bdf09a62e8a059c02d00363a2c10882a319f6072467340a5814a07241b740a7833a0242040ccf9032e421a023c2f904110076041814a802b001c00d8047056a00ec02b80810466151c0538b3b0cc2009407e8017002a04b43e6801d017a41d4161401580ae00ec119800709a22a142e28014814f0094003903a8103001c00d804702b60ad2023c183000e006c080852300ae001c00b803b046611947e6836b0bde12740c3842302821aac00acfbf00fa0e72003c0470102009420880070c92011c01d849521261bbc6bf87550ac643d2003c007008e020400a803b0dde186400d81c1027e02dc0a4409f8382022e2a3801a8103011c003801b0a72029c2a3809f0a42022c040827e8117029c04f84ef0a72001c00d8547008e00ec11b86eb01161bba053c0470076031437586ef0c02080a04fc539008e001c00d8547010214e4003801b0a8e011c00b803b0292029c2c581cd031e05d405986eb0dde0e6409b809e8167006c037809b02d20842053c539000e006c2a38047002e00ec0b881870dd61bbc1cc860d026e044404fc2ed0aba03c200ac0470029022e2b081ee808f015c29c816706060d1c003801b0a8e17bc001808a800f006c0c18007068e0c0c0278047043606a40374047800e059c1a4834700ae060c29c8116800f001c0238081042e093c0c181b50c0218340b882f902463a2c1b0821f0295026e0378e8a8103186c0cf826e808f001c0c1803b0a7200540b882f9022e1834377401580761f5a003c1832172011c003803b0dde18643eb8183003607040c980b71d3a390414e8f42800f060c85c803b0dde18643eb801505da06640d1801b000e011e53781090101001e003816b0166366200ac183217200ec37786010c321f5c012824f09a2005c174818d0aee1a0434187cd027600540238021003a0acc012804f0386006c03790c9013e026c0038139014e0f846f18d991dbe056477d40eb81d6035c0ed41a98352354c681829d19b506a60d4829f054633520d4cccd054233c20bbc4f709f21f640bb4117822e006a003c0b70162001a08bc117042503f607e801a831b1acc66182ae814b02942214117822e08420b3c3470c1a00ca043c47d0db6021a052c0a505420a4c79a40a59c820a547184091831a00e4137405597c2041c4c6404b807a08c2017c1671b763eb40178fb68073098412f820b0aee098400d803905b2024201cc5770072098402580a500763f0c02a8225035241f2112cc4f020e26b20bdc41b0bad00e612f826102f602942c48039003600ec21186eb1d7204741054039a17209840bd803902e2424c29780831f9a0c0201cc21904be09840bd849502e240dc17c862d007104a67bc829b1cdd00e601c82ec814b09840bd80a508fe11b412f81ef01d502962e3817b04c20d840b8404b821215dc01d81050096279c2e380a52172424c29782030c8d029601d81050aee012c4f3817b04c2278c12f81ef0036089416a811d13ae18fc11d86491d6d021e36789e480970984082803b0aee006c11282d502f6047412f8235045e279435e8087130612940254087807604144f286bd014a006c094827105020a943a287fb010e01a402a4129807627944f181a900aa10fc09490b9030e04aa117c26102e205ea112c25f04c2082e01d820b021215dc030420b8aee14d20fcc1ed0d5d07be2e381ed19860bb20a7c4f1206d021e3208086824f0124015411199ae356c14d8d42808b082c1a2804500ae07bc02b8303048615dc11e811082433b240b581c71e39044610581f10222136417580570a66006c1a380270292061401d8239060600dc117823105ce053c09c822d024e135c09f85fd03f209142c7411180ae090c0ca820b00ae090c175822506060a3411c83470046006c01d822f03e2015c173814f0aee04847d08497022104860c28027029e08b46d68121024e1ac426b85fd027d082e105830300ae090c0f8801b0a8e08f6112828c824304842ab410d8a5206547e68283048500c602b834901160d1c01986e10606006c3da8247027219240868547047a16842cf8030848f42e484983dd041508f600d820b04860a342a3410d8042005422285250b42167c0188547017e433c23c828280630f741e086f903aa0a0c018810d0457071c694408b86060d2402b83470426006c10882a105263a2c7268c230de2192202dc38512b2022c4e6401981b2006407f402f871a08f4017805a844f13bc3df40a79b86029c6ba42258042005429240138026089a111c22b01cd034e01180d280df01bc0dd41fd8c6a07f210dc247033507960f281c2841707bc0e1416182c219220fec2ff064d052e0a58a6e83eb065c11241f3a17204e20f5c2fd03d5079e0f381f31e7e3cc41498e3c83e707cc0fa82931c7e177c71d41f59e7a177c7a041f39e66177c79741e783ce178c2f68e671ee60a4c7c441e79f1a079c1498e650bca39aa0f3cf710bca3dd206fc0df03b5075631a868a830f006c01d84d108461bac66f41498292061c71882991c81061e14b8440830b061c0c241d39d1a38bc1518f2883a3125432441b79d3e390c1518f608367006c5f38d050532358a07ec04f01f906b61ea8648834300ec21141938326) (q (ReplayFast.packedGroup 6 0xc00281c91c5d008600180051e523ee40e48f60801b10c40068057068a007402283db000a008401681c7016e3b2a016c005003606dc81e8188804300342188057068a00740018005003600b4696810d03a500760018005074a00841d3400d801a10c401b8017000a006c07280e3006236d40a98cdf00c202fc00e802a806300340a9803301c610c400b8005003602fc0c48013015a00c2019c091034900760958074802700dc0358126801b10c4002801b004e011c00980e501c6019417481b3000a009414481fb09f218cc31a8577003a359400680d1090212dc1fa86aa802700dc071801b000a10c402381a5036e009c00b80e505da0acc15b817d002601ac2b88049202600ac3d880d9040d004e001800501fe08b402d8033002605546e74047886200dc05380050036009c00181d3036e045401081c71a0e05c417d8283026900ce0018005045a004c6e44031800a02ec00d402f80d21922010c003000a0e941a584708027081407c833b12a500460088dcd03fe37c2008c20504023baa006c0050076108c0288fa2800706ec001800d00220d14181803304c2077a008c003001a15fc0b882f905fa004426f81e5007207740098186801b00340178003006200e4010816d00760014006821d0f9e1b1c02382fd05f2006c0308cdf00b206b425b40478ab2000a018c5ef046d0086181800d82e20084018800c8043000c002810e801b000c1a2809d01fa001400d800d02ee083c010803904320974023856701da33846884021837a062c27f802118c5011e0fe8046801b000c1a2809d0115000e001800d002205c2006c649041a000c0b882f900da07ac0c380ca8007001400d803b060601b4001800d03d613bc2f787bf00e21abc027816f004e06140518042809f0014173834c80870ae4524402f860600462bb804f033614dc037845705f241cc1e08017000a00ec0a582750a7200f4008806d0056010c02e8145005e018c211406f809e066c111804f033607d467c908f05f241cc00b84db00e609d401e806d012e00aa031c0051b5a317a027c04f00c5019e00b800500761604119404f804a019c17c8005003600ec119842303f23f4c0df804f15e1019e002803b0466108c01c81d703f1018e17c8005004e006a027c185029207fc0274061800a006c6a38d05052e337202dc03b00c2042429a4059800a006c01d80d30d8e0fba027c143009e0a8c14b8ee4809f387414c8e1a80970014094801a806b08fc0a440238b420572003c1d505050016002800701ee008c02740318bde0712011c005068e00d401980230692015c00d820d00ce00f413a807703b201640528098800f00d4031803500ce012c00283470066008c1a480570036016c003820d00ee01ec3df827503b213c403782890149001e00283470692001c00d803100fe00340f3407f80fe015a02dc03500ce012c00283470066008c02b80070036016c01890ed00ff05bc02b801700ee01ec0fb812501de059202dc03500ce001402b83470066006c10680850131016603781ce809701fc0024035800a0d1c1a48057002e016402d80dd00e203fc3248117006a012a033c3030009016e02c8005068e0d2402b801b00ce083404480990f7e0294277805a81130c0c02b8085839e09d4037c0e70ea606042744067800a013e1a3801b0062019c2a382f9009e01bc23480ea80cf17bc08d405b8606071202cc005068e0d2400d861303e2016481e830d016e3a9a02cc005008a007c002834703e2006c2a3803105f20782008c227046d003e1e980b4800b15dc01d80050dd613443778105000e1ad402a806713ca278c007817103da092402c898300b60c4c4ac80390e72171c23684730cba00ec08289e300360b5c4f2903713ae13742c585990c46172c008405b80360b5c082803b05a21cfc244848f0b32275c4da800b002101660b8805509a200ec396838300b2028402d8de3199204aa007c03b020a00944c9807d0076041400d89e313ca069c4c180551382003c0268092801f006c01d810513c60b5c4e08ca50ff61e8c22d87ff0ea21fd43a684c30cfa20cc417843d091203ec044844b018e0304061845f0cae194c1ab8513136a126c3ee89cd0952118c1ff83b701ea02141f1800f0ae604ca033c109000b001401d857720f9015631c90b9029500162bb803b0dd61bbc02a804d0c9229bc00280250e5a0e0c241805901c217ec17c851d014237546f181c91bf900162bb86b502e202f4083803b1896001403e8010809b035c21f90930de2125418a8c3305d203a40268066817b05c44c689a900762694246801b097a1cc43ff82bb1daa01f420a899e80ab15dc01d86eb0dde001c00d86b500aa111c3208649017a05c406280f10c12171c09e80b71e9902f600d8641002e00ec0128685017a26944d48979059a196426e840f0b32267c03d855f028e3ea40bd40bd8d0a0094260801b0c8210f401d84cb020e23046258ba5000a1224166865911d2033c008900b09ba10d43f287e70abe030c2cb858d0c4a07a461a837706f20334349405589a200ec02a80250d0a02f40658107134502f60658c3e80ab006c01d805517c2269462590271749015600d84bd017a42e431c80f30222104402a8415173d015600d803b09a60152079cbe5135203cc5d44111897a006c24684c50f561eb40f487a30556) (ReplayFast.packedGroup 5 0x740f684d10046032c3244023802a0074002817100120bb401d8001046607b42688003002e07e403386ad029a15dc2e285b909e211b423f828b00aa009c011900e804f000c1cf8e8a803b0054001800500360d141818027005a198410f903b003900b600a83450006009c181800500361ab4340802d0c9209fc1738288805b0014356868100d1009e00b8005008a008c114819509b200540028045002e008c1148195003e0d14000801b00760bac0b18021823a091409c8e9c803b192413f4015803a01f400e8057000200ec211801d005a027c010802d003a0094013803100ae0004002803b00722cec85c814b002a1544578823f034a0b4a010c01d002a00740128027005a070c00280210066027a01cc4d1002e001414481fb09e213e427f86350282403a019c0df002e00141438103051207ec27884f909fe05045974027803a009a018c01d002a001400e81c300ae000401d8233084605fc310802102a201f42ed8432805b00b40e880050c92053c3a980a8805b0074014c0570019009e02b800e804300e480b401d803a0014010834d02e10086000800500760c0c010401d803a0004002803b02e200863a98c5f08450076002801b004200742a381130c9100760138021003a006c0b08546803b0c0c00e802880430c0c00e808f0042009c014c0010006006c01d8557096a0464021811d035e0c947444027800200ec13085528043001481d87e901b618d4110401d84ba099418180010006001400d803b0a2a014c2a980ab04a240ec800400f807608cc000400d83420006007800d000209d417580e680030004007800500360ad40148345016206da000c00f00ae001400d8001005a0d1400e80450a52137c81e83d719be43da000c639001e000402b400f801e0694007807900ea009c010800d002e04bc0e880e8804300340028fe880030014106827503e20004010402d801a039a013c027001e0702013c00f0c72001400d81a5036e02c4014400f801e05c2000c0011f71003e01280050036003c324843f212601a402080830c5e337c01f400f801a039c00283030aee01546b18dbb00063ca46b280250036009c17d80631f4612dc7df802d1da6071c0e581b71f720f5c299800f0afa15b401c8617042a3eb40bc838b012900b613a819103e20082013c0050036009c13a819103e2001400d8253004207240254029801a001400d8d7d1ae20a8c6dd400d800a00a400d800d056a054c0804029801a000c00281c103c607c401481c103e2078c106802100360a84018802d03c600147214031803607040f881e3041a008415080051cdd00b600d81c103e2078c10680210542))) (q (q (ReplayFast.packedGroup 4 0x2e0038013002a000c00683450606011400586490166026c2bb8138800f004c003843f0022005400080030076108c1a28045001604ac85c4013802200a2003c017000e01dc1b4843f1b5a11ac67c8495025e1202005c76d017207340e38d20800f004400a80010076001c1a28422800f0044000803b0846004400a80010006005c01d8057000e0114136801900860b9c18180a2800f005c00a80030026006402b826d000e0044000801b00760bac2ab864900860474122800b01f2404c6e14013800e19240ca862f07ae0f7428b8452800f001c2bb81f2800f0054001801b001a015c1a28e8b003a01141ed8121000e02dc0578de2800f01140088015002e004c2b8830301c602fc3e38006803300dc04680ff0032380200ecd03045634f2006c00d002300740d2801d0386015c00a8001000a00ec012807900fa01d41198023004e198408f81b115e200ac15980670d5a1ac427887cd0b8a09e428e8055005e00446f1402b803a015c01d8001002a070c012807900fa01d4013811f15e2006c02682e90c9200d42a84027807600041198017000a0bb401c90730056035402e805f1b5a31b42198649025a15840af86aa8047000400e8057007608cc03a807d00f2009400b801b020a021c14381b902ae00e47d48af10f9209043248148803b) (ReplayFast.packedGroup 2 0x3600180098216001a001c00b000a0d3401d80010846002c0038003000a134400681ed0a721efc313862109de17140b880090262172c2cd400d801600141a6400b80160d1406480068017001c0d5809103220322003c011000200ec211800b000e004c00880150002006c01d834505d6007c32480210aad)) (q (ReplayFast.packedGroup 1 0x4c0038003001a07d4847800704ea020401e80010076004409a40138006001c13a800d000a002c10b862703ea000401d8081211e172c008c1ed0845) (ReplayFast.packedGroup 0 0x58005000200241a64001801e001c0f880070382))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24512 : (runProg 6 (evenMask 217) (s24512,get4 s24512 0) p24512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24512 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1154,(R Z5325 u126 126),Z1154,Z1154⟩,⟨Z2054,Z5742,Z2054,Z2054⟩,⟨Z2871,Z7170,Z2871,Z2871⟩⟩,⟨⟨Z300,(R Z4426 u90 90),Z300,Z300⟩,⟨Z1293,(R Z5437 u90 90),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R Z5826 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),Z7410,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4696,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R Z1518 u77 77) u95 95),Z5527,(R (R Z1518 u77 77) u95 95),(R (R Z1518 u77 77) u95 95)⟩,⟨(R u113 Z2516 113),Z6342,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R Z7580 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z1018,Z5252,Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R (R Z5645 u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),Z6796,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3658,(R Z7746 u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z5360 u124 124),Z1181,Z1181⟩,⟨Z2076,(R Z5758 u124 124),Z2076,Z2076⟩,⟨Z2888,(R Z7216 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z350 u72 72),Z4500,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨(R u45 Z2301 45),(R Z5857 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3234,Z7434,Z3234,Z3234⟩⟩,⟨⟨Z905,Z5199,Z905,Z905⟩,⟨Z1584,(R Z5579 u126 126),Z1584,Z1584⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z7626,Z3498,Z3498⟩⟩,⟨⟨Z1034,Z5270,Z1034,Z1034⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨Z2772,Z6843,Z2772,Z2772⟩,⟨Z3722,(R Z7815 u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1209 8),(R Z5394 u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5775,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R Z7236 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z469,Z4569,Z469,Z469⟩,⟨(R Z1409 u95 95),Z5477,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2335 45),Z5978,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3270,Z7468,Z3270,Z3270⟩⟩,⟨⟨Z962,Z5216,Z962,Z962⟩,⟨(R u16 Z1642 16),(R Z5604 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2605 113),Z6494,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3557,Z7649,Z3557,Z3557⟩⟩,⟨⟨Z1093,Z5287,Z1093,Z1093⟩,⟨Z1943,Z5694,Z1943,Z1943⟩,⟨Z2819,(R Z7052 u74 74),Z2819,Z2819⟩,Z3794⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4360 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1236,Z5419,Z1236,Z1236⟩,⟨(R u43 Z2223 43),(R Z5794 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R Z7281 u74 74),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4628,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1437 u12 12),(R Z5497 u126 126),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2486 u80 80),Z6296,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3299,Z7511,Z3299,Z3299⟩⟩,⟨⟨Z996,(R Z5236 u90 90),Z996,Z996⟩,⟨Z1768,(R Z5624 u90 90),Z1768,Z1768⟩,⟨Z2667,Z6700,Z2667,Z2667⟩,⟨Z3609,Z7687,Z3609,Z3609⟩⟩,⟨⟨(R u70 Z1131 70),Z5303,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1996,Z5712,Z1996,Z1996⟩,⟨Z2842,Z7115,Z2842,Z2842⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1159,(R Z5337 u124 124),Z1159,Z1159⟩,⟨(R u8 Z2058 8),Z5746,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2875,(R Z7190 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z309 8),(R Z4448 u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1302 u90 90),(R (R Z5441 u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2245 43),(R (R Z5835 u124 124) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3151 109),(R Z7415 u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4704 u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),Z5543,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨(R u113 Z2520 113),Z6350,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,Z7592,Z3460,Z3460⟩⟩,⟨⟨Z1022,(R Z5256 u126 126),Z1022,Z1022⟩,⟨Z1849,(R Z5649 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3677,Z7760,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1190,Z5372,Z1190,Z1190⟩,⟨Z2081,Z5763,Z2081,Z2081⟩,⟨Z2893,(R Z7222 u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z359 8),Z4520,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1361,Z5463,Z1361,Z1361⟩,⟨(R u45 Z2309 45),(R Z5861 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3239,Z7442,Z3239,Z3239⟩⟩,⟨⟨Z922,Z5204,Z922,Z922⟩,⟨Z1588,(R (R Z5584 u124 124) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3506,Z7632,Z3506,Z3506⟩⟩,⟨⟨Z1040,(R Z5274 u124 124),Z1040,Z1040⟩,⟨Z1882,(R Z5669 u124 124),Z1882,Z1882⟩,⟨(R Z2785 u126 126),Z6863,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3758,Z7825,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),(R Z5405 u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2175,Z5779,Z2175,Z2175⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7242 u74 74),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4580 u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1414,Z5481,Z1414,Z1414⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6122,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3274,Z7477,Z3274,Z3274⟩⟩,⟨⟨Z983,(R Z5220 u126 126),Z983,Z983⟩,⟨(R u94 Z1666 94),(R Z5610 u90 90),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2626,Z6532,Z2626,Z2626⟩,⟨Z3574,(R Z7662 u95 95),Z3574,Z3574⟩⟩,⟨⟨Z1099,Z5291,Z1099,Z1099⟩,⟨(R Z1965 u6 6),(R Z5699 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2823,Z7081,Z2823,Z2823⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4392,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1249,Z5424,Z1249,Z1249⟩,⟨(R u107 Z2227 107),Z5806,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3070,(R Z7285 u74 74),Z3070,Z3070⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R Z4640 u124 124),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R u76 Z1447 76),(R Z5501 u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2500 49),Z6304,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7530,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1000,(R Z5240 u90 90),Z1000,Z1000⟩,⟨Z1775,(R (R Z5629 u90 90) u124 124),Z1775,Z1775⟩,⟨Z2677,Z6742,Z2677,Z2677⟩,⟨Z3616,Z7695,Z3616,Z3616⟩⟩,⟨⟨(R u94 Z1136 94),(R Z5307 u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2021,Z5716,Z2021,Z2021⟩,⟨Z2850,Z7133,Z2850,Z2850⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1163,(R Z5341 u90 90),Z1163,Z1163⟩,⟨(R u8 Z2062 8),(R (R Z5750 u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2879,(R Z7195 u74 74),Z2879,Z2879⟩⟩,⟨⟨Z342,(R (R Z4460 u90 90) u124 124),Z342,Z342⟩,⟨Z1309,Z5445,Z1309,Z1309⟩,⟨(R u107 Z2269 107),Z5842,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3180 u30 30),Z7424,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4716 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,Z5547,Z1576,Z1576⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7608 u95 95),Z3465,Z3465⟩⟩,⟨⟨Z1026,Z5262,Z1026,Z1026⟩,⟨Z1858,Z5653,Z1858,Z1858⟩,⟨Z2748,(R Z6821 u95 95),Z2748,Z2748⟩,⟨Z3684,Z7765,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4234,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u95 95),Z5376,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2092,Z5767,Z2092,Z2092⟩,⟨(R u113 Z2928 113),(R Z7227 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4536,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1385,Z5467,Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z5865,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3262 u95 95),Z7447,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z932,Z5208,Z932,Z932⟩,⟨Z1592,(R Z5593 u90 90),Z1592,Z1592⟩,⟨(R u113 Z2557 113),Z6468,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3522,Z7639,Z3522,Z3522⟩⟩,⟨⟨Z1063,Z5278,Z1063,Z1063⟩,⟨Z1888,Z5675,Z1888,Z1888⟩,⟨Z2796,Z6871,Z2796,Z2796⟩,⟨Z3762,Z7844,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4302 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1220 8),Z5411,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2202 u110 110),(R Z5783 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R (R Z7249 u74 74) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4596,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1420,(R Z5485 u124 124),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6186 u74 74),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3278,Z7485,Z3278,Z3278⟩⟩,⟨⟨Z988,Z5224,Z988,Z988⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5614 u90 90) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2647,Z6562,Z2647,Z2647⟩,⟨Z3582,Z7668,Z3582,Z3582⟩⟩,⟨⟨(R u94 Z1123 94),(R Z5295 u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u70 Z1973 70),(R Z5703 u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2831,Z7095,Z2831,Z2831⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4404,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5428 u124 124),Z1254,Z1254⟩,⟨(R u107 Z2232 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3076,(R Z7292 u74 74),Z3076,Z3076⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z4660,(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1477,Z5505,Z1477,Z1477⟩,⟨(R u113 Z2508 113),Z6312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z7566,Z3317,Z3317⟩⟩,⟨⟨Z1004,(R (R Z5244 u90 90) u124 124),Z1004,Z1004⟩,⟨Z1781,(R (R Z5636 u90 90) u126 126),Z1781,Z1781⟩,⟨Z2681,(R Z6763 u74 74),Z2681,Z2681⟩,⟨Z3633,Z7723,Z3633,Z3633⟩⟩,⟨⟨(R u70 Z1140 70),(R Z5311 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2029,Z5724,Z2029,Z2029⟩,⟨Z2859,(R Z7150 u95 95),Z2859,Z2859⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4202 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z5350 u90 90) u126 126),Z1175,Z1175⟩,⟨Z2066,Z5754,Z2066,Z2066⟩,⟨Z2883,(R Z7201 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z346,Z4480,Z346,Z346⟩,⟨Z1316,(R Z5452 u126 126),Z1316,Z1316⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5851 u124 124),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,Z5567,Z1580,Z1580⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,Z7613,Z3491,Z3491⟩⟩,⟨⟨Z1030,(R Z5266 u126 126),Z1030,Z1030⟩,⟨Z1866,(R Z5660 u124 124),Z1866,Z1866⟩,⟨Z2754,Z6827,Z2754,Z2754⟩,⟨Z3713,(R Z7810 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4244 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z5380 u126 126),Z1203,Z1203⟩,⟨(R Z2100 u72 72),(R Z5771 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2946,(R Z7232 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z406,Z4556,Z406,Z406⟩,⟨Z1394,(R Z5471 u126 126),Z1394,Z1394⟩,⟨(R u45 Z2330 45),(R (R Z5869 u124 124) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3266,Z7452,Z3266,Z3266⟩⟩,⟨⟨Z957,Z5212,Z957,Z957⟩,⟨Z1630,(R Z5598 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2576 49),Z6482,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R Z7644 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z1070,(R Z5282 u124 124),Z1070,Z1070⟩,⟨(R u109 Z1918 109),Z5688,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2815,Z6880,Z2815,Z2815⟩,⟨Z3769,Z7851,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4344,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1229,(R (R Z5415 u124 124) u126 126),Z1229,Z1229⟩,⟨(R u43 Z2212 43),(R Z5787 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),(R Z7256 u74 74),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4616 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1428,(R Z5491 u124 124),Z1428,Z1428⟩,⟨Z2456,(R Z6220 u74 74),Z2456,Z2456⟩,⟨Z3282,Z7501,Z3282,Z3282⟩⟩,⟨⟨Z992,Z5230,Z992,Z992⟩,⟨Z1742,(R Z5620 u90 90),Z1742,Z1742⟩,⟨Z2652,Z6682,Z2652,Z2652⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩,⟨⟨(R u70 Z1127 70),Z5299,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1982 70),(R Z5707 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2837,(R Z7110 u95 95),Z2837,Z2837⟩,Z3828⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4412 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1276,(R Z5432 u90 90),Z1276,Z1276⟩,⟨(R u107 Z2237 107),Z5819,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3108 45),Z7401,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z732 16),Z4680,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1497 94),(R Z5511 u90 90),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2512 113),Z6332,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,Z7574,Z3324,Z3324⟩⟩,⟨⟨Z1008,Z5248,Z1008,Z1008⟩,⟨(R u43 Z1801 43),(R (R Z5641 u90 90) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2708 113),Z6788,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3652,Z7729,Z3652,Z3652⟩⟩,⟨⟨Z1150,Z5316,Z1150,Z1150⟩,⟨Z2048,(R Z5735 u124 124),Z2048,Z2048⟩,⟨Z2867,Z7165,Z2867,Z2867⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,Z5328,Z1155,Z1155⟩,⟨Z2055,Z5743,Z2055,Z2055⟩,⟨Z2872,Z7172,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z305 8),(R Z4428 u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1296,(R Z5438 u90 90),Z1296,Z1296⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R u109 Z3145 109),Z7411,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z4698 u124 124),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z5532,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨(R u113 Z2517 113),Z6344,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3413,Z7584,Z3413,Z3413⟩⟩,⟨⟨Z1019,Z5253,Z1019,Z1019⟩,⟨Z1833,(R Z5646 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6800,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3671,(R Z7747 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,Z5362,Z1184,Z1184⟩,⟨Z2077,(R Z5759 u126 126),Z2077,Z2077⟩,⟨Z2889,(R Z7217 u74 74),Z2889,Z2889⟩⟩,⟨⟨(R Z351 u72 72),(R Z4502 u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1327,Z5460,Z1327,Z1327⟩,⟨(R u45 Z2306 45),(R Z5858 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,(R Z7436 u95 95),Z3235,Z3235⟩⟩,⟨⟨Z906,Z5200,Z906,Z906⟩,⟨Z1585,Z5580,Z1585,Z1585⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7628,Z3500,Z3500⟩⟩,⟨⟨Z1035,Z5271,Z1035,Z1035⟩,⟨Z1877,Z5666,Z1877,Z1877⟩,⟨(R Z2781 u126 126),Z6847,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3733,(R Z7817 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4262 u90 90),Z88,Z88⟩,⟨(R u8 Z1211 8),(R Z5395 u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2972,(R Z7237 u74 74),Z2972,Z2972⟩⟩,⟨⟨Z479,Z4570,Z479,Z479⟩,⟨(R Z1411 u95 95),(R Z5478 u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3271,Z7469,Z3271,Z3271⟩⟩,⟨⟨Z967,Z5217,Z967,Z967⟩,⟨(R Z1647 u30 30),(R (R Z5605 u90 90) u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,Z7650,Z3559,Z3559⟩⟩,⟨⟨Z1094,Z5288,Z1094,Z1094⟩,⟨Z1949,(R Z5696 u126 126),Z1949,Z1949⟩,⟨Z2820,Z7070,Z2820,Z2820⟩,Z3797⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4370 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1240,Z5420,Z1240,Z1240⟩,⟨(R u43 Z2224 43),Z5798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R Z7282 u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z599 76),Z4630,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1439 u12 12),Z5498,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2495 49),Z6298,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3300,(R Z7514 u95 95),Z3300,Z3300⟩⟩,⟨⟨Z997,(R Z5237 u90 90),Z997,Z997⟩,⟨Z1769,(R Z5626 u90 90),Z1769,Z1769⟩,⟨Z2673,Z6710,Z2673,Z2673⟩,⟨Z3613,(R Z7689 u95 95),Z3613,Z3613⟩⟩,⟨⟨(R u94 Z1132 94),(R Z5304 u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2017,Z5713,Z2017,Z2017⟩,⟨Z2844,Z7116,Z2844,Z2844⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1160,(R Z5338 u126 126),Z1160,Z1160⟩,⟨(R u8 Z2059 8),(R Z5747 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2876,(R Z7191 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z310 8),(R Z4450 u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1304 u90 90),(R Z5442 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2247 43),(R Z5836 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u126 126),Z7421,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z5544,Z1573,Z1573⟩,⟨(R u113 Z2521 113),Z6364,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z7593,Z3462,Z3462⟩⟩,⟨⟨Z1023,Z5257,Z1023,Z1023⟩,⟨Z1850,(R (R (R Z5650 u90 90) u124 124) u126 126),Z1850,Z1850⟩,⟨Z2734,Z6816,Z2734,Z2734⟩,⟨Z3680,Z7761,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z5373,Z1193,Z1193⟩,⟨Z2083,Z5764,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R Z7223 u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4524,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1365,Z5464,Z1365,Z1365⟩,⟨(R u45 Z2310 45),(R Z5862 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3258,Z7443,Z3258,Z3258⟩⟩,⟨⟨Z925,(R Z5205 u124 124),Z925,Z925⟩,⟨Z1589,(R Z5585 u124 124),Z1589,Z1589⟩,⟨(R u113 Z2554 113),Z6446,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3517,Z7633,Z3517,Z3517⟩⟩,⟨⟨Z1041,(R Z5275 u126 126),Z1041,Z1041⟩,⟨Z1884,(R Z5670 u126 126),Z1884,Z1884⟩,⟨(R Z2786 u126 126),Z6866,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3759,Z7828,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),Z5408,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2176,(R Z5780 u124 124),Z2176,Z2176⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7244 u74 74),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4584 u126 126),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1415,Z5482,Z1415,Z1415⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6174 u74 74),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3275,Z7478,Z3275,Z3275⟩⟩,⟨⟨Z984,Z5221,Z984,Z984⟩,⟨Z1669,(R Z5611 u90 90),Z1669,Z1669⟩,⟨Z2628,Z6552,Z2628,Z2628⟩,⟨Z3578,(R Z7663 u95 95),Z3578,Z3578⟩⟩,⟨⟨Z1102,Z5292,Z1102,Z1102⟩,⟨(R Z1966 u6 6),(R Z5700 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2827,(R Z7087 u95 95),Z2827,Z2827⟩,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4396,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1251 u72 72),Z5425,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u107 Z2228 107),Z5807,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3073,(R Z7287 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R Z4644 u126 126),(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u76 Z1456 76),Z5502,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2505 49),Z6306,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7544 u95 95),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1001,(R Z5241 u90 90),Z1001,Z1001⟩,⟨Z1778,(R (R Z5630 u90 90) u126 126),Z1778,Z1778⟩,⟨(R Z2678 u124 124),Z6746,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3619,Z7696,Z3619,Z3619⟩⟩,⟨⟨(R u70 Z1137 70),(R Z5308 u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,Z5718,Z2025,Z2025⟩,⟨Z2852,Z7135,Z2852,Z2852⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R Z5342 u90 90),Z1165,Z1165⟩,⟨Z2063,(R Z5751 u124 124),Z2063,Z2063⟩,⟨Z2880,(R Z7196 u74 74),Z2880,Z2880⟩⟩,⟨⟨Z343,(R (R Z4462 u90 90) u126 126),Z343,Z343⟩,⟨Z1310,Z5447,Z1310,Z1310⟩,⟨(R u107 Z2270 107),Z5843,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3181 u30 30),(R Z7426 u95 95),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4720,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,(R Z5548 u124 124),Z1577,Z1577⟩,⟨(R u49 Z2525 49),Z6410,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R Z7610 u95 95),Z3467,Z3467⟩⟩,⟨⟨Z1027,Z5263,Z1027,Z1027⟩,⟨Z1859,Z5657,Z1859,Z1859⟩,⟨Z2749,Z6823,Z2749,Z2749⟩,⟨Z3708,Z7768,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u95 95),Z5377,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R Z2097 u72 72),Z5768,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2934 113),(R Z7228 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4540,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨(R u109 Z2323 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3263 u95 95),Z7448,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5209 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1593,(R Z5594 u90 90),Z1593,Z1593⟩,⟨(R u113 Z2558 113),Z6474,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3525,Z7640,Z3525,Z3525⟩⟩,⟨⟨Z1064,Z5279,Z1064,Z1064⟩,⟨Z1889,Z5676,Z1889,Z1889⟩,⟨Z2797,Z6872,Z2797,Z2797⟩,⟨Z3763,Z7845,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4306 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1221 8),(R Z5412 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5784 u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u43 Z3002 43),(R Z7251 u74 74),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4604,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1422,(R Z5486 u126 126),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6188 u74 74),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3279,Z7488,Z3279,Z3279⟩⟩,⟨⟨Z989,Z5225,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5615 u90 90) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,Z6564,Z2648,Z2648⟩,⟨Z3585,Z7671,Z3585,Z3585⟩⟩,⟨⟨(R u70 Z1124 70),(R Z5296 u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1975,Z5704,Z1975,Z1975⟩,⟨Z2833,Z7096,Z2833,Z2833⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4406,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,(R Z5429 u126 126),Z1255,Z1255⟩,⟨(R u107 Z2233 107),(R Z5815 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3077,Z7398,Z3077,Z3077⟩⟩,⟨⟨(R u45 Z634 45),(R Z4664 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R (R Z5506 u124 124) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2509 113),Z6324,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z7567,Z3318,Z3318⟩⟩,⟨⟨Z1005,(R (R Z5245 u90 90) u126 126),Z1005,Z1005⟩,⟨Z1782,(R Z5638 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2682 49),Z6779,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3637,Z7724,Z3637,Z3637⟩⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R Z5312 u126 126),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2032,Z5728,Z2032,Z2032⟩,⟨Z2864,(R Z7151 u95 95),Z2864,Z2864⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4204 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R Z5351 u90 90),Z1177,Z1177⟩,⟨(R u8 Z2067 8),Z5755,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2884,(R Z7204 u74 74),Z2884,Z2884⟩⟩,⟨⟨(R Z347 u72 72),Z4488,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1317,Z5455,Z1317,Z1317⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5852 u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3220,Z7430,Z3220,Z3220⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨Z1581,(R Z5569 u124 124),Z1581,Z1581⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,Z7617,Z3493,Z3493⟩⟩,⟨⟨Z1031,Z5267,Z1031,Z1031⟩,⟨Z1867,Z5662,Z1867,Z1867⟩,⟨Z2756,Z6828,Z2756,Z2756⟩,⟨Z3716,(R Z7811 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4246 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1204 8),Z5385,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2101 u72 72),(R Z5772 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2958,(R Z7233 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),Z4560,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z5473,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z5870 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,(R Z7464 u95 95),Z3267,Z3267⟩⟩,⟨⟨Z958,Z5213,Z958,Z958⟩,⟨(R u16 Z1633 16),(R Z5599 u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z7645,Z3546,Z3546⟩⟩,⟨⟨Z1089,(R Z5283 u126 126),Z1089,Z1089⟩,⟨(R u109 Z1924 109),Z5689,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2816,Z6883,Z2816,Z2816⟩,⟨Z3773,Z7852,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4350,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1231,(R Z5416 u124 124),Z1231,Z1231⟩,⟨(R u43 Z2213 43),(R Z5788 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R (R Z7267 u74 74) u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4620,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5494,Z1431,Z1431⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6228 u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3283,Z7502,Z3283,Z3283⟩⟩,⟨⟨Z993,Z5231,Z993,Z993⟩,⟨Z1754,(R Z5621 u90 90),Z1754,Z1754⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3593,Z7683,Z3593,Z3593⟩⟩,⟨⟨Z1128,(R Z5300 u124 124),Z1128,Z1128⟩,⟨(R u70 Z1985 70),Z5708,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2838,Z7111,Z2838,Z2838⟩,Z3829⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4416 u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1278,(R Z5433 u90 90),Z1278,Z1278⟩,⟨(R u107 Z2238 107),Z5823,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3111 45),Z7406,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z750,(R Z4684 u124 124),Z750,Z750⟩,⟨(R u94 Z1499 94),(R Z5516 u90 90),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u113 Z2513 113),Z6334,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,Z7576,Z3325,Z3325⟩⟩,⟨⟨Z1009,Z5249,Z1009,Z1009⟩,⟨(R u107 Z1815 107),(R Z5642 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),Z6791,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3653,Z7732,Z3653,Z3653⟩⟩,⟨⟨Z1151,Z5317,Z1151,Z1151⟩,⟨Z2049,(R Z5736 u126 126),Z2049,Z2049⟩,⟨Z2868,Z7167,Z2868,Z2868⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,Z5329,Z1156,Z1156⟩,⟨(R u8 Z2056 8),(R Z5744 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2873,(R Z7188 u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z307 8),(R Z4430 u90 90),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1299,(R Z5439 u90 90),Z1299,Z1299⟩,⟨(R u43 Z2243 43),(R Z5830 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),Z7412,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4700 u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),Z5537,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨(R u113 Z2518 113),Z6346,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩,⟨⟨Z1020,Z5254,Z1020,Z1020⟩,⟨Z1837,(R (R Z5647 u90 90) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3672,Z7757,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,Z5363,Z1186,Z1186⟩,⟨Z2078,Z5760,Z2078,Z2078⟩,⟨Z2890,(R Z7220 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z352,(R Z4506 u126 126),Z352,Z352⟩,⟨(R Z1329 u30 30),(R Z5461 u124 124),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2307 45),Z5859,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3236,Z7438,Z3236,Z3236⟩⟩,⟨⟨Z907,Z5202,Z907,Z907⟩,⟨Z1586,(R Z5581 u124 124),Z1586,Z1586⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,Z7629,Z3501,Z3501⟩⟩,⟨⟨Z1037,Z5272,Z1037,Z1037⟩,⟨Z1879,Z5667,Z1879,Z1879⟩,⟨(R Z2782 u126 126),(R Z6857 u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3735,Z7821,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4266,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1213 8),(R Z5400 u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5777 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7238 u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4572,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1412 u95 95),(R Z5479 u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6008,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3272,Z7472,Z3272,Z3272⟩⟩,⟨⟨Z968,Z5218,Z968,Z968⟩,⟨(R u94 Z1662 94),(R Z5608 u90 90),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u113 Z2614 113),Z6526,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,Z7651,Z3566,Z3566⟩⟩,⟨⟨Z1095,(R Z5289 u124 124),Z1095,Z1095⟩,⟨Z1955,Z5697,Z1955,Z1955⟩,⟨Z2821,Z7076,Z2821,Z2821⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4378,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1245,Z5422,Z1245,Z1245⟩,⟨(R u43 Z2225 43),Z5802,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3065,(R Z7283 u74 74),Z3065,Z3065⟩⟩,⟨⟨(R u76 Z611 76),Z4632,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1444,Z5499,Z1444,Z1444⟩,⟨(R u49 Z2496 49),Z6300,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3310,Z7520,Z3310,Z3310⟩⟩,⟨⟨Z998,(R Z5238 u90 90),Z998,Z998⟩,⟨Z1771,(R Z5627 u90 90),Z1771,Z1771⟩,⟨(R Z2675 u124 124),Z6712,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3614,Z7691,Z3614,Z3614⟩⟩,⟨⟨(R u70 Z1133 70),(R Z5305 u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2018,(R Z5714 u124 124),Z2018,Z2018⟩,⟨Z2847,Z7127,Z2847,Z2847⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨Z2060,(R Z5748 u126 126),Z2060,Z2060⟩,⟨Z2877,(R Z7192 u74 74),Z2877,Z2877⟩⟩,⟨⟨Z340,(R Z4452 u90 90),Z340,Z340⟩,⟨(R Z1305 u90 90),Z5443,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2248 43),(R Z5840 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3169,Z7422,Z3169,Z3169⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5545,Z1574,Z1574⟩,⟨Z2522,Z6384,Z2522,Z2522⟩,⟨Z3463,Z7595,Z3463,Z3463⟩⟩,⟨⟨Z1024,Z5258,Z1024,Z1024⟩,⟨Z1853,(R (R Z5651 u90 90) u124 124),Z1853,Z1853⟩,⟨Z2743,Z6817,Z2743,Z2743⟩,⟨Z3682,Z7763,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u95 95),Z5374,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2086,(R Z5765 u124 124),Z2086,Z2086⟩,⟨(R u113 Z2921 113),(R Z7225 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4528,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1371,Z5465,Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R Z5863 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3260 u95 95),(R Z7445 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5206 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R Z5586 u126 126),Z1590,Z1590⟩,⟨(R u113 Z2555 113),Z6448,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3519,(R Z7635 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z1042,Z5276,Z1042,Z1042⟩,⟨Z1886,Z5671,Z1886,Z1886⟩,⟨Z2787,Z6869,Z2787,Z2787⟩,⟨Z3760,Z7832,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4294,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),(R Z5409 u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2177,(R Z5781 u126 126),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7246 u74 74),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1417,Z5483,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6176 u74 74),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3276,Z7482,Z3276,Z3276⟩⟩,⟨⟨Z985,(R Z5222 u90 90),Z985,Z985⟩,⟨(R (R Z1676 u80 80) u95 95),(R Z5612 u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2645,Z6554,Z2645,Z2645⟩,⟨Z3579,(R Z7665 u95 95),Z3579,Z3579⟩⟩,⟨⟨Z1108,Z5293,Z1108,Z1108⟩,⟨(R Z1967 u6 6),Z5701,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2828,Z7093,Z2828,Z2828⟩,Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4400,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1252 u72 72),Z5426,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u107 Z2229 107),(R Z5809 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3074,(R Z7288 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4648,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5503 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2506 113),Z6308,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3314 u126 126),(R Z7545 u95 95),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1002,(R Z5242 u90 90),Z1002,Z1002⟩,⟨Z1779,(R Z5632 u90 90),Z1779,Z1779⟩,⟨(R Z2679 u124 124),(R Z6751 u74 74),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3620,(R Z7710 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z5309,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2026,Z5719,Z2026,Z2026⟩,⟨Z2853,(R Z7147 u95 95),Z2853,Z2853⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1166,(R Z5346 u90 90),Z1166,Z1166⟩,⟨(R u8 Z2064 8),(R Z5752 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2881,(R Z7198 u74 74),Z2881,Z2881⟩⟩,⟨⟨Z344,(R (R Z4464 u90 90) u126 126),Z344,Z344⟩,⟨Z1311,Z5449,Z1311,Z1311⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5848 u126 126),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3182 u30 30),Z7427,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4724 u124 124) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R Z5549 u126 126),Z1578,Z1578⟩,⟨(R u49 Z2526 49),(R Z6418 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7611 u95 95),Z3488,Z3488⟩⟩,⟨⟨Z1028,Z5264,Z1028,Z1028⟩,⟨Z1862,Z5658,Z1862,Z1862⟩,⟨Z2750,Z6824,Z2750,Z2750⟩,⟨Z3710,(R Z7806 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,Z5378,Z1201,Z1201⟩,⟨(R Z2098 u72 72),Z5769,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2937 113),(R (R Z7230 u74 74) u95 95),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4544 u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1389,Z5469,Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R Z5867 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3264,Z7449,Z3264,Z3264⟩⟩,⟨⟨(R Z934 u90 90),Z5210,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1598,(R (R Z5595 u90 90) u124 124),Z1598,Z1598⟩,⟨Z2574,Z6478,Z2574,Z2574⟩,⟨Z3528,Z7641,Z3528,Z3528⟩⟩,⟨⟨Z1065,Z5280,Z1065,Z1065⟩,⟨Z1890,Z5679,Z1890,Z1890⟩,⟨Z2807,Z6873,Z2807,Z2807⟩,⟨Z3765,Z7846,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4336,Z139,Z139⟩,⟨Z1223,(R Z5413 u126 126),Z1223,Z1223⟩,⟨(R (R Z2204 u74 74) u110 110),Z5785,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u43 Z3005 43),(R Z7253 u74 74),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4608,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1424,Z5487,Z1424,Z1424⟩,⟨Z2435,(R Z6196 u74 74),Z2435,Z2435⟩,⟨Z3280,Z7490,Z3280,Z3280⟩⟩,⟨⟨Z990,Z5226,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5616 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2650,Z6568,Z2650,Z2650⟩,⟨Z3586,Z7676,Z3586,Z3586⟩⟩,⟨⟨Z1125,Z5297,Z1125,Z1125⟩,⟨(R u70 Z1976 70),(R (R Z5705 u124 124) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2834,Z7105,Z2834,Z2834⟩,Z3826⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4407,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1258,Z5430,Z1258,Z1258⟩,⟨(R u107 Z2234 107),(R Z5816 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3078,Z7399,Z3078,Z3078⟩⟩,⟨⟨(R u45 Z638 45),(R Z4668 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1490 u30 30),(R Z5507 u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2510 113),Z6326,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7568,Z3320,Z3320⟩⟩,⟨⟨Z1006,(R Z5246 u90 90),Z1006,Z1006⟩,⟨Z1784,(R Z5639 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z6781,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3639,Z7727,Z3639,Z3639⟩⟩,⟨⟨Z1148,(R Z5314 u90 90),Z1148,Z1148⟩,⟨Z2034,(R Z5730 u126 126),Z2034,Z2034⟩,⟨Z2865,Z7161,Z2865,Z2865⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1178,Z5352,Z1178,Z1178⟩,⟨(R u8 Z2068 8),Z5756,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2885,(R Z7213 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R Z348 u72 72),Z4494,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1321,Z5456,Z1321,Z1321⟩,⟨(R u45 Z2299 45),(R Z5854 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3229,Z7432,Z3229,Z3229⟩⟩,⟨⟨Z894,(R Z5195 u90 90),Z894,Z894⟩,⟨Z1582,Z5577,Z1582,Z1582⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z7621,Z3495,Z3495⟩⟩,⟨⟨Z1032,Z5268,Z1032,Z1032⟩,⟨Z1869,Z5663,Z1869,Z1869⟩,⟨Z2757,Z6833,Z2757,Z2757⟩,⟨Z3718,(R Z7813 u95 95),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4248 u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1206,(R Z5387 u124 124),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2959,(R Z7234 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),Z4564,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1407 u95 95),Z5474,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2332 45),(R Z5871 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3268,(R Z7466 u95 95),Z3268,Z3268⟩⟩,⟨⟨Z959,Z5214,Z959,Z959⟩,⟨Z1634,(R Z5600 u90 90),Z1634,Z1634⟩,⟨(R u49 Z2588 49),Z6488,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3553,Z7647,Z3553,Z3553⟩⟩,⟨⟨Z1090,Z5284,Z1090,Z1090⟩,⟨(R u109 Z1930 109),(R Z5690 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2817,(R Z7040 u74 74),Z2817,Z2817⟩,Z3774⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4352,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1232,(R Z5417 u126 126),Z1232,Z1232⟩,⟨(R u43 Z2214 43),Z5789,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R (R Z7270 u74 74) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4624,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1434 u12 12),Z5495,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6230 u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3284,Z7507,Z3284,Z3284⟩⟩,⟨⟨Z994,(R Z5232 u124 124),Z994,Z994⟩,⟨Z1755,(R (R Z5622 u90 90) u124 124),Z1755,Z1755⟩,⟨Z2661,Z6696,Z2661,Z2661⟩,⟨Z3596,Z7684,Z3596,Z3596⟩⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R Z5301 u126 126),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨(R u70 Z1988 70),Z5709,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2840,Z7113,Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z4420,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1279,(R Z5434 u90 90),Z1279,Z1279⟩,⟨(R u107 Z2239 107),Z5824,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),Z7407,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z4688 u126 126),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R u94 Z1501 94),Z5521,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2514 113),Z6336,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z7577,Z3326,Z3326⟩⟩,⟨⟨Z1016,Z5250,Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R Z5643 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),Z6792,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3654,(R Z7743 u95 95),Z3654,Z3654⟩⟩,⟨⟨Z1152,Z5322,Z1152,Z1152⟩,⟨Z2050,Z5739,Z2050,Z2050⟩,⟨Z2869,Z7168,Z2869,Z2869⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1157,Z5335,Z1157,Z1157⟩,⟨Z2057,(R Z5745 u126 126),Z2057,Z2057⟩,⟨Z2874,(R Z7189 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z308 8),(R Z4444 u90 90),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1301 u90 90),(R (R Z5440 u90 90) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2244 43),(R Z5833 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),Z7413,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4702 u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u94 (R u78 Z1559 78) 94),Z5542,(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨(R u113 Z2519 113),Z6348,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3418,Z7590,Z3418,Z3418⟩⟩,⟨⟨Z1021,(R Z5255 u124 124),Z1021,Z1021⟩,⟨Z1841,(R (R Z5648 u90 90) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2725 113),Z6811,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3675,Z7759,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,Z5368,Z1187,Z1187⟩,⟨Z2080,Z5762,Z2080,Z2080⟩,⟨Z2892,(R Z7221 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4516,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1360,(R Z5462 u126 126),Z1360,Z1360⟩,⟨(R u45 Z2308 45),(R (R Z5860 u124 124) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3238,Z7440,Z3238,Z3238⟩⟩,⟨⟨Z908,Z5203,Z908,Z908⟩,⟨Z1587,(R Z5582 u126 126),Z1587,Z1587⟩,⟨(R u113 Z2552 113),Z6442,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,Z7630,Z3503,Z3503⟩⟩,⟨⟨Z1038,Z5273,Z1038,Z1038⟩,⟨Z1880,Z5668,Z1880,Z1880⟩,⟨(R Z2784 u126 126),(R Z6862 u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4270,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1214,Z5404,Z1214,Z1214⟩,⟨Z2155,Z5778,Z2155,Z2155⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7240 u74 74) u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4576,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5480,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6118,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3273,Z7473,Z3273,Z3273⟩⟩,⟨⟨Z982,(R Z5219 u124 124),Z982,Z982⟩,⟨(R u94 Z1664 94),(R Z5609 u90 90),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u113 Z2617 113),Z6530,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z7660 u95 95),Z3572,Z3572⟩⟩,⟨⟨Z1096,(R Z5290 u126 126),Z1096,Z1096⟩,⟨Z1964,Z5698,Z1964,Z1964⟩,⟨Z2822,Z7080,Z2822,Z2822⟩,Z3810⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4388,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1248 u72 72),Z5423,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u107 Z2226 107),(R Z5805 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3067,(R Z7284 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z4636,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R u76 Z1445 76),(R Z5500 u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2499 49),Z6302,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7526,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z999,(R Z5239 u90 90),Z999,Z999⟩,⟨Z1772,(R Z5628 u90 90),Z1772,Z1772⟩,⟨(R Z2676 u124 124),Z6733,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3615,Z7693,Z3615,Z3615⟩⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z5306,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2020,(R Z5715 u126 126),Z2020,Z2020⟩,⟨Z2849,(R Z7129 u95 95),Z2849,Z2849⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1162,(R Z5340 u90 90),Z1162,Z1162⟩,⟨Z2061,Z5749,Z2061,Z2061⟩,⟨Z2878,(R (R Z7194 u74 74) u95 95),Z2878,Z2878⟩⟩,⟨⟨Z341,(R (R Z4458 u90 90) u124 124),Z341,Z341⟩,⟨Z1306,Z5444,Z1306,Z1306⟩,⟨(R u43 Z2250 43),(R Z5841 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3179,Z7423,Z3179,Z3179⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,Z5546,Z1575,Z1575⟩,⟨(R u49 Z2523 49),Z6402,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z7596,Z3464,Z3464⟩⟩,⟨⟨Z1025,Z5260,Z1025,Z1025⟩,⟨Z1856,(R (R Z5652 u90 90) u126 126),Z1856,Z1856⟩,⟨Z2744,Z6819,Z2744,Z2744⟩,⟨Z3683,Z7764,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4233,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u95 95),Z5375,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2089,(R Z5766 u126 126),Z2089,Z2089⟩,⟨(R u113 Z2924 113),(R Z7226 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4534,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1383,Z5466,Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R Z5864 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u95 95),Z7446,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z931 u90 90),Z5207,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(R Z5588 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z6466,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3521,Z7638,Z3521,Z3521⟩⟩,⟨⟨Z1044,Z5277,Z1044,Z1044⟩,⟨Z1887,Z5674,Z1887,Z1887⟩,⟨Z2795,Z6870,Z2795,Z2795⟩,⟨Z3761,Z7842,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4300,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,(R Z5410 u126 126),Z1219,Z1219⟩,⟨Z2178,Z5782,Z2178,Z2178⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7247 u74 74),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4592,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,Z5484,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6182 u74 74),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3277,Z7484,Z3277,Z3277⟩⟩,⟨⟨Z986,Z5223,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5613 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,Z6556,Z2646,Z2646⟩,⟨Z3581,(R Z7666 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R (R Z1121 u6 6) u30 30),Z5294,(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R Z1969 u6 6),(R Z5702 u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2830,Z7094,Z2830,Z2830⟩,Z3820⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4402,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1253 u72 72),Z5427,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2230 107),(R Z5812 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3075,(R Z7289 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4652,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1466,(R Z5504 u126 126),Z1466,Z1466⟩,⟨(R u113 Z2507 113),Z6310,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7563,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z1003,(R Z5243 u90 90),Z1003,Z1003⟩,⟨Z1780,(R Z5634 u90 90),Z1780,Z1780⟩,⟨(R Z2680 u124 124),(R Z6758 u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3632,Z7721,Z3632,Z3632⟩⟩,⟨⟨(R u94 Z1139 94),(R (R Z5310 u124 124) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2028,(R Z5723 u126 126),Z2028,Z2028⟩,⟨Z2858,(R Z7149 u95 95),Z2858,Z2858⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1173,(R Z5347 u90 90),Z1173,Z1173⟩,⟨(R u8 Z2065 8),Z5753,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2882,(R Z7200 u74 74),Z2882,Z2882⟩⟩,⟨⟨Z345,Z4472,Z345,Z345⟩,⟨Z1315,(R Z5451 u124 124),Z1315,Z1315⟩,⟨(R u107 Z2273 107),(R (R Z5850 u124 124) u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3184 u30 30),Z7428,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,Z5558,Z1579,Z1579⟩,⟨(R u49 Z2528 49),Z6422,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩,⟨⟨Z1029,(R Z5265 u124 124),Z1029,Z1029⟩,⟨Z1863,Z5659,Z1863,Z1863⟩,⟨Z2752,Z6825,Z2752,Z2752⟩,⟨Z3712,(R Z7808 u95 95),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4240,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1202,(R Z5379 u124 124),Z1202,Z1202⟩,⟨(R Z2099 u72 72),Z5770,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2942,(R Z7231 u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4548 u126 126),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1390,(R Z5470 u124 124),Z1390,Z1390⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5868 u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3265,Z7451,Z3265,Z3265⟩⟩,⟨⟨Z941,Z5211,Z941,Z941⟩,⟨Z1625,(R (R Z5596 u90 90) u126 126),Z1625,Z1625⟩,⟨Z2575,Z6480,Z2575,Z2575⟩,⟨Z3540,Z7642,Z3540,Z3540⟩⟩,⟨⟨Z1068,Z5281,Z1068,Z1068⟩,⟨(R u45 Z1892 45),Z5683,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2809,Z6876,Z2809,Z2809⟩,⟨Z3767,Z7848,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨Z1228,Z5414,Z1228,Z1228⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5786 u124 124) u126 126),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u43 Z3007 43),(R Z7255 u74 74),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4612 u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1426,Z5488,Z1426,Z1426⟩,⟨(R u16 Z2455 16),(R Z6218 u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3281,Z7500,Z3281,Z3281⟩⟩,⟨⟨Z991,Z5229,Z991,Z991⟩,⟨Z1731,(R Z5619 u90 90),Z1731,Z1731⟩,⟨Z2651,(R Z6622 u95 95),Z2651,Z2651⟩,⟨Z3589,Z7678,Z3589,Z3589⟩⟩,⟨⟨(R u94 Z1126 94),Z5298,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u70 Z1979 70),(R Z5706 u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2836,Z7107,Z2836,Z2836⟩,Z3827⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z4408,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1275,(R Z5431 u90 90),Z1275,Z1275⟩,⟨(R u107 Z2236 107),Z5818,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,Z7400,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨(R Z1491 u30 30),(R Z5508 u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2511 113),Z6328,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,(R Z7570 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z1007,Z5247,Z1007,Z1007⟩,⟨(R u43 Z1789 43),(R (R Z5640 u90 90) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z6787,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3641,Z7728,Z3641,Z3641⟩⟩,⟨⟨Z1149,Z5315,Z1149,Z1149⟩,⟨Z2043,Z5732,Z2043,Z2043⟩,⟨Z2866,Z7164,Z2866,Z2866⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,Z5353,Z1180,Z1180⟩,⟨(R u8 Z2069 8),Z5757,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2886,(R Z7215 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R Z349 u72 72),Z4496,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1322,Z5457,Z1322,Z1322⟩,⟨(R u45 Z2300 45),(R Z5855 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3232,Z7433,Z3232,Z3232⟩⟩,⟨⟨Z904,Z5198,Z904,Z904⟩,⟨Z1583,(R Z5578 u124 124),Z1583,Z1583⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩,⟨⟨Z1033,Z5269,Z1033,Z1033⟩,⟨Z1870,Z5664,Z1870,Z1870⟩,⟨Z2763,Z6842,Z2763,Z2763⟩,⟨Z3719,(R Z7814 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4252,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u8 Z1207 8),(R Z5388 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5774,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2962,(R Z7235 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4568,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1408 u95 95),Z5476,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2334 45),(R (R Z5872 u124 124) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3269,(R Z7467 u95 95),Z3269,Z3269⟩⟩,⟨⟨Z960,Z5215,Z960,Z960⟩,⟨(R u16 Z1635 16),(R Z5603 u90 90),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2604 113),Z6490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3555,Z7648,Z3555,Z3555⟩⟩,⟨⟨Z1091,Z5286,Z1091,Z1091⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨Z2818,(R Z7041 u74 74),Z2818,Z2818⟩,Z3793⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4356,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1234,(R Z5418 u90 90),Z1234,Z1234⟩,⟨(R u43 Z2222 43),Z5792,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R (R Z7271 u74 74) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4626,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1435,(R Z5496 u124 124),Z1435,Z1435⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6232 u74 74),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3298,Z7510,Z3298,Z3298⟩⟩,⟨⟨Z995,(R Z5235 u90 90),Z995,Z995⟩,⟨Z1756,(R (R Z5623 u90 90) u126 126),Z1756,Z1756⟩,⟨Z2666,Z6698,Z2666,Z2666⟩,⟨Z3608,Z7685,Z3608,Z3608⟩⟩,⟨⟨(R u94 Z1130 94),Z5302,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R Z1990 u110 110),Z5711,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2841,Z7114,Z2841,Z2841⟩,Z3842⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),(R Z4422 u90 90),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1280,(R Z5435 u90 90),Z1280,Z1280⟩,⟨(R u107 Z2240 107),(R Z5825 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),Z7409,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z4692,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1510,Z5522,Z1510,Z1510⟩,⟨(R u113 Z2515 113),Z6338,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z7578,Z3328,Z3328⟩⟩,⟨⟨Z1017,Z5251,Z1017,Z1017⟩,⟨(R u107 Z1827 107),(R (R Z5644 u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),Z6794,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3656,(R Z7744 u95 95),Z3656,Z3656⟩⟩,⟨⟨Z1153,(R Z5324 u124 124),Z1153,Z1153⟩,⟨(R u8 Z2053 8),(R Z5740 u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2870,Z7169,Z2870,Z2870⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24512 ok24512)
