import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 33538393350187) (lf 8855274911780210950174) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 801730896981164044) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 8560136028093227171896) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (node (lf 35737416622121) (lf 7822347323339725979692) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858317001) (lf 747675606690611214) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946225)) (node (node (lf 1677893641) (lf 139649252048936) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 8265060179407863906358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 801730896981262372) (lf 6510288921) (lf 6510288921)) (lf 13872528069060857757752)) (node (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 8657575993) (lf 1062950674377629752) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 8707691958588081111082) (lf 942183) (lf 942183)) (lf 141304291786976))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 94569274638376) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 801734195516096524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 8707718990081450033212) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 133053390676114) (lf 8265060175009817395246) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728595) (lf 9002839848374808018958) (lf 1728595) (lf 1728595)) (lf 111225898279995991730552880)) (node (node (lf 972878684850651272) (lf 1523770) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 8855355995265201438784) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 8560136017098110894116) (lf 614427) (lf 614427)) (lf 14020102023849557459036)) (node (node (lf 31338833174565) (lf 7822257240352062128152) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910847266820) (lf 639585917098639368) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693605) (lf 1062947375842476080) (lf 7315693605) (lf 7315693605)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 9371846801737359360040) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472298815690) (lf 134148203610124) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218401956012) (lf 9003074060844199149628) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 9445480644649884631060) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 120958896783508) (lf 123157785346106) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691405487) (lf 116009885581324) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321749) (lf 846767993437683750) (lf 6510321749) (lf 6510321749)) (lf 141304358953151)) (node (node (lf 57728186064937) (lf 8264898036627138740254) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512007) (lf 6789167505832317108232) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1098981670956531760) (lf 7449944167) (lf 7449944167)) (lf 3277089))) (node (node (node (lf 9740205152083657170950) (lf 3178857) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015105904807) (lf 7379517379178834346028) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 1153029265336860684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 8781713156148537688168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 105565532782744) (lf 131955086458956) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023641) (lf 7010510435711887654948) (lf 2023641) (lf 2023641)) (lf 974903)) (node (node (lf 158333969612824) (lf 139652204838996) (lf 158333969612824) (lf 158333969612824)) (node (lf 140200551833759) (lf 950363986388828202) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 8707908129171172032550) (lf 1843423) (lf 1843423)) (lf 8658083905)) (node (node (lf 1044936279962468488) (lf 8264925058224903012382) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514274869385) (lf 9445579717244617195528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 1099005860212703280) (lf 7584161893) (lf 7584161893)) (lf 3326251)))) (node (node (node (node (lf 1161938600137375748) (lf 3522881) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 24741897609229) (lf 8855301933377975222302) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 936838887815544844) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 8707718987882426777656) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 9372026947921477763116) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 6936741461720796839950) (lf 132505178595529) (lf 132505178595529)) (lf 70926084202577)) (node (node (lf 84628054252196339615170568) (lf 102266124582956) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 882795691481890852) (lf 14564368585) (lf 14564368585)) (lf 13872528067960540692536)) (node (node (lf 100617059377319) (lf 8855211858086892765208) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744829) (lf 1153037515701092412) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990885) (lf 8707709972986590625834) (lf 1990885) (lf 1990885)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 113260972589096) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1062942977795899404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 8560172059089269456956) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 105565330604086) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 8781496933888400261134) (lf 1745107) (lf 1745107)) (lf 132507192074449)) (node (node (lf 1269907) (lf 1687630) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 9372026958916594040896) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 8707718976887310499876) (lf 2056413) (lf 2056413)) (lf 14020074998952721350716)) (node (node (lf 26940786663433) (lf 8265006119719660945432) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 6272559592575707807752) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 882806686598234160) (lf 15906709733) (lf 15906709733)) (lf 3162383))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994319) (lf 8265096200508301541416) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 1044936275599491084) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856929871) (lf 9445831947411052724284) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655849) (lf 123158187999296) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 9445498659048394145812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 950362884998135822) (lf 106115691372703) (lf 106115691372703)) (node (lf 761941) (lf 1153012772662280230) (lf 761941) (lf 761941)) (lf 140204310388927)) (node (node (lf 92919941079177) (lf 7379472335485979164702) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1044909887320358920) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1062953972912341040) (lf 7449927719) (lf 7449927719)) (lf 3260709))) (node (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458746027) (lf 8855256905078282829868) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 1153049056546455564) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191861423) (lf 9445804952201567518828) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691241495) (lf 131951999451166) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487963) (lf 139651802185806) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 8707610890496253411364) (lf 1728663) (lf 1728663)) (lf 16577880247)) (node (node (lf 1315075283132653572) (lf 86871619387416) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9371806279240076607646) (lf 1062965521945559082) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 9445831935316424818726) (lf 1843297) (lf 1843297)) (lf 1056865)) (node (node (lf 10994520702001000833034) (lf 109961766567966) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455598217) (lf 9003074032256896827400) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 1153051255569743920) (lf 7047028777) (lf 7047028777)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 8265060166213724373022) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053955576194228362) (lf 1098968476816801804) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7181262891) (lf 9002893914660080746552) (lf 7181262891) (lf 7181262891))) (node (node (lf 1207006482449645572) (lf 3506553) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11216124835161333678124) (lf 116559910174766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353741) (lf 846754799298150414) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695729)) (node (node (lf 101715094446217) (lf 131952938975276) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 8265096210403906191418) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564270233) (lf 1071946878650023972) (lf 14564270233) (lf 14564270233)) (lf 8523833403)) (node (node (lf 100617059360903) (lf 109961363914776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1153029265336983620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 133056612319460) (lf 7231979454286396899370) (lf 133056612319460) (lf 133056612319460)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 139649252048936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 101158828245004) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 8707800054874742849596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327135043605) (lf 8707908115977032499214) (lf 64327135043605) (lf 64327135043605)) (lf 141303419314385)) (node (node (lf 10671579275) (lf 2080894) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 8855446073854818779212) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 9445777891021384646692) (lf 1728715) (lf 1728715)) (lf 115457138711704186634747998)) (node (node (lf 57727112241161) (lf 8265060162915189489688) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649892996) (lf 6789140484234552836104) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443613413) (lf 1098979471933243440) (lf 16443613413) (lf 16443613413)) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 100067101294636) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1153022668266995724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 9003056047545201262654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039678253408260) (lf 92369580261406) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11511056563710617518104) (lf 113263120072776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974937) (lf 8707691946493453205524) (lf 974937) (lf 974937)) (lf 134706416615636)) (node (node (lf 999886538786652302) (lf 139651399532616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117023) (lf 1044951123033391140) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 8707691956389057855526) (lf 1843421) (lf 1843421)) (lf 9445881518900173848766)) (node (node (lf 128104447402121) (lf 8855211861385427648542) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 6936804508817045258248) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1062957271447273520) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 900803497552822404) (lf 3342701) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 7527172396562072010796) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 1099009158747635724) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017742)) (node (node (lf 12282175639) (lf 100066832859176) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 131956428636256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 6567806592340562624548) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8658018409)) (node (node (lf 95119098552453) (lf 8264852997332330070040) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356228145) (lf 116010422517808) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397716005191888) (lf 855777391849898026) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 8657838145)) (node (node (lf 96218878664843) (lf 123155906297886) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668906121) (lf 1062927584632881164) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 8707709977384637136946) (lf 128108608430249) (lf 128108608430249)) (lf 3162419)))) (node (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 9371900839435329765406) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 846767993437601804) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9445795916415010439224) (lf 15906726059) (lf 15906726059))) (node (node (lf 1207006484530044932) (lf 3375485) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1378164161762451474) (lf 7084369475098456277038) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1080978823360118984) (lf 1071934784022118414) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 70926084153393)) (node (node (lf 972861642219094152) (lf 112161863598126) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565801365676) (lf 9372026955618059157562) (lf 105565801365676) (lf 105565801365676)) (node (lf 680011) (lf 8560118002699601379364) (lf 680011) (lf 680011)) (lf 16846315707)) (node (node (lf 1035927981128999046) (lf 123155503644696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140750441906360) (lf 1153055659186454644) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 9445588743135569625130) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 882795696851320965) (lf 3473749) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1433647) (lf 8264979106917989695528) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 114354578391052) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 8781695117560772362300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927837191354310794) (lf 95667712540696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9076653869361651925158) (lf 112162668904506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 6125057704176870785044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1153054011731804368)) (node (node (lf 12684845205) (lf 123157516910646) (lf 12684845205) (lf 12684845205)) (node (lf 69823216672799) (lf 9372026969911710318676) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 9445804912619148918820) (lf 1663131) (lf 1663131)) (lf 141304358985975)) (node (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912811079) (lf 747672308155727880) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 936852081955274800) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585063) (lf 116559775957036) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967695) (lf 1071960072789655564) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567638062) (lf 9445831951809099235396) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295441557) (lf 100066161770526) (lf 14295441557) (lf 14295441557)) (node (lf 106115288604825) (lf 139651399532616) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038938879508502) (lf 9445831925420820168724) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134706416615636)) (node (node (lf 4362330137) (lf 139651667968076) (lf 4362330137) (lf 4362330137)) (node (lf 105015911243935) (lf 116009885630506) (lf 105015911243935) (lf 105015911243935)) (node (lf 794719) (lf 8707709970787567370278) (lf 794719) (lf 794719)) (lf 8658083937)) (node (node (lf 128105521160329) (lf 7084333437505344225310) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 8560136001704948105224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1062963868517138480) (lf 15503777959) (lf 15503777959)) (lf 3162411))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 8855337969871575646252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 738668407435853838) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 12282224791) (lf 112161460944936) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 8855274924974350483510) (lf 105015911276715) (lf 105015911276715)) (node (lf 729173) (lf 8560054952304818077732) (lf 729173) (lf 729173)) (lf 7852597305)) (node (node (lf 1026915284316102788) (lf 7600815246673852039192) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362575929) (lf 127557509644336) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 1153014971685535786) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304358904033)) (node (node (lf 1053944578930204810) (lf 7379535385880762466334) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262138234951729288) (lf 1153002877057400844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 9445831941913494585394) (lf 132506789159081) (lf 132506789159081)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 7379562407478526738462) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094859710474) (lf 828752495148040204) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1080992019110232232) (lf 8707709980683172020280) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 8265069181109560524844) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573325) (lf 6936723447322287325198) (lf 123709085573325) (lf 123709085573325)) (lf 70926084202601)) (node (node (lf 3825410069) (lf 95669054717996) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 8265096208204882935862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 729161) (lf 828752495148138532) (lf 729161) (lf 729161)) (lf 13872528069060857626680)) (node (node (lf 10846928735012546469894) (lf 7527046284777389129752) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8657575985) (lf 1098994319904112696) (lf 8657575985) (lf 8657575985)) (node (lf 1594336947366314084) (lf 7010609518202224869418) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304291786944))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 8264925063722461151272) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 828755793682972684) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 8781505966376422457404) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961448981879698046982) (lf 3506557) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1089973376620322962) (lf 8855446057362144362542) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 696403) (lf 7231970431693979353102) (lf 696403) (lf 696403)) (lf 111225898279994892218925104)) (node (node (lf 1269787) (lf 1572928) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8265096213702441074752) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 8707709969688055742500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020102023849557459004)) (node (node (lf 22542605918217) (lf 8264979098121896673304) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940565911115702276) (lf 6936615357632695353352) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564549) (lf 1098976173398310960) (lf 7852564549) (lf 7852564549)) (lf 3260685))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994343) (lf 8265060171711282511912) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097464516) (lf 140746078683148) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 9445795918614033694780) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 765693303735009300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577880243)) (node (node (lf 14765490330) (lf 131953878499386) (lf 14765490330) (lf 14765490330)) (node (lf 106115691405471) (lf 122606955347980) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 936839987327270950) (lf 6510321741) (lf 6510321741)) (lf 141304358887615)) (node (node (lf 57727649128457) (lf 8855193846986918133790) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 6936741458422261956616) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 1153024867290284080) (lf 7986815079) (lf 7986815079)) (lf 3178789))) (node (node (node (lf 9740205152083657170948) (lf 3211625) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 96218744414351) (lf 7527091331768779194412) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 1062963868517138444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 9003074085033454960744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 113260301500446) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399027) (lf 139651667968076) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 7231871364596804927524) (lf 1777815) (lf 1777815)) (lf 8523800691)) (node (node (lf 158336117096472) (lf 131956428636256) (lf 158336117096472) (lf 158336117096472)) (node (lf 140200551768223) (lf 950367284923760682) (lf 140200551768223) (lf 140200551768223)) (node (lf 1827023) (lf 9445777892120896274470) (lf 1827023) (lf 1827023)) (lf 70927023743073)) (node (node (lf 1044936279962452104) (lf 100066161770526) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035271) (lf 9002866866674037407752) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258185) (lf 1153049056546455600) (lf 7047258185) (lf 7047258185)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 7600959365160463040542) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 1044925280483049484) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 9002866893062316474424) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132681343016) (lf 100067235512366) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 132506252353743) (lf 8560054940210190172174) (lf 132506252353743) (lf 132506252353743)) (lf 70926084202545)) (node (node (lf 84122774184073) (lf 109962706092076) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575931) (lf 9371810782835944980538) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 936838887815643172) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 96218610196615) (lf 95667712540696) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744825) (lf 1153024867290570812) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 8781496949281563050026) (lf 1925351) (lf 1925351)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884139) (lf 116559507521576) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 1098971775351734284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 9002893916859104002108) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680295) (lf 109963377180726) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 9002857862773317533710) (lf 1990867) (lf 1990867)) (lf 141303419347177)) (node (node (lf 1269899) (lf 1736788) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 8855355999663247949896) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 9002866882067200196644) (lf 1810587) (lf 1810587)) (lf 14020102020550485573692)) (node (node (lf 57727649128487) (lf 7600959361861928157208) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 8707529810309797806088) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 936849882931986480) (lf 16443580645) (lf 16443580645)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 61027123601455) (lf 8855446054063609479208) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 1062950674377408524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856897103) (lf 8707746012778725933118) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074117) (lf 123155503644696) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655833) (lf 131954281152576) (lf 3825655833) (lf 3825655833)) (node (lf 729171) (lf 1062930883168043028) (lf 729171) (lf 729171)) (lf 958579)) (node (node (lf 4228112399) (lf 131954281152576) (lf 4228112399) (lf 4228112399)) (node (lf 140200686117047) (lf 950352989795991572) (lf 140200686117047) (lf 140200686117047)) (node (lf 761933) (lf 6936804525309719674918) (lf 761933) (lf 761933)) (lf 9445881521099734106334)) (node (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1062924286098276360) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1098982770468175920) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 7379535393577343860780) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 1071986461069115404) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 9445831973799331790956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893331) (lf 139648580960286) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 123159530176596) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 8781397866791225835556) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 10773348923201055662084) (lf 7379409281792660979736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1581121) (lf 1071972721200316458) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 801734195516145706) (lf 8657838161) (lf 8657838161)) (lf 1056833)) (node (node (lf 10994736881380318609451) (lf 112160789856286) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128106595131529) (lf 9445831918823750402056) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1099009158747635760) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260721)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 9371864810638310735902) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1153011673150554124) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8707908139066776682552) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 3539321) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124835161333678120) (lf 123156980039726) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132506252353737) (lf 855761998687109134) (lf 132506252353737) (lf 132506252353737)) (lf 70926084186161)) (node (node (lf 119309428007061) (lf 139649520484396) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559227) (lf 8855392020763685584954) (lf 12953559227) (lf 12953559227)) (node (lf 778333) (lf 1098968476816900132) (lf 778333) (lf 778333)) (lf 17114816755)) (node (node (lf 819750800968704134) (lf 112160387203096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1153027620231151800) (lf 1099008059235991635) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8560145027595900534826) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303844) (lf 7600878305864728363048) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510062301381) (lf 103358119936012) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 9002947960054632546364) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 86871619387416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 9003056021156922195982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011731837160)) (node (node (lf 12550660251) (lf 102266795671606) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 9371954907919625748556) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056403) (lf 8781713118765142343716) (lf 2056403) (lf 2056403)) (lf 115457138711704186634616894)) (node (node (lf 31339370061861) (lf 8855355973274968883224) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404100) (lf 6936714436824497684488) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676933) (lf 1153022668266995760) (lf 15906676933) (lf 15906676933)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 102266124582956) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 882808885621522444) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 9003074061943710777406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 94568603549726) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (node (lf 680007) (lf 9002866873271107174420) (lf 680007) (lf 680007)) (lf 16443654372)) (node (node (lf 999903581552459926) (lf 113263388508236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309487) (lf 950352991003951142) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 7010609516003201613862) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 101716168319113) (lf 9371720695450234617886) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8560117987306438590472) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1098986069003108400) (lf 16040911047) (lf 16040911047)) (lf 3227943))) (node (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 7600959372857044434988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192783) (lf 1153055653616320524) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762366017710)) (node (node (lf 10671546515) (lf 102265856147496) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 6789167521225479897124) (lf 1777753) (lf 1777753)) (lf 8658018361)) (node (node (lf 125905692598437) (lf 8855148807692109463576) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592313) (lf 116010825220144) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 1044928579018031146) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8657969249)) (node (node (lf 837765199746654346) (lf 131951999451166) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443769540) (lf 765693303332175884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 9445579740334361378866) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 8855446048566051340318) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928551710733) (lf 1062940778772611084) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 9003083065844430651448) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 102266796662930) (lf 7600896323561772761134) (lf 102266796662930) (lf 102266796662930)) (node (lf 1080987069898670284) (lf 1098956382188994574) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129454063665)) (node (node (lf 972878684850667668) (lf 123156980039726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 7600959383852160712768) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 8707691955289546227748) (lf 1007699) (lf 1007699)) (lf 16846250171)) (node (node (lf 1035927981531652230) (lf 131951596797976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1613893) (lf 74770012012552) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9445615764733333897258) (lf 7047258149) (lf 7047258149)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 8265006128515753967656) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 127550328537100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 9003056046445689634876) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927837191354310790) (lf 1245208) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9076653869361651925142) (lf 116560715481146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 6272631656766815633428) (lf 134704738771141) (lf 134704738771141)) (lf 1153054011597586640)) (node (node (lf 14832607381) (lf 131953610063926) (lf 14832607381) (lf 14832607381)) (node (lf 69823216607263) (lf 9372026976508780085344) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 9445831934216913190948) (lf 2056347) (lf 2056347)) (lf 141304358985967)) (node (node (lf 57728185999397) (lf 8855392002071987912728) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528711) (lf 6789149491433807593480) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 1044938474622779440) (lf 15369543845) (lf 15369543845)) (lf 3473695))) (node (node (node (lf 9740061028098481635332) (lf 3228003) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1098981670956531724) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332299202606) (lf 8707908152260916215888) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108257235077) (lf 102265185058846) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897448) (lf 113263388508236) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 747687701318516772) (lf 1777875) (lf 1777875)) (lf 16443539668)) (node (node (lf 6509813785) (lf 131955220676686) (lf 6509813785) (lf 6509813785)) (node (lf 140200551866543) (lf 122606955397162) (lf 140200551866543) (lf 140200551866543)) (node (lf 778319) (lf 8781496947082539794470) (lf 778319) (lf 778319)) (lf 8658083905)) (node (node (lf 828755251310133384) (lf 7379481342685233922078) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135164195684672269221896) (lf 8707709954294892953608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 1071971067906097200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179))) (node (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 7600977387255553949740) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 6936714440123032567822) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281)) (node (node (lf 12282159239) (lf 113260972589096) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 9371783759039157452854) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 8707628904894762926116) (lf 5973385241) (lf 5973385241)) (lf 8657903673)) (node (node (lf 125355601207428) (lf 8264898033328603856920) (lf 125355601207428) (lf 125355601207428)) (node (lf 4362575921) (lf 134154579509296) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 6936777505910978658346) (lf 843877) (lf 843877)) (lf 141304358904001)) (node (node (lf 1053944579064422538) (lf 7527109338470707314718) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443769480) (lf 747687700647411724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 7010609525898806263864) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 7527136360068471586846) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 846766893925957644) (lf 13893214411) (lf 13893214411)) (node (lf 1080992018976014504) (lf 9002857885863061717048) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 8855392013067104190508) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 9445480641351349747726) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 31337759285257) (lf 1409068) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 8855392018564662329398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729113) (lf 846766893926055972) (lf 729113) (lf 729113)) (lf 13872483031964266987576)) (node (node (lf 10847144907794660253702) (lf 7600833261072361553944) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 96718788228421268288241712) (lf 1044951124644003900) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 7231970447087142141994) (lf 1892581) (lf 1892581)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 100066832859176) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 846770192460890124) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002866895261339729980) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 9371954891426951331886) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 8560136005003482988558) (lf 942163) (lf 942163)) (lf 132507192107241)) (node (node (lf 3959676955) (lf 1638472) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 8855446067257749012544) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 9002857874867945439268) (lf 1810643) (lf 1810643)) (lf 14020102023849557327932)) (node (node (lf 57727112241189) (lf 8855274908481676066840) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7010402333927667777544) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 846777889042399280) (lf 7852564517) (lf 7852564517)) (lf 3293453))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 8855355982071061905448) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815684) (lf 1071954575231434764) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994217999302828) (lf 9003083068043453907004) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 6789167512429386874900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315699)) (node (node (lf 120958896783508) (lf 139650460008506) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200686117051) (lf 950352989393338382) (lf 140200686117051) (lf 140200686117051)) (node (lf 794717) (lf 1044926379994775590) (lf 794717) (lf 794717)) (lf 140204578889919)) (node (node (lf 57728185999369) (lf 94568603549726) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 828737101985349640) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 882809985133166640) (lf 7047274567) (lf 7047274567)) (lf 3195173))) (node (node (node (lf 92919001325703) (lf 3228009) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971431) (lf 7600878308063751618604) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 1062977062656868364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 9445795942803289505896) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677910023) (lf 116558836432926) (lf 1677910023) (lf 1677910023)) (node (lf 34638710399019) (lf 116562057658446) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 7674593222366639472676) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 158336117375006) (lf 139654083887216) (lf 158336117375006) (lf 158336117375006)) (node (lf 7084410014100092207262) (lf 950373881993625642) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2089183) (lf 9445795906519405789222) (lf 2089183) (lf 2089183)) (lf 70927023611969)) (node (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8707908112678497615880) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 1071986461069115440) (lf 7584161865) (lf 7584161865)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 8855337962174994251806) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 1062939679260966924) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 8560172056890246201400) (lf 7449960491) (lf 7449960491))) (node (node (lf 909820593553129611) (lf 3449251) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 91882494649641645491191848) (lf 109962840309806) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085556937) (lf 801718802353356814) (lf 123709085556937) (lf 123709085556937)) (lf 62129856716849)) (node (node (lf 101715094462613) (lf 112161729380396) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094124077) (lf 7600959380553625829434) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 1044925280483147812) (lf 15101272265) (lf 15101272265)) (lf 1040507)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 1153044112770859068) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 9002857878166480322602) (lf 1990887) (lf 1990887)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 123156577386536) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1153014971685486604) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 9445615774628938547260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 9445579720543152078862) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 1532059) (lf 1835104) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 9372026963314640552008) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 8707908128071660404772) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 31338833174537) (lf 7822320290746845429784) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964864197) (lf 6125057697579801018376) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241477) (lf 1044936275599491120) (lf 15638241477) (lf 15638241477)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 9372026945722454507560) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 1071957873766367244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 9002893917958615629886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243006692703223812) (lf 131951596797976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362543129) (lf 139650862661696) (lf 4362543129) (lf 4362543129)) (node (lf 778329) (lf 1098959680723877908) (lf 778329) (lf 778329)) (lf 7852679253)) (node (node (lf 86441664369572064459407374) (lf 112163608428616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691307167) (lf 950352990869733412) (lf 106115691307167) (lf 106115691307167)) (node (lf 15101305045) (lf 7674674288259443916838) (lf 15101305045) (lf 15101305045)) (lf 9445881521099733975230)) (node (node (lf 101716168335497) (lf 7600833264370896437278) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1098953083654111240) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1153025966801928240) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105872015) (lf 7527109346167288709164) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 1099008059235991564) (lf 62127843434573) (lf 62127843434573)) (lf 140203773452463)) (node (node (lf 10671562903) (lf 95668786282536) (lf 10671562903) (lf 10671562903)) (node (lf 34638576050203) (lf 131955623329876) (lf 34638576050203) (lf 34638576050203)) (node (lf 1630359) (lf 9445480653445977653284) (lf 1630359) (lf 1630359)) (lf 17114783927)) (node (node (lf 1315106069458231300) (lf 7526983234382605828120) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 35738356260921) (lf 1098994318964588586) (lf 35738356260921) (lf 35738356260921)) (node (lf 106390194929471084095537232) (lf 828755793683021866) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 8657969249)) (node (node (lf 10994736874783114616842) (lf 113260301500446) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128107668971721) (lf 78068546912268) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 1153052355081388080) (lf 132506789404873) (lf 132506789404873)) (lf 3309873)))) (node (node (node (node (lf 80273610948740) (lf 3293509) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055082509) (lf 8265096195010743402526) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 91262686642188) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 9003056044246666379320) (lf 16846266603) (lf 16846266603))) (node (node (lf 1207006484530044938) (lf 3187075) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 11216124835161333661736) (lf 131953073193006) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855446076609906966728) (lf 1044913185855242254) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129722499121)) (node (node (lf 119309428007049) (lf 1425454) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107373) (lf 8855446063959214129210) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 1153011673150652452) (lf 761931) (lf 761931)) (lf 17114816747)) (node (node (lf 1035927981531660455) (lf 113259898847256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 140750441922748) (lf 1099008059235991647) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 8707718980185845383210) (lf 7315726437) (lf 7315726437)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 129754989961386) (lf 8264961092519480180776) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323589) (lf 104457765781516) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 9445669817824467091516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394254614662) (lf 92369177608216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 9003074035555431710734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919587536)) (node (node (lf 12550627475) (lf 112162400469046) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 8855392031758801862734) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 9003074047650059616292) (lf 1728667) (lf 1728667)) (lf 115457138711704186097745982)) (node (node (lf 26940786647049) (lf 7822347312344609701912) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276964839556) (lf 8560027915313891016712) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676901) (lf 855787287454646320) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 105564659515436) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300559) (lf 1044938474622779404) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332567834670) (lf 9445831948510564352062) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408787) (lf 95668115193886) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 123158724870216) (lf 106115288719513) (lf 106115288719513)) (node (lf 974931) (lf 9003074038853966594068) (lf 974931) (lf 974931)) (lf 16443654356)) (node (node (lf 999903581552459918) (lf 123158993305676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911309471) (lf 116009617195046) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 7231970444888118886438) (lf 1810645) (lf 1810645)) (lf 2105473)) (node (node (lf 128105521160357) (lf 95668115193886) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 8707691939896383438856) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1153029265336860720) (lf 16040911015) (lf 16040911015)) (lf 3309863))) (node (node (node (lf 900812294652502150) (lf 3211631) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176664260774) (lf 7822320301741961707564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 666610813397794830) (lf 53331750395977) (lf 53331750395977)) (lf 8855513644349823500462)) (node (node (lf 12282159251) (lf 105564391079976) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 139654083887216) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288981) (lf 6936741473815424745508) (lf 6510288981) (lf 6510288981)) (lf 8658002025)) (node (node (lf 94569275629700) (lf 92369177608216) (lf 94569275629700) (lf 94569275629700)) (node (lf 4362592305) (lf 116011093688368) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942040) (lf 1062942977795948586) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 8657969217)) (node (node (lf 1053944579064430763) (lf 139648580960286) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7969930299079227113608) (lf 81367081844748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 8707718984583891894322) (lf 132506789388457) (lf 132506789388457)) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 9371954882630858309662) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 1153012772662198284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 9445804923614265196600) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 133053390700723) (lf 8264979110216524578862) (lf 133053390700723) (lf 133053390700723)) (node (lf 1080987069898670280) (lf 1152999578522746894) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 70926083956785)) (node (node (lf 7969822186296669536392) (lf 131953073193006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 7822320312737077985344) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 9002839860469435924516) (lf 679963) (lf 679963)) (lf 1144052310303654074)) (node (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 846751500762972168) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 9003074050948594499626) (lf 7852630117) (lf 7852630117)) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994347) (lf 7527172394363048755240) (lf 34637904994347) (lf 34637904994347)) (node (lf 990906280989769924) (lf 129749620228108) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218402152620) (lf 9445777904215524180028) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 738671705970737172) (lf 119311307415701) (lf 119311307415701)) (lf 16577896691)) (node (node (lf 12617728148) (lf 139650191573046) (lf 12617728148) (lf 12617728148)) (node (lf 96114251527134608588390430) (lf 116009886015530) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956932425629850) (lf 6936741474914936373286) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358985919)) (node (node (lf 57727112224777) (lf 9372026936926361485336) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 6936723444023752441864) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 1062952873400696880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079))) (node (node (node (lf 9740205143286557491204) (lf 3309923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123585039) (lf 131952938975276) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 1153024867290284044) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361574202983892762670) (lf 8781695128555888640080) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295408773) (lf 105563719991326) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897432) (lf 116561923440716) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827033) (lf 6789149506826970382372) (lf 1827033) (lf 1827033)) (lf 2023543)) (node (node (lf 6510092319) (lf 139651802185806) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866527) (lf 950357389318963242) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 9002857875967457067046) (lf 1040479) (lf 1040479)) (lf 8658083953)) (node (node (lf 1044936279962468516) (lf 7527055295275178770462) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485877768) (lf 8781496930589865377800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1062977062656868400) (lf 1908841) (lf 1908841)) (lf 3244331))) (node (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771784) (lf 8707601871202370748430) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 70926084202605)) (node (node (lf 6715326495144419672198) (lf 123156577386536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610987) (lf 8265006136212335362102) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 9002776810074652622884) (lf 6510288969) (lf 6510288969)) (lf 8657772601)) (node (node (lf 125355869642884) (lf 94568200896536) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362543153) (lf 855785089840693304) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 8707664936990316838954) (lf 876645) (lf 876645)) (lf 141304358772929)) (node (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 765702099425329164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461608) (lf 7231970454783723536440) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 7822284265248361283614) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 855774093314916364) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 9445579743632896262200) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 8855446056262632734764) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 765690005200125966) (lf 123709085573321) (lf 123709085573321)) (lf 62129856913457)) (node (node (lf 3825410057) (lf 100067101294636) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 9371954895824997842998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 855774093315014692) (lf 15101272277) (lf 15101272277)) (lf 13872528069060052320312)) (node (node (lf 10847144912192706764806) (lf 7822194189957278826520) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691421881) (lf 1153024867290472508) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925349) (lf 8560136020396645777450) (lf 1925349) (lf 1925349)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 109962437656616) (lf 103915460059301) (lf 103915460059301)) (node (lf 59929625468941) (lf 855777391849848844) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194637) (lf 9445588753031174275132) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593105864873598986) (lf 3383707) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34638441930803) (lf 102266795671606) (lf 34638441930803) (lf 34638441930803)) (node (lf 679955) (lf 8707709957593427836942) (lf 679955) (lf 679955)) (lf 132507192107217)) (node (node (lf 1302683) (lf 1671244) (lf 1302683) (lf 1302683)) (node (lf 69823350956079) (lf 9371954901322555981888) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810635) (lf 9445579732637779984420) (lf 1810635) (lf 1810635)) (lf 14020102023849020457020)) (node (node (lf 31339370061863) (lf 7527136356769936703512) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111478853765) (lf 9445372551661757775880) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 855785088431358000) (lf 6778560549) (lf 6778560549)) (lf 3326221))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 9371873823335123632168) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 846777889042399244) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 9445804925813288452156) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 113259898847256) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 7010528441314304147476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9224480056519836713138)) (node (node (lf 14765490324) (lf 112163071557696) (lf 14765490324) (lf 14765490324)) (node (lf 106115691372719) (lf 116008006582286) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 1062940778772693030) (lf 6241820749) (lf 6241820749)) (lf 140204578824383)) (node (node (lf 101716168335525) (lf 6715389548831227346974) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035941177416278150) (lf 846751500763267080) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274535) (lf 1044939574134423600) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105904783) (lf 7822239236948668891180) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1099005860212703244) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 9445831971600308535400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691192343) (lf 123155906297886) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 17114783987)) (node (node (lf 1351717) (lf 6346391613663047041048) (lf 1351717) (lf 1351717)) (node (lf 9371810785588751548590) (lf 1044951123436044330) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1826975) (lf 9445804913718660546598) (lf 1826975) (lf 1826975)) (lf 1056881)) (node (node (lf 32438747504683) (lf 105563719991326) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 9003056017858387312648) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161833) (lf 1099008059235991600) (lf 7584161833) (lf 7584161833)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 9371846796239801221150) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772246155) (lf 1071946878649925644) (lf 15772246155) (lf 15772246155)) (node (lf 8255266859) (lf 8707746009480191049784) (lf 8255266859) (lf 8255266859))) (node (node (lf 1206988890263601156) (lf 3473785) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124826914795126824) (lf 113261375242286) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178579145) (lf 828740400520232974) (lf 132505178579145) (lf 132505178579145)) (lf 62129722695761)) (node (node (lf 101715094462601) (lf 113261241024556) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 8265060181606887161914) (lf 4362575917) (lf 4362575917)) (node (lf 15101272217) (lf 1062939679261065252) (lf 15101272217) (lf 15101272217)) (lf 1007675)) (node (node (lf 100616656707719) (lf 102264782405656) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 1062965523287736382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 9445579735936314867754) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 103365704237220) (lf 131952670539816) (lf 103365704237220) (lf 103365704237220)) (node (lf 130306155323595) (lf 97859890708492) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 8560226102284798001212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 8560145012202737745934) (lf 1744981) (lf 1744981)) (lf 141303419347153)) (node (node (lf 10671579283) (lf 1966192) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 8855392030659290234956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 9003056033251550101540) (lf 1826971) (lf 1826971)) (lf 70927023726655)) (node (node (lf 57728185999399) (lf 8855337958876459368472) (lf 57728185999399) (lf 57728185999399)) (node (lf 954875284611965060) (lf 738665108900970504) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241445) (lf 1062950674377408560) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 95669054717996) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 1098979471933243404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 8707908142365311565886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981044251920580612) (lf 139648178307096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825541145) (lf 112163608428616) (lf 3825541145) (lf 3825541145)) (node (lf 729159) (lf 1153002877057630228) (lf 729159) (lf 729159)) (lf 958549)) (node (node (lf 105014032031887) (lf 131954818023496) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117039) (lf 1004396186398179364) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 8560118003799113007142) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318)) (node (node (lf 128105521160359) (lf 7822194193255813709854) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1152996279987863560) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1044942872669356080) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 756688309476966532) (lf 3309933) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458746023) (lf 8855274919476792344620) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412361) (lf 1153051255569743884) (lf 53331750412361) (lf 53331750412361)) (lf 140203773255855)) (node (node (lf 10268893319) (lf 1376296) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 139652204838996) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023575) (lf 765702099828031524) (lf 2023575) (lf 2023575)) (lf 1144050111280365750)) (node (node (lf 1315106069726666756) (lf 7822131139562495524888) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4362592317) (lf 1153037514493132842) (lf 4362592317) (lf 4362592317)) (node (lf 141302345441489) (lf 846770192460939306) (lf 141302345441489) (lf 141302345441489)) (lf 8657969217)) (node (node (lf 102816082665643) (lf 116558836432926) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 846754799297871884) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 1153055653616320560) (lf 132506789404841) (lf 132506789404841)) (lf 3326257)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 8855392005370522796062) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 828753594659684364) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 9003074058645175894072) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 63225878470707) (lf 6863008546213539004462) (lf 63225878470707) (lf 63225878470707)) (node (lf 1008921229322191048) (lf 1062927584633159694) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 70926084153425)) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 9371954898024021098554) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 7674674287159932289060) (lf 1007709) (lf 1007709)) (lf 17114816699)) (node (node (lf 1035923583082487942) (lf 116558433779736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 140750441922744) (lf 1153055653616320595) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 9002866885365735079978) (lf 7852597349) (lf 7852597349)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961380) (lf 7822257249148155150376) (lf 129754989961380) (lf 129754989961380)) (node (lf 130306960662733) (lf 107756703318028) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 8707908141265799938108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837190347636870) (lf 94568200896536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 9445831922122285285390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837136)) (node (node (lf 12550627467) (lf 113261912113206) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 9371954912317672259668) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 9445795905419894161444) (lf 2056395) (lf 2056395)) (lf 115457138711701987074490430)) (node (node (lf 57727649128485) (lf 8855364980474223640600) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 8707601867903835865096) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 882808885621522480) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 112161729380396) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 1062952873400696844) (lf 114912858267791) (lf 114912858267791)) (node (lf 110620845065368920025317422) (lf 9003074065242245660740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876933) (lf 1294366) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 131954818023496) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 9445795896623801139220) (lf 974919) (lf 974919)) (lf 134706416615636)) (node (node (lf 999903581552427150) (lf 131955086458956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551866551) (lf 950362886608748582) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 8560136018197622521894) (lf 1810637) (lf 1810637)) (lf 1056895)) (node (node (lf 128104447385737) (lf 6715398556030482104350) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 7231970428395444469768) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1044949469739221040) (lf 16577781927) (lf 16577781927)) (lf 3326247))) (node (node (node (lf 900812294652502148) (lf 3260783) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071952929991475342) (lf 8265042159511796252716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 6125057700878335901710) (lf 62127843418185) (lf 62127843418185)) (lf 9372022478413690945710)) (node (node (lf 10671546503) (lf 109962437656616) (lf 10671546503) (lf 10671546503)) (node (lf 103916399583387) (lf 8264979114614571089974) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 7010528450110397169700) (lf 5973385289) (lf 5973385289)) (lf 8658001977)) (node (node (lf 125355869667493) (lf 7527028270378879615000) (lf 125355869667493) (lf 125355869667493)) (node (lf 70922862583857) (lf 122608163455024) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214564942032) (lf 1098971775351783466) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8657838145)) (node (node (lf 1053937981860438154) (lf 8264961087021922041886) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560226109437932765320) (lf 1071938082556772364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 9445804920315730313266) (lf 128108474212521) (lf 128108474212521)) (lf 3506487)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 9372026940224896368670) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 93461709930508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 9445831945212029468728) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 3441021) (lf 43432789794823) (lf 43432789794823)) (node (lf 133053122240658) (lf 8265006131814288850990) (lf 133053122240658) (lf 133053122240658)) (node (lf 1080987069898653896) (lf 7231952417295469838350) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 111225898279995991999184976)) (node (node (lf 972878684850667656) (lf 1490998) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 8265060184905422045248) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007691) (lf 9445561718239270469668) (lf 1007691) (lf 1007691)) (lf 8658002029)) (node (node (lf 26940786663461) (lf 8264961083723387158552) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940561512800755716) (lf 1062924286097981448) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693637) (lf 9445831937515448074282) (lf 7315693637) (lf 7315693637)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 7822320299542938452008) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027697860) (lf 130849266073612) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855504637150434525356) (lf 8781713131959281877052) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 747678905225494548) (lf 134705007206597) (lf 134705007206597)) (lf 16846332147)) (node (node (lf 14765211796) (lf 109963645616186) (lf 14765211796) (lf 14765211796)) (node (lf 106115691405495) (lf 950352988990685192) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 828753594659766310) (lf 1810525) (lf 1810525)) (lf 141304358953199)) (node (node (lf 31339370061833) (lf 7379454321087469649950) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503794375) (lf 8560036922513145774088) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1071960072789655600) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169870) (lf 139649520484396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 1098982770468175884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 8781713142954398154832) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954846693886673028) (lf 109961766567966) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717040758936) (lf 123158993305676) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777863) (lf 6936723459416915230756) (lf 1777863) (lf 1777863)) (lf 1040503)) (node (node (lf 6510092313) (lf 131955623329876) (lf 6510092313) (lf 6510092313)) (node (lf 140200551833775) (lf 950360687853895722) (lf 140200551833775) (lf 140200551833775)) (node (lf 778271) (lf 9445579733737291612198) (lf 778271) (lf 778271)) (lf 8658083937)) (node (node (lf 1044928033423917192) (lf 7822203200455068467230) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 9002857859474782650376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274569) (lf 1071984262045827120) (lf 7047274569) (lf 7047274569)) (lf 3309867))) (node (node (node (lf 2885804043) (lf 3441009) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 8855355984270085161004) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 9002749776382260445198) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856946257)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 9371810780636921724982) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794713) (lf 9445498667844487168036) (lf 794713) (lf 794713)) (lf 13872528069060857757784)) (node (node (lf 1368103) (lf 6862963498122637312024) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 1044951124375568440) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 6936804527508742930474) (lf 876647) (lf 876647)) (lf 141303419248833)) (node (node (lf 26941055131685) (lf 8264979101420431556638) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 90163174998028) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 7674692312553558081592) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p24111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ebe44d87249f5b222437f481b911a206a7d5c46914f93ea63838887114b229c2ae88a50e653cb6388855d065e1b9439947ff9e5a1ffa7d3c6e10e0d3c562b383611e2912d625184b49f4b15842ba4a798bce17a453c4fa3876e0f727d0c6a310ff222c446887e8f170024426878a9e2f159478b4f9f822e046407882da9ebb0ef47ae483b90ae20ea7cec5610a1e15d2414c8a710513e6e2ae86df1f353e5e19b8f969f37193c350873710fb3cfc43e44c38952130a440c88311013e661ae85651e3d39ee6a281c51cf53e5e0c082ae8fc7220c3f1489b8e060ae615c889a9f2b3e1c3814f9389da13ac15d48358a9220d215cc89d11110ade15b84ef057120d638686df094613e436788349f231dec1c94f8f81b23e36078850b02353e2e25186cf096d3cc62b38f309e2f0d5c78b4f8988b202e241ac4b7106a20ec44e8857111222a445186ff0e6219ec3904f879d1a22227c2ce93027d3e0e36f8f229f0322743ff4f7f89460e742594f7d8e1a3cea3f9c8a70fe53dee2a881270ace03b42878e730aea0e240a14f3d8aaa3cf27bcc66b1ee93dde79f8886907f229c41f84d89eeb1b9c37585909ee715947ac835109de1d3275ac4a91d69202e2b084930a1a15c2404c80b10113dc618480c702813dbe456882d910620b273ac56706ba39d27b6c5030bca1c1a7a3c1271e8d3dae27e847b0ad93da6255853c9ecf17442ff4f659d26050a7b1c0a900293d862a784910ae13d7e2b383431ce93bee2548efa8f7f202c3df47f5911a1fd23d8c88d0f613d76332845e9eb715941a8874d0a76054a7acc56506a239ca7abc7150e2616427aac4ab0e261b1a7a9c2571b7d3d462b2871706ba1d4a263c4a9098d130e1d284c29e9f16a431e48558952130a03bc85710a901d603a800b00ed3b962e585a91dc93d36335866d0b213d2e387830b0e493d2632f86610b213d1e2b3834901f2054a7a2c12702851fe640587f89e873cb441a4f418c3207da79fc8a711493cf606c81409e77157437283390e653ce606b80d300293cde44e889a906f20dc392888d113d3cd61ef8819906a227440c4f33911a20da798c35501f239d2791c55d0e1a1d6c79187331e5f226c796c89d11513cae076811a9e53172c3a54e8b9d16226a3dec8570f793c9e42a885711213c9607886ed05753c8e3ad8f218e1a1c9278fc0ed1ce919162b08644805700ac0b54f1d8a12155426247cf80be1f3c44a87929e3717642eb84f09e33187c3394f178e2e3c56376874c9dc7176477140c38b1e030c15044c18b6e1302789c5d11e2316a42fe4f0f83fa18f20f5c2eb041607aa786c58d0da53c2e39786830ca93c262c786d29e0f022429e4f058baa187c222819a9e07163c31e4f018c1a095c03f81ec9dff02fc14d4efd8b9619ca3fdc7c5112e1fea77dc54d098d3be606f8ef78aaa050a362c6c5053d205642688149deb3b343e14ef38b621b4a778c5ab0da53bbe1e080149ddb12c41d04eeb839e3b4a774c07b011d3b9e28484f09dcb1a942ff44c189821b6a771c05303313a5601a8e9490cb221443241378c2618f209ac137026a00523cfc8970f3d3b8626c8703107e229c4434edf84c601340fb8edd8b16066a3c3c78700113b6e2da863c9db30dac16e45a39d920a4a1d1c5a309620e8a3f8c439086214f23d9c8950fe11e463c887b29daf16bc0bd4ed58b6a05ea769c5d10bf93b4602984f09d9f01340cb4eb18f3e225c3f347d983260654007858b03f51e163ec87850f3a023a438c0bf1d611e3e3c788709d9b22543e7485f806e16ec0bd47d38b9617f23c4c7890fa51f062c1878f10bd174e43c87c088bb013c22e85d3078d07ae30581ea9d97185430b853c9d931f3c44a87e49d8f01f410181e88fb7225c3ed4ec5801a05f2761c42514ad3b0601b85bb07613afe01b85bb07653af62d781769d7722543ec4445801e07da21fc4450a4e10fa75cce9302893ade43787a5909a1e9275ac555098d3ace3d08811910a2042758c6c105413abe01b85bb02f121b643687c7910a1f1a756c5a1004e05ba755c623011607e2754c6190c85216e3c4885b0b0521ae31687d9112a21aa322c54d0a0e15ca320c6410b0e19123dac8a70f6902ee2d685fa817302e400780ba9d4f04a409682a09d4b00fc2e381849d47137426d812b011614f2750c085141b18640fd46058c0a26fc2f38a0c9d3f223c40ec8831039270e4f485e513e518162f485e51385180e30285850c053a762b084a90a0e13c25dac1ab033e2ed274dc561090610142304e99824e054274bc2651aff187c33a42ef8c4207da174c2ef05d235fa38dc61b0ce11c6638d87190b210ff6098801487ef0ff426f83f69d2b13042db83b48c3b16ec0be461b8c3a186c29e4e93825204ac00a4e918a22047a747c8511d1b227441a4e8b913a2142744c40d08c91ce62b284f10e7214f23a2c56509e21d1429e4e878ac60ef4202848108c13a161de8561090e1182741c7170e9d3a062b0848d0a9e15c273fc5650dda1c5c3a9826b060939f638b86c5054139ee5dc8bc5035e2f22180c61f03f504860f981f7025a1884311853c822f0484271811685ef0bdc04481f885ff0c0429d82fe9cf309c40cd4e778b5617ea73ac13302a5144e28282cb0e05133625184cd0a2612da739c12702a539c62c38e6f806605f2736c0bf053d) (q (ReplayFast.packedGroup 6 0x20fc4499060879b0f341ea883f110e1c122e7c4f90a0a26e21f1c3ed07c613c22e6c5cf0b9a13c2854c541096d429e2dc86d6a14b056c45d50a3840e084c6bc48a5914a15b2850d0a10ee61d7c57a50a195e21d74579509f8ace15941b4509b926224ac36f908aa11317945695015873a12d27dccfb91e41392e315839d1c95231e57589ef02b6265a361c70d1f861cca181c12d0626050c29f86c30606031c16982c1125613e44638e6d8dbe4222583c70311cb3c9c2b648c98dbe1b8458348c78d9e4052361c2d9062604b406382d3068a1c5c83a83051cda02fc36185890b1e037c3a68753001a00cc3be877b0286155c31d823703ee19bc1358155125a239427f88c9118a231c2358fda91cb14140ad88e911c62384472846d1fb50c0e84d875506260e52177c30305de0bfa84ec00d03ed426e1a290950aa242663ab876915e507a603f823f03d1425e2458576a12b04b4849c313028542460f78304a11f155c0a1508d871a3e923fcc7f91161422e27c86cf0a924052844c6e11569421e2488576a10b1d5c4985083870e050a7e4c53b1f9142067d2838709c6054a83fc387028141f6289907b9eee3cb23edc7db0fcd41e629d8529027d41de03682d701e23a4283ac12d20a141ce1d380dd1e3941c63c7862ca0df199c3a8506d8cce1d3a452c8a5109d271e16589c6a0d71b3c38150698ba2066a833c00d00e13b7e0428edea003187c13281f69db7186476d444fa002113a832c71106661cca831c6671d0541861e58704a0bf19943a8505d86121c9282dc34f0cde1d4282cc1910029415e7ab874a8bef1b7c38145f18be217dc2c850558c261642829c815073d414638b8302a09f09c433a504d9d660e7a825c2cf0bce1c22824c34b1eae1d32823c8170f9941162879040a08716cc1d850418aa23e9281fc8990e4140f63878804a06b210c40d84d90e0e0f7407082c12069224640f88909cef16ac7868e76a0771afc369503981de01ca81bc7170ea540d602b811ea0670ef422f503181e2047a817c06501de0462816c8431036229a815c26b1afd40a627084ef0231409e1db889ca04b00d41d95023876616cc22040a9815202b400a4e79809a39e27f4c5571fd140863728fe0a03f16ec1da501d81de3f4a80dc04703b940661cd86c910a9405e1b081529e6b0e742a38f35096940567ca84b6a0273ee4390501188963dbc398500f815e3a62806c5510285402e2778152a0131bb41b08752a00f010c03850058ece1c347ffc6df1ffd400e38b874ca00320b43dd4fff8c9a1cc243dc50710f53ff638686df0e613cee79d8f770a253fee01680709ff316ac73b858d0da10f7e1ef8ff7903212ca7fac61f03ed225644a853c9fe73dd43a5445b8c36116c2084fa785963e9a7f8c40908793fbe01883ae9fdb16c431e40f581f603d27f5c70d0e413a3e74784b2904b10a441288389fd3049c09f4fe78aa23e127f2c0f300293f8e36f8fe18e1a1cca7efc5b707611b6e202845e8dab1b6c2c486d49fbb15442b94fdb8a821da4367856d1d1e12da7d7c1271f37155409f4f97907e20ca7aec7110e653c2e376874c9d4b16b41d84e7f83120af2453c8a70dfd2ed63b486cf0a25187601b861c914f135c1ec489d8802112a44bc035076122562048014911b1f2c3d28098911700b401884c4910b03ec441c04909e121ee2a6857081eb03d400a48798a8a3eba439c75d1f3521a63728f96906b1d7441a485d8b823c2a1a9c3531cfd21662448f5c8057169c015485783522ed2426c1b11d4912e625184b8889b156c22644b7894612da259c4a3096515b62ac856c8e671574399414d8abe053239ac55d0e691cc62ae873088a3156c228444f8ab6113a225c55b0895148e42b8522903f215c40f4797910a1e5a422c89710891e1e44b8786901f225c40747c5912e1f12412c8831049136644684d8908722344454841913a2102411c89d1045201645388428ffb229c3fe4403900a100a425c80510f521264028868902f201440b4831909a20c23ccc84d0f31200e43c88028f5b21e43d64847912a21ca3d4c8950f51160e42e8582908b21642c145239096148a421c8470a452106424852289b3210c26c481f908a13623c6c84109b1100e40f840280131e340044f6b8ab23daa7ecc0130541130e284855309853f5e0938fd581da054a39bc55d0e6d144e37085129e5315947944f1d89523c721d1c02907453a662b38e989d2f175474b4e838aca3a0a744c5631d111b1e25586c6818b12b406245778ac215da2b9c5610ae515c62b08570899312a426444c589521312230c56308c115e62b0857888c7158c231445f8ac6117a232c56308c91d4e2b287528e9715943a5474f8aca1d3a0abc56702ad05462b3815082a7159c0a9474d8aca1d323a8c5650ea13ed62868fb49eab1b9c7aa4e818a1a3a027e9c0151e7203ac08c4fd18aa215d62b0850d0ae93f3e2a885610a1a124c2b94fcd806210f27e5c309028539ce2b38e729f9314a40a04fc78b663d5a7e2c01101bd05562b381549f873ddc3814fbf8aca3efa7e0c5ab0da216342fe4fbf81f20d847394fbd81ce0aba794c6eb1e513eee277811a9f6b15847da482790ae209a7dcc83b11453d862b08f609f6f16bc2ff4fb58a9e12342b94faf89fe1da47d74fb385921b843814fb185721c9278fc5611e3d) (ReplayFast.packedGroup 6 0x420449649ed8aaa231a327c0090a0e15347d2877f125e0024283854d1f4a1df449880090c8a0b042a685071f4a0e2c169891f13da121c3aa870d0dca24947b688871e7e1cc47be864f11ae317c48a4df9825a050a4f6c5070a9a3e943aa89ed1bf23ed449489271047152c41149ed8dca3db44438f3f13d92a3e28f844a93db1b9438690051efa1ccc4f6833718be2a3a6fcc6e515a2141c2a68fa50eaa40144558cd3924a210c7b648238e1a189c283854d1f4a1d5432284670802401445488231e6e10a480c872098bf04bc7d78e73024e055406e80f71ec52f8e36985b7098914ae294852b06090ff627680f708c2103400a43cb8ef642f2181c5551e89051e097815702aa03dc1fe40cb9eea1d42004c2d30606002436a908701962bac55886cf079627c40a38387062e0c4c52d8abd065a334c6e5810117c6074c695821518bd051e181813d827a14ac0a343cb8012032c181908715d60b4c5588df915e615243678e4d0a260f2c4448adf1e6e155c86188c706122af47b9c70f0e49393609387551fc90f2e7ac84ef024e144c4448f3707961c2c1dc838d02790f2e09387210e4a189c1848af102821dec1e54df98a921b3c3ab870d0a263cec44489f11e6e3c8439083092186393456f862b14b52ed67ab86118e9a3de43a740cb8ed2032a244c4890cca1ae2065cbb50a82032c84382d30c22421c0ad8501060615b423c89271fd2235a5dac0cb210e14041818545176a15b423c8df8976b421c065830310a23cdc2a2815b176a27bc56e8127027a0c2418980c9157537e65da8adc8197032c4954bb582b63fa44f740cba10e0b4c065861190a6210c5da891e819724bc367908702b614042a0856d08ce1b5416982c1019612cc74688890a261c0c38489e30dba1b7c2ee8ab50ef60d443a88e591ee61aec3308fc681971b3c36a8303019637e466c40cb8d9e421c28085410ada1b540ce80cb020237e43088beb0b320f440e681d31ad234ec2e3816d218b17ac42487cc9bf3421c0ad8303071a37e446b50c3824e426e2ab8140a10f0b6445d508185b24292823c343072904ce0998154a017138c27683f88daf163c36b412f825e03cc0a94fe5879604fa7add047073d3b8636a8dca9c9b0c5c6fcc127027926b60798f5e932b1c0c15c872a9123049c0a0481f8bd6017c3cc88668fef116424d47c181ee3f923c6c31107291e1e3208e6a8e0b13e428189ac88071df420146119cce04040ec8bea88070f2c7d284e109c63d6a1e6c8910e0d0eee3ab83ba879714ac294835120160ee21ddc76712c90ee61a8874c855b153c843429795ea179456c40c98e1e189c39340818a1a124c2bc40098606154486482c105b20c0c84090c512560b4c865819d00121b542a384130aa215d47d284e11bf20e1c09f853b0e9a02041ce86cf09f2128c37084b310663a3444487050e0603243ab89f48193157c074832d107e39341e783af00622f8a040c9e915b21b3c8614009a196154436a90c921021544160909b0d9e03a42af85510aee13e425186e1058202040048993210e120c4cd89950ece0edc77040818aea2492004c32d024a03a42af855109f2128c37088c705820f3406580c90772221c41987050bbe178c2a4870f09660f2c3c684d9103e3e0442087b90fee053415682af0082020414b80090f0e18443e043b9865a0494074855f0946154416087b50fe620fc0a682af076e0ee41dd87fd0946231c2a4870f100a02040048787080618463e886070c2206141788239048a0c240a0812b03f635da84dc5750aee13e425186e112d227a44f586cf01ce421c24189c313da426c2ad83b71121432e2a888c7124143261c68146889f113c0a650c58606420416990c5155d431e2a8813ea10315440938141071a4202862c3030aa2231c1698aa713c637e41c683871f4a1b5436784e1027e14ec3a68ab521871d5c19a8e549bf315440a348c7825a0c4c0a043039bf20c0c16988c713c60b4c16c88c7156243060ad898c918f0b6418180c7118e1b84160908b217f1da449650b38a46228a84dc7090e0a1d9c3708ab29bf30b6484d877d0aa23e94279857506060b4c06382c112561b3c45d88d70abe038c492891f0dc20f32181d09b1eb2138c18185510efa3e92181c2d921360c0c1a8812702aa3d6427780f301be00cc85980c705a60b046fc8a5b14b229443b486e1211537e616982d90606426c093835102aa3d6427780f301be00cc859883d217612e401a8eff0daa3d5406382c1215e0c241c68f730ea21c2c6fc8ab115d61b842a486cf211612dc3b38f3315e2227c7a487290bea18942de4df98ed242fc5538aaf0d9e37e472a82eb1b3d42fe3b486e1211624aa6ccc32b03ce366285ecf730a523d1285dc1f303f209ac38a8752a17331041048d76a16f1f1c3d050b58c561c9a859c317045e08dc0a18ea10a5209ac3a9509ba10a0b04063909aa1631b3c57550afa15e42cc8588d6f043e307a859c1ff042a084c61250b1840e082461950afa15e34145ff820d19dd42be8578bfd043233d2857c20304023012856c1ff042a30aa855cdc1188208346bb4fc580163f12830c0331ce316e40be483d801a004c06f45cf931e056c4f244cd9ce207e225cc4ff0b9d0f3625183cd106620f4746883f0f22222408483cf0e090f3625184cd09720f3408487af0f22))) (q (ReplayFast.packedGroup 6 0x15ca351c50308ee227c45088431102189c2f2870906fa1a8a74fc4df0ae5131e263872b0d920e6c3848e9f07b124f67f1893ca02b151c80a48cb91660574465486d844621b2874c1ab21d103262a580c8a177021485d504b8a0a412a22dc52708b53cd627b8f34a1c7080c8714fa78a0a3e9a8aec76122b945062a091409df3172c77c4e4d8baa3932382c5050e093fc62ab8ff0a02f03e480b48598aca2162782c2651e09457e2ae88349ebf03b47af472b8a0e1caa8aec71106461cca86ec2d501e24372399c6df0e65456e37586e71eae3d243a74ee789523b9a7cac6cf1f2a12ca8acc53d08b7021c22d489b8dbe226c79043e180920f841e35157861603226fece03188e10946fe5155862e08d28a9c317073120de27a85490d9e1da441b84b6a2a338ac720842518b54146189812d068a41428a7c8a91e6e1c825dcc55517714526283854d10a941fe3b38e6aa02741fc67a4e79869e0e5a72ec6cf2025396e72d8dd70d023972449c5431cf1215e449914910ae339c0da8bbe85f70bec29e514d85be0d1c1ca51478dda451a6c2cdb7194608fc6c24bb98a162ee28a5cc3118960814611514991262f2468681a31a89451e07884f0a28b0d041ca5143a1b618ec30a874aa28313d42b650138a92404c25b472b8a9a1312391c7230a2e1caa481c90f0142240a7edc4ff1fb543b6042861f21d941ee282907b1f4d01561338054a27f2514196893ca27b1b1c2c850e78082439a89dc2b5227317440ca51378b5e075c0178178a2570744895513588422432899c7990f9543d610190f4a2631094538512f8baa0662896c6ab1e2144563f58290a0b30d1c1c74a07a22a05ba0f8c1f120b1280e503839d140544ae2e89129808e0662893c60b03d944962ea8194a24701340c951218c1218b288fc02d00e544760238196a237011c0c951198ba2065a88bc03d00b51ca68598728a20f1f1c0b44ef59dea441a88ad0b7011d444e3d2808ea20b00fc88251118fce0a3a887c03f030d44361eb85eaa21718340f651098d0e17042f551078082096c8824ec9800a3b22882c5c90309440e03f90eea203021418050ff91fa056c45a47db8fb60a2a87ec5d51d9d05a60118168a1f7021413181f6a1f300941cf8eb3012143de00e816a90db1684879886d0c5943162e090c4a1eb01f487750c58b364314879504f8c2617543538459209d43ce011816aa1e30fa476050ef8c1a090414787db8fb607b2874c04121d143b613581f6a1d70a3c7588092a1d3171c873c245051e3b267648184a1cb15ec2bf862ca1c701f411d81eca1c30edc237844ca1bf1b7c398c75d0e614376287811aa1b7184c31d4fe38eae3f8a1f5c3eb0b5a00c41d950d989fa11bc2b6502d8a8a15b2267c5030bca40b2225c8ad115e20b403b844b099e15b286bc4fd08f6229286acc331a0a088c6de50d3846e07d2868c0310b5a0fac1d8463f8c3216d4114863ea19f08a43c850cd80120e425dcc0d909892ebe51785e5144d224e44981b70356070c5d64893912606f40d28bb89127224c5d74cf99a2a087c6214207840e361c69081ff1b75081e1038201042633e2103cd0d040e35ca85fd0bf1a42315410a8dbaa17f42fc61d8213181542fe10f82191a19421e33284970d75420e53c8a20a103004c14f4cf5a10233d4612820b180933d61088cf4a103315c69182091b1141fe83f820d043e33ea83fcc29040e303273cc4ff08f239e280cc1a50356341277cc6a51e2139e63b98b069c9b09940ca4a25944a179c55949418b9e250267ac22319e9366600482de9ad7042416f432b865a0cac4ea4d3784ca3082678cd151826087469b48e59d56187c17b853c8e0f23943834c2f9526079c55e4c218c3e07d2600c06900ca0052449c1b119b51ec63d88c0103fe30ba3d8c209040634023d7cc211ad6085467847918b6a05da327c5d51cf112f62a685071f49042684381090c9e42fa230c40115d10f3e3a787510dd63d5a084c2d3123e393446b8009079e12f42aa82d90212213c4298f3f1086144c36484c701aa037409390cd01ee005477c838d070e0c4c18b815518be24844828085077b366448a41098c9e24b41e78501001204241d289250c9e24b42a280090752049c2aa864f125a15b4233846f125210141de90831ce50ef627680f301ee406423041098c9e24b428081090f62249a084c0e70f2200241e784bd0c9e24b428082c1124e24942a1856d08ce11ac23c8929125e0ef42fc83fb00ae04240638fae8f23193c4968009079e12f42aa85010f5e1e4479f88930a261b2426380dd01aa433449380f70a8600542b6846708d624a405583fc897b049c2aa84e3097a41fc7394f5d8dbe3d721e7ce4d0c9e24b400482d905a60b042aa83cf098a215406e80d50d92247c46b86e1024e3be4184831321022482866cf591ebe24c47968920a197150c2b650818e1e21e25c8c54308f215b21e7c2d30012393427190810a121554327892d0a02156416088d7124a39cc0938f591ebe0e1c1c58141126224840638f2d079e22aa3d8c54308ea15b21e7c6e101ce210c3d88fa702120f541e78b9109b1432628c84d8a103278c7398127070e3bda057c0af203302ac00a50058d7611643594fe5806600dc2624fc783361bac2ea87529ef342944964f6d8aaa21527b1c62914af189c52b4e4d8c9e) (q (ReplayFast.packedGroup 6 0x45ac59c877d07260d2c1a28a6922da1b3c54289bb0c560b2c70c516d8826190470f8e6b059618ac4c44b39818e42248b4814923662be479d916b0aa237e4537c54b14de1b3c5428b1323062ce28b5c4130c82152c189916d22c6228c537883b0efa3e2c735862b150945a68448af9029246cc3bf8fcf1f8a2e5c7fd8e1f17d6453e08388ba95f3422436a4a6994d21c3c57c513f92ca1b7c4afd08b12bd2a2627084e3057529be2a5855f12b62c143158a8914de04948b44b0592b624ec59c8b13066a1c12534cb0514d218ac49d50138c56404a784c5871e1142260a491b3097a3de63bf892e946715444cdc3171bf11afe6688ef284e71afc38e8587207503ee07d8f79146609cc4cd4e65a27e0cd419c893299af010c0374cd58dbe1c348d6499f99aa04045f4427384e604f2382c70d133d09ce3138551118e1c1420983170c8209cc004908d071a143473586030d9e422473242738c4e09cc3be8e1919ae39ac08186cf132d09ce8a786cf15de296455d917104e5453e313855f229e463a4cdca331ef203ec4cd85510e0a45cc0a0853b00120b0446382df22d63c2e3be834b1e1545ae38291631e76465c2a5916b12b646b436f8af4a2e700242a88413062e42341c691630c82143473586030c56420c733499b946603ec4cd813ca2d30cd4544918d1509266e3828317082619048b1899b22d6453e66a81031c2d3cee27c850513752c263708b0897ab384c68d81bd17a92eae081810717552936696818f836637720c5c1e1031e062c1b44a47a34626623c3c31721621e1a519c0fb0da925e6668919e81f71554496850701f6423409e40fb81f604f24adc70f0e1a2c6207dc705062e03ec313916a81f70c5c28385551df61cac2db813f0da61af42c684bd0612104c38284a907361b2432284670efa152c39188a3113e209c214851f0802256c2678a4d0ac23a4c1d8817d11420f041f483e709e2078c07d805110ae291c5198f3b12f12936839892492b7152c322846707360c2439188a3104e10a420084bd0efa141c2aa8413149a0ec4450895a949b15547f2803120e617ec0f18a4ca07f1bb43a84f7f93460b2c57b4a358e1e26d481f499fa29e3f8a26ec4dd0a7925ee51a899f059225ea72ec6c122e933462c4858f0c7528d616582cf14692cb6668810117a92936184854b22da227c4218a4d22e626f2526c50522d2226c2688b2d0bd2293266cc38d027926ae83c87528e0b04f40a491b30efe12f436a8fcf0aa2425c4638b9719b23e9427087050a960c2418b89ab05820e1c004889b1caa01d40a58beb196e040405c906f119d2e5e367892a93571b54382854b172e336470f810323562264451883b1356100445f89b58abe39724d5c9b51efe26aa8d9cf7911ad112e200846b0ca6112c39b51b18c3207d2205c77b081546be2da817ca35b17d438151ab931e45fc4be51a98ef6122277bc12d1ded469e2dc817a962f2c5c5888fe3234b3d0c7c54a9da34a0cd419d8a9ca34b2c5c1988aa4a3470b3c51651a1869e0e528cfc5b10da1102e332840aa33b363c6bc821319fd466e2aa853ca3070cd48c14ff386961dec1ca4eb58aaa2f8e5f18eb490b3052c65b45f3810a09ea244c3450729102e42c84890a6e102c2f98ff2a3330d14741501ba036078a8cbc3170279465623a8924a3270c5c11b5191a14a235a41bc103106d463e4c78997133a04943878335231b0f644548fe2a3171b3c55d51898d9e2aba8c3c333114945fe387917ea30b18c42c8501ba03601c2843d0870d65460e7f1870d1e5e45fa8c0c3351eb93e461a58f9083e309ec0f88278a2ff0c3485a4feb8d9e18ac7f550c1a18223628bec345200545ee3bd834507212c2636f8b08a2f30d2c1c74417a166422a1eccf371d1a152c27c86cf0966105c1ec4e8f88ea0e74747856ca2ef155440351758b721b4a8b9c31322da26948b8c899066a3cfc7f1516f8c5639aa8b6c30906260c5c55f854b0e1e1c9c8b5c62b14b945a61678a2ea2c71b3c5764417882e1c828abc0d9027942ce063813ca12311d44a74f358d92388628591629beb079c1784df181b24074440c88b0231201e096831502851a8615c84d0863f0a1418f8651070a1a844408806951b2a4479a8a8c9b2b17942f388f69afb035406e80148beb0ae439045ef8bde17d47ab42e786b61c5c1734aff8dc21b7c57f471b8d9e2b1a139c30d01910636139827903160634749871a85cf04b418a909085cb04ac0a142e385c636546fa82e71c410b8e1728d8905c635f2172c2eb05ca37c280ecbb90a163f7c8b14fbb89c640725facc4109622fd2075cc31083e36aa062c0eb018936d62708fba811b04ac206808c86f70dec1bc837306fa36d21bdd0b31b4e0dec6fd50b386ea0dbc6d2503d8a22046408d806d05b53fde4968f7182ba235a380c511177203641f4811887b3128c2a3884080c73fdc1ec406180c2000403144d18e0213443844f3588ee179479a4e7f8dc20b143678f709cbb049481e493b89f2397249bc35f0dda03c416b8e7e864b157c49989371276455c3878125080242ca190c321064a24ca8b3c0ef00ce04628b2c0d9027d458e06c8eb4a2c30c8c18591608daf161c36b4fc38d9e13e436f832922c23f8c1bc8fc28d47189c3518722a2c31b7c2a386cf1e453dc627c89951ee2422a450c50d090e) (ReplayFast.packedGroup 6 0x1c4419a8fa892f70d1c6cc4961806605ea45ac3ef0c0521661338ea0904700cc8d747878b0e162438e40bf817e0a820cac21518ad064e0c9819500a23c6a266c5071df63f7c39543b187d2222c1d84461811607ea173c3c11dcd0b8e755853c859f39440a58cb2857f18640fc418f862e19020c6cbab165903560c680d5172d062e29d814281f70e641c783450f0103560c680fb0aaa24b484a841301ba19143649149059e12f43be855510b2189c06a885f057e062c69688ef031e384c1c58ddd1c9e06d40a58be519ae32c20c5c5e71b2a22840c542bf90be104c33c86410b6638620c5ca31104628a206ac41301ba19143649149059e12f43be80d50aaa21643138679029204240c582bf0df20b8c8a78be485c70b3c87883e920350b3e1f38ea4857f104c0a488590cf2155406e80d50c8a12f43be81090316189c15f84bd0efa0e3c18d89310dbe208c7f189291156228466942bf871244fc704418b8c820c5c0c5419183220afa0c6c0fb031a0b8c167855121290b3e36a87870aa22164313867908260b3c3be8fa50aea39ac2708a6922860c5c17285b515f10b3e2a580c710b2189c16782c105ce157c36f870d106a1c1419a91ad0a0a2682173c4cd10b10b3e36a87870aa221643138679018e152c209846105ce39ac70b877d1bf2189c2a5855f059d0b9e209854b10b219e431386d508c21544063864122a61df46fc86270a960e3c18d870505cd0b3e17388350e0a0cd44d082cf146d1e1e209854b10b219e431380090daa11842a88399071e1df46fc854b0c4e0c6c38284cd818e0b9e31382e688c3031c1848313062e1c8c41e8641114631b441d8de706a6296410a82031a6a13346ce435389f23e2a173c9450e1e24ec4b042e3831a03ec42c86270cf2031c2a582e308c21e1c4bd870b0e1e268c09682e7062639ac3c0838b1ca641d4182814b017e32d406f883d1b3200cc3768353046e3fd481b42e78a9603ec0638859031a0b8c313897b0e1e268c096870b0f0e0b0433c84130c820c5c45a834505ce0c1483a82290c3202fc31d80df1f8a16142d4802d032e215c87f49a389722c444d18a391f163e1c825497b92761c844dc8a49113e210c82548b58cf2190418b8781116a422418d833f0e0a23248458b36916b19e43c084b9072a0c6c3828b17166e21c6387893a8f0f118417180fb10b2189c3c38a471c2d1e1e23082e301f6216433c84130c821e1c438834b12f6387c3a18e1b1b621a1c70a85a9160a44b2438c0fb10b219e42098641062e0e3a3c3c78122a50b8e0c680fb10b2189c33c80c70a96104c00484610f0e1e0443886411c2e22d45c0834b068a0b8a5c0c009071d22d625c83090e46228c41d8f8b15d521c633c8781001212e418b838f06960d143a182e31b62386c34384d111123a3479b8f8b0e421c3c588478780121e1c1cc4461831a1b52171cf7f05c61c3c49d8b0285c73dfc165870f127626e20c6c0fb10b2189c2a5855501ba24b428384bd0efa0634160908d071611845c082e32292379c729885f029634d465a8cd717d206d445a89010a0a3352171c0dd0aaa37e48d3823710e2469c7848627028604ac0fc82e2970304240c6497588aa14f2230c5550a0e423433c84130c821afc8a485b30c761864117810910bd063625e877d01ba2164313854b031a2e0423091491c2e217c69a8ca11ca6052c65a8cd717d2041c0dc897499430c6c382893088c32e042aa80dd097a1df40c6846110b2189c6fc91a7046e469c784854b22d21c1419a8143025607e48098a529703037425e877d031a118442c86790826190435f8ed5229216cc65b4a9b9c16052c650446190b20c4c313854b12622a6c382418d8aaa06346fc818d097a1df432280d501ba155442c86270cf2152c0a48413170245240c58b93071e0c6c3828e63128a22842308a34831716cc17283b1071e0f9c1f4818b00292e063be88590c4e19e42a584131d2a1afc784838f06361c148b482e5170208d40fd8347133a0b2c55a4b8190b2189c2a58b811c1e251451a8419189545a67849061028604ac0fc901314bd0b8e80982e314a5063625e877d10b2189c33c841306260c5c1c48641031a394c89fc93115370cd4490418d8c4e19e420981390ac203742aa84a90a963c2413990610a7a3aac89f88a10822021c0c689310e0a208c19a833b153544fe73b901a9cc745241d885ad052e398a844c641062e0e5279dc34b072d386618b8cb7845e186431d4beb8b5217ec582c58b0c752be611b822f072a18641a781fa94d3180c73384130c8245bc841485994d242240a491b315f221648b982c1018e366458288ed227d2c165349089029246cc42c82c1018e1df489f48ed86960e5242cd08914d22be40a491b30aa21dfc7e7909710b20c5c1728395172e002403a814917d637bc0048fc51b3202d415a8347196e35a40d4824511d921660a491b30aa21dfc7d284db211229a484b8af90ac22e5c42c8e49029220f47e28d99016a32dc0a58e55068e37bc09089030402367a42cc149070e20f47e28e55016a2162534c149236629a418b8b050efa0e62582c149236629a418b85511bf242240a491b314d20c5c59c916321123f142a580c7029246cc534831716722c143128551046e050c0198e9296731dfc1cc4a69a1122be40a491b3018e104c8b48f3b0c82)))) (q (q (ReplayFast.packedGroup 6 0xb6c252892d0a1e15442b9809d177203641f481168d8f104c4968551094a143c07886c71be20272363c4a5125a143c2a8857301e21c0404ec09d12550abe3638325106a0ca436f86c7094a24b4822850f0aa215cc35884930ef2027406a841312562ee480e80d91df637c476080310d92038408b82db03be05fc49285030e06221c3f98f3f055e24f241ac4a5125a4114384c77912611b1e252892d0a1e15442b98493013a104c0788df11255027606a809d12450d5e41a8838813b02747e1893085130e7441c409d81aa248c367809d05120c96162891e851324b4252850f0aa215cc2338a350822249451a8627013a24b425290450ef2151c27c84a30aa2228414483250dc2265418589208513189c2a3812d1cfe247a04ec6cf0dda24b425280f10a8e13e428785510ac228d4313809d0582046c08f80c7196a12dc799889f114d0276252892d0a1e15442b98467146a104431380f109f20a2404e835711ee0b5c08d893f018e21c21abc09d146a12944968551095e1b54376850f0ae61584209812d0e2e0d5c81b86c705ae2e0c8ac8a9a8d8f119c31384f905121044513409d894a24b428785510ae6119c27c8a350c4e0a2483b88a10d8e0272144c2890bce1c2204ec8f3013a23ea363c6270dda0d5c81b86470d8e179c4774a35894a24b48228779125d10462a3839d0bca1042453cfcb0e4520e627c854709651c267d087088f170b5c516464b862a0512324c6ed06ae40da2f0c5b30759104628184108b07144406c8af889ab1b844ca44d38a960c3c85a44a78a963d2a252c0d5161111b63c487a0885714342438570882312cc41c8e8d103a222445342e78bce134204fc6230821027623686270802152c2af81250e1e3d2c51a88991146227c26584d309aa1294253882905ce209c42186ff089a192c32484290856178404e809f0b0600943c54b7f86523f8a584cb0911752d462f28fa6966f0d6c8314b2d8a0e3bea58bc12d201929a6534914896171e7c3ca4b0982b2248a582c6ed06be1d4a57dc6ed06be41ba57ac77920dd2afe3bc909690831bb43a547b790821eda546c779101529be364914894d30e6c2144a4d83fe349a524c70d0e1e2c2a520c6e1058a1c0a51cc5a90bf5257e2a5917e8f9f213401f87ce92771b3c392487f86021184095853c906b20b441c46c789a221fc34f42e7880220a440284d311390a5e753813e8313161478640f581ea0b9a06ac0d5125a41142a88297071a37e48228297162e0b040c4877f0efa157c36380c712be24ac313908b127620d4370870f15f5257e584895e8d8f411466c82978aa2425414b440f83360f0c2ea8464852f06242a8850f0ae641143bf877d052e292406980d901ae1b1c207806707de28e417280149473031c2af8413062e0e240c78a6f19623d8c2f38a38881f41143be877f052e292406c80d71482143c08f80ef081d290636a80c70abe104c18b818f02ea29bc6588f6312561b3c5f48d350372385a363c55f208a1df452480d9018e0a5c3bf81890d8e035c526850f125e29042b0810b0c06104c1c78cb1223e0124023854b0c4e29a476a8ca11c260b248c44a6994d22afc54684f0957f34b470981a11ac12a366688a5d0ddd29a65bf8b7903662d4252ec58516091b1e822877d0efe0a5c52480d901ae1b1c526c413075e180c063855f062e063c0ba8a6f148232c47b18a4c9493143c08d811701de29240358fe6949304f4822877f052e180c2098a690312143c08d80ef022e1df418b8389031e01cc0188a4908263d8c6ca8a3894932bb455f8af514ba2b5c19a8e4a852f154454682971492019406b8f6494930a5c54686c78a1e047c07780d7081f15441728fd2852f2a34063841314920624822877f0efa154428785730ac2157c18b8389031e04e4207810b00da019424c8a6f0e163d8c14b8a390d8e14f47328b8e94733994727470b881a3ce2363c533165917c62e685fa881f2a3409c8413208a1dfc18b81891dfe035c06980c714921b542a8850f0ae61df42b0811f09d213bc0778b371472402c5378015081e1c2c7b1893b1255103e29e86c7081e17c259bc0d709322cdc0be81db03c617442fd4b3781de13a43c38f39081a14f2546c50f022e21ce81780691fcd06262a8909518da143c82285510ae61df43bf90dd031203c416a811f00ae031c7c784670abe0e3c18d8347028604ac59b8cb110e6019c79c48738bce1b543018a8d050621cc6f08cb78d9e2bba59bcaed15ea152c59b4cb5825614d44428f3898db143c82285510ae61df43bf90dd0312035c07882d5023e01947b24b2d8b9a1e1c2fd418981ae034c06382d51f1e03c408f855f08260c5c1c4818f165a011c0c4817514de447c1f483ef1ec632c42f38a4d949a31b2658ca2b106a28c2636ce13189210947064a418bca179c51f883514810626078811f00ae157c2099077031207445378f63151a0a5c727833106762b0214bc5e5052e20d45694be58bd22b525d5c2c915612e067bb8fb287b3157c092870f07b12cde7f184f923492cb615e82b70dd20a8258bc38d22ad2be6839916701b215547c24a6981b22ee480e915700620e3408b4a4981b22ee416c811700da00c480e4a4780120e6251cc3e907ce078c51bc037203d28a62f389a093730ebc01a813c93470ebc1d68ec1006216b40f149a18dbe) (q (ReplayFast.packedGroup 6 0x43560fb834103f142d613185d11d9d42a61f383ac8eef143c2bc47758eea1ddc3b9875d164d133e267839e9dc73b8c0cc805109e12b363b58acc953f1da43b58a9e9deb3bd40b650958b92067c87340578ed6015a849c00f001a01ca844c229226d41d6007800d00dd41b63409120a0d719fc89043f1822a0fc403a43ed87da180a831c5a5004e05b2805c01f2016017a82fc59b02d93f361548fcc8faf1f5c3f0904b830a00140f643f58a223bbc00a806707e9412618b8f44a0731dfc84b503585aa4162819c11b2072045a813ce21177216dc06c85550a16045c1d88644910b15943768884a04703647d749ed81b227b280fc2b10535033605e80cca02b068c0da8d489fef3fdc49148cb91962302518cbe107aa38b23bbc77516521d7c59247758ec21dd43bb8b3a945f28bc518915f1455030614d8eff0182046252eca5d1e213d561a08f54a027035c8cb500ba26600aa383c4ff0e0d3fd642f817b0b5e0fe27efc04703353f3676687b3221e160414c4fcb9daa08d40ba4fc389f213fc5754f2789fe17947b58f270dfd3ea60768f589f4f00bc76b4d959b2a3f5a7d1c08503e536563b483510eae2bca440cd95175e17a456b40db8a16036c4404fa1824a03a4196814c9f1b155c202848508ed3e2e01e8f878032017a602cc05046e21641174c0580663b540bd82350b0e021413381fa832b065460245f383ea17cc0fc4f858c4207e27bfc77d09793dde16a8f8e91233f5c44883871e553dbe11381749ed306dc8794d2380f6024a020c041048a0612110cd031a3206ac66e4155824e05520cac2211a46084c0ca4d23844230f410f90d4844308841118217186530166918c0517fe089486a4c0584363012691cd0f181a08646914f658c4207d27aac311071d1b6625484ab0db13d2e6b582dc9e87049c8494f0d8dda1d4a77dcf170dda07ec310874a9c331dec70c451d8a3a0532752c7371ede114274fc0ed02ad3a7638b874a9d0b00642ca84251cff0f541cf42f985f20c0214ec229235d044e025804f09e2044c16e401185360a74008858d0335398e31181f687271df41c948f78a8a1db447b4d999b320b7222dc53908b538361a78e0c9ca713d48544cd389ea334a728c4f72029393e288916688c3188c2304e4b8a0640d23b1c76321ad0ff607983fc87bf13dc1ef4e1b8dda412270cc34f1c1a199c83787150d6e18cc7ba4e158c6e123c2204e13846a3b541174c05843a3012179c2f305791c9e3868726858f0b1c4344e0d8ef641b269ac06d0a22402c08e4cd98d92388438d4cd78a8a3c8266ac88500e5118e20284628c9704b432548138f5a204a669c541096523de387862911ed13161d484c499a320441d046398aae18e411b85bb088532d63378cb1880a120481947198b221c647b44ca18dda0d2c3a84c6d8dda0d2c82f425f83ce097a5c1cb831151112e2a1844a97d3036408b481b9eaa3d221edc82b10360f6a5c7d15b0e992e0e7c082f096ff16cc1da4b2b90961f5a422c84522212c6e04e8a429613217c11b4b078dbe3ea257fc03302e900e628880db00712be61628aaa958706a48824ab78066469a1edc3b708d20f6a54dc5b30b622152227c471076e02842274a49947216a451e4a45813a2b1251ec58b0c79105e3708416946b22ac42186fe944f186417b498f8dc2104249fcfe31e860d4a49ec5570a723f3474946518a72050a227c3310ca2113a47dc6252296084410e8d6c91ef0c3439348a7914601dc7b5488f8086005243ac4f920d5048e367812281c3143c0704871803a05b240ed023087920662938e84900315243678f4a8a47148c40044d18a9e12442b943a7809a02ca1abc39d06ae057201cc3a711163f9401c44c7957e19941e6c48b0a4e14a422f84eb0e950576234902680af05247fb836b02ba015c49883cd0a1e249c070c54f01c10d4e2a48352879b2dfc4548f371d1a0ca436f805702ba0dac26383cd09a2152436783531e463d2c0ac80c70612263c096909a89a305644cb44c782b2264a1eecfc51ff503867ce80e10ae50f3632284bd01c312443c1405782923fdc0ac815d0abe249c45d8fb50a9e143c7ce89250ae61de42818467090624bc49485e5076e131c49584a300ae0384078891f0dc20b141e640578d9e15241db8503103a1344160811b023e031c02b835310320f7240ec5490a0622244478e8d103a0d4c7d180c700ae0462263c50f0ae6119c28180d9098e0b041628f8d123d20e62a48f4a906b20d459585e9148920d62f385e514791fce2a784831d3e1b6a267c80f10e9132e142892e894b120c2b940f5a0e603d46be44778c6e1102208c4ff160d0f861f08fe701de3a72157c77905590646376819082bb0574157412388ee104206ac2c5059a263204ec4a5125a143c04e80d908262ee42a885731df616dc1d8811901e2045c16086c907360abc233904501aa1fcc8b2813d024604b418484cb15962adc56184cf113e0322265c55f0ef2122c57f854b14921c9444c889f10861c0c2658503100a100458d47f38a1e03642098bb90aa215cc77d85b7076241cc28786c782321a8e0778fe6855f0abc49684a50a1e1b1c04e80d91df604f43648309125e1a8c49246c78d8e1294496850f013a41cc06c902f1fcd1b1e36384a501aa104c16d87f3013a2ee480e80d90062045a3f9c0d50d8e) (ReplayFast.packedGroup 6 0x19c7cf80d90daa1d547ee85690aca04e480b808307c6033c6f08d13179a06f405940cfa08a1df428780671f3e02d606c8b9681071b541d840678aa202d4063813f010601ac0338e92819b15948a34083816a031c2a8813f0a6a41143be850f010601cc819888505b5020e041801b208a1de405a80c70aa204fc09380cf0c0a052c3aa850f0ad2222c018809d106a03346e2892b09623b82066d0450e8600c428785511116005c3bc80b5018e04fc09380cf0106006c096812b0a7204f483c877d1fba104c2418443019a16142c5863d03fa163436881630fbe1e945cb8099188103363a08743005e00c4445800b0a6a159406684f101e240dc06d8ee3045609da0b1c5850b16163431e86d103fa08ac5cb8d771e0237aa067c083003602d40638551027e14d47ee90450ef222d428780ff0ad2159461d802100f6097420980910f46174c0b1814b1b8e1d041ad8073111600c4067892a86b703bc441425d818e13344958fef019f373c25886d51bc102ce468809d11f1020e05a80c70aa204fc093812b0a6a3f748228779116a1df43aa850f0ad215943968043010602cc039844708b2120c22b8239005e033c3a0826704da13c4087825d031230ec6d68d451bbe35cc0d085c90c1a082432e884b0fad097668681898c0a027441a40cf818e41e4582875305b636d205ac0cf016a03062a88fdd0a1e03647108eb5111640740c486bd0906030205ac6d5172e033c05a801b1fba41143bc88b50a1e15945bd8de1199a035c0858e990c0a052c6e5874109e2012403940cf9fba41143be850f07ca0fa45dc86d5019e2e5c666810b022204e412e8922819f143c7ee83e917720f9405a801b208a1de445a877d0aa204fc36a810b02220dbc5cb80ce84bb15941bd874109e22dcc1bc8b74819f15945bd8db10e7213c429b87410dda1cfc6e580cf1bd6052c1b9825d13b102d67ee90450ef222d4287855100860d6c1f283e9090e2ee404186d5027e042c1b780b5010e1ce41d8cb9716f50dbe088810b0aca3e6480b8e731dfe0d8c3a0911b09e22dc45aa8b7916e60aa4512435b8086447c039888b0daa2e5c66640838106049c05a410d80f60432190c42521f1043611185a1140d036e3029083021a2ffc65e8d09125612c468986d701b607e46878227842233ba086c5390a6a15940868443044e088c1058c37183e239417b8c3f0dae19ec5fa8a85165d089e6e88c3d199608244958d7509620bdc36b8de6821b289c08683650e8609dc0cc81f18b0a28f2086c10d0412052c61a410d829635c206dc6d71fd9033e3a9827b0bae44a200dc0db208a1df43bc850f1fba159400d8c990e8619b4337873f1926033c4ba8bb901b20464351907307521262067cb471fba143c06684f1021e323c1b9810b01820c82066c3e500920f1a060c5510a1e2ee444583e08037036c11c90450efa143c2a88fdd0182326c0c486d5095e2ee406c8eb50b6e1af43608c8d0036222c1d8848307c1006e63a80bd01fe2e847cf81170036067406787ab0f5a3b343e491051902073c0e38c9520be31e2060c0db0c8e41143be87790a1e1b24710916319b2089c060835f126e19246498f9f06de035c0698c9103e20c62060cba10d92388466c810d191e03fc06080d7019903060608118844f143c06d86c91c4241143be8cd9021a323c0889079160a089a086c2c506e646241af8c92819b191c11c82db033a03346408277220a1f443e2810d18f2075414e8c950cf6325a086c5a510e103360ce81cf038e325463c85e5003a417c3e5879900c10306323823901fe03c48c482c5191e043408782db18ea0d6c5d080c1033a006c64680cd0f561eb476687c9220a418c64081c718f1089e43982da81b744445a390450efa143c2a88fdd0aca089c07886ed1d32036c36a8c9b19b2015c16bc6cf13dd036e07887011f1e036406d82d719aa0462113d0450efa44cc649822719220dbc09e80d906431b5438d8c9a844f41143be9133168e1de428785511fba15942298c9906423204113853b027244fa113cb47032644cc649813f0632245412a8c8708c2089c29e862103f6003c0cd8f1b0ba2043408581e286431544822877d2266324c190813f01a6036414d86d5191a326c1559188864341143be91331926143c2a88fdd0ef2114c64c82591d3e14ec09487530dce0a8c64682ab15320c844eb445399262d1c2b2873b08a604a409581390602321c89f8c81152e0a6c646513f8aca3f1c8178192952f0bac54b4453968e04fc30d853d1dfe21fc2298c8d190e19d417585d519022a5e12782ab152d44ce81b8e9906c940de07880ed06c90d6e1ad827b206e36d481481cd05b544462a8812d027e03644bac6d5172e326a385c0d301ae01b403280150e16102424c414f829e25d287fcf171eca30843a550f3813a2a8271dd0f30df61bdc71d50f39c921be471e43df873a0f7a17ac2f5054143c62d0822321e5195e1238656950b18ac3138a84894b153c25250e78efe020286bc77f05591ffe1998da70ffe4192745c34d071d37d627e847512be373674590ca9b4f1c3c1868df4905f20bc6d383871b65369e6e6882f871a0e246d347bf9e2a14ec80b44d789ae114228ec55f105620bc26c87bf0a393f762878fdc9d2303e4739463381de019c74845918c661642266c54d11161332398c70d0e61))) (q (ReplayFast.packedGroup 6 0x3b47eb80b31d32026c1b9892906360d621b9c0c5124a0dbe7eb85111e560e1c09e40c5818a248a1acc75f09fe11bc1ac90e1105220b442788ad0ada145c399435989fe1b7c28f851511490c961bc902315d50c2e2578ae715262b7c8588ad50ca60d5a062c0c51fae0c6c09e902306120ac606d892a818b03b47eb82b1018a0c2c81e836120462bba185c1271f362b4a062c0c50562049c09f8fd70ed2155c2a0830b064a2b645678fbf08d61b3c57c898f15550c96076903d06c224c2185c0b301da2ba41d48ad0856303140598127079213f409f853f0aae155415883590ed215b44288f37064a2b8c7cc830a86b311bc23a8ada864b0dcc747430b90022ae2158c5550aae0f245728add08de0d62062c37901da049c5798fbf207a2ac456a86e1058a04fc281853f0aae155456f8aeb073a1dac7ca40b386f23f5c18d80ed1d32049c05880b301560c2c39680c505622ac479c86e50e1a1d5c7f088a911563cdc421832506ce2b247f48adf09a6296c18a8f3d1f8642c4520432581da0de418582b11d3202ac0598f391fae03143ab831b15621b947f088ab108622a479b8e8d04be2bac2a48fc3216221d47908fb305820c245168117218601b41b78ade85630c2c3af80c506163f5c81182b106360c941f142b192461134158892a889b0c2c1f0cfd706360f8439988af00ee13fc81643e18e1a0c2a158c4ff06161b7c7af80c501da3a6405580b30162248448f891520ca3ce445488ab10862e5c43a86ff1f660b0447782b11d1a334a158c5dd07360f4469a892484bf155406c850b112103161f0830b0ec2097c798830b01da3a6405580b306f23f5c18d8127089a2af479c87111e56046416082b10f16408c0628fc3002a2c1c0358be4889b097c7eb830b01da3a6405580b306363ce479582c120460f8e49584ff06f5097e1f0830b0ec214444928f310616097c388892084bf0c2c36f85110a16137c1f08f3101da3a64058837901363f5c18d8733115a22bc3f18077125a248449589150a8245043b18467232a24bc4938f8d0db62414323827d04bd0f867eb834912450ea67df903c861724c47eb83511f323efc1d489231242247c185870f0dc20b141e2c87907631b247108b96875324b41bccfdd08ce1544822850f01da3f5c18d837909a2122c249877f1be20ec41e283a905823cac063893e878b006c49843b1958e0d6456e43a9a08a1d547eb831b09f20dee36786df0d850de67bd827686df12dc1448703018e2b54160850f1e550d661b9876b0a962b9456983b70802140c1b78aef0e1a1b7c808865315220de479188a5061602745758abb13de0d6478f437986360ca47eb89ee86df1dac209801b15d6432c427885110a620a479b8843113a0dbc52086471576192455743738a961b3c5728ad308020edc3b5805705ae3f5c0768e990636026c2268829105a213c45690d91fc642c400d8cb686df129c41c8adc86bf20cc414815c86b700bc08b4299843a2f6a142c4bd0daa387a13bd04500361e0a033c0671c4109762ab904883733eec08f41918eaa41120c3c557100d058e2ab86510885044e2cc8e7e800f001c00282a9053216040c3410b8b921834129904a81b715243678f82819f1dec57d40c18f7620b43dc855f076e02848648450816703bc807408d9d56186478381f8810f126c261849c80cf3f7424680670da9020e18589e480d327a41ce89ee80cf143c5dc80d901820ea4363401b803641143be89228037006c034828500ce3f5c1b1891480d3006c822877900d23f5c1b184cb152901a682287790073015c474401ba08a1de400d8039010e044408580d30a1e020c36a806900ca1df42a88fdd0aca3a4c38580b316f636c429e808d0e7a39f46e58da306e60a9c55440b38072006c0418b96811b159429e87390e7a39f47c94087803600e403480651fcd020e03680c08073006c822877d0ef2143c2a8808d01060364710902f027e04f478486bf025604b474983191fca00e41198e7703f6077c1308265205226aa041c067011a41143be87790a1e15447ee8565024e3f5c0768151027e405c1b187410e7a047c05984870106044c29e8087016d02ce076812702a23f5c041814f09310236822877d0a1e15442b28067024e3f5c0768151027e405c3a0873d023e035c06980d90106044c44a4067a08a1df4491805d80ae235a00dc067208a1df43bc801b0a1e0b6c08f80ed1f3e036436a80d7208a1d5407f8b97188236c45e6808d10be3b546e9805d1bcd02365e6856902c6344c7da81b90165017600c859f084a023487c839f000a205c3cd805c811b0f241ea86031bc1006e28790450efa019c7cf80d90daa034c06b80db02f6217c76a859300360f247fa8eef00f2033c6208dd30642379a027ceb3012d006e822877d0a1e019c7cf80d701b603c4069855100360b9400a82e502f616242c381431f9604b475381fb06be064200dd0450efa143c0338f9f01ae036c0bd85930b0a217c76b80d90daa034c3bc8fdd1ede020c066808d09320f1c209804f00362e5c6208de10daa01ec5cb8bcd1ba60f5487c408d88ae02341e2801481b741143bc80db0a1e019c3be8f9f01b21b545cb81638c0637846898bcd037a2eba06dc50f208a1df40338f9f01b2035c2a880db0106050c066812b07823f4a06dcfb50dda03c428790450efa) (q (ReplayFast.packedGroup 6 0x91c69c46c799b6344412d8c788d8708745fd8247181d1b066878ce9048a31f235fc9010eb223f235ec19f05161fa43e387890af705ac2bd804087fb1f9c148410d804e359460e810d19090b46135910082c3172c30f826906a20c0433b8f19001a04c405586a907fa0542010c0210d0205240978ce104960a443f387eb0f3e174c774808f0132058463b8079084a04046718bad0062223a003c19f0b42001c5fb8c4d188a009c154810302d61fec1684007833e008c87887c30f961f1476687b30f4a1f9c14a86931bee3874003808e8d470f542cc8cd10fd11a263678a1486b320ac455835881cf1b84073883e8cbb06046b443278ca60c9c39b465b9ea213bc73a46598dbe13fc388875f230d19261a78af48c4314247b6453f8d9e14fa066c511019918166c78dc3040a390a2c6c72b20c24522227c125089d14fe3928f371f5913ee27a8e8e89ef0d3c1c844298a7e341c67b8203180d0f6e2a584a3073a13dc4da8821106610a438f84b2818b0e7427d80c502ba04041ed458180b22f9a2afc1d71f4d14fe29f8215041235c229fcc3503fe309a290c61921f5147e32c857f0cb51476344868b0cfa376228bcc4f0df6319a28ac6352309142e7658f4e8053165c1ea80288a07109462e44fd8d2a0a5226bc60b21c513563b3812289a7154481c44cb9862300c0ff8c22898f0c5c59c44b586f204fa237c34d12290dee3ab837a85df0bbc0fb858f053d11ae1899046879b076c83481e286e722b4416815c86b30edc238864d151e437a1abc1a11b5908f604e8a7e83231de426340cf85aa40c2060c50f0efe4102040c4f90d9e1352031c75714be0d64040823d00c5020625a83730eaa0204485406386e6100c46983c9096a03041b98403019e1d54031850f1f3a12f47b08529125624340c88e0d073a02e44818c9e80c7243c2af83b70a0612d41b98755097a435c45b892b121a038c25185470d9e018c14486f11f2d08f625a866506ad06461bc8fef022d03063aa80cf08de030426581910dfa1bcc3aa8ca123320dcc201808108d6157c1ab8907047a03a416580a1130225fc7d083b70f72136425184bd130d0d5e1b98755079a2afa11eca6505962612060c647047a132c33283730cce293c37e86f70de61bec20180cf0eaa12f41cb808121ae0c6c1a2834b018229cc53d8a8114ca0e7416582c9130a28843bb89a30d52373a060c35714e2272c5318a6d014203a40608fa086af0d5c26989cf1392152c03144d38802156c05080e909a629d4535854b09461c3c09287b71f41134e1db851d02b90d5e530835714cd132e3b384ca899b153c7ce44cb819e1d540c884ca847b08f425a44cb93120b2c79d8ab2896b1d9c488446f9cf2293a0c8c19106e508f61b98755208a199c1b984030cca02e40678755047a12bc1cb834b08d6240c2a885770daa1aa437d86f7196508f61b9823d1efe261a11ec75506e6199c52784030cca02e437d82cb120e1bb4785834b21fe14a423786a9047a08fc1248d92847b32bc11e8c8a890f3f94738446f86e61d542bb446b938e259a031c4f7073a11a41db806288a7243423a890a81df03bc08f444d889a36ac6a6819f1a2d11362268d0b034e3392226c1a10366350a163c0e7058d112e5e28bbb033e2ec2089c01f02250fd61a5903f0cc2386a1f6cd4f036e34fa1f1cd41192209446b743e1856a44921d4c02d01bd0de601a83ae86df0c4c8a242cf869a317a067c3730eaa033c1b7904505bd033e3b58a55059e293c3b389110eae033c48942cf8ed6295416a897d07520dcc3b58a5506de1d547a383e106f21bb41a58f0b0ea214a44878665144212f42bb8fa50aea1b5422c83ed14f22e5c16743e18eaa27343b3875713a231b44e943a986e61dac52a8f470752028446943a9888e08e416a836f0eaa02e41d4837906963c2c2948767138a2884488890910160cc403a890b00b22e921d4c7551e2e0de63ab891286e71da452d436f82120d621afc5510aed0d663b58a54864b0c942378faa864b29dc2358a70852f12f4004410f8b521a9431e402980523bb205ec0bd1f99034625880d080df0114087806e817f02fc14b430b8062410a12fc41f1299034640980d084bb049c86340d39ff604fa062c35f1ca102d680b853b201102ce794860081530de4496825d124a031406c892b018a02cc06384f50a8202d4233846b124e097c1cd84b51d1a22240548fbf018a247c06989230ed203645cb8a40816b031406387692282214474680b51ca502a6054893081a702a40768f59126102a612e89250eb20d64069830b0a8213d40598fd70636248c7a38f5f123e248437287110896229423380a881a7031406980d701da0c9474c4359816609743b2835908ce11ac492830b09ea1504054c30b018a034c06b80c701da3a6404d8fd7063602a448a89270ca6097c1cd84b5106620a479f87350e6e147c26b43598eca0f82192c0a912290c2e06280d9125502ce059892884bf034c06b8ff107e90976059892908de031406c80c71fb624aa062c0b306f203b40628f5f1eb2097c1b7825d15b22bcc5748ac115de13f42a2846f1b2a32dc38791411d1e21445718f3720ba430a12ec0b3018a0dbc0768fd7069a3d647af8f4706f23a6404d831b06b22b9c5498ad5157a0c941858757076e2324329825d1d4a296c29087fe86b3) (ReplayFast.packedGroup 6 0x3b3c5a2447d8b521ab42ff4451848e2b0a1d6c01d036a0ea43e688490f9620c43cc87a50f863b342b485a503fa2cf429884a10952149426d8b650ae203945b3845107920f4c5b185ad075a104c2208b410d5628e404985bf0ba2172c0028b5316d6091c0c2445185762d7c00e81b507521f143f387cb0f3216940fe837d00be2d1401f8b53039e17440588ecf225a2dac11c8b690cfe0a3a072c1b5003a166c34d83d706fa17ac23e805f00c211fc2e085c50b86141420080e509b220ac22844dd89520f241ea8b63086a17821d4c5a503fa13740b54111895212b408883a88b4b12a42d286d516d916965ac85a5042a2d022d2c4a90b1f1b3c52c456b895616a482a42bb857613ea267c5350a4a04fa1bec03d00bd0aee5a084a90ad62db415d831716b20df438d42bb899e0aec2c7837d16b10aee18982ba899f2dbc2678062857712ac25682a116ba0b0427384e907122d645b082bb042a0a9c528458f96da12a438d457982ce08ca2b5cb4102ce11345b48223046611345b48b410a62149436c85b716c6110c761451d8b561b6227dc5350a4a050a26ec5930b4a1b645b644cf842a2d62265c4db09b908463cf8090841f080462b420d841a084460f820f1865084611282111add083661e8d75041a36f2262c8fb2296080c6c0446f91f636ba22dc45b042a08741018cfa88b7116c60681ff1851116e102821717f911362d886d8889712a48cd43fd8eae2b321f8c55710390fb6275874908bd0f861ce8924878f1dac3b38aca85fb0b4417dc2fd05f50ed626583b51a06080c67943b5842a08246b643678d9e0a221abca5712210cf63b98f2682631d5c09841198a92046217cc019222d0bd63ae8ffe85571bb487f42a3842a3da2143c54309f501ae102806a844308a476d41d984de0f82087c613021d06ee0ec83f0834f1d5c7fe41a5839e44ea0d1c26905f10686298845a813f08ac513408b8116027a0b0c08b1cc5054630f887e8263152c7f5411989f23e5208ac7570e0904363ac8cd680a3427c0cd80511da103b62ab8555076903ae1b3846f06d102c613890fc80ff16840b5406b847e01fc89340279a3e346437a8d1c8043154c2624007800e0c5c0ce82f5062e009c1c3834903e607e430f827b01621864303858f0b16161c11c80ad002e3e141c6800706d601ac075810d004203b408a8d6518360854031411581da0dac2d0821700c605bc6b387c50d020ff2086c38d070e184400b819d021a068c0cf81150b4204646218ccf179e088c01880751d5a37541e487cb084a414a08cc11500c6088c5cd8c35187e01d41f8872f0cfa0fbc35b85790d8615ac59d41159bd22f2c6f28dc900ea1cbc1f786b70a3a2592086c611047204bc0ce814906d604340d4811900c604541438bb71a5234cc03a872f07de1adc4b2411999e2241208ac611033a018c349821d180e303c39786d712c904366838d111a1e34542e4867d0e5e195443b8803067a0a9415582a31a0103ae00b819d10ae00c403a83c9021a04540758d071a1a2ffc6888d0f1a12345442e8595084a133a08ac1a5033e377461d82211bc5043601080ed036e35846b1821700c503b66a48d4704423052075c1ab1a62302c36d8d2c80d7002c1c3819d0ace03b47ea86c700d614d442b83c7022a0462013c1bb000e051c7f4819d062e0dac0138389069202b40fc85870b16186430f86c702a211340758021026234fc65f8d47182a040c111810c826306cc6a88c17042e44d2010ccdb19d632e46748bfb043a0082075c0eb0261054635885fc826304c40a88d03197a2ffc6878103084223120a8c1a71a36087460141318262069c68d9135180504c66818cbd17fe343c081810d8842260a075c017028e06740d1819f0342112c6d78c31006201d42d082231b520f241f7816f01d63d6a013c147033a0e5c237834d02c246c47d181f30262054436080ed004e41d40319015174e04341228bce8443088c03141bb800e067418b82f4835f06bc0dd8e7b038206fc5df41bb835e2eec69f81c31a9d06be0d781bb035206ac5e941bb835e2f140d88dac835f069c0d781ad1791051e0dd81470442069c0d78d0c83770d5c1f681b3037635121abccdd19b607046734147833e06941ab40ad825e0d2400a81f3015a051a377c5670a7a13a40a946db843a018a1a4c00d010a051a17ac17702ea161c00681f8800f23bc003812f0692021418b8fa3015a005408482f503ba00bc0f042f5862e001c1a48085025e07e42c782f5062e3aac0038349010a3e1447786ef02120adc7558fa3010a3e142ee8109072e1d542b380a9024e39cc36d84e91c1a17e429e85570dfe1bcc37e46ff955a264c571907b15711bf652f8a5314a241ec4be46f3924224b46fa89248de3168487b46ef8ace049c739855109d214f236dce730f0213bc85d46d7872e1acc3638f47059e3662363c0ed00d6180208cc11b09e20e3416a86110ddd01ae288806b02311b0e61c8c09042e318a1a4c155000f0c5c1b5846f069a0d241c38389236207d47d181f31842161c2c7800d00260a8c003817d0d81001e0038027804e085c1118c15187e096c5f64027804e351c6f2825b192d009e10a8c1b048e31aa003c063021a001c6f482471cd1001e2d08007199e37b464e80271de904360868cc0800f091c00346c18d821b1c361806319da))))) (q (q (q (ReplayFast.packedGroup 6 0x934644473f9786362c39cc4511a791cde5ce8c5908a23062100c2011b1e086461642018406080462e4735a33a1cd45268dc28e6b428c1008d1488b7116c39a8c310436312a39ac225043236ba22dcda5188e0874701433383a60e62192c325150629ec23a8a7284270ccc67c82130432304a199cc5d1a4e08546e1420f88b62a744f0833314390836855820d18b6080c6c6420d843208046154205841a081439a8203041d1cd61028d89043230a2102c21b043a08146124733848a34f22fec5fd13a91cc601791ae88b72a744ff410188b604040818bc088b72ea40838cc48417116c10544c583ea07cc2c38ec488df13142374487890e2152397c1ff042a30b236dcd151af2082462142278c261a9477e420b8db6082c111822684172ffc1058c1e8e5730441018cfc8e3f304c68a820319fd1c4e2c385891fb207e2385c1cb1d791c1608481e28d8b33c410b821518dd0c1625e904501bd0bfe17f86c506091c0e47f847911f1062e294818a8e031da43b38a4a815702ac3e046ff8a6e1d1c23246fd8f0615da379c2d91802045a34fc73110fa1a7a36dc45b1a1e35d41048c3c85ef1524386875b059a1b7c3678fb110e90b8e17b82e28db3452444b8b2c8daf232c36b815f02b2239a36bc94902b62372363c26b0086116405b46c38cf64482360c59f004a0e7a05bc085016d084610887948d5700643e741a3834644f22fec15b1315171655b813c8b8719d45da86708b5b072c058422d8b6a08b4737456b89e62f8c25c45258eda1492118c23119ea018a065c7130e2a3d34065432b865615ac4f145319c4e14c46f945ab8ece16963b48af08af31c4c38a8f49019515ae1968331151514c61758d8e8a4b11e46e680c88a473954705838d1c49147654d86b309cb16b42d5885489bb08bc857806289b3193c6af44cf80663b5a128c25104ae356a258cd4104b636fa0d8cbc7036236ea256c00f1db912861338fa2892b148c178448f84720a3a23fc757165111b62d690a8889b0fa47f743ad9d620a3a1d4c6810c121094316430784ca4472179c1ab02cd07660e381d8857706ac2368166854b003c18042a183ba051c510427d8b2a18b2119c2b504da448a0c1c5d504de066a08ec1c92239044630680bd0d0e17043f0884b0ca903963c280bd8482442a049c2410c1a07b43ef87a5012500a60728b4d0052157c0728b4d005200bc29884a90a4a02f45b18b41023a2db40c1811103a62d2c76a84b116d2110c2128adc830703945a6811d16da2d9c37c8b5e823b12ac25490a6817b12a40728b4d1d7e00a41f48a3709f614c42928441045a1872014c0e5169a13ec05e8b5f005216bc28e81d5034a2db475e885f12c2005c5a081fd045a2d8c5a58b69084a0e8c082c8170f4e0262014c0e5169a13ec59f8b5916ce070c5a0802903fa08b45b485950d2204145b183d51d0a109440a886f10ce43942f5410581ca2d3429884a90a4a28dc75f8441091e24ba014cb6701ca2d3459f84e509b618745b183f907aa0414226882316da00a45a5410596c62d045ac85310a4a2da4221821d226100a659f80e5169a02f45af861d16c60f545ac81c3095212c40148a3f14ea203400481c71d9a2c745a9827d109902f605e8b67167e03945a684fb0582060c5a5810509b613a408e8b59095213941198a371d7e18741fd822d091e2da434888cc84672cfc05e8b6701ca2d3416081831696041426d84e9023a13945b183f907aa264205ecb3f01ca2d3416081831696041426d84e9023a2d640df8b41017a072c5a084fb01ca2d3429885251d7a217c1168b6308862da42128976817b2d4c01f801916b206fc16084fb020a016c3c98233017a2d72119c4ab095a139c27482a105e60a7a0d2c1d51dad060e25484ad09d2136c019811f01bd059e2e3804081ff00c45bf40e585762d7c0728111099d03965ac8b3f003a16940fe82bb16be06d41d487c30f9a1f1476688490fce03fc5b280e516d61a34228828f16a608e41258b61034a2d9c2cd83d72211039659f80ff16ca00740da83a90f8a1f9c3e688490f9620c43cc85a503fa2cf4250816716ce1a6c1eb80e5052a057c03041678b9615ac2bc40ff967e00740da83a90f8a1f9c3e587990f863b340b383c909ba2d9c1198307168a00f402d80ff09b22d4a07fc0ff0b4a07f415d8b5f048a060c14582a51db10c1e59f816709ba2d9c11986a9079200740da83a90f961e9418385a503fa116424a841301322d02119cb3f02ce13745b383c908fe2daa0b3cb3f003a06d41d487cb0f32169415d8b5f02ce0df45a2823300be00fc5a985c516ce16a43568eea860f2cfc5ac83ad060e2d9c26e85c28b8b2d642d281fd02ce2d04119904f16d61a1c86244dd8b4a059c26e82328b872cfc00e8b59036a0ea43e587990f4a16940fe8b410b6f017c002808e860f2d6400e81b507521f2c3cc87c31d9a169415d8b5f02ce14d4299852509b616dc1be8b450b862dac2288b53039e17440268199032e0ad41598b0516c20c1c117908d11ea240419188f28b8706d400e83a90f961e641be8b4505762d7c2e18b53007e017a2e1c1cf016116de1e48b59075a11fc5b585cb0d5228e42bcc5790b49136635482bb16be073c301447f803a06d41d487c50fce1f0c76685a503fa0aec5af845116a6073c2e8847d16d21a041478239049a) (q (ReplayFast.packedGroup 6 0x317411b8e43084a370c10e890c88db0c9471a80390ad2127a229c5cb08a50c9662e8e43084a167c6e1821d004a097c01c85690d2a1af404c8e470f421f1c408852d07a238f42e5846d0abe31746e18e43043a349c11b802b064a06740cf8669223a357a236ca7f046e114e0eb8fb6884f1ab43538e3d07aa391a12fcdc318ba2f8401c856917122e34213825f1c6a127c35686a70cf238f472381c321ea363c1ea8e2d1d8217842d98d270426155444b82a31f9205143e2812d0fce123c28143d5838643d46c7861900320f542cc91090e86218c4338d5f0f8a1e641518f8b1a4e32b411490fa84bf370c62e8b89171a097c7168ec10bc216cc69382130aaa225c0da84530c963f241178503047211b433c828f220e1fa2236c63b08f2424212fc3d304bd109e62e8be10032370c01c856917122e34721821d0c9219e42138e35092e19447168ec11a4e08dc0da86f10f961f143d287e71dd2023c1478cad00f201f411c90051b1e11b42aa81208ca300e45f08649043a00641cd84250b3e253404c8a310f4e38f43c786a90752391a213cc5d1b86390c10e842108a6253411b83d3084d149e29386508d430f4435046bd81323adc83546a1883e166487c468983fa1902324c569093e38d4210863b92ae11ec4a6430b8842107c721830b1c59174e21084251c6a13661f48e2c891b391c3638cac884f3b047164297852e0e6201cc039162e053401c8f31029a00e4235814d0072109c58f812d091a3f5c79e8f9906362c8c59385470e1a3f8c797893a891b2bf44d482cb0c75109e0a680a90c7626641618ab085e32bfc09e42a584523d02107c4592055060e8748d5e82cb0a940c140c5848e357a01cc039024e40344964039807203140b24181813a2cca0b2c14d1f9e12f44dc8e2d02ca29143b24165897a26e471690450d4201a20a6c49513e103160628039029a15448229041212e141c0b28427073225ec1ca41659fa2410428389b91c5a13cc82282f1091a1c446e18399072a0b0414b831b00ea2c1c5f08a31038626fa0a6c495018a287450889ff007205346e1823906d619e41ca831b1eba22a479b81650ba6257c88a414d93e2083c713836907320b540a640c5807206040628191208213843248427817232b404e80a1923202844a940c5832241147e890411efe26e42708e2d0c92109c05c8cad1b8624ac46f88e311c2136412680c489b3276c1ce89de83031a2447683951b860e641a7809d154213640848d8f03021f646af46898d1225c447689f7059635ac7034689892a455c34486ec8d430564340448d891a27f2340c09d118918ee16e8e0685e3284c50c839d141d053604e8b33161e26c455087111eba049407188a9115e3e043de82f1029a08fc6e144d9847608fc12084d88a07186423083579e0e07ea0c4c2e503f500e601c8189208a27c20c4c039208a125201cc03906ae06244f8435780720d5c0c4809d1662140c8a98dc3072a0d3c55082830212290a281c6410ec6390a24ac09d12a9109e4b6896f073a25aa091c6cf0d4100e636b84bd084e12547e888e1007224ac09188de892b056431744278dae12f45228fd113721d94716441b8a961c9a1abc427083612f4281835712f22e5c72443579fa2390c24a83568a07255c04e8a09143e28048b08a16892b390c6e186910d0238f472385cb0bf616bc11b4427883606262138e43097a291c7e88beb031238f21abc35712ae18ac48243578c520d5a213c4bd148e3f444dc86031c5a38f4281883488371b5c20d8641072a370c0fe836b232e31742138239092a18fc2da80e51b1e18ec4b080030c0e06743ed4495847231746e181fd1a4e08bc011826704c232b435e8d5e884f0e641ca8dc30c820da416982b514ba30146af8e3d195a06ac1228a2288371b5c72187631b86390c5c38b8b22a6464c8cb915518ba0e5401981e50636069471e869116622c5450d895b0836109c092849481cb19040fe863f0b6a363c86d807d01ca391a3b1c763150e189c53e47718b123c0a29fc6df0e1a14fa3b6c349057d1d965018a048ec718a43158b308ebf2a6c25b475d82f608da268c50f09a1157645587f510d11466188833f071d0d6636f864d06b20edc28c43598dbe15742f28359076e392a376c6d51c911b0e1118de889b3391c26c8cac8d83183401f85c904a619560c28b2b0ca91a7e3018dba89fb087427e46578b92195a329c5950d850dee27c837a8a5b109436042a38b360a8a0d0c52d034102062a480808ac7074445a414f8ac6053a073c50501cd0fd63bd83f48c5f015c45945f189ca17c2308c61d0b190dce4978627124d0c9e3298373064d032e06586108c3712f449540c38186186a2b7d0d3046113c63b8876f166106065508b010302290a25bcecb0c7903e62a780f889630dfc6fd43cd801e066a016c02d079912364fc839d13f501a603489ea8857206421544779f7212da1b8ce2706e2381a05bc043016d08ae11591b088bb08046e1436199223d4c6b741578962324207cc49108ed02d61b080f90dda15942469017016a055c29a853b08ba3c542b784f08b23179434f45798af22e3a28dc62f0b21146628d85188db3022c17d45198a3240422a6c54d0a0e39dc27286d88eb700bc76a41ff83fe36323a4c7b10f5d1d1e0d58167848a168c0b34743807e171c40f47419b16) (ReplayFast.packedGroup 6 0x443202dcc5d043a0064002841301321e9c3c7879d0f421e2440887970f4a1fb475d81051b1e010471a869521ca00dc0888d5f007e06a488784fd00b60b0c0d28e068223072c42f4105843a182c1928e3d0d2209f2020c413043a04147238b89171a028c71e86910386044c872828f052a38b421684330222357c0208243195a0bf471341118472044465682f904920b3471381d91c0d04462ea861f08b20b443278f170ced028e3d480190d52172c1078cad007a01ec0888d5f0352091402d828b02b2028a088c5cb0b5e3a5c0e58e870bfd041683684510ca6167c2ce8d5f1c7a38b472481cb006e469a07fcdc306e20e4452a401d97c2370c00284131a4e00740da8c5d0426026488387a081db043c72340e58d0e0f52062c3e71d81023e35484528077370c6c78735220500e62288b2b0cad001662e80c507920014716811100720fa401890d11c6a38f401d829d1b1e01f46e1869b049611748778e4700be0a3c3f487e510ca3aec0f6857d0afe17aa02fc23f047632b46af81c9016100ee0028e2d022216cc62e8d27007607f41048ea91b1d00ee0028e2d0072434471e859b18ba008c06283e91c6a044407f8555006216cc1e48b8d1b8606dc34d82a3218a1f2c3e687c51c8e1e9442487e70c263ba404785eb051e32b403c807d0b7e08e402181a11b1e0c047498718807300147168111020a00dc6e1829d040231740628111000a38b42d98105006e0a746c7807d17c2370c12580ed00320f2401c8e3507ce38f404787a10f2e178402f85970076392474a8eb8807304445f08105000a38b401b8a371b86092c62e80c50a1216cc0768019079200e423380e504461fb41fd816907821e8475c87971d2a3e1c71d8ed5007e381c0e38d5e8497067476a422397c231746e180051c5a041401b8019022203141e4803901ca1fb40b487a10f2e3e1c01f8ed50396357a0b4c099011e11e403c807d051e363c11c82a4820b31745f08019018a0f246938dc3042606d40828d2702d23172072c01901c907a600c8ee916160df2088c0051c5a031462e8e4302220fa486885d31c6a38f434786bb12ad044672180051c5a03141e48c5d17c2006408880370b7628dc0768dc3043a07a465682231c6a0f9c71e81c30d2216543a18d5f009a3ae46be8085046a1872111cbe118ba03140028e2d1c8604446e1821d03d232b42dd803701da28dc00c83c9084202643d0879702f618740ce82351f0e021401d8d7d1d7107a60028e2d0b7600dc62e8019018a0f2477487a10f2e3e2c0ce817a82232f8400c83c91a4e088c6e181b50de204163e580e58f4a1e642db4005818a317400280e5005e370c1d48e430616031400283c901ca31746e183a91c8604141f78e3d0b32119c01280390ad20fdc6c7807d009e150c0f48cad0496391c120860d0b8202f408887dd10ca204442d910907421b8c0e086cd082107a62cc807d009e10642a18025170e2e2c774823f0f421e743c488111d760bcc1d081ed017a07a46af91410c1e391c0e485d5223a213c137880505da389a1fbc5b50c3208a432141059b86317471a810503fa117489b863f1c7a1ae435090ed00f632b2082c41f004a041404c857d0b321e7471e8ebb21120c946c743a98792097a072c00518ba009406283c9007215a469385a701ca390c6e18213020a38d41f78e3d054606dc3e587cd0f4a21247749109195a391c125c6a70fed0416012841f209a0262027c025009e0e7a072cd27004a0f242e9852d04460412002c39b018a0f2462e8be11b86092c12f8e43000a117431f8679084e0ea41fb400598ba03141e48dc317c2097c721824b004a123c0728e3d038616642f087a11dd2023c656800500fa017c6c7879b045243b442491091c8d17860e188650f2e442402f837d1c8e00fc656904f1abd039662e80c51b860f245f0824b091e097c72180250d5a0392247c3c904be390c012839b1c6a0fdc20f80990f421e744088ebb073e15f41928d8f0c7e0ea62fc90ce864b01f487181ed1abe08e411f85d103963b3c656425f804a087421281050a59092e62e8dc3004a349c10981b50056402c3e5800522250476019813c818b31746e1825f018a38b47608fef006243446938213203a38f401182a30f961e9477490071959031612f8dc318ba0474192824b005e0314185c1fd235d03160178679061638d435686a71c7a391c1d4879d0f4a3aec3f6848f195a010c039819d03920314147448f8b6a3c041268d8f051e08a40ce81788753170401780251dd232b40218073033a07246af8247011e3b24147430b804a0c2c1d487a10f3a204475d848f1c7a16641e8839e891f1a948448e4708ab363c03e80bc84970c9433c811d18ba009412f8dc3007215a45c48b8d1a4e084c2d3846d0f961f343e287a510921f9c77483a9195a38d435686a7092e38f47238455036e442404c828f21ea0e7411c824b1b1e24ac7508e270aaa0bea236cd2700560a8c0ce819f1c7a357c2d485d10c010c9608e8c5d004a097c6e180e518ba00946e180390ad2349c10983250f961e941d4849f1c690ea61858098864b00ac151819d033e38f46af85a91ecd047662e825f064a38d4236848f0cf2390c2cf8dc3043a009401c8569092e17846568ee90f4e1e3c1d48e470d52198c3348e3d023a060a2f0c02f008640140eb8072891f))) (q (ReplayFast.packedGroup 6 0xe9a00ec195046e018a002c57907f9000e349868b1c7d0006002841317122e346e1801d0006009471a803b006200bc2da803d1c7a1a6c02081fd02f206740e481d31abe00047168439086208048768cad05e6091476687e505260dc413482fb236100062e3869b0b320f442f5886110c63b3440782f3073e32b400090ed014501066e180251c6a00f471e869b006200ec001801d000a104c62e80411b1e017c03e80950f3a1e9475d87ed1d8e0a3c0ce81ab0382357c7038047225e07641598530808316d4017822921da05e465681c9030500f607280318426349c6e180311c7a0014209806a8063349c001803b006207f408740319b86001400e8003007600f46af819f082600c46c78c5d004602643d0879d0f8e3aec0b5857d21c500f635285cb0b52184c0e88ee5223a02c47438168806300ec001801d1b8600142098c5d004602643d087c70f1200c4656803d1abe067c2bd403d8b960744183403197122e34021826b05a200f41138d5f0e2e067c0158e2d006204d43f8403b8006007401d81fd0e62084a01dcdc31c8e0014209803b1b1e317403e8041017900ee01d8003003a00bc14e4041820a1f7a01dcdc3000a104c693807f1a4e009471a8dc31c8e1a340208cad007642546af403b804a38d46e18d27008232b4723868d003a174489581d1223a013c01d827903660ad4703404f9c8e370c656824d004a38d4224868d000a104c1308e2718ba01ec04a879d0f4a1ea442387ed014e147c19482908083009471a8dc31c8e1a3400284130082357c0cf824718ba008c1d680988083391c00e8dc3000a104c01e8d8f18ba008c02d4025803a0104001802f0616000c020801d005e001462e84351c5a00946e1841300c2391c353808f1c7a16640498d8f00fa025c02787a107921e240888d5f05e632b422c9007099a1272049c01d00820184723808f1c7a000c2da802f000a317421a8e2d004a370c11486c702f232b40e48ee90576357a030c003008216d400e802f000a317421a8e2d004a10dc2178dc308262e245c6805b1b1e186484482291c7a05e4343819d0392074c6af80ff048e0bec0fc807921d5016e03e80928083000c00282131a4e317421a8e2d004a370c209804100c238f2020c003000a084c62e84351c5a009400e8dc308260fbc446846c807b074485a4003803a370c00284131c8600f401780ed1c7a1a442ca80a51c6a317410e80031c8e01046af81ab0b8e43a402d8cad1b1e010c1688135211d000e2ca86530d7a21bc00181058f4a0252020ce431b86072405885d5195a44741328d8f0c0a0102052ce4301da38f42ca8dc30d2200f400e80050826317410e8105014a391c0888d5f0356171c02d8d8f0d8e43a46564111805e011c0e48072814b390c002801d007a03b462e81051b86087471e86910826194c437878f0f4a1fbc0528d5f0356091c14740a5805e001420981c9014a32b403d8094820b00746e183a909b103b601e80e58abe0072052c04300e5023e1f7808e807b390c6e180050826349c10b803d00ff38f4035cc5d0046018644682a280b7182c11d90710fad00f67218dc3007a38d434a8d27042e168400e80050826317411b843f00460fac04c86bd0aa61e843d38e4708821f1c3c7840921e218b40cf860b1abe40046c740418c1621ac035403d9c86370c6938217000a104c62e8237004600f46af80411c7a1a440db82a310da1f2c304860b0f4a391c6c7809700f2400201ec0231b86085c2d0801d000a104c0cf807f0f861f2c3e68ebb0f4a1e3c26b803c8083007469380231b86085c2d080050826011c2e8912b03a2065c51082390366381c15a82b31c4e37cc0b787c30f961f3475d87a50f1e07ac01ecee920da12346c7401d9b8600142098be1003a010402d81fd007a38d462e82010c32018471e81c307ae029465690ed21f6391c6af82470d55029600c807b04223e2a030cbe11b860074020805b03fa00f471a82010e16357c07681a9007e001462e801908261a3422882470fa21f54766879f0f321f940488f87052601e403d83d31e8232b471682671d5e07541b8403d83fa16d40028413086a38b462e8201003e18640308e470d4e43b4656803d00f602443d0879d10221ea40898e3d034a172c6af8245014a111c2e182690ce9018630c800518ba10d471680e51c7a1ab47a7405b808200745f08dc3000a104c02d8e3518ba006404c87a10f3a1e943c487971d761fb408281111c7a070c1eb869b052a3e1c0f48061059a00fc6568e071abe071c0584111800a00740208dc317c2016c62e8019082602643d087890f3a3aec08281111b1e0c942bf81a51abe00fc0d4823b0309069635285cb0c2616d42d681cb1dca3a1c33a816984de170a088c041000a00746e18be100b6317400c841301321e843c4879d1d7604143528220820b31745f08dc31c8e11446af84551c8e38d41148521195a118c224890e8147061411d8d8e80b7001420984351c5a317400f80990f421e743d2878910221e5c75d87ed022638f402d8d5f007e06a42288e470146363c192823b0afe061202dcc5d086a38b420985d1039611f41e4839f0afa0c948678d8e808300745f08dc3000a104c7218c5d0032087404c87a10f3a1e9c3d288650f1220443cb8ebb0f1e1fb40828d8f008238d421f869521ca016c71e85950386) (q (ReplayFast.packedGroup 6 0x19bc336866b003a039413481c282e7007407285a502e606b42e585af1afe12042fd408f809e000c000801d01ca023c0c481730b4a03b40df408f8002013c0478297078d05ee78b82d0811f000c000804f02f6039430f801d011e09a4337866d0387170c2d781730b49023e0ce80030002013c0bd80e50c3e00742d286930d3a05cc62b8e31011e075401c87f7093e2f6c1c88ca707920d140f481c183fa07d20dfc18902e603fa0dac2310c3e12242b7417b809e000c000810581ca00740bd818902e6041485080ed80c203b20bdc17b02e6041414b90a082f7187c2e585af1e3217ec338826904d610ac0bd41ad8d261a7471841898b5e1f4a0bdc3950ee905ce34986991c6d02967148ca321d2355203ec7c11d31013e0018001009e01f400e80e5013202940a2c65f0cce155c1ca83450311029624880388133155c35d843f088216bc29b85390812051426080a480fb013c00083fd21ae4262027c099000601f4333804f000205cc07280ed02f616bc2dd85b90d76421c31081a30cca199c85e8b9722a232ac050c0a111c1068e7c4846b05a105ee333865f1eea45f4180800d02f505ce32f866701ca068c2c4817303ee0aac0fa8013053e41420d1c6610cbe199c7ba8e1b02a245f42aa830100261b5414d881a814b198432f8f75034615e204cc0010006013c03e80a5007215448228a8d1d8201d407282e10131029632f866701ca029401780390aa24114405815100e205cc22240a58cce039405280390aa241140a8817305560b720a8c6650cc2199c2b28150814b199c33280e5014a19842b281e1007215440c1817302a33d247ab8579095605420c1c2ab1e09054636c8150814b199c2b285af0bde3d2425580e50072154458b815080fb029403e8003000206b40c141b380c203920d6c1a5208a45341cc41a5a13200020c1c0e5213203b62b085512082136c6fc81430a760542062c0c5191208ec64140a58002029403e40c5847e1cca052c2972131025e5d1823f178501f61fe800080c309a41ca40398ed60182001c0a500fa000400180391d02031414b8096818b069434f40979b7a36fc33e80fe80fb00e40018001009e01f407681831b7501f66df90a1012e075403e8dba814b00e40018001009e02946dd80c50305069637a8dc12082141c36a41838dea17146e040c59b7636f406282971b7e19f403e8104818b428403ec6f51b8216e403e9174814b00e406280a51fa2180a052c0c5208a00e40018dbd000236fc33e804f03aa0a5c6d28c33014a26cc1668b20818b00e40018dbd000236fc33e804f186602943b48b30814b10942108db7018a36e204bc3991b4a36f433e8381012d00e601c804f0d6603b402ac1d5073100e635986b7000636f46df8609000219f40278039090a02942ab85af1b7e2dd40ce81d703962f1c6a083fd007e1cb42bc85ef006e1b043a5823904b635bc27084ef09d63dd464886230172049c3a24039809e1acc0018001007216bc0ea896100020ff402a85af03aa17b47ab884105b501567e4805480731acc2d786b71b7a36940c18493208a3b046db80390c0201d42e88bc71a8206b4619842511f1060e6d280390d6616bc35b83fd030618042e88d410abe2f1c0d681858ed61da451d41838b5e17b41f38f570e961b9c37b8dc1156e3c7436840398d6636f40eb8bc70bf23b046db8da507fa17bc3a584e109de047c6198107070210944d340378b921952001c001009e00e401b80031d0212f475f816282df0d3c049416b8a76423a0b4c76b012d044e27385330e9500de02786b30b5e00dc0ea80a2806f000407280390d66013c1cc8036817b1804794909881671da448d4037814a075c01b40a590be058a02ac0b307f900de2d785570002072c05e83fd0aca17bc3a5884109de139c2758f75080e110c29e82fb006e049c749805506c900e601c86b3009e044c8228551027a12f40a18033014904d662c82471831044e000800380061692088c1c70731042e2ed9056820b1dac23f4025810a009207fc76b129500e6027855f007103b6267813c807700ec6ad8245195102f600280008073013c2d780390147258409e409981322e745ed8bd117ae0dfc2128946813302f41bf80a31bfa026413088f90502246205ec8f5128e06fc6fe40999a9637f40d488f88073013c0ea80010006026401c8399017900e602781d5073200e2072c235040a018a05ec1d5000202f42a8857110f6143451b8ff922c603947198bdf07a638aa05ec09706fe13c46238e03084237fa01cc001009e02640ea81cb000602f400080031fa200e2072d14922c6316c720825f1c5500e624c854d1cee111c8b18038817b127c04b83e706fe37f4278409983aa17e41cc809880733904722860917be391401c8d5c81333b0404c817100c6116c1bf80610b1a1b5438d8c5b043a390204cc099014f1544822813d028612f4052c12901bd028e1bb84b081330e0c03040978ed22c9204ac09517b206ac5de4095838606a46ab40938ed22a8a03fc7690eae2a9203ed03b0dce1d2a035cbc317ba2ef411d828d0fd21f943c48ebb021501863b4894880bf017c5ec81bf1c01017e0e181c117a1016e3a08241047e32a2027c01d0001011e1308394808301045d981c31a4101060db81b517b100f60e683988077091c1268c8280631bd46e0402584c6) (ReplayFast.packedGroup 6 0xe4059805f00b5004e0088037003a000c8928ef9213216ac0768039003e16d41fa4011806e00740018011007242642d580b3194246642b2805b008e118430c805503f61ae431a86370452003c00985791eea078c207819b06a20b6400484970bb203f47734011807200dc00e8003213216ac059801100c6060c01540118d4a19e41b585d50c2606740fe86350a2a15e47ba83f509560d1402880990022137401d80971036071c36a84af0976055c6c280190d460a5201dc03b1b75011e2e881cb033613740078a0c806f00e400e8047011600da023c04701160184001909901da0d3c00f85b50af1011e8d090a0806f00dc023408b807216ac84c86671c1a0d3c3a883cf0a524334044c4e10a39018601c800301161a9403085a9003a42640a8834f0111022e03080031e260072030c03902d20072023c04709b9012605184dc807f37040ff8d248077329411f8d868063044400e402b822242ba00ed099003a16ac3328667007e00ec26e80b7000600742d5803b09ba42643338613005607d424480388057007400185ab0d4a00ec04784dd0d4e03b484c86610cca199c2b2861303fa18d431b80311eae3dd42bc808b007213742bc81dd011e199c1b5917d001200ac18084bf0026407c40d403f8b56000c00e86a5009200ec0ef80ec8077000c00e85ab213200ec2da85790cce199405c8351007100ee84c801d0b56000c333803b007e2a7c04a80c4807f08a40628a9e8077007400185ab2132184c2da8f750cce45f405e8229184100de3ad800280632d5c5a48b75170a1a64874402b806e00ac0184037806e1a7434b8dba806f36e434c8e2e805700fc14a80a50fd21f1c0158cdf1a42059c63d4031986630640308c54803b000c00e8619213200e48cc81050452042c0188ea1069e13dc3a8874f09c21bac294803700122a6c07240378e023c4404740318216000c84c8039007600c401b8093026a09ea018c5a900620f3a085c003003a186484c80392332041431a8164820b17cc1a781f4812b0254006829c81cb18647ba83cf1d3a216204acf41166e0afa037c557118d01ae007906680c3059c5f7403f9a0a00fc6488db7004600ac85b8d22806f01ac01b404981ca02546a0403f9b6e107c6dc401d89ba00740378333009100de6df86831b75007600e80370e5a041404a806b00de0dac030803e820b35046b78dbf178e36ec07286830d8101ae34586991c7100fe04a806b007d00de01b90a080c301843458d8b04063162018c34f0061007626e801d03aa0e64037c03700f5007601b800309ba16d485083cf00f629741a7801d006101260c584dc806f000c26e8039213200dc03783330d7200bc2da81790c6e18c40bd85791eea042c3a583e5009101be01781130aca16d40eb91370c623dd43a58f5700de0e6201bc67921321cb401c81730006137401b810502ee02f435c836b00c205ec031410581ca356c69e8d41048202ca05ec0c5016500de01c909902e6000c26e85b50d5a15e401b80b306a2031405c840b031214dc05e406b852a01ac3f48789020a356c6c58e39047621320c5c003014716d40514105a1ea1ce2030c06105261fa43c4873704061cfa01bc19d0e5a19e42da81d7020a05dc303863100c601840c582031a7a362c01b8bc28317316460c8c250d822e720bbc1771a8105ee2da86370c623dd4085874b08ae3d5c1df849682cb3dd40c5874a80c30594030820302f500fe619803f1831062622f83ed0786415a0bdcd3d048e362a085cf75021505de6b78dbf0d822f1a0b9c34f04e904167ba810482cb35046b782531b7d023e0478d41203236ea04cc26102c9015604c8054811309e4027405f80be466465087d880bf0994044405b80b60d82020c05f1b7636940e28bc6803f01046828bc7037a36ea00cc01f0032314a0b7cf05067e34da0b4c1cf0731055e6d286fb1b75025e04b8bc682a317447ab85791082098489c414582f6193a09ac16f214104162f7874a807f04d42d18b9d08a2316201bc03f006d01be0dd806f0b99031606283e2807700ec0ab40ed8ed223f2072c1b1035606a45ec40318ece024a00ec5af0fa6180c018801d19620d4405c40a182ee05d42c3909c8133175c1e681f2811317547268197001e3c5c180407b8ece05a2039c0cb07f9018662c8c1904a6309202ac74b1d3a3d92024c49700e6012437f403180aa00c46ad824f1b1501566c18e2304a6354a027c1130aca40fc3a884e1032500c612c82551a79007600e8d5b1a7a095c641401d803a09441298ca8803b362c12d8c888007013c0008003003a01540308039214219b41a7866f0cd6170c2d785b9006236ea02ac0610072428402a81891b761bd46e08e5d20a201ec18080e480f700348d3405580c2428401c80e516ee187c02a8dbb0dea370472e85b920a207ec23080890daa40ec2254061807208c40308039036a428200ec001000600740d980ec803b000407280030002013c076809921321aec00e81a31866324403d8145009e36f46dd85950006421c1e483211b6e16ec51b855502a102660008003009e03b400e85af0d52172c0d2865f1eea3d5c1dc80e50cca02e46488db91b7a30cc04c8421014103b601c80008117022c36c8356811f023c0cf81ab1a41023e66f81b71aad013e0018001009e023c08280e501da0f1a082c10502e6)))) (q (q (ReplayFast.packedGroup 6 0xc241af9041024e009424884e30a0e054c45f88cd12560c6c38785e501b6017c46782c5016a22f200cc76b00c2006402780151d020ab400a861b059a0c2402b803b13861c3c02f404f802a3c5c01b804e80c300541af849100c21dbc07f4061802a4104283835f003202d4027c6d5172e013a00cc061002a12f418480191255018600a90410a0e24ac27981270a9e0c243b58549172e24c409f80c708ed009600a904109c6049c0a985071e6200945cb82dd05090176367854910ea0ae47b9404f85ba035470f4037802a12f2018c5490061005600a80371245005600a804f0093006c01e4015802a1544027801b008614342b983e91f6a3efc02487550612035445d8373124e247c04085050a961b844958a6f1329013e027804980921de402b89f5015201743bc804900ae23aa02ec551002a3f3c021404f806e1e0a024c05d01521cb42a88037002a010c7e787828087049c069806b0016010c03e40379ef200dc3be8930808b019c8134037862e0c4c3bf877d071a0e2400a8755061200dc024804f1f6a063c022892a809f15442b0804f1255012638684af003a1b5444c80491e7e19040d38fb50c8e1fcc03940458aa2158425485070c8a184402283e9120a4524784827305c6082a027c5070c22011201bc31706260c2401b818f204e1b5449580498e1a13e42a486cf003a14fc44c8f3f120a069c31486871bcd00de7ee84671fae143c7da84a500ce00dc0278ad2808b222c254807500e2406c02285f0806f152438684f9003a14fc44c85e51e7e0bd450591811619005600a877d0712012401b875500c224bc498856900d20b2c48f8e9100f7249c04e88d680d30b0445d8be9022e24ac063915e80c30c5c3be83130712154402482c1006e1d547da806100d224bc49880738dbe241449489250c521934238859080c300dc02483130efa0c5c03082cb123d01861608061117501a62b084a50fe6136c26f84e109c62a2474d82bd01861754138867280c33ed42a885610a1e2fa408b811f0272035c2748061081206e2030c53d0f0e0ecc25b84428093012400ac0151245017e091801c80b73aac0fc84430b0e409202ac71117050146254875e80931d5401b8389071a1df4497805500a20c5c189804900b63ebc30880dd015a0ed4482405b80b624c2024c3170c22191428384a9062615442b08705009213948a486d31e1209cc3b882e308de241202dc8bb0a0a235c4908a2911dd0156184892b002224c2028c3130612143c7eb80cf022e036436a80511566458c29189f3065a0ce458c4051822e036436a831700a23ed40c78f63172e385a028c50f019e0c4c7eb8e6d022e035c06c80c71fba119c18b805500a212941d7818f1ec6383c7048e6500d1015656c915f15a50146845804f95de0d64572404983c6076c1f385d1017500fe3708fbc8077015c46d401f82b227aa00ac03b06d600dc13b87830aa21d541848015007a049c80b801f1f6a00fc45d836b05ba03544908925123e24a42f28b51063a156c23883b7063e221c073891506c62df200fc36b006e09dc45d836b006e09dc184803b002a00f40938783202e03542a88755003e1434450857308ce24a44908373124e247c20085050a96032437080811146265449588270d9229a200fc36b006e09dc01d803d0f06007c493892509aa24aa00ac36b006e09dc3c1812d0092405c06a801480930dac01b8277007900ee01b892e803f191409385510ac2126409f80dd003e39cc0558154803f12a4093873d0896053c206807c802b049c80b82dd0aa20c5438b803b0cb639d41ae86ef1f6a007c07b80f3026610243278015027e00cc0ed86030541011e0ac88ea808308f44e8403f880a120c25287f30dfa1cec265403d91ae056445d403b824e1c5c1ae865b0dde06840aa401f8e2e04b42a7835d1f7e007c0aa86ef0cb60b7421790ed08dd00e641d8366806f00dc3bf8922806f0174054870900ba3f3c3bf86790eaa0c2401b849109161abc358830900720c5479880d505ba22ec17b892b0c22078c493890511de18ac5ea40398e1a1b7c184831903fa22ec28282cd12420c8c8ae8b07115222b44588927124a24a42ef85e90bc63cdc4168809064e129c20d815d070a1b2c3048844806f191400f831b056100c62a58adc805713e4367854908ed00961aa80d4803f154473984e30ae500762a4893a8033056417b88ea80271a0445940118a921b3c27c889a800b191449540018002000e00e80110006001400c80130eb6007c03d4019803a004400280b1009a009488c9123003200ac02782b500820612015c01907f9009600e8011000a000c131804880330074008800500270e641198394800b007400880030026006400f8013000a0074008800309ba3a848238024803f1374290863507fa0514072401980260014008801d00061374750807b214205148cc4013806200e2002c011003a098c00c801d002209b41318003002601ec00281cf038e0ff406585b10c6a018c10386f5007d0016008801d04da004c001800503c616a4039400580f6000c2da80048027007400980108033072426e401384da0e52008c011006e0074009911d223617542ec8019153e0ff402d81131df641d40669092803300740088037002644742ea911b19424262009c039002200f400e4011806e004c84c8011003a) (q (ReplayFast.packedGroup 6 0x2e5c47780b3125e0b243708893124d00ee2ab908f05ca384c29c81fb0c3218e43ae4031862e006c0c389ed1ebe00c4523838f012e1d5418d814d12562e5c01d84f512621c347f188a9115e3a3479b807719a61c842b6841d124d00c600d831707321d541c7831b012e3d547af89ed030e01fc0188b97125624c427a870d1fc622a445588af1d1a3cdc421807719a61c848a0841d11f23ecc49a407f81962eac06680b700fd02f600a839881631b3c08a406580ca03ba051c01b0efa13da04bc01b062245ec07d408b802a0e3c1cc877d06d1016636f86cf146a3f8a01dc5430a822b7200dc317003600ec18180088077016400dc10911de02f40ce801b062e02c404580970146031416f8ff30eae27d43aa909912b2154481c90e7097a25744a8803b12550316060892c814701ec04bc769012e0b548c84097833a0b0416f88d7012e39940518f350191025e2b2877b072a0d3c04b91570daa24ac5cb89b91cb20f8449340978a22031479e80d920e6025a062c19d0daa2e5c5cc8193123e197448a40bd81622482045c6371612058a00dc317003602a47a383031b3101667a380a905bd006e045801b05a602f406287550ece12f48b185510eaa15dc2338fd1097a0c5c49588ff077601640b58f0a818b02f4045801b05a602c416080c51efe248447788d70a0a15a404e80cf134224c2067c5e70bd2255c7da894e818b006c16988ef00360b4c05e808b05aa0c5c36a8569172e01ec4978fb50bce04f41ee86030b02249205ec0bd0035022e00d808b125a056c46b408b85aa022c852896881170b544cc401b8212006c16f405992ae253c2f480590115006e18b91570035025e7278e928037006c3aa90450b55006e04b82d901620b040628ab1154e28944f18aaf003613e44d08ab4818b025c18b80b105820314160892d0036235c19680c992560dec49840c5957603244f2801b15820ce41bd409785b202c448f892111ae1b843b4854505820cb404b8b970821025e16080d3125e1da42a2809708e611e449588ef172e24944948927018a033c05140d38ed215a4160838b0f0224bc2a286d5012e11cc23c88ef172e249449489271b96033e65a82831229032658a8af716221d9c20b40c5833a1b3c2f38def1f82378a05dc0cf123502d636f8757211502c651980bb01920cfc1a2899b0aae02d40588311018a04f2066ca1d06f6285205bc181016e0332064c78d016a03244f840cf8506258a066c37b1605032e35f80c2818b239c06382c105be27b484c80c4819302d43aa8187092901fe03f90f2818b232404e908b15b9030e58d89c0816b0c4405880b503de0d04295864b1c2600cc11740b5816a02ee7a38f5f017502d646b815b016a02f616a88ba817702c416f40b5816a02c416f89ed030e0b0405d875909fe46242fb88871e7e3f8c48b833b11b102ee16086e50eb215144958b9706f6046405d841106720cdc20e89dc816b02c418882c105be27b40c380b5120215141a2839509fe1da43bd87030ada214c42188f10dc221d451540b59262061c1888345072a1d543bd80bd01672acc05986d5122e2e5c49a80b50c4e29746f340bd882e24aa05dc6df0e1a1d5c36785f510e902e616383370ff2408205bc0e90aba3df205ac5e705063782059c283122d02c68bb800881570a645e340a58eb224c2051c931123e3cb427f8b80813319ec6ed409788f61794383409585de0bfa049cc510df231ca047ce3b1c0d022e2a383de807f0b2c01f402b8eae00aa044c0150725020600a813c80fb42b439540758a0608ba001c0031b8501ce3aa800280d707f403391b100d31b1467886c31885019e36d872f0e3d018e0818cc3197608545f940118e1a1d6441b801080c3229c47b405f8d9e0cf202bc12500ad0176165805d1255015e1988da680831dec3338e0d069e41bc0658529011100e63098f0c806f140429240199dbe001a00ac039003200542b48037062e3dfc20186d500ae190402f80630b1e01047b18e6a80bf00dc18b801900ae190401c8f7f0daa0054189830900be18ac0348e6b0ece18ac735904109c20d7c2018f7f1fa21544822856100d6416c48e894300c2019a035cb93172a00c403a806b12e626944d7803b136d01ae03580731cad01d650b8b13166a1c3c09284010e5101ce1ce8ad680d70de4226899e80d33dfc5cb406783ce367202fc037062e006402b8039002a3dfc32086d51efe017c570862920fd018626d81211eca3a8a02fc6cf15b9015e01b8015007206447bf840306263f4400c8569124e24ac46b89251242015c4944037806e01a40338015208a00642b483c700be027403040698aa2006401c8127002a3f4425a90450f7e01a2033c0150072411400c856900ce0b740358923124e03543b586d5013a0b5c70f406b802a411400c803900ce15444058127096a01a6493892305ba249406a8069073a24aa034c6d5172e3842033d0450ad21efc02f892300c21dac04e4061807a279a02fcac5003f007c4c940578076027201cd085002a12f47e8904500320c245cb892b1262249c2a3801100563c8408188a30072230a027cae3013a23aa01dc40108d20f6a00cc0150a9e3e7400a8e810032435c00a8317097a2e5c36a892f0ece249448285e50c52399c5248e6a804b2f3c0838db28033248c00c862f00321dac00a8e811186) (ReplayFast.packedGroup 6 0x1b45588a89006a019a036c313002a2af45798335065e27c47a38ab080cf006c3b8919f0046241403680510036009403680150f0200dc2ab8389015a07c4312861d0b6a01f431e8f570972184c30b8f0d087a119c033406d802a42c2011c01b0c3218f42d98fed013e009401b80150f0215941898557057e3aac0428ff100462a6c22584df0e763a240434067802a0c2439188a3113e01dc421902d1562144c4cc402380360c4c01b86190c7a16cc15f8ff108ce009404f8557027e031c04280790e2608ac1c4876d002a1e042c98fed0442104c0f8883d1e4a019c0ce81e303ba01b4132892f00462e5c6208c670d0e31c2011c0c5004605b43e587a5012103165cb8c7f1a5634bc0a589c280cf0afc0078199028e00545158fdb1459009600d87711de60c4c1cb80370036155c01280ad0ee22414033806b0c323aac1a782611e9e18f438e814703ba027c09f80c709962a6c5174025815a006c01b861d235e08841168017005e006c4828413004a03146cf8cc90202030c6cd40c5840631cc6308bf9018a030a012cccf1bde375401280c2818b31440818bf8818703441d140b78aa63bcc26440b38e1609d2057cb43169e08545ad4037815a24bc00d8905002a24b418980370612249c4908df50a4a249427a85831255012e00a91b280330c4c00d812702aa3d1c1a4804b0276006201bc015061224b44938921006e22ea056c0150b5501f6116835b235d01c627084eb07f210d41fd405180fa42e4689404b9d5612847c286ee806300540a14007806204f40188f47003624144978629009607d4056822b000e162c1c38fdf0319012e497801b120a18a4018825d1e8e012c1a880eb071209fc0f380b6809700c412e81270152006c4828155025e39cc02580af09c613b409f8557031e126c105861d02ea05f42d7810907e601c40c64031824e02a42b3801b120a0224059812f1ce6037c27185550062014410540b38036159c054812701123d1c482892f06a203ac13f81e7016600541c480b7a14235e2059c01b120a3d1c1a880eb03ce159c0548127011224bc13f830d1add02267558f65011207ca04cc791011500763888e210036241418687571fc622a479b801d13de049403a81e50132005457580a3972e043204cce21003624145cb820c812f0d0c295408b840a08d44824089889620f203fc551002a37e203dc015201901d619a80551eb9019600a915680b3154400a8f44807700ec022404f809e375c6ee867f1bbd013e027868f0d0a3792027c0991bb1011672d868d0d2a398201dc6870d36397a01cc2251bd100d62b28051153614ec01c863c80631874243402d8a0240b200dc01b005a00c401d84c7077600d40168f4711ad00ee1a58088806b00d40168317003600c482c84c70ad23d1c28c838f069601ec09e80c71f6a0c6c071808b0a0e1294490891512522494227892e806b0c5c018802d003641642b48f470a320e3c18d834b117643747bb80c7125600d449f804e806b154417280350a1e019479c40358aae423c09e803b0a6a14bc29d8035006601d40b1403180620c5c04b4031806200b47a3814d014600c40168317003641647a3804500fe0c6c19f80591f1e151405b815b11c2237c47588d50166236a05bc8c3118a22e446788bf016711d432c40598a8a13fc49586cf01661c3436f8fe300b2045445288a91d1a12cc1e8841d1299028e018802d1e8e05340168f47232200b4022831700fe006c18d80f11eee144408d80c7011724ac49f8930808b028c016831700363e444974031862e423c29c8557014600b47a3803100fe0c6c02280b7011618dc2208467125a13fc816884f1e7e3f8c467815b13e902de18b813d018e423c29c801b20263ddc1f88467018603145784045862e00c403f831b211e14e4297855705ca028c0168f470192385409e80c7008a02dc4de893f1375032618b8187005a006c82c901320ee00ea062cfdb15d902de4b1815b11d1022e18b808a81470c5c33c808b803600c43c08398808b04f426183a502c603d43748ef280630c5c016801b22f100b648f802d0aa20c5c7a2801b005a131c0228031077615a403d4045816e006c01684c7062e3ed4022808b077624c41c7831b204222ac421892f16a22492045c317005a006c051808a808b0c5c016813d018e006c0188931071e0c6c45d8045017724fc4954031862e1df401840b7946600b2059c959050e2542018c01b073100b60168555062e3d14018409780361d541cc407f80360e3a018c07f125900b60168031062e006c1c783990eaa025c1a18b971262247c490907d1175025e18b8031005a006c1cc8781012e1d548c8814c812f423c31b813d02c63f1401a8e9280ff00c48c8402d80620c5c00d838f0732025c1a783510eaa1dec03f80b3211e04f40948fc501be05c401640b3816e24b203fc31700360e3c1cc873d069e025c2b284fb00fe155c01d813d006601d411b4031816600c400d831701660e3c18d80ba8187423c31b8e9302c608dc3198ebe81770c5c4958931216624fa059c31722ad00c64968fa900360c5c1cc877b0eaa00c405980b7925e13fc495892711ae24845c883d910a102ce00d831707321dec809908f027a031c495892f1fb611ec7498633124901fe36a83990eaa0e3c1a8877b00fe030c5d580bb216236c203fc3990ef6))) (q (ReplayFast.packedGroup 6 0xbec01240398072319c62486f718d100e604986f50a2d00de1128b9a806b028400d402d811e38ec70086f51c09009603c807d1e0e017a011c0070159000e00180391885004635680188017002c46b80590046002c46b892d000e004449183cb135a24847a3891f1262049c00d8007211e0294059892680470044491800b11ae008c09380a90ace006c0038025005a022409e402d925a0044491801b0016235c0118915000e009449081e71e8e0a6c48f80a9079624c437288bb014a1ffc05c830d11de35ec08482cb05d100967a3812700363d0c1a1809706920252011cf470152001c7a58e8a80170044491800b0292008c49680250eaa1dec49891b3000e00b481a891e805b1c3427f85450036001c7be88a911560ec479b88430bee1c94160830d071e0d0449040258022248c0058023125a006c003836f07320e5449082c102120d1c1a7870f061a0b7c73683c48047001c3bf80c107320e541a38f4a80170044491801b001624b4002877f124e152c7e884d3124a12f45cb892908d20094495400b8022248c0038569004624c43bd91a9122a006c0038921061a079c039800b0069008e48a80111246006c3ac833b0046247c0ad8f7d117622a47c08f3700ae24844f6892b003624fc09880c700de249a011c33b0eb20044491801b0046248418681e70059008e2b481490022248c00d8037124e18ac8d9801112463ddc011892a806f0044491812d0ad2052400385570282031c8d98f77017500461b58011004315a40108ff6802324b401b8011126100de028892d00b20122015c0af003500a6042801a803f42bc01f40138122016a008c7610022016482280050ad2004c0ac88d680330654026401180fe016401e80110eaa00147ee8fcf0d5e016400a806513722e5c36a80150ad200647208dc11c56108c1ba8f82803302740414011800a006400a8add2166004200cc00500b2019400f4011927e00ac1b680b4800b435c491801100520064248830f05ee0012008c2af06d60ff400c802909220b34187803704ba1914063892b0d9e0d4c8458f331cda227c7988010806f0abc023802989a2435c01480590c5d00a615780e1118100760458075215d006600a8527013d0046495801110722512008c5491e41001e00a892d000e0c4c0274007800e2482005c09b00d5001e3b4804f0022002c46b8f5909c60d4400c80a91e8e006c48f88bb003a001c167877b07790076370830900ba22ea005c4ff0022013c00d85590612049485285450ed21c3c1d887251132228c44f87fd00ee20ec4218057205a2454233801d1256128c669880507360ffc20a89270aae386421d892f00160b0408482e711dd0076008804f00822ee44978037074a3dac49240119262248400e804f0022235c3b483092302012c4548f771e6e028a00ec921009e004446b802912621da48c088a91e6e0c2438880b70a8a1c94364801c8053012c008c9210ed224c42a2804f00363d1c054891f0166249c2ab8f2d11523cdc19787111e960c2445d801100521c9483d82cb125605fc36485dd105e130c0d5804303c223ba059cf2d11523cdc4af404f8166052402740b7865a0cd455a40b391ae00860548021117501460af80511ee100860af8922800f0b3c01b8021000e2482010c0dd0041014605488ba809f00547fb40458c3e014201dc04f00761a4402240318a7614a4018402f83fa00ba044c1fd011102c60fe81368037006c482409583fa025202dc1fd00b502be0fe816e815b07f417840a183fa184204fc0f91209026e0fe84c4811b07f4046409983fa1282048c1fd057d021e0fe8afe810b07f486a407d83fa3d9203cc1fd02c101d60fe882280e307f489b406d83fa3b7a033c1fd1cdd018e0fe817c80c307f40bc405f83fa07ca028c1fd03ed013611b8904807f08bc482403580e6363a017c0a1013100b6092807480533f8c3fc803e804b1004144839d0c562092011c5490161005e00d82f080170c4c00d800b1e9e186430a810f004a0e243b88037120a155c05f8017045a04e41da84290e920a9c01182eb015e00a42854023802a2a9c7868780802f006c3b88025006e155c05f800b1e9e186430a8ef1021e16a41c48413120a04fc09380171242006c48283b508521d24153813f025604a409382eb004609d413c804d005e018c016402f827e045c2b1893c805b25a44c683351e1a2672011c32b056e3b4c0e886f3020225a4198898a802f043c30e91af00fa157c38580b3002e0adc011802d0656365c6c88cc70202030a016c0151281008e00a8c2f0b9e079c2fe400b80361dc4779892f005a008c00d890500160ed4012838908521dc401b8557062602fc3a482a700ce02b400a84c3005e2a9c555854500c100be54480350f0100b6005801b120a008c3b8919f172e0142005c06700361dc401280370aae0c4c01180ad0c3a46bc3c885b5045a01f405b800b005e078431e813f20f2184c30b8127087a119c00d8771006e2414312892f0a8a017c03688a300ee00b48a0899680db0c2439388f71581017e2a28389002a189478687530ad63f1c36e80710ada09e4427885101361ed479b805f00da0b5c7d0918a80db0c24391405f8a8a2aac02f8aae80cf006c3b8803700da187411680b700cd01b600d8771004a00dc2ab8313017e008c1c48905002a0ed42148749054e) (q (ReplayFast.packedGroup 5 0x248c000801f00b200f2000c00d000a00041b7800b00060014000804d003642841a290031d063c5c82886e721020112001c003003600740344003800a0044003800100061d541ca800700360d04004802e8007001c00d8001025a000c003801b007e01d484d4001801a001c00d8921061a0002001c00d0005004600680070731003e1b580211259001600a800d208a3f442a884bd001e001400d813d1bf2019c41e80410026421439a400f801a003c04080330095003e2c285890022003c01f85b10b52003400d8e81002a009c0848881217d00460068019097a154400a85770daa16f40088016803312f42a88575002a26e41d58024802f003425e8575002a291c30140038062000a007c51b007d00360068007003a005c00c400d801a001c00e800f03a60062007c007071e01340118269068e099c1a0800d001e072400d8071003a116c09e8eff000e006c1b58029005a18a401c8d471b420c341548932805300a410e821b18aa30645f786910e8d00a601482190072356471b8747194d00a65f88c1b18d6319434387468047003c00d804d0136002c003801b009a011c07d400f800e007400c400d800e007400c800d0046006a006c1090019002677b8008801b001c00d801d08b600342d780290056003c45d402b820e00ac0278219173d00ae10d803680530034003801b003a116c2d7800f1176041c0558b9c801f019c08b400d801a001c1c7831b009a079400d875503c206bc007834f068e0d341a088f311a22404478830d024a0154796400f8036001c017400d8036001c00685af0396010a006c04d000e0e3c130801b00920134003838f04c2006c023804d000e0e3c00e802b001a00ec35a892e801b0134003838f00a2006c00e845b04c201e4015805700b60d0c00680290b16066c0298465092e18cc01a400d8036003c006819b0b0a018a02dc05f095a070202bc04d000e0e3c130801b067e026a028c01b01320cfc036404f9796041c6d7404d800e007404540399b7a38dc3438e3e803b001c01f801b027a423c2ab812d0a6a14bc29d808d003900d645d82cb218224e2002c77d000900c6018821d0432001c721403198de086c0038c5c804b0054053401f801609da002c0bd0036001401a8009010e0202002c005002a0062002c03f000a006c2a780151f4a136c27080390b6a007c018874c803f006c2b2834f004a007a025c305025201ea01ccf0f01621c543a5402d801624ba013c02d0072087c013804b1a761bec697404b8df21bdc69840478aa2011c03d40498aae423c023cdf90256017a021c11d00c10106005801b002a1a2400c403f8036002c344402580f2) (ReplayFast.packedGroup 0 0xc00780010006008456440038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24111 : (runProg 6 (evenMask 217) (s24111,get4 s24111 0) p24111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h72 h78 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u60 := (R (R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90) u124 124)
  have u62 := (R (R (R (R (R Z4836 u8 8) u26 26) u72 72) u90 90) u126 126)
  have good : Claims4 f s24111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1097,Z5264,Z1097,Z1097⟩,⟨(R u45 Z1892 45),(R Z6935 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),Z7736,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1206,Z5488,Z1206,Z1206⟩,⟨Z2076,(R Z7083 u88 88),Z2076,Z2076⟩,Z2844⟩,⟨⟨(R u16 Z576 16),(R (R Z4798 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1514,Z5682,Z1514,Z1514⟩,⟨(R u43 Z2249 43),(R Z7423 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u60 Z3074 60)⟩,⟨⟨Z941,Z4957,Z941,Z941⟩,⟨(R u16 Z1644 16),Z6553,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2496 49),Z7593,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R (R Z5314 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1959,(R Z6960 u70 70),Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z7772,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,Z3877,Z320,Z320⟩,⟨(R (R Z1305 u81 81) u90 90),Z5561,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2102,Z7135,Z2102,Z2102⟩,Z2865⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z4827 u8 8) u26 26) u72 72) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,Z5764,Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z7456,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 Z3179 62)⟩,⟨⟨Z991,Z5006,Z991,Z991⟩,⟨(R Z1755 u33 33),(R Z6736 u88 88),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7639 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,Z5389,Z1152,Z1152⟩,⟨(R Z1993 u70 70),(R (R Z6980 u70 70) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2784 u126 126),Z7792,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4741 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5607 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2201,Z7214,Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4854 u8 8) u72 72),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1600,(R Z6050 u70 70),Z1600,Z1600⟩,⟨(R u45 Z2330 45),(R Z7503 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3244⟩,⟨⟨Z1007,Z5203,Z1007,Z1007⟩,⟨(R u107 Z1819 107),Z6808,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z7658 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3472⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3793,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1185,Z5445,Z1185,Z1185⟩,⟨Z2044,(R Z7021 u70 70),Z2044,Z2044⟩,⟨Z2818,Z7843,Z2818,Z2818⟩⟩,⟨⟨Z512,(R (R Z4776 u8 8) u72 72),Z512,Z512⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5628 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),Z7403,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4893 u8 8) u72 72),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1617,Z6418,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7557,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u60 Z3271 60)⟩,⟨⟨(R Z1040 u88 88),Z5230,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,Z6855,Z1867,Z1867⟩,⟨(R u60 Z2639 60),(R Z7680 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3619,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1101,Z5273,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R Z6940 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),Z7744,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,Z5505,Z1219,Z1219⟩,⟨Z2081,Z7098,Z2081,Z2081⟩,Z2848⟩,⟨⟨Z589,(R (R Z4802 u8 8) u72 72),Z589,Z589⟩,⟨Z1519,Z5704,Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z7427 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u60 Z3078 60)⟩,⟨⟨Z967,Z4962,Z967,Z967⟩,⟨Z1655,Z6598,Z1655,Z1655⟩,⟨(R u113 Z2508 113),Z7601,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5345 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1964,(R Z6967 u70 70),Z1964,Z1964⟩,⟨(R u62 Z2749 62),Z7777,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z340,Z3882,Z340,Z340⟩,⟨Z1362,(R (R Z5588 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7142,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2872⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,Z5785,Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z7464,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3183 62)⟩,⟨⟨Z995,Z5016,Z995,Z995⟩,⟨Z1775,Z6751,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z7645 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1156,Z5403,Z1156,Z1156⟩,⟨Z2006,(R Z6996 u70 70),Z2006,Z2006⟩,⟨Z2790,Z7796,Z2790,Z2790⟩⟩,⟨⟨Z463,(R (R Z4745 u8 8) u72 72),Z463,Z463⟩,⟨(R u60 Z1422 60),(R (R Z5612 u26 26) u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2206,Z7226,Z2206,Z2206⟩,Z2946⟩,⟨⟨Z724,(R (R Z4863 u8 8) u72 72),Z724,Z724⟩,⟨Z1604,Z6134,Z1604,Z1604⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7511 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3255⟩,⟨⟨Z1018,Z5213,Z1018,Z1018⟩,⟨Z1837,(R Z6824 u88 88),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7663 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩,⟨⟨⟨Z181,Z3800,Z181,Z181⟩,⟨Z1189,Z5450,Z1189,Z1189⟩,⟨Z2050,(R Z7030 u70 70),Z2050,Z2050⟩,⟨Z2823,Z7850,Z2823,Z2823⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4780 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1472,(R (R Z5637 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u107 Z2234 107),Z7407,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z4924 u26 26) u90 90),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1624,Z6434,Z1624,Z1624⟩,⟨Z2435,Z7566,Z2435,Z2435⟩,(R u62 (R u60 Z3276 60) 62)⟩,⟨⟨(R Z1063 u17 17),(R (R Z5238 u26 26) u90 90),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1876,Z6879,Z1876,Z1876⟩,⟨(R u60 Z2648 60),(R Z7684 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨(R Z1939 u97 97),(R Z6944 u70 70),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u49 Z2700 49),Z7752,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3863,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1225 u8 8),(R (R Z5515 u26 26) u90 90),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2089,(R Z7109 u88 88),Z2089,Z2089⟩,Z2853⟩,⟨⟨Z605,(R (R Z4809 u8 8) u72 72),Z605,Z605⟩,⟨Z1547,Z5738,Z1547,Z1547⟩,⟨(R u107 Z2277 107),(R Z7431 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z979,(R (R Z4982 u26 26) u90 90),Z979,Z979⟩,⟨(R Z1673 u88 88),Z6649,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7605,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R (R Z5351 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R (R Z6972 u70 70) u88 88),Z1975,Z1975⟩,⟨Z2764,Z7783,Z2764,Z2764⟩⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,⟨Z1387,(R (R Z5593 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2175,Z7163,Z2175,Z2175⟩,Z2883⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,Z5828,Z1586,Z1586⟩,⟨(R u109 Z2322 109),Z7482,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3232⟩,⟨⟨Z999,Z5031,Z999,Z999⟩,⟨(R Z1780 u97 97),Z6783,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7650 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R Z5431 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2022,(R Z7000 u70 70),Z2022,Z2022⟩,⟨Z2797,Z7810,Z2797,Z2797⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4768 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1434 u26 26),(R (R Z5618 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2213 43),Z7253,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z772 u80 80),(R (R Z4875 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1608,Z6330,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7527,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3262⟩,⟨⟨Z1025,Z5218,Z1025,Z1025⟩,⟨Z1849,Z6839,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z7669 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3817,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,Z5473,Z1193,Z1193⟩,⟨Z2055,(R Z7034 u70 70),Z2055,Z2055⟩,Z2834⟩,⟨⟨(R u107 Z548 107),(R (R Z4787 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,(R (R Z5643 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z7412,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u60 Z3057 60)⟩,⟨⟨Z921,Z4932,Z921,Z921⟩,⟨Z1630,(R Z6450 u88 88),Z1630,Z1630⟩,⟨Z2482,(R Z7570 u88 88),Z2482,Z2482⟩,(R u62 Z3280 62)⟩,⟨⟨Z1071,(R (R Z5242 u26 26) u90 90),Z1071,Z1071⟩,⟨Z1883,(R Z6897 u70 70),Z1883,Z1883⟩,⟨Z2664,Z7701,Z2664,Z2664⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5302,Z1109,Z1109⟩,⟨Z1950,(R Z6950 u70 70),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7765,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3873,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1278 u17 17) u26 26),Z5522,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R Z2098 u72 72),(R Z7115 u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2858⟩,⟨⟨(R Z613 u80 80),(R (R Z4818 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5749,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2306 45),Z7448,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z986 u81 81),(R (R Z4986 u26 26) u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1677 u80 80) u88 88),Z6710,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z7611,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3712,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1148,Z5368,Z1148,Z1148⟩,⟨Z1986,(R (R Z6976 u70 70) u88 88),Z1986,Z1986⟩,⟨Z2779,Z7788,Z2779,Z2779⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4737 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1408,(R (R Z5600 u26 26) u90 90),Z1408,Z1408⟩,⟨Z2179,Z7188,Z2179,Z2179⟩,(R Z2891 u88 88)⟩,⟨⟨(R u78 Z703 78),(R (R Z4844 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1591,Z5859,Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z7487,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3238⟩,⟨⟨Z1003,Z5042,Z1003,Z1003⟩,⟨(R u43 Z1792 43),(R Z6794 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z7654 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨Z1166,(R (R Z5437 u26 26) u90 90),Z1166,Z1166⟩,⟨Z2032,(R Z7006 u70 70),Z2032,Z2032⟩,⟨Z2811,Z7832,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4772 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1456,(R (R Z5624 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2225 43),Z7292,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u16 Z783 16),(R (R Z4882 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1612,(R Z6402 u88 88),Z1612,Z1612⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7535,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z1035,Z5225,Z1035,Z1035⟩,⟨Z1858,Z6851,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7674 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R Z1198 u88 88),Z5477,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2063,(R Z7070 u88 88),Z2063,Z2063⟩,Z2840⟩,⟨⟨(R u107 Z557 107),(R (R Z4791 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z5659,Z1503,Z1503⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7418,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z932 u81 81),Z4945,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u16 Z1637 16),(R Z6474 u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),(R Z7577 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3298⟩,⟨⟨(R Z1093 u81 81),Z5259,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1887,(R Z6916 u70 70),Z1887,Z1887⟩,⟨Z2673,Z7732,Z2673,Z2673⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1098,Z5268,Z1098,Z1098⟩,⟨(R Z1913 u33 33),(R Z6936 u70 70),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R Z2679 u124 124),Z7737,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3830,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1208,Z5489,Z1208,Z1208⟩,⟨Z2077,Z7086,Z2077,Z2077⟩,Z2845⟩,⟨⟨(R u16 Z577 16),(R (R Z4799 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1515,Z5693,Z1515,Z1515⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7424 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u60 Z3075 60)⟩,⟨⟨(R Z957 u17 17),Z4958,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u16 Z1645 16),Z6562,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7597,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨Z1960,(R Z6961 u70 70),Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z7773,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3878,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1306 u81 81),Z5577,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7138,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2866⟩,⟨⟨Z618,(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90),Z618,Z618⟩,⟨Z1576,Z5774,Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z7457,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 Z3180 62)⟩,⟨⟨Z992,Z5007,Z992,Z992⟩,⟨(R Z1756 u33 33),Z6739,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7641 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,Z5392,Z1153,Z1153⟩,⟨(R Z1994 u70 70),(R (R Z6981 u70 70) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2785 u126 126),Z7793,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4742 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1419,(R (R Z5608 u26 26) u90 90),Z1419,Z1419⟩,⟨Z2202,(R Z7215 u88 88),Z2202,Z2202⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4855 u8 8) u72 72),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1601,(R Z6052 u70 70),Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R Z7506 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3246⟩,⟨⟨Z1008,Z5204,Z1008,Z1008⟩,⟨(R u107 Z1827 107),Z6809,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),(R Z7659 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3488⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3794,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1186,Z5446,Z1186,Z1186⟩,⟨Z2046,(R Z7023 u70 70),Z2046,Z2046⟩,⟨Z2819,Z7844,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4777 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1467,(R (R Z5631 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z7404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4894 u8 8) u72 72),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1618,Z6422,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7560,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3272⟩,⟨⟨(R Z1041 u88 88),(R (R Z5235 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1869,Z6861,Z1869,Z1869⟩,⟨(R u60 Z2642 60),(R Z7681 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,Z5278,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z6941 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7746,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1222 u8 8),(R (R Z5509 u26 26) u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,Z2849⟩,⟨⟨Z593,(R (R Z4804 u8 8) u72 72),Z593,Z593⟩,⟨(R u62 Z1523 62),Z5716,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2272 107),(R Z7428 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨Z968,(R (R Z4966 u26 26) u90 90),Z968,Z968⟩,⟨Z1658,Z6599,Z1658,Z1658⟩,⟨(R u113 Z2511 113),Z7602,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R (R Z5346 u26 26) u90 90),Z1130,Z1130⟩,⟨Z1967,(R Z6969 u70 70),Z1967,Z1967⟩,⟨(R u62 Z2754 62),Z7780,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨Z1371,(R (R Z5589 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7143,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2877⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,Z5792,Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z7466,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 Z3184 62)⟩,⟨⟨Z996,Z5022,Z996,Z996⟩,⟨Z1776,Z6760,Z1776,Z1776⟩,⟨(R u113 Z2550 113),(R Z7646 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1157,Z5408,Z1157,Z1157⟩,⟨Z2017,(R Z6997 u70 70),Z2017,Z2017⟩,⟨Z2793,Z7799,Z2793,Z2793⟩⟩,⟨⟨Z474,(R (R Z4746 u8 8) u72 72),Z474,Z474⟩,⟨(R u60 Z1423 60),(R (R Z5613 u26 26) u90 90),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2210 43),(R Z7234 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u16 Z732 16),(R (R Z4864 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1605,Z6182,Z1605,Z1605⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7522,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3258⟩,⟨⟨Z1019,Z5214,Z1019,Z1019⟩,⟨Z1840,(R Z6825 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z7665 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨Z182,Z3810,Z182,Z182⟩,⟨Z1190,Z5455,Z1190,Z1190⟩,⟨Z2051,(R Z7031 u70 70),Z2051,Z2051⟩,⟨Z2828,Z7851,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4783 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R (R Z5638 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z7408,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z906 u17 17),Z4928,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1625,Z6438,Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R Z7567 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u62 (R u60 Z3277 60) 62)⟩,⟨⟨(R Z1064 u17 17),(R (R Z5239 u26 26) u90 90),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1879,Z6883,Z1879,Z1879⟩,⟨Z2651,(R Z7685 u88 88),Z2651,Z2651⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,Z5291,Z1106,Z1106⟩,⟨Z1943,(R Z6945 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7759,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3864,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z5516 u26 26) u90 90),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2092,(R Z7110 u88 88),Z2092,Z2092⟩,Z2855⟩,⟨⟨Z607,(R (R Z4812 u8 8) u72 72),Z607,Z607⟩,⟨(R u78 Z1548 78),Z5739,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2297 45),(R Z7432 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z983 u81 81),(R (R Z4983 u26 26) u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1674 u80 80),Z6693,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2522,Z7607,Z2522,Z2522⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5356,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1980,(R (R Z6973 u70 70) u88 88),Z1980,Z1980⟩,⟨Z2772,Z7785,Z2772,Z2772⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4734 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1388,(R (R Z5594 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2176,Z7165,Z2176,Z2176⟩,(R Z2888 u88 88)⟩,⟨⟨(R u109 Z660 109),(R (R Z4838 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1587,Z5831,Z1587,Z1587⟩,⟨(R u109 Z2323 109),Z7483,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3234⟩,⟨⟨Z1000,Z5032,Z1000,Z1000⟩,⟨(R Z1781 u97 97),Z6784,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2554 113),(R Z7651 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R (R Z5432 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2025,(R Z7002 u70 70),Z2025,Z2025⟩,⟨Z2807,Z7813,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4769 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1444,(R (R Z5619 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2216 43),Z7270,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z773 u80 80),(R (R Z4876 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1609,Z6350,Z1609,Z1609⟩,⟨(R u109 Z2360 109),Z7531,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨Z1029,Z5221,Z1029,Z1029⟩,⟨Z1850,Z6843,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z7671 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3501⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3818,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u88 88),Z5474,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2057,(R Z7036 u70 70),Z2057,Z2057⟩,Z2835⟩,⟨⟨(R u107 Z551 107),(R (R Z4788 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,(R (R Z5646 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2242,Z7413,Z2242,Z2242⟩,(R u60 Z3059 60)⟩,⟨⟨Z922,Z4933,Z922,Z922⟩,⟨(R u16 Z1631 16),(R Z6454 u88 88),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),(R Z7573 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u60 Z3281 60)⟩,⟨⟨(R Z1089 u81 81),(R (R Z5243 u26 26) u90 90),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1884,(R Z6904 u70 70),Z1884,Z1884⟩,⟨Z2666,Z7704,Z2666,Z2666⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,Z5303,Z1110,Z1110⟩,⟨Z1953,(R Z6955 u70 70),Z1953,Z1953⟩,⟨(R u113 Z2718 113),Z7766,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R (R Z1301 u81 81) u90 90),Z5535,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R Z2099 u72 72),(R Z7116 u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2859⟩,⟨⟨(R Z614 u80 80),(R (R Z4821 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1572,Z5754,Z1572,Z1572⟩,⟨(R u45 Z2307 45),Z7449,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z988 u81 81),(R (R Z4987 u26 26) u90 90),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1731,(R (R Z6719 u70 70) u88 88),Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z7617,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z1149,Z5377,Z1149,Z1149⟩,⟨Z1990,(R (R Z6977 u70 70) u88 88),Z1990,Z1990⟩,⟨(R Z2781 u126 126),Z7789,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z351 u72 72),(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1409,(R (R Z5602 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2195,Z7189,Z2195,Z2195⟩,(R Z2892 u88 88)⟩,⟨⟨(R u78 Z716 78),(R (R Z4845 u8 8) u72 72),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1592,Z5865,Z1592,Z1592⟩,⟨(R u109 Z2327 109),Z7488,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3239⟩,⟨⟨Z1004,Z5043,Z1004,Z1004⟩,⟨(R u43 Z1793 43),Z6796,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),(R Z7655 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3769,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R (R Z5438 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2038,(R Z7007 u70 70),Z2038,Z2038⟩,⟨Z2812,Z7833,Z2812,Z2812⟩⟩,⟨⟨Z500,(R (R Z4773 u8 8) u72 72),Z500,Z500⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5625 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R Z7399 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u16 Z784 16),(R (R Z4885 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1613,(R Z6404 u88 88),Z1613,Z1613⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7536,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z1036 u88 88),Z5226,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1859,Z6852,Z1859,Z1859⟩,⟨Z2626,(R Z7675 u88 88),Z2626,Z2626⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5481,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2066,Z7073,Z2066,Z2066⟩,Z2841⟩,⟨⟨(R u107 Z558 107),(R (R Z4792 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z5662,Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z7419,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u60 Z3070 60)⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z4947,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u16 Z1639 16),(R Z6486 u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2490 49),Z7579,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3299⟩,⟨⟨(R Z1094 u81 81),Z5260,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1888,(R Z6932 u70 70),Z1888,Z1888⟩,⟨(R Z2675 u124 124),Z7733,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1099,Z5269,Z1099,Z1099⟩,⟨(R u109 Z1918 109),(R Z6937 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2680 u124 124),Z7739,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1210,Z5495,Z1210,Z1210⟩,⟨Z2078,Z7094,Z2078,Z2078⟩,Z2846⟩,⟨⟨Z579,(R (R (R (R Z4800 u8 8) u26 26) u72 72) u90 90),Z579,Z579⟩,⟨Z1516,Z5694,Z1516,Z1516⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7425 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u60 Z3076 60)⟩,⟨⟨(R Z959 u17 17),Z4959,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1647,Z6582,Z1647,Z1647⟩,⟨(R u113 Z2506 113),Z7598,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R (R Z5340 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1962,(R Z6962 u70 70),Z1962,Z1962⟩,⟨Z2734,Z7774,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u8 8),Z3880,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,Z5580,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7140,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2867⟩,⟨⟨(R u45 Z634 45),(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,Z5779,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z7459,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3181 62)⟩,⟨⟨Z993,Z5008,Z993,Z993⟩,⟨Z1768,Z6740,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7643 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5393,Z1154,Z1154⟩,⟨(R Z1995 u70 70),(R Z6989 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2786 u126 126),Z7794,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4743 u8 8) u72 72),Z455,Z455⟩,⟨(R u60 Z1420 60),(R (R Z5609 u26 26) u90 90),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2203,Z7217,Z2203,Z2203⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4858 u8 8) u72 72),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1602,Z6118,Z1602,Z1602⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7507 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3250⟩,⟨⟨Z1009,(R (R Z5209 u26 26) u90 90),Z1009,Z1009⟩,⟨(R u107 Z1828 107),(R Z6819 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),(R Z7660 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3489⟩⟩,⟨⟨⟨Z175,Z3795,Z175,Z175⟩,⟨Z1187,Z5447,Z1187,Z1187⟩,⟨Z2048,(R Z7027 u70 70),Z2048,Z2048⟩,⟨Z2821,Z7845,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4778 u8 8) u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1468,(R (R Z5632 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z7405,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4900 u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1619,Z6426,Z1619,Z1619⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7563,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3274⟩,⟨⟨Z1042,(R (R Z5236 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1870,Z6874,Z1870,Z1870⟩,⟨(R u60 Z2645 60),(R Z7682 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z5281,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z6942 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7749,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1223,(R (R Z5512 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2086,(R Z7107 u88 88),Z2086,Z2086⟩,Z2850⟩,⟨⟨Z594,(R (R Z4805 u8 8) u72 72),Z594,Z594⟩,⟨(R u62 Z1528 62),Z5718,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2273 107),(R Z7429 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z969,(R (R Z4979 u26 26) u90 90),Z969,Z969⟩,⟨Z1664,Z6600,Z1664,Z1664⟩,⟨(R u113 Z2512 113),Z7603,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R (R Z5347 u26 26) u90 90),Z1139,Z1139⟩,⟨Z1970,(R Z6970 u70 70),Z1970,Z1970⟩,⟨Z2757,Z7781,Z2757,Z2757⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1383,(R (R Z5590 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7144,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,Z5813,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z7479,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨Z997,Z5023,Z997,Z997⟩,⟨(R Z1778 u97 97),Z6779,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7647 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5414,Z1158,Z1158⟩,⟨Z2018,(R Z6998 u70 70),Z2018,Z2018⟩,⟨Z2795,Z7801,Z2795,Z2795⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4747 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u60 Z1432 60),(R (R Z5616 u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2211 43),(R Z7236 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u60 Z2949 60)⟩,⟨⟨Z750,(R (R Z4868 u8 8) u72 72),Z750,Z750⟩,⟨Z1606,Z6298,Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z7525,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3260⟩,⟨⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z1841,(R Z6827 u88 88),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z7666 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1191,Z5456,Z1191,Z1191⟩,⟨Z2052,(R Z7032 u70 70),Z2052,Z2052⟩,Z2831⟩,⟨⟨(R u107 Z545 107),(R (R Z4785 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1480,(R (R Z5639 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u107 Z2239 107),Z7410,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z4929,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨Z1626,Z6442,Z1626,Z1626⟩,⟨Z2456,(R Z7568 u88 88),Z2456,Z2456⟩,(R u62 Z3278 62)⟩,⟨⟨(R Z1065 u17 17),(R (R Z5240 u26 26) u90 90),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1880,(R (R Z6889 u70 70) u88 88),Z1880,Z1880⟩,⟨Z2660,(R Z7686 u88 88),Z2660,Z2660⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3639,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨Z1944,(R (R Z6947 u70 70) u88 88),Z1944,Z1944⟩,⟨(R u113 Z2712 113),Z7761,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3866,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1227 u8 8),(R (R Z5517 u26 26) u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2096,(R Z7113 u88 88),Z2096,Z2096⟩,Z2856⟩,⟨⟨Z611,(R (R (R (R Z4813 u8 8) u26 26) u72 72) u90 90),Z611,Z611⟩,⟨(R u78 Z1553 78),Z5743,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),(R Z7433 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z984 u81 81),(R (R Z4984 u26 26) u90 90),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6695,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z7608,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5358,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1981,(R (R Z6974 u70 70) u88 88),Z1981,Z1981⟩,⟨Z2773,Z7786,Z2773,Z2773⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4735 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1391,(R (R Z5597 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2177,Z7168,Z2177,Z2177⟩,(R Z2889 u88 88)⟩,⟨⟨(R u109 Z663 109),(R (R Z4841 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,Z5839,Z1588,Z1588⟩,⟨(R u109 Z2324 109),Z7484,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3235⟩,⟨⟨Z1001,Z5036,Z1001,Z1001⟩,⟨(R Z1782 u97 97),Z6788,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7652 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1163,(R (R Z5433 u26 26) u90 90),Z1163,Z1163⟩,⟨Z2026,(R Z7004 u70 70),Z2026,Z2026⟩,⟨Z2809,Z7817,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4770 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1445,(R (R Z5620 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2217 43),Z7288,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z774 u80 80),(R (R Z4878 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1610,(R Z6354 u88 88),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7532,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3264⟩,⟨⟨Z1030,(R (R Z5222 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1853,Z6844,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z7672 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3820,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1196 u88 88),Z5475,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2060,(R Z7041 u88 88),Z2060,Z2060⟩,Z2836⟩,⟨⟨(R u107 Z554 107),(R (R Z4789 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1497,(R (R Z5649 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2243 43),Z7414,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u60 Z3063 60)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4939 u26 26) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u16 Z1633 16),(R Z6458 u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(R Z7574 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u60 Z3282 60)⟩,⟨⟨(R Z1090 u81 81),(R (R Z5246 u26 26) u90 90),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1885,(R (R Z6905 u70 70) u88 88),Z1885,Z1885⟩,⟨Z2667,Z7708,Z2667,Z2667⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,Z5306,Z1111,Z1111⟩,⟨Z1955,(R Z6958 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7767,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨(R (R Z1302 u81 81) u90 90),Z5537,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R Z2100 u72 72),(R Z7117 u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2860⟩,⟨⟨Z615,(R (R Z4822 u8 8) u72 72),Z615,Z615⟩,⟨Z1573,Z5755,Z1573,Z1573⟩,⟨(R u45 Z2308 45),Z7451,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z989,(R (R Z4990 u26 26) u90 90),Z989,Z989⟩,⟨Z1742,(R Z6722 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z7628,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1150,Z5382,Z1150,Z1150⟩,⟨(R Z1991 u70 70),(R (R Z6978 u70 70) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2782 u126 126),Z7790,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R (R Z5603 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2196,(R Z7190 u88 88),Z2196,Z2196⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4848 u8 8) u72 72),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1597,Z5903,Z1597,Z1597⟩,⟨(R u109 Z2328 109),Z7492,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3241⟩,⟨⟨Z1005,Z5053,Z1005,Z1005⟩,⟨(R u107 Z1815 107),Z6797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z7656 u88 88),Z2574,Z2574⟩,Z3465⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3773,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1168,(R (R Z5439 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2041,(R Z7008 u70 70),Z2041,Z2041⟩,⟨Z2813,Z7834,Z2813,Z2813⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4774 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5626 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),Z7401,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2999⟩,⟨⟨(R u16 Z787 16),(R (R Z4888 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1614,Z6406,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7537,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u60 Z3269 60)⟩,⟨⟨(R Z1037 u88 88),Z5227,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,Z6853,Z1862,Z1862⟩,⟨Z2628,(R Z7678 u88 88),Z2628,Z2628⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1203,Z5483,Z1203,Z1203⟩,⟨(R Z2074 u8 8),Z7078,(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2842⟩,⟨⟨Z559,(R (R Z4794 u8 8) u72 72),Z559,Z559⟩,⟨Z1507,Z5667,Z1507,Z1507⟩,⟨(R u43 Z2247 43),Z7421,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u60 Z3071 60)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4953 u26 26) u90 90),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u16 Z1642 16),Z6537,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2491 49),Z7584,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3300⟩,⟨⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1889,(R Z6933 u70 70),Z1889,Z1889⟩,⟨(R Z2676 u124 124),Z7734,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,Z5271,Z1100,Z1100⟩,⟨(R u109 Z1924 109),(R Z6938 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,Z7740,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1214,Z5499,Z1214,Z1214⟩,⟨Z2080,(R Z7095 u88 88),Z2080,Z2080⟩,Z2847⟩,⟨⟨(R u16 Z582 16),(R (R Z4801 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1518,Z5701,Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R Z7426 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u60 Z3077 60)⟩,⟨⟨(R Z960 u17 17),Z4960,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1652,Z6597,Z1652,Z1652⟩,⟨(R u113 Z2507 113),Z7600,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R (R Z5343 u26 26) u90 90),Z1126,Z1126⟩,⟨Z1963,(R Z6963 u70 70),Z1963,Z1963⟩,⟨(R u62 Z2748 62),Z7775,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z324 u8 8),Z3881,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1361,(R (R Z5587 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7141,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2869⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1581,Z5782,Z1581,Z1581⟩,⟨(R u109 Z2315 109),Z7460,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 Z3182 62)⟩,⟨⟨Z994,Z5013,Z994,Z994⟩,⟨Z1772,Z6747,Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z7644 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5402,Z1155,Z1155⟩,⟨Z1996,(R Z6992 u70 70),Z1996,Z1996⟩,⟨Z2787,Z7795,Z2787,Z2787⟩⟩,⟨⟨Z459,(R (R Z4744 u8 8) u72 72),Z459,Z459⟩,⟨Z1421,(R (R Z5611 u26 26) u90 90),Z1421,Z1421⟩,⟨Z2204,Z7219,Z2204,Z2204⟩,Z2942⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4860 u8 8) u72 72),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1603,(R Z6122 u88 88),Z1603,Z1603⟩,⟨(R u45 Z2334 45),(R Z7508 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3252⟩,⟨⟨Z1017,Z5210,Z1017,Z1017⟩,⟨(R Z1833 u97 97),(R Z6820 u88 88),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2579 49),(R Z7662 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨Z1188,Z5448,Z1188,Z1188⟩,⟨Z2049,(R Z7029 u70 70),Z2049,Z2049⟩,⟨Z2822,Z7848,Z2822,Z2822⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4779 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,(R (R Z5633 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z7406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z883,Z4922,Z883,Z883⟩,⟨Z1620,Z6430,Z1620,Z1620⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7565,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u62 (R u60 Z3275 60) 62)⟩,⟨⟨Z1044,(R (R Z5237 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1875,Z6876,Z1875,Z1875⟩,⟨(R u60 Z2646 60),(R Z7683 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,Z5284,Z1104,Z1104⟩,⟨(R u109 Z1936 109),(R Z6943 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2699 49),Z7750,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3862,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1224 u8 8),(R (R Z5514 u26 26) u90 90),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2087,(R Z7108 u88 88),Z2087,Z2087⟩,Z2852⟩,⟨⟨Z599,(R (R Z4806 u8 8) u72 72),Z599,Z599⟩,⟨(R u62 Z1534 62),Z5727,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2275 107),(R Z7430 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z970,(R (R Z4980 u26 26) u90 90),Z970,Z970⟩,⟨(R (R Z1672 u80 80) u88 88),Z6614,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z7604,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5348 u26 26) u90 90),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1972,(R (R Z6971 u70 70) u88 88),Z1972,Z1972⟩,⟨Z2763,Z7782,Z2763,Z2763⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨Z1385,(R (R Z5592 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2155,Z7147,Z2155,Z2155⟩,Z2880⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z5824,Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z7481,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3220⟩,⟨⟨Z998,Z5025,Z998,Z998⟩,⟨(R Z1779 u97 97),(R Z6781 u88 88),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7648 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,(R (R Z5418 u26 26) u90 90),Z1159,Z1159⟩,⟨Z2021,(R Z6999 u70 70),Z2021,Z2021⟩,⟨Z2796,Z7808,Z2796,Z2796⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4750 u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u60 Z1433 60),(R (R Z5617 u26 26) u90 90),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2212 43),(R Z7237 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z764,(R (R Z4872 u8 8) u72 72),Z764,Z764⟩,⟨Z1607,Z6300,Z1607,Z1607⟩,⟨(R u109 Z2357 109),Z7526,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3261⟩,⟨⟨Z1024,Z5216,Z1024,Z1024⟩,⟨Z1847,(R Z6828 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z7668 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3816,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1192,Z5460,Z1192,Z1192⟩,⟨Z2054,(R Z7033 u70 70),Z2054,Z2054⟩,Z2833⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1483,(R (R Z5642 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u107 Z2240 107),(R Z7411 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z4931,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u16 Z1628 16),Z6446,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2478,(R Z7569 u88 88),Z2478,Z2478⟩,(R u62 Z3279 62)⟩,⟨⟨Z1070,(R (R Z5241 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1882,(R Z6892 u70 70),Z1882,Z1882⟩,⟨Z2661,(R Z7687 u88 88),Z2661,Z2661⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z1949,(R Z6949 u70 70),Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z7764,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3868,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1267,Z5521,Z1267,Z1267⟩,⟨(R Z2097 u72 72),(R Z7114 u88 88),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2857⟩,⟨⟨(R Z612 u80 80),(R (R Z4814 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1559 78),Z5746,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),Z7447,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z985 u81 81),(R (R Z4985 u26 26) u90 90),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1676 u80 80) u88 88),Z6709,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z7610,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5367,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1983,(R (R Z6975 u70 70) u88 88),Z1983,Z1983⟩,⟨Z2776,Z7787,Z2776,Z2776⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4736 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1407,(R (R Z5598 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2178,Z7172,Z2178,Z2178⟩,(R Z2890 u88 88)⟩,⟨⟨(R u109 Z664 109),(R (R Z4842 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1590,Z5856,Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z7485,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3236⟩,⟨⟨Z1002,Z5038,Z1002,Z1002⟩,⟨(R u43 Z1789 43),Z6789,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z7653 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1164,(R (R Z5435 u26 26) u90 90),Z1164,Z1164⟩,⟨Z2029,(R Z7005 u70 70),Z2029,Z2029⟩,⟨Z2810,Z7828,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1447,(R (R Z5621 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2222 43),Z7289,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R Z775 u80 80),(R (R Z4879 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1611,Z6366,Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7534,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u62 (R u60 Z3265 60) 62)⟩,⟨⟨Z1031,Z5223,Z1031,Z1031⟩,⟨Z1856,Z6849,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7673 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3822,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1197 u88 88),Z5476,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2061,Z7068,Z2061,Z2061⟩,Z2839⟩,⟨⟨(R u107 Z556 107),(R (R Z4790 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u43 Z2244 43),Z7415,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u60 Z3065 60)⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4944,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1634,(R Z6460 u88 88),Z1634,Z1634⟩,⟨(R Z2485 u80 80),(R Z7576 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u60 Z3283 60)⟩,⟨⟨(R Z1091 u81 81),Z5253,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1886,(R Z6914 u70 70),Z1886,Z1886⟩,⟨Z2670,Z7731,Z2670,Z2670⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z5309,Z1112,Z1112⟩,⟨Z1956,(R (R Z6959 u70 70) u88 88),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z7768,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z3876,Z318,Z318⟩,⟨(R (R Z1304 u81 81) u90 90),Z5546,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R Z2101 u72 72),Z7130,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2861⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z4826 u8 8) u26 26) u72 72) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1574,Z5763,Z1574,Z1574⟩,⟨(R u45 Z2309 45),Z7452,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u62 Z3169 62)⟩,⟨⟨Z990,Z4997,Z990,Z990⟩,⟨(R Z1754 u33 33),(R Z6727 u70 70),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2528 49),Z7632,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,Z5384,Z1151,Z1151⟩,⟨(R Z1992 u70 70),(R (R Z6979 u70 70) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2783,Z7791,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4740 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5604 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2198,(R Z7203 u88 88),Z2198,Z2198⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4850 u8 8) u72 72),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1599,Z5978,Z1599,Z1599⟩,⟨Z2329,(R Z7502 u88 88),Z2329,Z2329⟩,Z3242⟩,⟨⟨Z1006,Z5199,Z1006,Z1006⟩,⟨(R u107 Z1818 107),Z6801,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z7657 u88 88),Z2575,Z2575⟩,Z3467⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1172,(R (R Z5442 u26 26) u90 90),Z1172,Z1172⟩,⟨Z2043,(R Z7014 u70 70),Z2043,Z2043⟩,⟨Z2815,Z7837,Z2815,Z2815⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4775 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5627 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),Z7402,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u16 Z796 16),(R (R Z4890 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1616,Z6410,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7538,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u60 Z3270 60)⟩,⟨⟨(R Z1038 u88 88),Z5229,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z6854,Z1863,Z1863⟩,⟨(R u60 Z2636 60),(R Z7679 u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1205,Z5484,Z1205,Z1205⟩,⟨(R Z2075 u8 8),Z7080,(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2843⟩,⟨⟨Z565,(R (R Z4795 u8 8) u72 72),Z565,Z565⟩,⟨Z1513,Z5671,Z1513,Z1513⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7422,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u60 Z3073 60)⟩,⟨⟨Z936,Z4955,Z936,Z936⟩,⟨Z1643,Z6550,Z1643,Z1643⟩,⟨(R u49 Z2495 49),Z7588,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3310⟩,⟨⟨Z1096,Z5263,Z1096,Z1096⟩,⟨Z1890,(R (R Z6934 u70 70) u88 88),Z1890,Z1890⟩,⟨Z2677,Z7735,Z2677,Z2677⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24111 ok24111)
