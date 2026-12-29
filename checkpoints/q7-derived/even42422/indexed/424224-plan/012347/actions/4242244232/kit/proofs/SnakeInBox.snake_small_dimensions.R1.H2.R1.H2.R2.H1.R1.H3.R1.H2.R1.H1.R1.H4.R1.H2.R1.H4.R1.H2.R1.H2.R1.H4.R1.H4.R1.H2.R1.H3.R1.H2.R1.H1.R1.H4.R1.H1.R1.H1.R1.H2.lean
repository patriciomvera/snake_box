import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s24848 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 50364451) (lf 3589) (lf 3589)) (node (lf 87715) (lf 34144844876) (lf 87715) (lf 87715)) (node (lf 20747787) (lf 8175715625236516) (lf 20747787) (lf 20747787)) (lf 12814616116631596)) (node (node (lf 27017945737) (lf 39868440) (lf 27017945737) (lf 27017945737)) (node (lf 14642600461) (lf 42012680) (lf 14642600461) (lf 14642600461)) (node (lf 30253883025) (lf 32005741676) (lf 30253883025) (lf 30253883025)) (lf 130687)) (node (node (lf 10884489743) (lf 13215362734110) (lf 10884489743) (lf 10884489743)) (node (lf 15988452903) (lf 8174887770284044) (lf 15988452903) (lf 15988452903)) (lf 65389273) (lf 203057)) (node (node (lf 19244814706696) (lf 65073196) (lf 19244814706696) (lf 19244814706696)) (node (lf 25954181793) (lf 8175713477752852) (lf 25954181793) (lf 25954181793)) (lf 100003) (lf 203119))) (node (node (node (lf 99987) (lf 58820192) (lf 99987) (lf 99987)) (node (lf 60649127) (lf 55384076) (lf 60649127) (lf 60649127)) (node (lf 5984586550283110412) (lf 8386822127777830) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 62770895)) (node (node (lf 40705675) (lf 7895888303269912) (lf 40705675) (lf 40705675)) (node (lf 44912271) (lf 7331286930716680) (lf 44912271) (lf 44912271)) (lf 108179) (lf 203659)) (node (node (lf 23798817423) (lf 27690310686) (lf 23798817423) (lf 23798817423)) (node (lf 50157211) (lf 8175712404011020) (lf 50157211) (lf 50157211)) (lf 113307) (lf 222127)) (node (node (lf 79387) (lf 17483234322484) (lf 79387) (lf 79387)) (node (lf 5840188786643076100) (lf 12942120613930) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 62245541) (lf 15419373043728))) (node (node (node (lf 43330181) (lf 22586347536) (lf 43330181) (lf 43330181)) (node (lf 23800925833) (lf 15348110221354) (lf 23800925833) (lf 23800925833)) (node (lf 8318658068973708) (lf 7331291494119466) (lf 8318658068973708) (lf 8318658068973708)) (lf 31780407)) (node (node (lf 27552717445) (lf 17065010286620) (lf 27552717445) (lf 27552717445)) (node (lf 8737020457) (lf 11428944694284) (lf 8737020457) (lf 8737020457)) (lf 42567) (lf 211225)) (node (node (lf 40708755) (lf 28498241576) (lf 40708755) (lf 40708755)) (node (lf 17062723103) (lf 6626775655276558) (lf 17062723103) (lf 17062723103)) (lf 115421) (lf 215375)) (node (node (lf 10069198377858070) (lf 33333768246) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 60661447) (lf 14318926078012) (lf 60661447) (lf 60661447)) (lf 8671741968485542) (lf 27423184924))) (node (node (node (lf 3359904263) (lf 27418204176) (lf 3359904263) (lf 3359904263)) (node (lf 120491) (lf 15971287879740) (lf 120491) (lf 120491)) (node (lf 107089) (lf 8386823469955120) (lf 107089) (lf 107089)) (lf 33484559065)) (node (node (lf 27821153927) (lf 17481623703580) (lf 27821153927) (lf 27821153927)) (node (lf 63794867) (lf 8174063136557068) (lf 63794867) (lf 63794867)) (lf 111193) (lf 198949)) (node (node (lf 28493292676) (lf 50364460) (lf 28493292676) (lf 28493292676)) (node (lf 66944695) (lf 6625951826855956) (lf 66944695) (lf 66944695)) (lf 15491736383648) (lf 207763)) (node (node (lf 30249665183) (lf 8951424842508352) (lf 30249665183) (lf 30249665183)) (node (lf 31325523593) (lf 6697147352768548) (lf 31325523593) (lf 31325523593)) (lf 17073763356840) (lf 83500)))) (node (node (node (node (lf 69253) (lf 52528712) (lf 69253) (lf 69253)) (node (lf 5263725831013024772) (lf 34145369166) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 61710027) (lf 8316590553594916) (lf 61710027) (lf 61710027)) (lf 122479)) (node (node (lf 7047339141565572) (lf 6767926803721240) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746189) (lf 6626087655197704) (lf 14645746189) (lf 14645746189)) (node (lf 30253879953) (lf 8316593774820412) (lf 30253879953) (lf 30253879953)) (lf 33349183)) (node (node (lf 10884489737) (lf 17475986544670) (lf 10884489737) (lf 10884489737)) (node (lf 13081309170838) (lf 6626912825795596) (lf 13081309170838) (lf 13081309170838)) (lf 65385113) (lf 219445)) (node (node (lf 19253271211016) (lf 13769684058164) (lf 19253271211016) (lf 19253271211016)) (node (lf 13288409751712) (lf 8598063384919060) (lf 13288409751712) (lf 13288409751712)) (lf 27576901) (lf 203659))) (node (node (node (lf 9703941) (lf 66668158) (lf 9703941) (lf 9703941)) (node (lf 5513169417) (lf 29972569102) (lf 5513169417) (lf 5513169417)) (node (lf 31863445189) (lf 7330466860392490) (lf 31863445189) (lf 31863445189)) (lf 64349875)) (node (node (lf 7118946179815563) (lf 30104666136) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62740111) (lf 19095624716) (lf 62740111) (lf 62740111)) (lf 6128138514200037396) (lf 198921)) (node (node (lf 28089588361) (lf 30106239006) (lf 28089588361) (lf 28089588361)) (node (lf 25550738586) (lf 7331424906542092) (lf 25550738586) (lf 25550738586)) (lf 108187) (lf 209221)) (node (node (lf 41760403) (lf 65073204) (lf 41760403) (lf 41760403)) (node (lf 27567426181) (lf 13492681738288) (lf 27567426181) (lf 27567426181)) (lf 29151847) (lf 26212317208))) (node (node (node (lf 3936775) (lf 17474107496464) (lf 3936775) (lf 3936775)) (node (lf 31319216805) (lf 58548272) (lf 31319216805) (lf 31319216805)) (node (lf 6020685853485732934) (lf 8601227433662506) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 65400551)) (node (node (lf 27418237578) (lf 26652) (lf 27418237578) (lf 27418237578)) (node (lf 10700453749739536) (lf 12940773193740) (lf 10700453749739536) (lf 10700453749739536)) (lf 114393) (lf 220441)) (node (node (lf 7400970914441363) (lf 34135407656) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50691767) (lf 6909075267811342) (lf 50691767) (lf 50691767)) (lf 49759) (lf 212309)) (node (node (lf 21650814607) (lf 7472856570040384) (lf 21650814607) (lf 21650814607)) (node (lf 14112034373) (lf 16799269709932) (lf 14112034373) (lf 14112034373)) (lf 12674634408839208) (lf 83484))) (node (node (node (lf 9808650761) (lf 33323806736) (lf 9808650761) (lf 9808650761)) (node (lf 14642600491) (lf 16385215355964) (lf 14642600491) (lf 14642600491)) (node (lf 13040393801) (lf 25279625266) (lf 13040393801) (lf 13040393801)) (lf 17144231350488)) (node (node (lf 41754251) (lf 17070110579740) (lf 41754251) (lf 41754251)) (node (lf 15719492147) (lf 6626088192068620) (lf 15719492147) (lf 15719492147)) (lf 23374361) (lf 208165)) (node (node (lf 8139287) (lf 14183613110316) (lf 8139287) (lf 8139287)) (node (lf 50163359) (lf 6626776460582932) (lf 50163359) (lf 50163359)) (lf 54887) (lf 217441)) (node (node (lf 30249665169) (lf 34141699136) (lf 30249665169) (lf 30249665169)) (node (lf 31329723081) (lf 8597103459721252) (lf 31329723081) (lf 31329723081)) (lf 28628523) (lf 83508)))) (node (node (node (node (lf 99973) (lf 17482178690124) (lf 99973) (lf 99973)) (node (lf 15690632610948) (lf 33341632596) (lf 15690632610948) (lf 15690632610948)) (node (lf 14651005509) (lf 6626778876502054) (lf 14651005509) (lf 14651005509)) (lf 25166254492750)) (node (node (lf 7048439728771716) (lf 7472301445513240) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 62743211) (lf 6626774849970184) (lf 62743211) (lf 62743211)) (node (lf 15421268400272) (lf 8387374836385852) (lf 15421268400272) (lf 15421268400272)) (lf 34288024766)) (node (node (lf 9575653213215752) (lf 8738252460682270) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16930540702870) (lf 27954028556) (lf 16930540702870) (lf 16930540702870)) (lf 47691) (lf 205119)) (node (node (lf 21649238665) (lf 50364468) (lf 21649238665) (lf 21649238665)) (node (lf 101059) (lf 43073572) (lf 101059) (lf 101059)) (lf 30722629) (lf 221561))) (node (node (node (lf 18106885) (lf 10877012555792) (lf 18106885) (lf 18106885)) (node (lf 14103629321) (lf 14525349788692) (lf 14103629321) (lf 14103629321)) (node (lf 29717011085) (lf 6626916852327466) (lf 29717011085) (lf 29717011085)) (lf 65399539)) (node (node (lf 3896777221) (lf 13215362726940) (lf 3896777221) (lf 3896777221)) (node (lf 62750351) (lf 6202638773266444) (lf 62750351) (lf 62750351)) (lf 8600134121530564) (lf 208141)) (node (node (lf 23798817417) (lf 44062760) (lf 23798817417) (lf 23798817417)) (node (lf 8740170285) (lf 12116139991054) (lf 8740170285) (lf 8740170285)) (lf 25475669) (lf 216393)) (node (node (lf 79499) (lf 25817546806) (lf 79499) (lf 79499)) (node (lf 7473132551373956) (lf 16241729263666) (lf 7473132551373956) (lf 7473132551373956)) (lf 64869095) (lf 14594741413912))) (node (node (node (lf 39654023) (lf 24465402896) (lf 39654023) (lf 39654023)) (node (lf 15966585310372) (lf 55403570) (lf 15966585310372) (lf 15966585310372)) (node (lf 28105870991) (lf 31184703536) (lf 28105870991) (lf 28105870991)) (lf 66973415)) (node (node (lf 10607664651) (lf 17479207775260) (lf 10607664651) (lf 10607664651)) (node (lf 10700453749739536) (lf 16789063919628) (lf 10700453749739536) (lf 10700453749739536)) (lf 108231) (lf 217373)) (node (node (lf 11416121877) (lf 26668) (lf 11416121877) (lf 11416121877)) (node (lf 50691767) (lf 8386818906552334) (lf 50691767) (lf 50691767)) (lf 115423) (lf 221525)) (node (node (lf 7824008820896910) (lf 8739768852584512) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 10890807817) (lf 6274522567693348) (lf 10890807817) (lf 10890807817)) (lf 33481412265) (lf 13426109218846))) (node (node (node (lf 4758337232222555140) (lf 39860248) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8199099917) (lf 6624300948789256) (lf 8199099917) (lf 8199099917)) (node (lf 10891858449) (lf 26355992636) (lf 10891858449) (lf 10891858449)) (lf 64346813)) (node (node (lf 54345359) (lf 58769436) (lf 54345359) (lf 54345359)) (node (lf 8201194005) (lf 6626363069977612) (lf 8201194005) (lf 8201194005)) (lf 31765065) (lf 204071)) (node (node (lf 41759383) (lf 14596199980076) (lf 41759383) (lf 41759383)) (node (lf 98881) (lf 23929578516) (lf 98881) (lf 98881)) (lf 124645) (lf 201065)) (node (node (lf 15418974878864) (lf 30117249096) (lf 15418974878864) (lf 15418974878864)) (node (lf 7614145052117128) (lf 25544391716) (lf 7614145052117128) (lf 7614145052117128)) (lf 62248619) (lf 47793718)))) (node (node (node (node (lf 75403) (lf 55674452) (lf 75403) (lf 75403)) (node (lf 5299825683971458054) (lf 34156379256) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5984586550283113540) (lf 6909078489036838) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 66969323)) (node (node (lf 37558923) (lf 8950045084254232) (lf 37558923) (lf 37558923)) (node (lf 50160271) (lf 31174217736) (lf 50160271) (lf 50160271)) (node (lf 58963) (lf 8319479992864828) (lf 58963) (lf 58963)) (lf 33342017)) (node (node (lf 23794622093) (lf 25811255326) (lf 23794622093) (lf 23794622093)) (node (lf 50166427) (lf 32785885196) (lf 50166427) (lf 50166427)) (lf 38427) (lf 215361)) (node (node (lf 14864921996436) (lf 53516340) (lf 14864921996436) (lf 14864921996436)) (node (lf 11428729413) (lf 43597862) (lf 11428729413) (lf 11428729413)) (lf 61196997) (lf 210303))) (node (node (node (lf 51712645) (lf 37763088) (lf 51712645) (lf 51712645)) (node (lf 14105727497) (lf 58542116) (lf 14105727497) (lf 14105727497)) (node (lf 31867640461) (lf 31720003626) (lf 31867640461) (lf 31867640461)) (lf 64342741)) (node (node (lf 10346576397) (lf 17475986537500) (lf 10346576397) (lf 10346576397)) (node (lf 16380783056014) (lf 6906326220285964) (lf 16380783056014) (lf 16380783056014)) (lf 8600133718083732) (lf 213265)) (node (node (lf 6203464102779016) (lf 26887622696) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 99005) (lf 6625951021549582) (lf 99005) (lf 99005)) (lf 24422941) (lf 215373)) (node (node (lf 9998691925767180) (lf 28501911606) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 101959) (lf 60899432) (lf 101959) (lf 101959)) (lf 62770887) (lf 17480959458328))) (node (node (node (lf 43855495) (lf 25807585296) (lf 43855495) (lf 43855495)) (node (lf 15966585309320) (lf 64071284) (lf 15966585309320) (lf 15966585309320)) (node (lf 7825252091006094) (lf 6909079831214128) (lf 7825252091006094) (lf 7825252091006094)) (lf 127609)) (node (node (lf 21378702987) (lf 50364444) (lf 21378702987) (lf 21378702987)) (node (lf 25950507665) (lf 22048425996) (lf 25950507665) (lf 25950507665)) (lf 126663) (lf 215327)) (node (node (lf 28628560517) (lf 15417615608876) (lf 28628560517) (lf 28628560517)) (node (lf 66945727) (lf 42018836) (lf 66945727) (lf 66945727)) (lf 115297) (lf 210267)) (node (node (lf 25946308249) (lf 8739906291539008) (lf 25946308249) (lf 25946308249)) (node (lf 5912387943877872708) (lf 7330053738222628) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 33481396905) (lf 51204136))) (node (node (node (lf 20573393541) (lf 22588444696) (lf 20573393541) (lf 20573393541)) (node (lf 6588484109) (lf 6624850704607240) (lf 6588484109) (lf 6588484109)) (node (lf 30253883085) (lf 31993158716) (lf 30253883085) (lf 30253883085)) (lf 64084156)) (node (node (lf 6581132813) (lf 66649116) (lf 6581132813) (lf 6581132813)) (node (lf 10844766129644564) (lf 8596687921632268) (lf 10844766129644564) (lf 10844766129644564)) (lf 56994505) (lf 199979)) (node (node (lf 41758343) (lf 55617580) (lf 41758343) (lf 41758343)) (node (lf 17070641) (lf 31714236436) (lf 17070641) (lf 17070641)) (lf 118467) (lf 200045)) (node (node (lf 20003) (lf 28507678796) (lf 20003) (lf 20003)) (node (lf 8177645701662856) (lf 32792176676) (lf 8177645701662856) (lf 8177645701662856)) (lf 16386972554410) (lf 14044585826368))))) (node (node (node (node (node (lf 5637) (lf 50415168) (lf 5637) (lf 5637)) (node (lf 91811) (lf 28508203086) (lf 91811) (lf 91811)) (node (lf 54368971) (lf 8316453114640420) (lf 54368971) (lf 54368971)) (lf 62248653)) (node (node (lf 27022140041) (lf 17475181238296) (lf 27022140041) (lf 27022140041)) (node (lf 8199096845) (lf 12940772145160) (lf 8199096845) (lf 8199096845)) (node (lf 30253882057) (lf 32811051116) (lf 30253882057) (lf 30253882057)) (lf 33355375)) (node (node (lf 6581131785) (lf 15414394378270) (lf 6581131785) (lf 6581131785)) (node (lf 10915272581735446) (lf 8315625259687948) (lf 10915272581735446) (lf 10915272581735446)) (lf 59093657) (lf 208177)) (node (node (lf 9857674860046344) (lf 66649132) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25953657505) (lf 8316450967156756) (lf 25953657505) (lf 25953657505)) (lf 8530729332999330) (lf 205711))) (node (node (node (lf 6836920372497540) (lf 17484863044704) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8104935117636742) (lf 58529804) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 28105348805) (lf 23666909226) (lf 28105348805) (lf 28105348805)) (lf 66969295)) (node (node (lf 53288587) (lf 28494047256) (lf 53288587) (lf 53288587)) (node (lf 62740135) (lf 8175711867140104) (lf 62740135) (lf 62740135)) (lf 109141) (lf 208131)) (node (node (lf 28093784719) (lf 7895889108576286) (lf 28093784719) (lf 28093784719)) (node (lf 47011483) (lf 8316449893414924) (lf 47011483) (lf 47011483)) (lf 114379) (lf 198981)) (node (node (lf 8141339) (lf 58769460) (lf 8141339) (lf 8141339)) (node (lf 5840189336398889988) (lf 16240655521834) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 64342725) (lf 42803216))) (node (node (node (lf 51718789) (lf 19341006864) (lf 51718789) (lf 51718789)) (node (lf 31319216807) (lf 55399466) (lf 31319216807) (lf 31319216807)) (node (lf 106063) (lf 8175716430542890) (lf 106063) (lf 106063)) (lf 33353271)) (node (node (lf 19364385924) (lf 17477328719900) (lf 19364385924) (lf 19364385924)) (node (lf 6588486161) (lf 11703822603276) (lf 6588486161) (lf 6588486161)) (lf 36375) (lf 213273)) (node (node (lf 47000211) (lf 8951421621282856) (lf 47000211) (lf 47000211)) (node (lf 17062194719) (lf 25270188046) (lf 17062194719) (lf 17062194719)) (lf 58043085) (lf 216399)) (node (node (lf 10069198377858062) (lf 34139077686) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 54365831) (lf 15968193531964) (lf 54365831) (lf 54365831)) (lf 119401) (lf 28496930844))) (node (node (node (lf 3359904261) (lf 27686640656) (lf 3359904261) (lf 3359904261)) (node (lf 6588487205) (lf 15972898492476) (lf 6588487205) (lf 6588487205)) (node (lf 10892384841) (lf 8597929704060976) (lf 10892384841) (lf 10892384841)) (lf 17144231350488)) (node (node (lf 41755279) (lf 14595931543580) (lf 41755279) (lf 41755279)) (node (lf 16654588003474) (lf 8314800625960972) (lf 16654588003474) (lf 16654588003474)) (lf 25473621) (lf 199973)) (node (node (lf 28494080644) (lf 15420031537196) (lf 28494080644) (lf 28494080644)) (node (lf 97951) (lf 22855832596) (lf 97951) (lf 97951)) (lf 15491736379552) (lf 211297)) (node (node (lf 25946305169) (lf 30115151936) (lf 25946305169) (lf 25946305169)) (node (lf 31327621829) (lf 7330466055086116) (lf 31327621829) (lf 31327621829)) (lf 17073762832552) (lf 99884)))) (node (node (node (node (lf 71301) (lf 15420594372684) (lf 71301) (lf 71301)) (node (lf 5263726380768838660) (lf 30120394836) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54367883) (lf 22860551206) (lf 54367883) (lf 54367883)) (lf 17074804303)) (node (node (lf 7048438653193348) (lf 24467500056) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 46487207) (lf 22852686856) (lf 46487207) (lf 46487207)) (node (lf 15421268400328) (lf 7331843665856572) (lf 15421268400328) (lf 15421268400328)) (lf 6885977045520137278)) (node (node (lf 9573450028423176) (lf 13215362738206) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 16930540709030) (lf 25269663756) (lf 16930540709030) (lf 16930540709030)) (lf 8741146621743256) (lf 220469)) (node (node (lf 19253271209992) (lf 14044563013684) (lf 19253271209992) (lf 19253271209992)) (node (lf 25953919136) (lf 11429486808100) (lf 25953919136) (lf 25953919136)) (lf 27576869) (lf 211321))) (node (node (node (lf 18092549) (lf 66684542) (lf 18092549) (lf 18092549)) (node (lf 14103629349) (lf 15349713500174) (lf 14103629349) (lf 14103629349)) (node (lf 31863445133) (lf 8315629286219818) (lf 31863445133) (lf 31863445133)) (lf 16937804211378)) (node (node (lf 72205) (lf 8741137873420312) (lf 72205) (lf 72205)) (node (lf 50155151) (lf 6624438924614668) (lf 50155151) (lf 50155151)) (lf 6128983214411523092) (lf 206089)) (node (node (lf 23798817421) (lf 8952244912832542) (lf 23798817421) (lf 23798817421)) (node (lf 25279681690) (lf 8601223407130636) (lf 25279681690) (lf 25279681690)) (lf 104091) (lf 211273)) (node (node (lf 41760395) (lf 66649140) (lf 41760395) (lf 41760395)) (node (lf 30791799493) (lf 16241460828208) (lf 30791799493) (lf 30791799493)) (lf 27577895) (lf 13421544225816))) (node (node (node (lf 10228231) (lf 13213483690000) (lf 10228231) (lf 10228231)) (node (lf 31317117577) (lf 12942905735216) (lf 31317117577) (lf 31317117577)) (node (lf 6020121941324106766) (lf 23936918576) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 65400503)) (node (node (lf 27417449604) (lf 34124359708) (lf 27417449604) (lf 27417449604)) (node (lf 20899323729960) (lf 13078212148236) (lf 20899323729960) (lf 20899323729960)) (lf 111303) (lf 211229)) (node (node (lf 76309) (lf 27400366124) (lf 76309) (lf 76309)) (node (lf 99007) (lf 7331287736023054) (lf 99007) (lf 99007)) (lf 48719) (lf 214357)) (node (node (lf 25677872795) (lf 26893914176) (lf 25677872795) (lf 25677872795)) (node (lf 9816541705) (lf 22323153956) (lf 9816541705) (lf 9816541705)) (lf 12673603213496360) (lf 99868))) (node (node (node (lf 9808654857) (lf 34129116176) (lf 9808654857) (lf 9808654857)) (node (lf 8199099941) (lf 11013942417416) (lf 8199099941) (lf 8199099941)) (node (lf 10892382737) (lf 31722100786) (lf 10892382737) (lf 10892382737)) (lf 33484820696)) (node (node (lf 27824823947) (lf 55617564) (lf 27824823947) (lf 27824823947)) (node (lf 7126927893) (lf 6204150601765900) (lf 7126927893) (lf 7126927893)) (lf 25473609) (lf 197927)) (node (node (lf 14430743) (lf 15420568410156) (lf 14430743) (lf 14430743)) (node (lf 66944695) (lf 6697145205284884) (lf 66944695) (lf 66944695)) (lf 6381115388755739682) (lf 220075)) (node (node (lf 13215790084240) (lf 27432884296) (lf 13215790084240) (lf 13215790084240)) (node (lf 31327621769) (lf 23933772836) (lf 31327621769) (lf 31327621769)) (lf 29152811) (lf 99892)))) (node (node (node (node (lf 71303) (lf 54101582) (lf 71303) (lf 71303)) (node (lf 30644978820) (lf 34146942036) (lf 30644978820) (lf 30644978820)) (node (lf 10891856397) (lf 25276479526) (lf 10891856397) (lf 10891856397)) (lf 25168269071438)) (node (node (lf 3938827) (lf 7894513913724952) (lf 3938827) (lf 3938827)) (node (lf 50160295) (lf 25268615176) (lf 50160295) (lf 50160295)) (node (lf 15421268398224) (lf 8177093236006972) (lf 15421268398224) (lf 15421268398224)) (lf 17556546632894)) (node (node (lf 9575653213214728) (lf 7050089782607902) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8668436843023510) (lf 31175266316) (lf 8668436843023510) (lf 8668436843023510)) (lf 47643) (lf 209815)) (node (node (lf 29165431433) (lf 17068231524404) (lf 29165431433) (lf 29165431433)) (node (lf 102083) (lf 12941315307556) (lf 102083) (lf 102083)) (lf 26511909) (lf 199555))) (node (node (node (lf 37032581) (lf 19338901520) (lf 37032581) (lf 37032581)) (node (lf 6587435529) (lf 15347303339044) (lf 6587435529) (lf 6587435529)) (node (lf 31864494733) (lf 25277528106) (lf 31864494733) (lf 31864494733)) (lf 64349909)) (node (node (lf 6047408653) (lf 13765120637980) (lf 6047408653) (lf 6047408653)) (node (lf 13080367549582) (lf 19900934156) (lf 13080367549582) (lf 13080367549582)) (lf 7755433910044820) (lf 197903)) (node (node (lf 28093784713) (lf 44066856) (lf 28093784713) (lf 28093784713)) (node (lf 8740170269) (lf 12940773718030) (lf 8740170269) (lf 8740170269)) (lf 25475661) (lf 221513)) (node (node (lf 9996488740972556) (lf 26891292726) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8036082504795268) (lf 49365052) (lf 8036082504795268) (lf 8036082504795268)) (lf 61198023) (lf 15419375140888))) (node (node (node (lf 43848327) (lf 7050087903559696) (lf 43848327) (lf 43848327)) (node (lf 8174891678910600) (lf 58549298) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 32132931215) (lf 31721576496) (lf 32132931215) (lf 32132931215)) (lf 66973367)) (node (node (lf 10611335695) (lf 13769684058140) (lf 10611335695) (lf 10611335695)) (node (lf 50684585) (lf 5992632050796556) (lf 50684585) (lf 50684585)) (lf 126675) (lf 220445)) (node (node (lf 11422413333) (lf 33317480492) (lf 11422413333) (lf 11422413333)) (node (lf 25954184863) (lf 8388193296097294) (lf 25954184863) (lf 25954184863)) (lf 114383) (lf 210263)) (node (node (lf 7824008820894862) (lf 8950875086690368) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 11964549641) (lf 22860026916) (lf 11964549641) (lf 11964549641)) (lf 31333388969) (lf 42810398))) (node (node (node (lf 20573393543) (lf 17062862796824) (lf 20573393543) (lf 20573393543)) (node (lf 14645746219) (lf 6905775927597064) (lf 14645746219) (lf 14645746219)) (node (lf 13040392721) (lf 27966611516) (lf 13040392721) (lf 13040392721)) (lf 64338621)) (node (node (lf 7258857692533894) (lf 17072526508060) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15719492133) (lf 6696731814679564) (lf 15719492133) (lf 15719492133)) (lf 23368217) (lf 207143)) (node (node (lf 40185479) (lf 54041644) (lf 40185479) (lf 40185479)) (node (lf 8740698673) (lf 25271760916) (lf 8740698673) (lf 8740698673)) (lf 117443) (lf 207209)) (node (node (lf 7894515137982608) (lf 33338486856) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8177095005538440) (lf 27960320036) (lf 8177095005538440) (lf 8177095005538440)) (lf 62772939) (lf 47744566)))) (node (node (node (node (lf 83595) (lf 17483244043348) (lf 83595) (lf 83595)) (node (lf 48059047) (lf 28361953288) (lf 48059047) (lf 48059047)) (node (lf 5984022775292528652) (lf 7331290957248550) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62772943)) (node (node (lf 40704651) (lf 26883428376) (lf 40704651) (lf 40704651)) (node (lf 62750385) (lf 31711090696) (lf 62750385) (lf 62750385)) (node (lf 109267) (lf 8389848737566780) (lf 109267) (lf 109267)) (lf 31769153)) (node (node (lf 28089589389) (lf 8738939655454750) (lf 28089589389) (lf 28089589389)) (node (lf 49637035) (lf 6697968765270028) (lf 49637035) (lf 49637035)) (lf 63003) (lf 217409)) (node (node (lf 14863981684872) (lf 54041652) (lf 14863981684872) (lf 14863981684872)) (node (lf 13578312261) (lf 12941583743014) (lf 13578312261) (lf 13578312261)) (lf 61196965) (lf 211867))) (node (node (node (lf 39131781) (lf 17061789054992) (lf 39131781) (lf 39131781)) (node (lf 23800925861) (lf 14525085546532) (lf 23800925861) (lf 23800925861)) (node (lf 8318658068976836) (lf 32793749546) (lf 8318658068976836) (lf 8318658068976836)) (lf 17075377129684)) (node (node (lf 4830534739116168196) (lf 13216704909340) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 16380783053966) (lf 7328538688497676) (lf 16380783053966) (lf 16380783053966)) (lf 48729) (lf 215313)) (node (node (lf 7330463521249416) (lf 27424495656) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 97855) (lf 6626088460504078) (lf 97855) (lf 97855)) (lf 24418845) (lf 216397)) (node (node (lf 9998691925764108) (lf 8951423500331062) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 20746823) (lf 61948012) (lf 20746823) (lf 20746823)) (lf 62770855) (lf 22591328284))) (node (node (node (lf 52252295) (lf 8738937776406544) (lf 52252295) (lf 52252295)) (node (lf 10492233063875594) (lf 64077428) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164252632206) (lf 7331292299425840) (lf 8389164252632206) (lf 8389164252632206)) (lf 31779433)) (node (node (lf 38084235) (lf 17068231524380) (lf 38084235) (lf 38084235)) (node (lf 25816289424) (lf 6625950753114124) (lf 25816289424) (lf 25816289424)) (lf 102039) (lf 217375)) (node (node (lf 20440228996) (lf 47737900) (lf 20440228996) (lf 20440228996)) (node (lf 34276212383) (lf 12940775290900) (lf 34276212383) (lf 34276212383)) (lf 12391577405141072) (lf 212315)) (node (node (lf 30241275545) (lf 7895893671979072) (lf 30241275545) (lf 30241275545)) (node (lf 5911824443228325896) (lf 8315216164049956) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 17073763371208) (lf 28496930860))) (node (node (node (lf 27017941637) (lf 13764315338776) (lf 27017941637) (lf 27017941637)) (node (lf 14642600485) (lf 11291504691208) (lf 14642600485) (lf 14642600485)) (node (lf 28105874065) (lf 32798468156) (lf 28105874065) (lf 28105874065)) (lf 64075964)) (node (node (lf 10876100109) (lf 17488066179100) (lf 10876100109) (lf 10876100109)) (node (lf 10844766129637396) (lf 23659044876) (lf 10844766129637396) (lf 10844766129637396)) (lf 65385173) (lf 208171)) (node (node (lf 48053911) (lf 17483234322476) (lf 48053911) (lf 48053911)) (node (lf 21998972991536) (lf 32787982356) (lf 21998972991536) (lf 21998972991536)) (lf 124651) (lf 203117)) (node (node (lf 22051) (lf 30118297676) (lf 22051) (lf 22051)) (node (lf 104011) (lf 6697971986495524) (lf 104011) (lf 104011)) (lf 121453) (lf 14044996081728))))) (node (node (node (node (node (lf 5639) (lf 50366016) (lf 5639) (lf 5639)) (node (lf 84517) (lf 30118821966) (lf 84517) (lf 84517)) (node (lf 61709003) (lf 8386821859342372) (lf 61709003) (lf 61709003)) (lf 62245581)) (node (node (lf 27022144137) (lf 13214557431832) (lf 27022144137) (lf 27022144137)) (node (lf 14645746213) (lf 6625950216243208) (lf 14645746213) (lf 14645746213)) (node (lf 28105347729) (lf 7331431348993084) (lf 28105347729) (lf 28105347729)) (lf 33355327)) (node (node (lf 10876099081) (lf 41441310) (lf 10876099081) (lf 10876099081)) (node (lf 10915272581729302) (lf 8597100238495756) (lf 10915272581729302) (lf 10915272581729302)) (lf 65385161) (lf 212277)) (node (node (lf 19253271211028) (lf 17488066179116) (lf 19253271211028) (lf 19253271211028)) (node (lf 25953925296) (lf 8386819711858708) (lf 25953925296) (lf 25953925296)) (lf 28627557) (lf 209263))) (node (node (node (lf 68101) (lf 65095288) (lf 68101) (lf 68101)) (node (lf 86569) (lf 14525079255052) (lf 86569) (lf 86569)) (node (lf 31864494795) (lf 6626779413372970) (lf 31864494795) (lf 31864494795)) (lf 17486886587598)) (node (node (lf 44906123) (lf 8740313239693336) (lf 44906123) (lf 44906123)) (node (lf 50157199) (lf 8316449356544008) (lf 50157199) (lf 50157199)) (lf 15725791765) (lf 209815)) (node (node (lf 21647137417) (lf 28495620126) (lf 21647137417) (lf 21647137417)) (node (lf 25550742698) (lf 8386818638116876) (lf 25550742698) (lf 25550742698)) (lf 114331) (lf 200005)) (node (node (lf 7616019) (lf 17072526508084) (lf 7616019) (lf 7616019)) (node (lf 5840189336935760900) (lf 46219312) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 64342693) (lf 51191824))) (node (node (node (lf 51726981) (lf 12526286297104) (lf 51726981) (lf 51726981)) (node (lf 31317118601) (lf 15349720840234) (lf 31317118601) (lf 31317118601)) (node (lf 14919441935) (lf 8316453919946794) (lf 14919441935) (lf 14919441935)) (lf 65400563)) (node (node (lf 14038137640068) (lf 22556) (lf 14038137640068) (lf 14038137640068)) (node (lf 8737020433) (lf 12116139466764) (lf 8737020433) (lf 8737020433)) (lf 6165082517612825622) (lf 214297)) (node (node (lf 47001235) (lf 30108860456) (lf 47001235) (lf 47001235)) (node (lf 21869721845302) (lf 31712663566) (lf 21869721845302) (lf 21869721845302)) (lf 113365) (lf 221519)) (node (node (lf 10069198377856014) (lf 7191381591232576) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8106588688450694) (lf 16243071440956) (lf 8106588688450694) (lf 8106588688450694)) (lf 16267921993) (lf 28505319452))) (node (node (node (lf 5509489161) (lf 28491950096) (lf 5509489161) (lf 5509489161)) (node (lf 8200149547) (lf 16243057796668) (lf 8200149547) (lf 8200149547)) (node (lf 13040393805) (lf 8316592164207664) (lf 13040393805) (lf 13040393805)) (lf 33484826856)) (node (node (lf 27824824975) (lf 53516316) (lf 27824824975) (lf 27824824975)) (node (lf 8201201189) (lf 8596275604768780) (lf 8201201189) (lf 8201201189)) (lf 23374409) (lf 202021)) (node (node (lf 77335) (lf 52465708) (lf 77335) (lf 77335)) (node (lf 130751) (lf 6626364143719444) (lf 130751) (lf 130751)) (lf 15491735330976) (lf 213345)) (node (node (lf 30241272465) (lf 8741143242129472) (lf 30241272465) (lf 30241272465)) (node (lf 28104297097) (lf 8174890991509540) (lf 28104297097) (lf 28104297097)) (lf 120427) (lf 26222821428)))) (node (node (node (node (lf 75397) (lf 53560908) (lf 75397) (lf 75397)) (node (lf 22591915140) (lf 8741145926484052) (lf 22591915140) (lf 22591915140)) (node (lf 8247326714725514) (lf 6626366559638566) (lf 8247326714725514) (lf 8247326714725514)) (lf 17074802255)) (node (node (lf 7048439726935172) (lf 7050088977301528) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 50160299) (lf 6626362533106696) (lf 50160299) (lf 50160299)) (node (lf 7895689420968080) (lf 8176268602279996) (lf 7895689420968080) (lf 7895689420968080)) (lf 34290130142)) (node (node (lf 9575649051678728) (lf 41445406) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16930540709014) (lf 25538100236) (lf 16930540709014) (lf 16930540709014)) (lf 48733) (lf 210231)) (node (node (lf 20574972553) (lf 14594320924724) (lf 20574972553) (lf 20574972553)) (node (lf 25953394848) (lf 11704364717092) (lf 25953394848) (lf 25953394848)) (lf 28625477) (lf 213369))) (node (node (node (lf 18094597) (lf 10464699363344) (lf 18094597) (lf 18094597)) (node (lf 6587436553) (lf 28361959444) (lf 6587436553) (lf 6587436553)) (node (lf 31864494789) (lf 8597104265027626) (lf 31864494789) (lf 31864494789)) (lf 125557)) (node (node (lf 3896777227) (lf 33325903896) (lf 3896777227) (lf 3896777227)) (node (lf 62750375) (lf 11015017211916) (lf 62750375) (lf 62750375)) (lf 6128982939130169364) (lf 208137)) (node (node (lf 28093784717) (lf 33327476766) (lf 28093784717) (lf 28093784717)) (node (lf 25548117146) (lf 11015017736206) (lf 25548117146) (lf 25548117146)) (lf 15285306889370) (lf 213321)) (node (node (lf 81563) (lf 17488066179124) (lf 81563) (lf 81563)) (node (lf 28641168005) (lf 16791216646192) (lf 28641168005) (lf 28641168005)) (lf 29150759) (lf 26212329496))) (node (node (node (lf 10231303) (lf 37775376) (lf 10231303) (lf 10231303)) (node (lf 31319216777) (lf 14525088692272) (lf 31319216777) (lf 31319216777)) (node (lf 6020685853485732878) (lf 25279100976) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 66973427)) (node (node (lf 27418237572) (lf 13218583964700) (lf 27418237572) (lf 27418237572)) (node (lf 20897309151248) (lf 16239308101644) (lf 20897309151248) (lf 20897309151248)) (lf 126681) (lf 212253)) (node (node (lf 11422411283) (lf 27669325868) (lf 11422411283) (lf 11422411283)) (node (lf 50691743) (lf 8175712672446478) (lf 50691743) (lf 50691743)) (lf 65119) (lf 217429)) (node (node (lf 7821947101064334) (lf 7895343916161088) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 14112034313) (lf 6626091413294116) (lf 14112034313) (lf 14112034313)) (lf 6489412817325690920) (lf 34142485532))) (node (node (node (lf 4757210232804084740) (lf 20412643352) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6051088909) (lf 5779876012365832) (lf 6051088909) (lf 6051088909)) (node (lf 13040393745) (lf 32795846706) (lf 13040393745) (lf 13040393745)) (lf 33484296408)) (node (node (lf 41754247) (lf 17070915889180) (lf 41754247) (lf 41754247)) (node (lf 15717393957) (lf 6274519346467852) (lf 15717393957) (lf 15717393957)) (lf 31769177) (lf 200999)) (node (node (lf 14433815) (lf 53516332) (lf 14433815) (lf 14433815)) (node (lf 34275683999) (lf 8385995078131732) (lf 34275683999) (lf 34275683999)) (lf 118501) (lf 221537)) (node (node (lf 15414813339792) (lf 27701320776) (lf 15414813339792) (lf 15414813339792)) (node (lf 31329718921) (lf 6626916047021092) (lf 31329718921) (lf 31329718921)) (lf 62773995) (lf 15419383005238)))) (node (node (node (node (lf 75399) (lf 15421668114516) (lf 75399) (lf 75399)) (node (lf 85543) (lf 33344778336) (lf 85543) (lf 85543)) (node (lf 14651005453) (lf 31182082086) (lf 14651005453) (lf 14651005453)) (lf 25168269069390)) (node (node (lf 11278859) (lf 25809682456) (lf 11278859) (lf 11278859)) (node (lf 46485135) (lf 25537051656) (lf 46485135) (lf 46485135)) (node (lf 15421267873936) (lf 8317830725410876) (lf 15421267873936) (lf 15421267873936)) (lf 33354337)) (node (node (lf 19499129481) (lf 7190827272011806) (lf 19499129481) (lf 19499129481)) (node (lf 50166451) (lf 31712139276) (lf 50166451) (lf 50166451)) (lf 42571) (lf 211265)) (node (node (lf 29167530633) (lf 17480549957684) (lf 29167530633) (lf 29167530633)) (node (lf 104131) (lf 16239850215460) (lf 104131) (lf 104131)) (lf 62247653) (lf 201607))) (node (node (node (lf 39129733) (lf 13213483677712) (lf 39129733) (lf 39129733)) (node (lf 14105727525) (lf 15348108648484) (lf 14105727525) (lf 14105727525)) (node (lf 31867640517) (lf 26351274026) (lf 31867640517) (lf 31867640517)) (lf 65399525)) (node (node (lf 10342375949) (lf 14589757504540) (lf 10342375949) (lf 10342375949)) (node (lf 16380783056038) (lf 6624851241478156) (lf 16380783056038) (lf 16380783056038)) (lf 8600134121530516) (lf 206095)) (node (node (lf 28097979017) (lf 24471694376) (lf 28097979017) (lf 28097979017)) (node (lf 8740166173) (lf 13078212672526) (lf 8740166173) (lf 8740166173)) (lf 25475613) (lf 211277)) (node (node (lf 9998687764228108) (lf 27428165686) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8036632260609156) (lf 49889342) (lf 8036632260609156) (lf 8036632260609156)) (lf 61197991) (lf 42807320))) (node (node (node (lf 52236935) (lf 7190825392963600) (lf 52236935) (lf 52236935)) (node (lf 15965644998792) (lf 61974124) (lf 15965644998792) (lf 15965644998792)) (node (lf 32132404879) (lf 32795322416) (lf 32132404879) (lf 32132404879)) (lf 64868023)) (node (node (lf 9501844199707654) (lf 14594320924700) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 46486161) (lf 6203738284902412) (lf 46486161) (lf 46486161)) (lf 114375) (lf 210207)) (node (node (lf 11422415381) (lf 34124359724) (lf 11422415381) (lf 11422415381)) (node (lf 34276212407) (lf 11291507836948) (lf 34276212407) (lf 34276212407)) (lf 130783) (lf 214359)) (node (node (lf 7824008685366414) (lf 7473268886903872) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14112033289) (lf 6626366291203108) (lf 14112033289) (lf 14112033289)) (lf 33481411241) (lf 51199006))) (node (node (node (lf 22722974343) (lf 6766277536267288) (lf 22722974343) (lf 22722974343)) (node (lf 14641550861) (lf 11014210853896) (lf 14641550861) (lf 14641550861)) (node (lf 13040390673) (lf 31187849276) (lf 13040390673) (lf 13040390673)) (lf 62241469)) (node (node (lf 74257) (lf 17484844941340) (lf 74257) (lf 74257)) (node (lf 15719492117) (lf 7330050516997132) (lf 15719492117) (lf 15719492117)) (lf 31765017) (lf 208167)) (node (node (lf 48050839) (lf 17482429013036) (lf 48050839) (lf 48050839)) (node (lf 17071677) (lf 25540197396) (lf 17071677) (lf 17071677)) (lf 120551) (lf 209257)) (node (node (lf 15418974875792) (lf 34143796296) (lf 15418974875792) (lf 15418974875792)) (node (lf 8177644761352328) (lf 31181557796) (lf 8177644761352328) (lf 8177644761352328)) (lf 62772907) (lf 51211318)))) (node (node (node (node (lf 99979) (lf 17483252431956) (lf 99979) (lf 99979)) (node (lf 44387975) (lf 14519710525452) (lf 44387975) (lf 44387975)) (node (lf 5984585725245949964) (lf 8175715893671974) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 34288291535)) (node (node (lf 44898955) (lf 27420301336) (lf 44898955) (lf 44898955)) (node (lf 62743183) (lf 6697968228399112) (lf 62743183) (lf 62743183)) (node (lf 108227) (lf 8390123615475772) (lf 108227) (lf 108227)) (lf 51572699200)) (node (node (lf 21647138441) (lf 26885001246) (lf 21647138441) (lf 21647138441)) (node (lf 49637019) (lf 6909074999375884) (lf 49637019) (lf 49637019)) (lf 6237280849675981850) (lf 219457)) (node (node (lf 14864921996424) (lf 55617588) (lf 14864921996424) (lf 14864921996424)) (node (lf 11428727301) (lf 12117486886954) (lf 11428727301) (lf 11428727301)) (lf 64346853) (lf 199041))) (node (node (node (lf 43326085) (lf 6766276462525456) (lf 43326085) (lf 43326085)) (node (lf 22726658697) (lf 15349719267364) (lf 22726658697) (lf 22726658697)) (node (lf 7754883078391948) (lf 6697972791801898) (lf 7754883078391948) (lf 7754883078391948)) (lf 126583)) (node (node (lf 4830535840239196676) (lf 15415736553500) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 16380781481102) (lf 8595176093132812) (lf 16380781481102) (lf 16380781481102)) (lf 45639) (lf 216337)) (node (node (lf 7330465535302796) (lf 27692932136) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8740695583) (lf 22854259726) (lf 8740695583) (lf 8740695583)) (lf 59095765) (lf 221517)) (node (node (lf 81439) (lf 30112530486) (lf 81439) (lf 81439)) (node (lf 54366919) (lf 64045172) (lf 54366919) (lf 54366919)) (lf 64868007) (lf 51144732))) (node (node (node (lf 6977933276680327) (lf 8950044010512400) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 20492642436106) (lf 14527776202812) (lf 20492642436106) (lf 20492642436106)) (node (lf 8389164252630158) (lf 8175717235849264) (lf 8389164252630158) (lf 8389164252630158)) (lf 13237654830239832)) (node (node (lf 21378702983) (lf 17480549957660) (lf 21378702983) (lf 21378702983)) (node (lf 91699) (lf 6696319497816076) (lf 91699) (lf 91699)) (lf 126615) (lf 218399)) (node (node (lf 14588969297028) (lf 17066889341996) (lf 14588969297028) (lf 14588969297028)) (node (lf 97975) (lf 16239310198804) (lf 97975) (lf 97975)) (lf 15491736383696) (lf 215387)) (node (node (lf 25946308241) (lf 28504533056) (lf 25946308241) (lf 25946308241)) (node (lf 5912387943877872648) (lf 23665336356) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 17073763371176) (lf 28505319468))) (node (node (node (lf 27022135941) (lf 14588952205336) (lf 27022135941) (lf 27022135941)) (node (lf 8200149517) (lf 11428943645704) (lf 8200149517) (lf 8200149517)) (node (lf 30253883081) (lf 31726819396) (lf 30253883081) (lf 30253883081)) (lf 61978812)) (node (node (lf 6581132809) (lf 22590017566) (lf 6581132809) (lf 6581132809)) (node (lf 93751) (lf 6626775386841100) (lf 93751) (lf 93751)) (lf 56994457) (lf 198961)) (node (node (lf 6414433838244998) (lf 58769452) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25954187953) (lf 6697969839011860) (lf 25954187953) (lf 25954187953)) (lf 120515) (lf 209261)) (node (node (lf 84643) (lf 8741144852742220) (lf 84643) (lf 84643)) (node (lf 20748875) (lf 6909078220601380) (lf 20748875) (lf 20748875)) (lf 25028547102764) (lf 14594751899712))))) (node (node (node (node (node (lf 4650039322884967428) (lf 51216448) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7125357093) (lf 33340059726) (lf 7125357093) (lf 7125357093)) (node (lf 53843595) (lf 8597928093448228) (lf 53843595) (lf 53843595)) (lf 31871060172)) (node (node (lf 5921439234722948) (lf 39872536) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14641547789) (lf 22315813896) (lf 14641547789) (lf 14641547789)) (node (lf 30253882001) (lf 8175856285416508) (lf 30253882001) (lf 30253882001)) (lf 33353279)) (node (node (lf 10884489741) (lf 17063668111390) (lf 10884489741) (lf 10884489741)) (node (lf 25683644055) (lf 23927481356) (lf 25683644055) (lf 25683644055)) (lf 56988313) (lf 214325)) (node (node (lf 9857674860046344) (lf 47737908) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25953925280) (lf 6909213512072212) (lf 25953925280) (lf 25953925280)) (lf 30724709) (lf 218023))) (node (node (node (lf 3412485) (lf 65111672) (lf 3412485) (lf 3412485)) (node (lf 6587436581) (lf 15349712975884) (lf 6587436581) (lf 6587436581)) (node (lf 28105348749) (lf 6697148158074922) (lf 28105348749) (lf 28105348749)) (lf 64875251)) (node (node (lf 53302923) (lf 8951419473799192) (lf 53302923) (lf 53302923)) (node (lf 62750379) (lf 8386818101245960) (lf 62750379) (lf 62750379)) (lf 6128983214411523140) (lf 222127)) (node (node (lf 23794621065) (lf 8951420279105566) (lf 23794621065) (lf 23794621065)) (node (lf 25550742682) (lf 8597924872222732) (lf 25550742682) (lf 25550742682)) (lf 108235) (lf 202053)) (node (node (lf 7616011) (lf 17484844941364) (lf 7616011) (lf 7616011)) (node (lf 28642218693) (lf 12942925920304) (lf 28642218693) (lf 28642218693)) (lf 60132005) (lf 17480957361168))) (node (node (node (lf 6907426824589445) (lf 37771280) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 23800924809) (lf 55402544) (lf 23800924809) (lf 23800924809)) (node (lf 14918913551) (lf 8386822664648746) (lf 14918913551) (lf 14918913551)) (lf 66974455)) (node (node (lf 14038137640068) (lf 25786607644) (lf 14038137640068) (lf 14038137640068)) (node (lf 8737018385) (lf 42014732) (lf 8737018385) (lf 8737018385)) (lf 111315) (lf 217369)) (node (node (lf 47003283) (lf 33330098216) (lf 47003283) (lf 47003283)) (node (lf 21869721845278) (lf 6697969033705486) (lf 21869721845278) (lf 21869721845278)) (lf 113357) (lf 211285)) (node (node (lf 5155429569463331854) (lf 7261750335934528) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 102985) (lf 16380510395452) (lf 102985) (lf 102985)) (lf 16267907625) (lf 30115938332))) (node (node (node (lf 9804456457) (lf 30102568976) (lf 9804456457) (lf 9804456457)) (node (lf 6588487181) (lf 16243057802812) (lf 6588487181) (lf 6588487181)) (node (lf 10892384785) (lf 8601228238968880) (lf 10892384785) (lf 10892384785)) (lf 33484826840)) (node (node (lf 54338191) (lf 54041628) (lf 54338191) (lf 54338191)) (node (lf 8201201173) (lf 22316862476) (lf 8201201173) (lf 8201201173)) (lf 31765077) (lf 207141)) (node (node (lf 6565395) (lf 17481623703596) (lf 6565395) (lf 6565395)) (node (lf 66944671) (lf 23661142036) (lf 66944671) (lf 66944671)) (lf 52837) (lf 215393)) (node (node (lf 30249665177) (lf 33336389696) (lf 30249665177) (lf 30249665177)) (node (lf 31325522569) (lf 8315628480913444) (lf 31325522569) (lf 31325522569)) (lf 29153899) (lf 30115938356)))) (node (node (node (node (lf 83589) (lf 53577292) (lf 83589) (lf 83589)) (node (lf 30645766818) (lf 8952252160589908) (lf 30645766818) (lf 30645766818)) (node (lf 105037) (lf 23665860646) (lf 105037) (lf 105037)) (lf 25168269071462)) (node (node (lf 7048439728771718) (lf 7190826466705432) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 46487183) (lf 23657996296) (lf 46487183) (lf 46487183)) (node (lf 14390073069712) (lf 8317006091683900) (lf 14390073069712) (lf 14390073069712)) (lf 34290121918)) (node (node (lf 9575653213215756) (lf 24469072926) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 16929599868054) (lf 26343409676) (lf 16929599868054) (lf 16929599868054)) (lf 47699) (lf 214327)) (node (node (lf 21649239689) (lf 15418957791284) (lf 21649239689) (lf 21649239689)) (node (lf 35395) (lf 12116681580580) (lf 35395) (lf 35395)) (lf 28625445) (lf 215971))) (node (node (node (lf 18098693) (lf 20438855696) (lf 18098693) (lf 18098693)) (node (lf 14105727527) (lf 14523470733332) (lf 14105727527) (lf 14105727527)) (node (lf 28105345677) (lf 23935345706) (lf 28105345677) (lf 28105345677)) (lf 16271059509)) (node (node (lf 10339228171) (lf 34131213336) (lf 10339228171) (lf 10339228171)) (node (lf 62738063) (lf 5780426305054732) (lf 62738063) (lf 62738063)) (lf 32939281045) (lf 203021)) (node (node (lf 28097979021) (lf 34132786206) (lf 28097979021) (lf 28097979021)) (node (lf 96829) (lf 11291506264078) (lf 96829) (lf 96829)) (lf 113245) (lf 214345)) (node (node (lf 79507) (lf 7190830493237302) (lf 79507) (lf 79507)) (node (lf 8036632798268098) (lf 46743602) (lf 8036632798268098) (lf 8036632798268098)) (lf 62771943) (lf 14044985595928))) (node (node (node (lf 37556871) (lf 6767925729979408) (lf 37556871) (lf 37556871)) (node (lf 12117354301576) (lf 15349722413104) (lf 12117354301576) (lf 12117354301576)) (node (lf 6020685853485730830) (lf 25547537456) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 64874167)) (node (node (lf 73231) (lf 47737884) (lf 73231) (lf 73231)) (node (lf 20899323727888) (lf 16376747056140) (lf 20899323727888) (lf 20899323727888)) (lf 111255) (lf 215325)) (node (node (lf 7121154581) (lf 28476205100) (lf 7121154581) (lf 7121154581)) (node (lf 66945727) (lf 8316450161850382) (lf 66945727) (lf 66945727)) (lf 48671) (lf 218453)) (node (node (lf 7824008820896918) (lf 27430787136) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14114132549) (lf 6204153822991396) (lf 14114132549) (lf 14114132549)) (lf 33481412297) (lf 13216058474526))) (node (node (node (lf 4758336132710927364) (lf 13214557419544) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14641550885) (lf 18826139656) (lf 14641550885) (lf 14641550885)) (node (lf 13040392777) (lf 25550683196) (lf 13040392777) (lf 13040392777)) (lf 64346845)) (node (node (lf 27824823943) (lf 17483234322460) (lf 27824823943) (lf 27824823943)) (node (lf 15717393941) (lf 22853735436) (lf 15717393941) (lf 15717393941)) (lf 25473561) (lf 202023)) (node (node (lf 40185491) (lf 17482160576556) (lf 40185491) (lf 40185491)) (node (lf 66944671) (lf 8597101312237588) (lf 66944671) (lf 66944671)) (lf 120549) (lf 200035)) (node (node (lf 15418974878872) (lf 28506630216) (lf 15418974878872) (lf 15418974878872)) (node (lf 8177645701663940) (lf 25275955236) (lf 8177645701663940) (lf 8177645701663940)) (lf 62248651) (lf 47737891)))) (node (node (node (node (lf 99975) (lf 55658068) (lf 99975) (lf 99975)) (node (lf 10351220159693830) (lf 34150087776) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14649952781) (lf 31718955046) (lf 14649952781) (lf 14649952781)) (lf 34288293583)) (node (node (lf 11279883) (lf 8738938850148376) (lf 11279883) (lf 11279883)) (node (lf 62743207) (lf 27952979976) (lf 62743207) (lf 62743207)) (node (lf 43603) (lf 8388199470112828) (lf 43603) (lf 43603)) (lf 33354305)) (node (node (lf 21647138445) (lf 7472302250819614) (lf 21647138445) (lf 21647138445)) (node (lf 50166443) (lf 31980575756) (lf 50166443) (lf 50166443)) (lf 42523) (lf 213313)) (node (node (lf 11015690987656) (lf 52465716) (lf 11015690987656) (lf 11015690987656)) (node (lf 100933) (lf 12116950016038) (lf 100933) (lf 100933)) (lf 64344805) (lf 213919))) (node (node (node (lf 43324037) (lf 13763241588752) (lf 43324037) (lf 43324037)) (node (lf 14103628297) (lf 55396388) (lf 14103628297) (lf 14103628297)) (node (lf 31863442061) (lf 31183130666) (lf 31863442061) (lf 31863442061)) (lf 65399509)) (node (node (lf 10346570253) (lf 41434140) (lf 10346570253) (lf 10346570253)) (node (lf 16378902432910) (lf 6695219986180108) (lf 16378902432910) (lf 16378902432910)) (lf 8599858840176788) (lf 211217)) (node (node (lf 28097987217) (lf 25813876776) (lf 28097987217) (lf 28097987217)) (node (lf 8201198109) (lf 14315163262990) (lf 8201198109) (lf 8201198109)) (lf 24422989) (lf 212301)) (node (node (lf 9998691925767188) (lf 27696602166) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8036632797480068) (lf 51462212) (lf 8036632797480068) (lf 8036632797480068)) (lf 64872167) (lf 51195928))) (node (node (node (lf 43851399) (lf 7261194137665552) (lf 43851399) (lf 43851399)) (node (lf 15966585310344) (lf 61980268) (lf 15966585310344) (lf 15966585310344)) (node (lf 8389164252632262) (lf 6697973597108272) (lf 8389164252632262) (lf 8389164252632262)) (lf 8953906156129462)) (node (node (lf 9505142734590982) (lf 15418957791260) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 50684561) (lf 6274107029604364) (lf 50684561) (lf 50684561)) (lf 126687) (lf 213279)) (node (node (lf 28628560531) (lf 14180660309036) (lf 28628560531) (lf 28628560531)) (node (lf 50691743) (lf 12116141563924) (lf 50691743) (lf 50691743)) (lf 114335) (lf 221527)) (node (node (lf 21650813585) (lf 27699223616) (lf 21650813585) (lf 21650813585)) (node (lf 14114132489) (lf 6696735035905060) (lf 14114132489) (lf 14114132489)) (lf 31332864681) (lf 15419379335208))) (node (node (node (lf 27017941639) (lf 21246262296) (lf 27017941639) (lf 27017941639)) (node (lf 8200149541) (lf 6624438387743752) (lf 8200149541) (lf 8200149541)) (node (lf 28105874121) (lf 31724722236) (lf 28105874121) (lf 28105874121)) (lf 64084188)) (node (node (lf 2285640201) (lf 65073180) (lf 2285640201) (lf 2285640201)) (node (lf 15717386773) (lf 8315212942824460) (lf 15717386773) (lf 15717386773)) (lf 59093717) (lf 197931)) (node (node (lf 41758355) (lf 15421642156076) (lf 41758355) (lf 41758355)) (node (lf 17071665) (lf 26345506836) (lf 17071665) (lf 17071665)) (lf 124647) (lf 199021)) (node (node (lf 18979) (lf 27702369356) (lf 18979) (lf 18979)) (node (lf 8177645701663880) (lf 31718430756) (lf 8177645701663880) (lf 8177645701663880)) (lf 61707947) (lf 13770118172736)))) (node (node (node (node (lf 83603) (lf 58803808) (lf 83603) (lf 83603)) (node (lf 60641959) (lf 15347297047564) (lf 60641959) (lf 60641959)) (node (lf 5984586550283113484) (lf 8316453383075878) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 66969319)) (node (node (lf 53287563) (lf 27688737816) (lf 53287563) (lf 53287563)) (node (lf 50157223) (lf 6909074462504968) (lf 50157223) (lf 50157223)) (lf 124627) (lf 199939)) (node (node (lf 23794622089) (lf 27421874206) (lf 23794622089) (lf 23794622089)) (node (lf 49632923) (lf 7331287467587596) (lf 49632923) (lf 49632923)) (lf 113355) (lf 220481)) (node (node (lf 14864921995400) (lf 17070915889204) (lf 14864921995400) (lf 14864921995400)) (node (lf 5840189336936548930) (lf 44646442) (lf 5840189336936548930) (lf 5840189336936548930)) (lf 62245573) (lf 13426105548816))) (node (node (node (lf 51714693) (lf 21244165136) (lf 51714693) (lf 51714693)) (node (lf 31317118629) (lf 15349719791654) (lf 31317118629) (lf 31317118629)) (node (lf 8318658068976780) (lf 6909079025907754) (lf 8318658068976780) (lf 8318658068976780)) (lf 33354359)) (node (node (lf 27552717451) (lf 44060700) (lf 27552717451) (lf 27552717451)) (node (lf 90673) (lf 11291505739788) (lf 90673) (lf 90673)) (lf 45591) (lf 220433)) (node (node (lf 7330465535301768) (lf 8951009304419368) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 17062723127) (lf 6626363338413070) (lf 17062723127) (lf 17062723127)) (lf 59095757) (lf 210255)) (node (node (lf 10069194215795726) (lf 8952248134058038) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 60658375) (lf 13494292351036) (lf 60658375) (lf 60658375)) (lf 60657319) (lf 26222821404))) (node (node (node (lf 70153) (lf 26881331216) (lf 70153) (lf 70153)) (node (lf 87691) (lf 15352409923644) (lf 87691) (lf 87691)) (node (lf 8389164117101710) (lf 8316454725253168) (lf 8389164117101710) (lf 8389164117101710)) (lf 33485089513)) (node (node (lf 38084231) (lf 52465692) (lf 38084231) (lf 38084231)) (node (lf 48064147) (lf 7329638200133644) (lf 48064147) (lf 48064147)) (lf 8670640303869078) (lf 220447)) (node (node (lf 28494080658) (lf 17479207775276) (lf 28494080658) (lf 28494080658)) (node (lf 50163359) (lf 22050523156) (lf 50163359) (lf 50163359)) (lf 7931769028452512) (lf 221531)) (node (node (lf 30241275537) (lf 8740318608402496) (lf 30241275537) (lf 30241275537)) (node (lf 31327621831) (lf 6626778608066596) (lf 31327621831) (lf 31327621831)) (lf 16042568028328) (lf 30115938348))) (node (node (node (lf 22722978441) (lf 15413589071896) (lf 22722978441) (lf 22722978441)) (node (lf 14645748269) (lf 12116138418184) (lf 14645748269) (lf 14645748269)) (node (lf 28105872017) (lf 31736256616) (lf 28105872017) (lf 28105872017)) (lf 32811104444)) (node (node (lf 10876100105) (lf 8948396622106654) (lf 10876100105) (lf 10876100105)) (node (lf 8470160935) (lf 6697144131543052) (lf 8470160935) (lf 8470160935)) (lf 59093705) (lf 201009)) (node (node (lf 78361) (lf 17484844941356) (lf 78361) (lf 78361)) (node (lf 25954187937) (lf 6909076073117716) (lf 25954187937) (lf 25954187937)) (lf 124611) (lf 197999)) (node (node (lf 85667) (lf 33339535436) (lf 85667) (lf 85667)) (node (lf 28089931) (lf 7331290688813092) (lf 28089931) (lf 28089931)) (lf 12814616116631596) (lf 15419385626688))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa836d6f5c2d20c252df424816a4b7496b2a28cf625a865e0a5836d653ca9e1a1994d6f1caaa1b052031b29add3b5cd9a35c431748083164824e9f3b58e9d35fce4235f52130c09b1e35d4e7f3cd8e7d0c5d2c248386c648483be42385b6498858e0c59b6f27f997606495f605a92d9484ca822a899562678ac143dc58e4234317498811e54780ca03490f50c0c31625f8301483ca82481caa20ed9b6d480dbc6481920e4809bd66b792116f5dbc648192021b2921334c9211483d20e4805bc76f19bb56f4cd324aa5bc76f192f96f3cd324c15bc76f192c16f2db1e38c5a0f24d9a0d6f1cd321b19ade4c15bc324b89ce0aa8c5e29c89556c1c9366c15bbf05a88ce0875a6b24d9a696eecb8e27880d21dd88d61ee5bb74b092fa34d93016ecc99e26e8ccd6ebca8e33b520f34d920d6eac7562585ba31af82f66e85a0f31b9a0d6e9c35a6e586516e8c35a6e7caae65583aa07183e96e6c9d26d55b973259b8e0bd85421885b932a38cf9667c2a20db4d8b0c18a7605a8d8a66783696e3caae0bd835a0ea5b8b26d89b21865b8705a83696e0c80629646170aa8a723179a99184c61226e86156dfc2d26ac5b7b3299ad96b0caae6b05b772a89b6d040c10266d40e703c80e601146ab2aa8ca61aa8d1d6dcc92e1cc894d386cf363865b6f2818ac16dacc326d85b671dd8ea73cd8ea62625b633268ca22c15b5f172972138fce4238f4e873c38e856d6c0ce0c45b570a883096d4caa26a25b4f2ab86ce6555ac71ae864e19485c26b15b4b2da8bbd6d1cc963335b4319c8cf56cfc5ae1c25b3b03383056cccaae6cc5b3727588ea2ad5b331a69955696c9366964dbf3908dbd6cbca7e2438abd6cac1022ef5b2736c8606387cf1e3875b233b39b1f3c78d896c6cc923228b056c5c98a3608f363a95ad36b48da96c4c0760ad80320655b0f24d8a8625a5b0b24d89696c1c74e2585b0324d89616bfcbda3be5afb0c29af70db9a7f3668d8565bc3460b49a7e0e0412365b8309047c11e00481216bcca8233d5aef2d78b2a2ef5aeb2e18cd56b9c0ce1ed5ae30a89a9b24b9a996b7cc8e6b6caaa3475ad728483316b4cf363b15acf0d581b20e65ab3274892e6ac4e3b3b58e393a4c92e27482d20a9830a3608d863cd8f2e36a8e920e08a262554f333cd8f316b2c1ee0da5ac71308b056b0c6be0bd99551b0c6c26985abf2a89a9d6aec77a1fb5ab73a48f2e3964e973c78e956acc9560c29aaf3a48f2e3615aab3239aa72aa869e3475aa33a48f2e36b5a9f2809a896a6c9563a58f1e367836d6a5cb5e3465a933188c6a2c15a8f38e8a1a3b58db9366cf2e3665a8b2a08ac16a1c67a5da5a830d1995a69fc36e69ecdaa3cd8d9569dc2e265559fb2a899f969cc9f63335a6f1dd87b5104c9de2ad4063018841169aca861d38965375c9ea0c44817205997d354c0e23758f263545a672df8b7a26f5a633298d1d02dc3fe2df80b5697c0760654f132ca8bb93becb2a3034dcb3728f123bd8bf9377cd12307423308c8185371cdde3448f123c08c1d164c5923be8dc5052c14a296419b2ce8cf5064c1920058199696ca7a25a594701d9945370da323705a57065887321588722965a530a180760ad59bf1c7894a1d140b702d8445336c08666f4ccb332899a3365a4f0d8835e0115a4b1a58649691ca8e33d4d3f34f800d651c19633a8135364da22167476f1c8886e1db486b0fe9945214c86a2148a59353cd4e3645a431c8876d68fcbfa1659a3b3be8ef168dc3fa01e84193becf2a37f441f0fe841d352cd4a3be5a333c98dd5300c82e3005a2f0fe8b4a1074d433508ddd68acbde2965a271659a233758f2637e5a1f3768df33ca8df1109c3fa1095a1b1c8808a2d38765685c3fa2cd841d37bcf2637b5a132f88c0d220ca8e2205a0f2a28969682cd5e393cf123935a070fe808a2d38421680cef667fcf1237259fb29e89ee2af59f70fd809a10b59f335b99ef3cd8da967acb3e33b59e72628db23c78ea9678cc5231d59df67899de43088c643159e342f93d623393d9677c8e223593ed676c0962d5842d675c4ae1278b362ed4e633c38e612f1caa227f89122af4bc32f18ada2f059d32a8893627b89bd673caa22808ac1672caa223c880622c59832a99981671c13a06159c32f98c491fcc35601147e71fc89961f959bf1c8895e2d1876d2f9cbe629659bb283833566dca0e0ce59b33b299af3cb8e9166aca7225499a70da99a33a5999f3c78d9d666ca6a0da8ab6665cd9a3cb8ec9664c7fa20d598f20588bd662c9fe2a888fa65f8a3e2ae59872a9877a20188ee22c59831de88b965fc77a65ecaa223e88b165dcaa22418a7e2ae59730c4996f36a8f36360596b28483390cfcbee296432f0cf899e0cb59670bb83520ea59632cb8bb5657cc063028b05656ca9e0d18a19655c35a0e7595326c899a04287e9286c67a653497724b89762868955653c2da0e0594b29988e620d413704d813e29659470208425650c286171593f0fb8411) (ReplayFast.packedGroup 6 0x1dd87fa2255c1728c88956addab61ed5c132fd8cf1703ca760a89b9a1cc9999702ca82701c9fe2ae5c032cc87656ffdaae0c15bfb10d86216fdca7a27b8ab96fbc08a2d384256fac6766de5be31fe88916f7ca6a6e15bd331b9bcb27d8cca6c09b0a2ea9ae16eacbb23325b3726c8cd56b8c0861d95acf2a29b01698c1c66d559db20188b166acc6e332599b6ab895165bca7e2ae50f72ec87e53cdcb321d74f2f01a80722594f2b02a89bd3c9cb3a2cf8cc626c87dd3c7ca966b3475724d87553c3ca726fb4f0b2a7996d3c1ca726b84eff24b99a93bcca926664e932a78e91377cb523774eeb17a9a613b7c58243d4ec32a49b35018cb260184e4311899d90e1ca9e0e1442f0fc842d12dc3f612d44bb0fd84b91d0c71e1d047471c787451cfc71e1cf474b1c78749256c92e25648972a58895255c92e255494f24b894d0e3ca9e0e3437f2a7837d0e2ca9e0e24d172a68d15227ca9622748932a58891226ca9622644170fb8415385ce423854ad73ca8ad534fcf2a34f4e4b3ca8e493afcf2a3bc4e773c38e7535ecf0e35e4d473c78d45383cf1e3834eab3cb8ea939bcf2e39b4e0b3cb8e093abcf363ab4e273898f093aece263ba4e533898e5135acec235a4d573b08d55388cf063884eb73c98efd359cf263594ad73b78ad528ecebe28e4eb33ae8a393abceb228e4eab3ad8a39262ceae2624d473aa8989003cd4600344330fc84316e3c2da0e0ca9e0e05b872778ab72a48ab56c1c9f22a19b056dbc2e20e74a1b2a78a196a5ca8a6a55a8f2aa9a8d6cbcaa26cb496b28489696a2caaa6a259e32d299e1663caa6663475f1c8875d1dac7221da4c5724f8c550a4c9420a444230fe8421106c3fa10644470ff84452b1caa22b14ac32a88ac12afcaa22af4abb2a88ab925cc93625c496724d896525bc93625b481b1ca88191d8c7221d847671c8876522ccaa622c4acb2a88ac91e2c7261e248b72a988b522bcaa622b48bb2a988b922fcaa622f4d1b2aa8d19348caaa34845c710185c5650c40665043a72ab83a50e6caae0e659572ab99550e7caae0e743a32ab83a1349caaa3495b571af9b8d65dc9fe65d59672ab99650eacaae0ea5b2319d92d56bec77e26f5acf0df8a3222544132778a920c49b221045a9f019810d6a5c93631c9ba96a3cca26a552970a992956a1caa61de89bd69dd4e257484625905a6317b97dd683caae6b3589f1f089bd347cb362ef47b32aa8d1d06edab61ec41b306c81ba011552b0b89b4d4c2daf60c052ff0ed9ac14bacaa20ed9a754b7c90e0f552d72a782d20e052d344082a24bc52cf0a583014afd2d64c14e5f3c78e5d38ec6f66f2831136ecdba38e86f5369ce423694dab3679b1e0c0496b3258cd5258cbf633e46db2ab86da698495324b89511b0c16a0dc43170c5837a25a8aa22a092c236a86c26a78a020f58aba24389624a952af2799af94a9d2024c149631a08a9e44092da4a88a76199829e65b47572589b061d58c0d1b0c96a0c5837a2a092c236a92d61b092a62668aa24c18d1f1b28d1d4a9caa22b08aba0f5826e24493022f09a0e49846c34988aa243d930644086ca1b08d1e4ad899a19e9a862ae8266244952a03592c94a6c29e29c92973179ab1424ca72421c2a26ac4dab4b0896a2a883164a99a9e0f292ae16d92622a89a9e0f290f62818a822ae8daa19d867a6b792be32582ea188948e3358cce11089be31a87be2ef4dab2a88a826a783ca43d90862818aba36a997623e81924a54dab43d929a2a8908623083462a78e2a38d8f363c38daa35e995a0e181a64ba88f248092ce4b7908b0348225421c3462a790924219ade1b0866619d908a6a386f54abd2624b0896a4a98aa26a783ca0c585b643d86824a68e2a3cd8daa65692b61ae989d4a6c6f619992a14a5c3462a792963cd8daa656838606992ae4b486ba05a96194a5ce2a35b86f6199929a4a581a66ef52bb2f69b614a9c96a2818a822a88ac20f283164b083462a792624bf90f66d5930a1b092ba286867a36a8f3638a86f619992a56d5c96a2818aa22a08ac20f285b649892c243d9b566db908d6d5d26243d8bc2683d2ca2e398a14bad2ea1b092ad4bfd2c24b5cd2e4c052c72e392c94acc7761ee510729d9b8525ac3160d19bb64b09bd244190fe0b492b236a8f363608d9668389c227989d24b192ee24d8c6e2a29b064b58a7625a52b30d18a9e65683824ac86826f192fd683db560c292ee0a592ab27d9a0d441c3166ed92c26f4910634c92024aa510734c9be227089c62779bde4419bc64ad5be334c866629a83466f89bc644182d20a79af96f8c66629a9be227d9bea0a782aa43e5beb6a092b56f4dbd24be5a9b29c9a996f4dbb66f489c60c592c26fa92a16fcca123335beb2848d326f792b66f193056f7c66629a9a820a59bdd6f4dbb628483164b09bea3259bc66f48a6a0d1866634c8cce3168c6e4bd9bef0aa9a996faca126f892a16f9cc8e3335be329a86664ad9a820a582aa6f7da0e4bc5bdb)) (q (ReplayFast.packedGroup 6 0x4d839e06158db63696e217b97d5185c9ce1855e1b2d0841d289c0760b0437700780226d843670d98a260dd5e172268a222ad5e1301f9e0f04c8189782c13a062400f0038745781c08225c5e03020808a2595d7b75e8ec977fcdb63a18db22a781a61dd8d4677eca2a2255df727a830977cc35a0f65a6b6c29b020a180860ad47f32908651129c9f269a439f01d807e25941b30e781b10bccb2a12941b306c839e0e983a20bc87f177bdb6234941bf06d81be0115deb01e9d716dadada6da8d21256c8ea2565de70ee869a1c45de30d683a1777cece6f741c31e181c222c5ddb2bd8c7575fc07a75f439f0d482ee0e75dd72a39b41774c5d21815dcf1a683a1763c9c629c88e605a8ab63bc8eca28c8e6e66b883e7638955056c1620565dcb3558ee5771c8a62485dc304e80660625dbf0d785c5384c2d63845dbb07183a1768ca7e7685db705a955976cc2a227483460485daf2408ac5468cc8231f91a176ac6ae07183a5769c6ae0e95b672a59b652b2c9fe2448ac9421ca720b590854b5c3464b55da32438ac5767c9ea0339c49766caf6303494f29b873225341230b681226e35d971dd9c9937fc95637f85f16dfc99e2b04f1b3c69d966df984a14195d5765c4c613c84ee5785b7f13584da57e4f1b3c697be56a84e25e74f1b3c695a613e97a9450c4c613d84ee6224f2313584de62f4f1b13384ca56d4f170208cbb2d28425276ca626df479b27691411e4c92e1e48e8e3a899ae3a98d4e3c6830e1e68cb925dc2d204892d5256c0ce104479324b89762568f160c38d823538ea63c887913c5c7961ea8ea63c58cb9726c0ce726514327389ea45047d329b89551efc7d21ef89bd2d8cb662d889bd764ca62255541b45289de5065d7f75c8cf975ece6e20f5d6f75b935175dcb2e75f5d732d0842575bd34634a9355488c2d60c24e9f1cc8951384c2d24884dff3a78e1137ccdf237f5d5f6659cf91bfc6fe4bc5b2319c9d816b4c29e0c246ff1bf91014aecd9a0dc46ff4b086fe46283c20f4908e4829aca3168a826d046ff1bf91010b1dad275342bf0b1801a0af46ff1bf918a4b092fa75792fa4ae92b675e92fa4ae92b60a88a720f6920a0b49d6e3258cca333899e2829d754aedd5e0b582a229c92ba746920a6c89d6f3169ab16c8dd6e33252bb0b58db2374db1e6e646ff4628dd24b082a229c93061aa92b60b586fe4c09ab231792a11bfdade75c86fe1c0920a31683460a88a722558f063a3865e67b9b221c2469f19c869e4ae9b416b2c2d20d189d20a88a726ff89563a38ea267b8da66b2837d763cc5a7045aa30e09aa2255415b05a815a762c742003ce520035d8701e8185760c6921c25d6f19c9d6e75fcb2a33c46ff6b786fe3328cf22ca8cf23238cf63468a8e72a5d7b0bd8c961a986221a986726d5852a1c25d7719c869233c870a1888b2a16c9b4975cc6b66b75d6f19c835a1a69b421948cf22a39a1175aca3e2ae5d6703392c9758c2a60c25d5f34a9301756c6063868d81755c0a66a75d531ca8a591e4c79232e40d30348221753ca622ad5d4b3169b41751c9ba0ea5d4367b9b8d74fc07a1095d3b10d84a12ebcba62eb8b054aeccfa2ce9ada4ae8d2174dcbda2c15d33169870972cc1a672c889974bcbb23355d2b28c883d4bbc1a608650ff069837d43ec7c66394dd337490fa27792ed374c9d227190fd30ece523744c2f30e8c2e2c15d276c29b0233b82b2748cb3e1d95d1f1cc82aa3bf5d133469ada3048676744889d746c3466535c330d18381253c94e70c8841745ca6e6649c322535d133a28dbe0e15d0f36599ee39f9cbb72e837d742cb461d75d0719d995559bc1a659b5d0304c818573fc77a22b5cfb0d1836d73dc9ba0cc5cf31dd9be121fc76a2cf887d076c3aa07481da0115cef6b48ab573ac0fe0cb5ce73238d19738c0fe0ce5cdf2fd8ced736c5c23155cd726589b60cd5cd32ea8b05733cb4e6905ccb2398ab5731c9ba0ce5cbf72f8955730c95272fd9ae3b28ab572ec9862255cb7258883d72cca320df5caf1de892130ccc3e30c9a9172acbda3035ca729f99cd71bc16a71b5ca30b59b99722c7727225c9f01f8765726c2d20698306725db1e7155c931dd81a67249c556ffdbfe2555c9339787b9723c9fe2b043132798c5a25c872e0c487b5722c0be1fa5c8720f8e763684f1f0b481a63c75c831b39ad900ac11200a82b571fdada3468676304838a2269c7b3a18db571dc2a66ac5c736cd87e971bca763668e6e0da8a3220d5bfb01d81856abdaae0c048771b49bf9202d95e202887571ac4be1945c6704d818d03ec0fa1d687e1718cbce2c28b962ff8ebe3b85c5f0d683a9716c06a0445c5736c8e823c743132618311714c9861ed48ab2f988aa2065c4f1de88b1712c2d60c45c471dd8895710c0721d85c3f3cb8111334cb3a3345c3b04c819570dca022ae5c3339d8e9906eca6e1cc81ba2545c2f27b9b5170ac6de6b75c272e18cd1708cb461d95c1f2a08ac5164c59264f5c1b) (ReplayFast.packedGroup 6 0x3b7858a4985c7b1fe81a60df9c7a225529729b9295674ccaa1e099d17eac72624e89bd7e9cf122ca9eed7e8c51a14586210a4c2de0a45cf72669cf502ec2e602e5f9f786841e2d28ced187c4060ff861d7e6d8b262d882262f4f8b02780660454f873e18f8a0115f971b19de1655c6c66555b7f0e883a62909b7d713c8fe7135f936b69b6a26699e97e3cca632685c57e2c2f61b483a52afc9022af899626788b229583993a7ca6e3a746c329d86c16b4c2d66b441bb27281b93c9cb2a3c95eeb09a9ee972fca6272f4f231318f21506c79a50640fb27c80f9712c9ea7125cfb29a9cf95dacaaa5da5d571209d557e1cb5e3c45e4729f9e45576c13a5765e2701b9e2576ac3ba76a43ef2809be5018c3ee0185cc32718a6273048ab0b888a97c6c9ee7c65e432819e417e0ca8270d5a9727c9a9522ac3b26cc4147296814622a4ed323988423b49d4d7dfc35a2ab87cd7dec35a0e65f770eb82e20ce9a0e0395e6f1fe9e6d5dac93a1c98a1232389bd1b9d76a1b997497dcd8ee585882e6385f6f04189157dac8be2455f6734a90557d8c9ee29e9b017d7c72a1c9890207388b17d6cc8e79e431b0c689bd7d5c48e10855eb1c8872628387e956fd5be57a5f531029e3a1429e597d3df4a61c84f66115f4b13184de6295f472728f0d6a8ca726a85d7b29988ca1fe9d7a7534ed339d8ed17d0d5f658a84d2577599729899967535f3f1249f017ceca1224e872632582ea26f46b71ad86450b1c2c60e05aa30aa83466a85f2f1999f2d7cdc1720d95f332829d2d0bec2fa26f5f2f0aa8a726a05f2b1b59add7c9c6727c8c6961c35f1f1ac86457c6ca7a2595f0f10d86ba1885cd32e89cd13c1c9d23c154832819a8951ac6961c2546751a948252284ee51954831329f0d51ad49e51a84d652053bf0048026063476f01f8b3e1db53b74f093b634a93bd47fc1a647f5f173b29d4d688c55a12b4e430269a210fcc3f23905d570939d557c4c0a60435f0f13194797c2c07a7955f0709583e17c0cb3652bc07a1085493524850252b5eff03f83dd7becb361259ef701b84217b1c48a7b14dcf3558dcd7bccbbe7bbcaea3035e731339e717bac49a16d5ee722290c57b8c0a67b7cb761115edb1f581157b5c53e1c251af46b91b634a91b97b4c24a0cd5ecf2da84457b2c0a6027856d7b1cb6a02984457b0d1f24788d2a47b5ebf34a940d7aecbce2ff547f51e949e113947d7adc0920384dc33709e99275c9d64e45eb345e8d324615eaf0259e917aac12e12d5e7f2a98aae04c9e7d7a9c7d62495ea32f584b579fc22a79f5e9f2d48b957a6c09a7a45e972d78aa62aa8bda3125e932d6842d68fc24a12c4acf2b38ad268f5e8f0d18a6a0da527b23692797a2cec67535e871a88621753c9c67535e832e58ebb3ae8de979fc09e0795e7b2848cd5046ca0a284811905dc05a1d09a0a05d5e77014993d680da022ff5e7304a8bd61668df212d5a231669a2210b56e32b38ad22ff45cb17296e217897d5172c5ce17296bd76ec6ae76e5b2f28183ca6cb5e6f1dd88d22255dbb0ee9db979ac1e26d55e6726e8d1a1569ad9797cc521715e0f019822a78353ef79793d623493ed798d7ee17598d5797c8ca23793d9794c9f62a28c6e6c047cf2a38a591dac7ce2cc80721da52ef23392ed792c9566689105253c9ca2534cd32ca8cd1050c282050804578dd5fa5ef850e62f57db01c8b321f38765576c07a06555af092826621e46476b79ada32686725f695da2b9864633e8cf22a28c75191c6462a397da5768afa2b98c0d191caaa5f695da1ca9ada2698a5a56b864678d55af19c97da57680222b995ae74c842156bc6725f695da008803a56b870e06182561c255af19c97da5769ada0109e4a32686aa79485c656b5e535f68fc657658632a28a8e69057db1008672101864900dc01e00d8185576c67257687095f2cb3e2d18cf1580d7d21419609570d5c2600964213c98b9570d7ca58084ee57057cb14184fa5f257a3420917e4a2928249d88e60aa9cbd584ca8e3028cf94b1d2624b19301576db6a19c9e5e2ce8cf679487f156bd5ae584986214195d9584c4d6136961156bd7a25f684e256b55bf56f97fe136963d56fc4e213595bd57ad88257a85065ec5e5f19c8d2233e85221fc5e3b7979e3a57884de56d5e3b13a9e39797d64660184da6225e5b79684e214197b5796d5ee13595c5632c45611797bd62bc86606443772d08376108581362b98ca60484fe5fd58cb13b84f664458af5f098ca14298ad795cb421085cbf2719cbd0b1c9c60b15e531488d21793c16a0895e4b3489e4e1489e49793c5ba19c8649792c6721c25e4723c8ab9790c3ce6d44e173178e152eedd762ee5e3f0a89d8d78ec50e5ea5e3719c8d2219285221c252bb4ae8dad0eac5520ea5e332f68b420dd842578bc4c613484ce5f598d677a960d67aca8a31c99ea6c059976658371385dbc20aa8ea238585f578aced60875e271238419788c0320b0530b29a829e4c25e1f))) (q (q (ReplayFast.packedGroup 6 0xe9cc96186414305083a5854c3c26af4c333468c326f959b73238c3234640ef0b980ee66d5b8f3018cf936ecdba6e35c233cb9c21853ca7a3cb9d997f1cb2a33246e71b99765727c5963808d427a64d273238d2525cdfc625c9b0a21b89f2727614b5d996b217a97797aacbd27aa542b222934d4d6c25e064534f4eb940a34c94114cae11a50a40b302d844602c89bd370d35a4ca8d364d344173708415851c0260058115850d74e1139735796c026005810d78ede3a796851213995a584fc24e84ec0666714dcf0158dce038400b10b800a12d61377849e0e1f84f0b1a08f0984cc3be2b25c072449c0584bc3ca6dd5b5b2799b597ffc1a625e9ffd84ac3ce6dd61276ab8e9d825ce7e67b83468254abf2408abd72be12272b89291dfc77e1fa61232828a0224a611f20488bd50ad3ce50a8d3250c611b84693d234a93c5846cd2e34d942d845c3fa0ff849d373cdce01861134a38bc74a28d2a4a443ab0ef8bc50ccc6ce0d69ada34889ba0ea4143284833a0cc809e01a8141843c94224d82c178dcb120fc87423928dd9751dbc20aa8ea2369836556dde3656d41470519d45842d7ba5fa845e5e556bf5af85de5fc5e378429e3613b84f25915e3784296061419e35842c50a14384f657e55b784295b656a851278d55b713f95b5842d7ce57184fa6016107321860972ec29e3c24d3f39f99ee72e4aef2a28ced0a0c2820ad4abf0728abe0ef8a3e29088b226d83991c7c01a00485c62bb8445057c71e3768de63928d3e355874205780e1840c7aa1d060cb07aa0ca4f160ff5b996f617996bd83ec2aa19b9569785ca8a31b9b4172cc2a225d4e870a88f09187c2ea325861d25ece7e67b9cb1034c58e034489f36d9e163a1897a2274abf0ef8abd3c9ca0a3c95d932719d910a4c35e0a44e9f2728e9d3e2c22a3e247932798791792ca727925e1f24d9e1d749ca8a7495dff2359dfd703c9d27035d1f2729d1d6ffc9d26ff60f727d8c6e6d15b372659b3583bd0b234c90d581ccc4230d9a9281c5e8b2368e8b83b9e89226c1a63a2889983cc4be19360ef236a0d583ac2a672f5c3f54b878670f55b714095b5839cc9233560e32cd8869837c43e12b44bf250893e171415312f8151836d98614ea0a1822e08a4e560d739f99ee069838a0e1898670560a71aea0a66b15d5324e9d51834c58a08760cf0c884ad7eedfba19360cb4e588ea42c429316f8291831c0ee66e60c307388f682fc80622d60bb0b49df580dc80680d88bd82dc58a4ad60b3236936d02ec43a02e60af02f83356e0caa66e060ab15985721108c362c160a7110857572cc1a672c898622760a320188ee73f609f1b29b6974cc6a274c609b1478651732ca6673260971fe9cbb0699cb9785cdb667b8e863b19e15824c2a627647831e089bd731c99a7315c6b6939c6a011608f0a889554a6c1560d94baf0b4929909fc15609f403f007803e0ad4ba704d8195202ca8e24281066c1874e31987e62e9880a2eb608b23493ad821c4de5d060836a38bb66588ced81fc50e5d54e933178e9181ece2637a5c232599c226c26077020841981cd95e33f606f1cc9139737cc5a737606b0b6867a0e2408f28382b2023427f09c827e06788c222560671b29a8b6a2899a6b660630d1829e25d5cdb3199cd9817c45a7ab605b46582a64776057101840219251bb1dd88c61ed40af02b8445466d1ba6f191992cfcb3e2ce9b013a2ce8a36f837d814da7e6f559db23d99d9813cbf67d084ea140984565cc2d265c837d812c40e5f760470278045810c16a1cc8efd21fc87e21e603f288837167ec90e67e59f367c8385498c8fa4db4edf3b79262420603b05983711d6c39e062408f1d68f2e0e79e020235cf32319cf180dc9a22965fd32439fd1743c1a61fe9d0e0dc60332738c5e80c5c8705a9c861b060330d1a02f0aa86666a6602b1fea009809c8fa4e5602332a9af9807cb3e1d74d5f3508d5d806c9fe6f860172fb8819804c8ce664600f645882e58f5c8b1cb9c89802c8ce22560072698d19696c9ee696600327f877a23e87e139ecd7e39e5fff35b821d6b9c8e26b95ffb27b839e76659f367c821d7fdcca63465be323e8ab96c9c1062edcb2a2ed537f1a0867a4df4d530fc809635441230b481226e385ce6c958f723f99813abc7fa39f8eae2609be1634d8f617897f1172c5ca5f798d217596e5699da661115fab2bc8afe32b9fa97fccb622ed5fef1f287c612c9ccf0229ccd1d8c7621d79a1a01c8b3212c4eb33518eb17fad7ca1d75fe76a38bb97f8c0821085fdf1f58bc17f6c08275c5fd72ca84b1766c9ee6969c227c647671f28f2e1d948432b89d9920ec83a2888841700c7c67005fd3240881952bcb4a52b5a432d1807e6905fcf0b490fd7f2cca634949932648a597f1cb3a2cf89717f0cb4a1085fbf39b88357eec5c231d5fb73f88fea0115caf1fa9cae1f95fb302981157ebc8b622f877a24a5ddb42080ce49c4adf2b79dd91d5c9f21d55abb27f88fa6ae5263) (ReplayFast.packedGroup 6 0x3f788023bc8d6e35c8d7639f99ae6c789520d3872e2c889860b3a002056936e7058369200cc3244580ce4d980c203180be274919e0a88a723168fe63f78d963678e7e6c78e960d3895226182ce2004ef30d2937a6a9819e3bc48031cb8b22800936e22587fa2009d893bcd0a230c911603393664678ef205aa1a53bcd0a282d821d0d3cc3244580ca49a80ce4d9919e0a89df66ea93810d2cc32445896e4dc89d246782a26a9819e4288fe63f79d4e7308eda2c88d7e85b88d20868ef203180ce030834a0d39d8985bd19e30c9116428896e4dc9d4e3b28d9a0a89ad705a83661979d8d25bdaa60679ad6078896d79bc8ea239a17d25bcc32445937a316919e428936e82ca16e6f78ece6c7896e0a59e6e4da9b064d9a193033830179bcc32445919e6f78eda35f8eca39b8ec639f816a1fe9f268029e6e086872e1dc936602f89f21f8496f30c9116467a0b26f78ece6c78e5e3b28e6e3b18e7e4db8c5a0c4936a7c99e6e1cb936627c896d0c4cc5a30c91166c18a860c45ad727b9ad686da01377393616b5cc5a7d89a5a0a5872e6a9919e4289ad60d99a6e078936d773c3c26d45b772359c456a9cc5a6a99b7669682967d8872e29e919e30c9116428835a773936286ba1b60d9816a4da9b0680493664db89e603388d61dd87b63968e66353a19286861b786e919d86bc35a7d8872e29e89362ab90a23688e7669b936e804936a86b88c26fd61af467816a29d88361fd8a596b9cc3244587721de93662799ae5804ca7a24d9b8169bcda239d8d9e3978c32445919e7c9936a6c1936627980ce2359a6d7c9ca7605aa0116dddaa62a09aa64dca1964d890a27c993822808aba230919e30c91160a8a1b64d980ce849936a23c936e86b9b7586dd19e30c91160a899764da816a86d836686ec6664c361b730c91164678d9e6c79b9a86bc2ca868c6c67175f277c99371865c3c22a099ce7ded3827c9cc5e4c35aa7428937a6a9937286590a24de833a4678c324458a6a2778ab63b39b1e0fa9f267de61970ce93724678c324458a6a2778ab63b39b1e1a69c5e7c9c2ca6e643134d980ce4b383116a9df264d8937a1a69c5e26e9aa5864c2ca267919e30c91166c09b0a1cb82960c19c6e033a17f4da9b064d95aa76a9a17b4e18d2a78593817c9d37a30c86e20fa835a0e886ce8644c337c98c324e1a17a34c8d2e865937985edf2630c938685f83b685e617f7c9919e85f90a24c386661b88c324e1921e0f886820d18a062a08d2e2ae93822309c024dc8a720aa9bda3658d9e67ba0d63a583824db897e79188fa254936a1cc9365700ca062a08aba31b9e524aa82b23329c022168ced85fdf2630c938685fa18a85e619b67b9c31862c3ca6af617f7c98c32862938580dca8e80d617b34c93790cec33a23a93657c9d36286680ef86d936203b9da70f19f25422c5864225ad7428919e234c1664ad40ef03b90a10d5c2e20ec9da503bc0ee36692b64678a6a86e816685e837103bd19e29a8c324e18eca34a938203b90a23b093660ce83562ad433b239a0b2661936903bcc324e1919e29a8eca34a938228480ee48783c60d58ab62309ad686881020ce936603f88de234936a4db880622d88b226c8b7279e9f773338c6a2ef5ad719d839b19c870d0d5c9c6785937103bceca30c93863f88fea0b883b20e683520d580ee428a1ae2849f7503bd19e29a8fe23fa8ec285f93664e08a0e6b5833a03b806a01161bb467834622a921d0d7c64a0d7865186dd3621a586721c2851e19287f21948cf60d7c35e79761b30a5910586bcd2a4e061a346782ca6ec8c5a31b930e6a8937185fe17e30ccc3286886b64d861a3868937a34d938270a8c31868cc32520c3b65204c33467921e868936230c937a2818fe23fa87b28278c8e67a93824dca0324c35d0f0d1816a2339d0d86ae09636561a765d9369868cc32866de424de4c337c7a19a4d88fe23fa8d364e08a1230c619f1409549866cc8e4e08d367c79361865dabe4e0619334c9385863dabe862cd2e4e061870719f95860ca0a3354cc72cc8cc585fcd2a4e14dd33748d9d85ec66e4c361032718d3634c93824e19ade19d897580bcc5a80b47ef28287ed3aecb4a7f8461310183fe18449b72c4a10126ac35a1b38651002cb5a2f58009268c9aa26589b62688b6212687c22ef4b9310b8eba2e461770d181a665c61732379d4d74ac16a74a8ef185bc9226c1892585ac40610086590e3ddfe0e34edf3b792c249b858642c41771ea81753cac2e63ca579f13a979d859c3fe100856d709ca822ae5bff1ed872e7945b771dd8a96279892e0a88a726ff83063168d823638ea63988c7a70992b15eac2d66b4829e1998d823618ea63668a2e287836d450ca826dd4f235ea91423c898495ead7be60184d25ea60ff27483460aa8975634ca8a33d430f032830d3bae0fe3ba98d1858c492685615f1a499416f6ca726f6552b0eb9529856ca1274b61571998a6a6a05dcf0f09dcd262c77627a898a3539b59)) (q (ReplayFast.packedGroup 6 0x445800e06882ca0b4921e0b39daa4d842cf34d8d324e09c2a4e141a34678c326e69115058ce8e39f9cf1056c3d267340c30d68a59003d0a200388c20309bf64de833a23a88e682c93664da88061de874e27c8a861f8887a3cb9d01030c00e4289372030937a239936a82c88064678c32445815a6b2921e0a8835a7df82be03e83ea51640fb7df86721a6a0f1030cc32445815a46790a26b2921e00388c27e08a8203093822ae936234b899a7209385031ca7282340c32a0800e2308815003c0fa4d8830a4678c3244590a2058936a05a800e4e08a024c386660a783663658d9e3688d9a39f9b1e39d8e2e0c080be03380ca4d9926a2ec9aba4db87fa7c9872e1fa8772802889207e8c121bd86763448d264e1400f4c390a230c91162c580ce4d980c203180fa4d8919e058936a05a830a0568fe63f786660a79d460d993723658d9e3689bf639f8e0e6c78e7623e85f677d936e26182ce1fe9f268028b26068800d2c5c0fa4d88c3244590a246781624da816a4c3866625bc29e1eecdaa0d9416303e93620c2815a4678c3244590a220799764d9896e4dc89ee791936e36293824c3877603389e6199829e0c08d863638d9a3828e620d985f61ed87ba6ee81620598b160188c3a1d24d8b0c299764d9896e4dc89ee791936e1dd90a230c911603389e6467930e0a783023638e626ff496f4288c32445830a65d936603389e6056919e29c82a2257daae82348d33538301205c15a4288c32445919e6fd8ac64dc83c26b2921d1e1c2a22749e4903ec0fa0c2919e30c9116234921e0b4895e205878636c9b1e39648174288c3244580ce205495f30c9116279881765d93651e1c30a46790a230c91160569aca4dc8a7a27b83460b490fe0df936e06788f26619c3e67240fb46790a230c9116234921e0d182d24da80fa4d989e60338786362441305a8a7a27b86c23679b1e0c182968539ffa53840fb234921e428936a4678c32445815a6b293720c28a7a27b80fa1049be24db441305aa09635b92ed03ec8d2487896e1e18c3244590a2032926a02f936a467815a6b293720c2841205a83464418d96825936e23e8816800877a03e818a257957525bd0a2467936a05a8a7630c91160569aca4dc83460b4830a067837e36b8d9a39b91060a59f1a1cb9e12664926258848d30c284a70f09b322679dcd0c2c15a4678c3244590a24de8a6a2779bde3b28d9a66ba08e4dc896e4da8ef20c2930e0a7835a1a68e3e4d99b061299436234836550dc65e31999421934e3f6f78ece6c7a1910c2cef230c937a42893620fa930e30c91164679bde3b68e3e3b39b1e3b28d9a27786660a783660c2830208182ca74186f53bcc96e4da8c32445919e4de9bde3b39b1e3b199ee27790a248782d20d190fe0df936e06799864d980ce396c3120c1496f30c9116467937a29a89de6f78eca428816a39b8d9a1e19d2a0d98bf61978cfa4678c32445937a6f78eca2778a6a05699ae8238a8a4dc478730c911646783130a7930d056d19e30c91164288c5a056921e0b4834625b831203393661e1937a29a9bde3b18eca67b8d9a0df81ee0d2836a4dc829627c8a8a6c247874288c324458312033936602f896e056921e316a1a6467834630c911605a84124dc82a22748efe0d2872e365a002825936d104d19e05a8a760d18c3244582d27d89a5a1cb829671b910636b8da269b837e39d936e06788361fd997d0c4c96e467815a487834630c91160b48c5a4288ef24dc83124da8a7605a84127d89a5a1cb829671b910636b8e5a3618da269b837e0c18e764db819e27988366b993661fd9979104d19e0c4936a29d896e056921e30c91160b484124de4313428815a487896e3bc937230c91160b48c5a4679b064d989e61e183060a59a5a0c4937a3979ddd1e1d0a2056921e25b8ef24dc8c5a6c1919e0d18c3244582d23609b1e67b8ece43f837e6f7936e067937a67288f26968786716952d3bcd19e0d18c3244582d229c82a227483063608d866c799ee36699ae3b390fe0d291062549bde4db81564da872e4de88062c8ca7e23c887925bd19e056921e0d18c3244582d231690a225b8b224dc82a227483063608d8667b8d9a0df81f60d24b234288c5a2309e6e6fd937925bd19e0d18c3244582d2033820a07f93660df8dae366834a4dc9e6e6c1937a4daa1b2696434b29c82a20da415b4288c32445815a0d280be03380ca49a9366230896e702937925bd366230a0b21de88024e08d3634a93621ad9385200cbb21fb434b05688c26a990a20d29362200937a2a083c22b14803078a0b10d2c6e2056919e30c911625b93720a89aa6428834a4de83ea239a0b24da81d607788067df8942516943601a9fb50d2c8c27e09f79056d19e30c911625b93720a89aa606790a20d2937a056a1964d8930e199919e4ada0b605982220d3ced60d9415b0d2937a4288c3244580ce4d989fe80490a230c9116033936603080be0d2937a25b9372274919e0a88a726a9819e3168fe6) (ReplayFast.packedGroup 6 0x29c999d3eed08e6f186f203b920a06883463208a1a0b68dae36c8d9a6c786c24b699764b289e27679dfe44092e62819e453c1ca7605a83464ae8a192f4c2da77f46d71bc9bbd00fc3463c1401f007803e766410303b86e26af9e4226b86fd03bd4fe03b8fba2f48fc26fc8c926ec8cca28492fa34c92c20f194ea0408bbe19c9d7503bd2fa3ee80ee53f8d324b09e164bc40ef1b5930625192fa3ee8bd23f09bf23228c923258d324b0867222a80ee33c4fc31b593065568fba3188c6e316918a4be8d324b0908e3f08fc64bc92a20aa9cbe23688e623a86724b992da4b28a8e81ca0a1561ca3e560c67233e55770d19cfa69e8381556d2fa53f8d324b086722f492fa34c92c20f1950316b871953fc6d64c146070d1816a3219d1a0b6868636b8db23668e1e7a386c2173860503bc0ee46292f23f08fc6482908e65786860b683464b688e60b151c71f589290cfc33e1964fb73149941336c9ba654810a33699b92f4d2fa2f492c21b59bcd2f4c6d61b88fb61bf9e1647149af2a289367948c6e4aa8cca69c87222cc808600f89ae3248c8a0a08bd22c14fb719c8fb61c38fba4408676785869a4bc920a76c918953eda46210406b5d79b5e5d9402b01a80293eec6d64714fb70688fb61b591c683d92f13edc6e225186fe252c6721a4870d1b5d4f64be8fb63f08d364c09ade3238fc634099b625286d66fc8b953edcfb67c79bb53edcc8e3ed9a724bc4fb731b8fba3ed99b526dc05626d54f77c792c153ac3c673854d70ad8965516d82a11a981d50dc37e3b1897e2ad52cf4b39f194e1c2a684953830d189d272c53732779ad14dbde1a68b8cf14dac3c2482534b0f49dad3a1ca723a1530f462908e4b692e6487ca7674351c74c092fa34a93053cbc34625d498b2a589892f4da2a33b4b9744092b627c9189252d20a1b793051cfc63221c404b487804a6fb976d08cc25e2178191020da320fc404b487804a5dc973e13a8bf62cda1623cb404b487804a1ea973e134974a7899501012d73e13a84d2471804a020971e68d9589020c04a4879a365cf804a4878b1a13a8bd22fd894a1069e265688082535955a4c98e4668c8eb60fc9582149852e5658dde567408b0938191017c4624d2404b2c6973e13a91c6112808a012805601782324da8b562e5957e53d96aa09381920619d02207803259799f63768e4a1cf89460b04b9708c848e54042331349749022d73e134974a0228b564db921d022d73e134974a02282324db91c60228232597852a5c5408b112930e2c6973e13a91c667d8b963b88ee63928d561d0881e022936a02480e207a937211d819255f53730649581022c44a5cf84d2471971e5cb808a11e81ea7ad94fd2e5c44a2c68b954dbc4765cc536b4da94fa11d94f54dac48212397154c3cb1a7a04233112934a5cf84ea13491c608c930e123957e5979367019824e740530f5c7958a598806e4c3423353d94fe53594ea01e82314d2cb561ea8b1a7a083f14c9c05e66f44330258b5611884312cdcb3674f530f08a9d014bbc112009818549ac06685181852e4cb560268b91498c4866d2423304c8231487d722471c4de5cf494b2d29d3e252958d46ed71a5ca84e65c9519f14d8d19445d116142a085445d7461359789428caaa4ca4fe72d58b913f8c06e7d54fdf430817241c4c3b30e971a141974130ec4e21369725252d77613a973d21ad77a32d9771022c1923f7973a56284e25d38cea56284da5c784e25d38ce22d0886a5ab9d725d68c3a022975225290ca059816e4714fdf3f781923cb4fdf3f7850213a97393f7d74613397553cbd58a56684d25614ef303f996934fc1a60d18166162821e35b8d7234f8d9a80f4b8f0ef8b8d396c10a12a4e3f0ba9f0d27fc9fe23e9d6a73f4dab2829c71362ca0a3259d2d058c1623a74c3b0229e052e3c1c67e24b170fa83e20b89c5d27cc67a76c485303388d608648173258a127dd896909fc7761fe827e664474f16c80fe09c438f0b68c861a1838d1a7cd3234b93490cecd2a4c943130a889510b3ca8a24d92aa31b9e5233b80862149d21068cc32445919e0c4800e46781a24de8a820b393620f4815a7019b5270b8ac676893824d989c24dc88c2240936a29c936e3a787321fe87763a38e9a06e8e7e3988e762e3889646e999249a819e02f815616c82710b3c1a24de800e0b393860ce921e0e8c3be1b39a890cec2ce4e18c32445919e3f88fea0ce86766b793827e4930e2eb93710ced19e0d18c3244581a24de8a820039c064d989e625d42cf4678c3244581a24de800e0b3921e0b483461a0838236c9b1e77d93827e0890e4da8a7686d8f090b3c1a24de800e0efa18d068c2ce4d881a24dc8d324e18d364e0830b31b89f66f942cf06893722a28fea3f8869e85e41a330c9116277919e29a81a23619b1e36699ae3b39d922549bde31682ce48783467a3a102209936277593690b3c1a236199ae7648c5a00382ce4d883ba6d086721a69de60d683a214787f1068cc32)))) (q (q (q (ReplayFast.packedGroup 6 0x3e1c72a24e904e7df90263ea89de2368ab23e18ab63b199ee0b490fe0d18f95579c6b23494717480943657985ae1a587163ea8f963db834627792b62a39b423f18fd6316866e3c355e74158d3240354371ca893a7df489f29a834623681a6227897a50d55a30f49c2d1c5c3c61c5559705b800d539c8ce59b54d7620985213b97b14e1cd2e411536b4039327413930f34d90414c1cd2e415530329d9c854b9c3be67e52db7c68f167d845d717598da17696bd3d6c2aa3d642c379482c14b4c00e7d49e39416d05a5f097ae13395b94b2c10a2ec95e94b1dcee70c4f873e18f8e29c92093e1ca6a2988f852f4c5366b6432f0f187220088af22b99e522f49cea73d832e6ca9e7921ac3be6af43af0eb88694afc2e25da52b71c89e5240c52a71c8802201089f62a194d54a8d976404520b1c89e5240a4f871c88022010803a00b9e523e143ef31683ed46ec72200880420ad9f19450c346445daf66f5510303394e5436caae0d69d51423c6721c880222bf80422b98cf60ad9f1a31d45d763696f617597f1419d11646e505b41684f2136984d416d5fe13195e53eed0d649781a65044f1f56c95de137962930aca4233e4c2701297752b4cc262b48c293bce0520d94eaf09681913aac8ba2229411399cb0e1ea9325341c54a1c24c7b57d95b213195dd2f9c29e5ac4bd301082c12e1d50a1169799257de625bc48d30eea18521ac2e23bc439b1a683991bfdb1e56746d72f99b610c5c6ca7e4427f3168ced06ec0ce4e141030b883ae65540ef39a883d003c0ee2a0800e0408c7a34b92c27908bd24b2910265d9c8e70192da423918a09f82d2226400f0408cb200392be03b8a821bf82fe0c592c23ee83d24da81ba4b986fe0b480ee23c92da462908e4a883460a7910669f959d0c5c0ee2a080ee2b1810203b9c2e06e878e4bc92e623c92da1cc886906ec77604089e21b586fe06e88d603387b639599ee39f8f1e0408cb200380ee46283164bc9c2e257827f4da80ed06ec00e4c1810234b92c21bf82fe1b587761e38cb203b8a823ee88c246288d24238a760f49c2e4b492f206e8e9e0c592c63a38e9a02f85b239f8e7609f49772a0a12d1bfc6fe44046d704080ee1cb86d670b8a7a6fd9f1a23082962e18c7a34b92c20f4a12a4da8976436930e416497703b86d670b810231e8d2e4b0936a0f48b861cb9f1a0a59bf62308a962789d964198a760d19bd625d8d823448d0a3ab4c7b00393052e1c0ee1cb86d67c682966fd9c2e003930604080ee34b92c20f086fe230877604089e244088d272692091b5c6fe1b591891bfc0ee0408cb200386fe0f3895f4af92c11bfd14203b46d744092f21cc86d60338b861bf88d22574b870408cb200392bd1b5c10232c800e1b588c225792be1bf495f70780ed1b5c6d604048d303b92da243908d1b5c2a229c89e21b592b232d895d1b5c8d2399431729c89e66ad8311040c1024c092a62a680ee28086d64b0918a48391022e192da65d9e464b292e627987760c592b632195950c5c6d646288760c54b8703b86d62a09f8246283162078b861f1cc6e7948cca1f19bc92e1c6d603b920e440918a0c592f221d92b60b590927038c5a6ea92c921dc2f632588751b5e15203b41034c08102482438f069838d040c1021b592a62a680ee28091024b682d229f99767918aba4b292e6230890e279877642380ce0699c927158b863358c7a28bddfe3518a2e43f46d74a980ee28086d679092c242392da4629c0265d9e460d192f24b292e627281a60e392b63258cce80b92a11b5e18a03b410320786d604092a603b86e24238a828629c06462910255683166f492f1260c2a66f546d71b582fe07a80ee6af89ae597489b29d83462a687fa2339c7a43f889a2608dae3418ea91b5d2a603b95a258888c223e86d6040530f0d1a1aa44146d707a881e1a092e683581a635b918a1b5930d597c3d61b886fd568d5a24b256237e080ed568d18a05a91020d180ee70092f274792a1040c1024b0559f2799b39556c6824e04b3306988d61dd82d27259b5921ad76e742875e2cc886953dca7e84a400f00394f54aede0232e4fbb03b9bf61bf8ac52f4c0ee4b2a01a4b94b973208bd281a400f46280ee00383a234092a603b8a82003a12e440930248283462e592f26fd890e4a892da199829e29d836e69fa0b92e5d1022e59bea4e0400f1b880ee3ee9102003920a0f59c2e6a292f219d9381003c00e4b980ee53f955a79188062639f7d003cd024a993023ee910227a86e203b8a822a592ba1b6800e32094fe55699764b28776565d7aa4a8555b42392da064816a57d86ee1b7961953fdc821b789ba348853a71752bb440908e03b920a0f5a1767239d653eecd024a9908e4c080ee2a0920e2818fba4828aba0d188c253a92e606992ba4b299764b6930e05a86ea67c52bb27892b953acc464bec6ca34852bb1dd81a67448c7a32981a22f48a193eec0ee2a08fba701a12e1bb920a44092ca0d189e625d829e4a84fc3) (ReplayFast.packedGroup 6 0x4b1ca0a1f851570569b6a3124df313481fa4b18df2166479b506879a27189d245556ab365897e86656a777f90fd569d5a6544566f11b972559ac2aa0a79121598c4da4b0565f0a787bb03387b9596c2a646a56530a98c5e5bd55ff57f9b45588c1ee544462710d862557fcb2e33555a7569983957adc060f555c73c6800d0bccb420bc4f233c8800d56ed52211898b9569c46e5e6557f2849b45076c6c607647cb1f29c41300cbce30054c351d846a53040bb02e804537dcbd67a88b5237d8e26307557b3448fb954ccb5e54c40eb1ea80e9557d1920a8933954cc93e24e8b2a74d551f02481fa038550f01da10d264c06624e894204ca045263c98e26454e72d69e9a516e07a30854531329645139d45251695d613995f9516c51213a9849514d60661584e262f54378139f4213398714e1e04e629530f4c384f214084ce5ed530f4c395c613195ed4c3c4d213d95a53baceea18a85d54c1c9ca6dc52ff0ae83e112dcbd67ab9a1e12d4cc7592980a143993931ecc7a33197ba13397a5331c4f213698451d7c75e7428cc530bcc2e73947471ea87454bad346103928903ac05678d40bb03a80b91d3c3c61d3431327483114b2c9ee85352c71349ea9031c9d203152b77d78159053c14e80552a7859a0a53b4ca663b452a327e9d251d8dfee1d8520b2779bd5327cc9e736508f69e86c1416cc922da9e79411ca6a4b1502b1108621409c66a80e50230b69575405c0667404feb56d800d3f6c06604e82520614fc71bb85953efcb1e64f4faf5fa8cb65fc4f8713d850255f4f733dc950e607847260a4f733dc845a11795313dcd51e11898a13d7cf723d7a1093dcd45a5e54f5f11384566284f4f23290c53a2cb1e79d489f55a956213b955d0aeca822b19c2628183d5056c15a0ae889e7c78e8a410489f0ae815a7d990410aec15a0ae8f4e2a08cb24039e4242342bb8198f5e6f18fea3e5889e0ae867a0568c820b6930e3d483422868db2387860a10a99ee38a802200e8ae63d986f615f8f7218f8632109800e416856608b81853dcc89e05682ba3d7930e3d4834228699ee38a867a3d986f62a08afa2b98cfa1ec899a0038c0e709858a2438f493d9c66a0034f5f2278f4f4c18159227c89e4034e8b34d900d227c15a2278c7734a9f1e415489f19c82ba4108a8279083d233d91ba3db8f963d28c5a6b290310aec89e3d78e8a3d98faa0568cb20088afe0108ae63e38e6a40a82ba0a88f4e3ff8f726b086be6d583ea0908fce31d8c5e5c486ee5b74f733e38f6639a902a0a8872a24e9f7e40589ea3f692223618d9a3ef866a7cd4f4f056889e3d78e8a3d98faa008804239a82ba3e3902a0a88f723f6835a19c90da297872a24e9f7e40589ea40992224218d863168e6e76e8f422338f4d3dcce6a40a872a24e9f7e4058f8e32c80222bf803a2b99ac20ee8fce31d8f420628c5e05a95793a2ce8a3ea4f6326e9c813d7cfaa2ab815a32c82e23d78f6228192fe7ea4f633d78faa22a889e05693863ff4f5f3ea889e1b392ea410489f2278fa93d6cc820b58ea53d3d0261fe816a704883d39aca8a4364c331b3835a1ec8acb26e9b9d227c15a34d900e0568d2a1ca893a22a86b63e68f727df88d243686724088f4e2a29e3e40e432f79091b9056c32e3ea889e2a08159246c3d22b2415b056891a403415b227a12a46e90323e5889e413815a3d28a72227904e84a8a022ae88c240981a630c8f5a1fea09605a9d0e35b8e6a087883e13f800d3d6cf5e7529ac930cd0262278f6e27482a276592a1246c91a30c9055246d04e2278aa22469f3a1a092b63db8f9683f8fd53d4caa21ca893a2a08a59246c022010803a00b891a7ed4c33480904d0e1c3460e1491b4138f961c89e5240c9f2e3f54717003866a34f432f0cb904e40980221ca893a00e8ae62ab871630c8e8a3d08f523d992be7ce90463f6867e3e39f7e405818a233816a1b196523ef891a4b28fae1088fce10395b93d4c32e1c58e8a30c86e241382fe0fa8f8e0bf8f42008872a24e804200e920a25182a27df82ba405818a76d4e8b2a090d930cd04e2278a02773900d227c32e4104717861832e0ef90410cbd04e2278716407904e30c92024098faa4158d324038e8a0cb8f6d3a2c8ca2999b863b28d9a3e583463f181720d292b530cc7164138c323a28ab2248802e00e81e64098f4a2ac8faa40783e25394e8b2ac892200b803a07990263d28afa2bc9aaa3128e8a0698fa93a2c8da5a98faa3a2905530cd04e227c89e0d6869a19c86521938afe0109b96171489f227900d2c5cb167e5489f4139c2a34c90551c5d04e1c58f4a41387162ac8f5250d8c323d890563d690262278e8b2368d123a292b5227c89e3e54f636aa83e130cd02630c81a63d64c3300b871600e943607994527ce920230c8f5a00b871600e943607990561a18d3259a86964034f5b50d8fa93d5c29682b4f534138f8650d90264a98f6200880420ae8f521c58ab200e802e0798f560f681a63d69659)) (q (ReplayFast.packedGroup 6 0x16c90ca239839a19c82ea1a4817e2848c9655f896a6c895fe1888486498966a0649a2e1fc86525608a522928bf66a187be03b95be4b845b30e686720f193424ce870e1c685b217353430e683c6252529f0e69e42505439b0e691d503bc16a29d87fa82580ed4a1c6720f49501491c0661fa4db736d8d7a086503b0f086ae0789b7d40dc66e0034edb0f69f213b5c6721a59b3d2f9dfae2484a57295864d2b2ca3e33d417f1aa817d03ec81e04880fa53d941503ed14647580fa20781220af8be656246131ab870d03ec0fa18499764f740fb3b680fa0f0924903eceda3b588062078122491835a1a686722b280f93b6ced6201861229f83d279190ca26599ca06791460b4898e0d0837e36c9b1e567914a4754ed718483d243283c245194062cc924919ac1a61dd88d67444613207812250541b70d98ed6089417f40d9425048c122475415305f880e0d881b6054412304893ba1848d36508461348083a5170c66a199929d0e9ceda509437322f8159048d3f2048903a0dc82ea1a48c96188844238f83a617086122a39b225608816657a0da05643730dc903b40d9f1e509503734a94210dcc3726aa903640e8a8e19c9b42560961200393423188c06657866e6c69e7a2e89a1681292854dcc166003437322a8a6a2a386726d09582068924a40b9032584800e3188c06657933a0b68346746868619b9b1a36b957679e8d9a0a58ba268583724a38166607412304891d5493dbc64ca41230e691460488ab26e8924d4cfc29e5ba524f2ac83de6f182be3b68be64d0514b0a793390e6c39a4514acb6d5865219c851e1c2439b19c800e4ce82be0a7866e5b941234fc839a048914a2b251db0cc89a92b2cab20f7835a5099c821b38ac9452c1223b6cd324ee4123451839a04883ba43286720af8a8e0d6958200391d64ce866e05980fa0a7885655a41230488eda7c7800e4dd91de493934219b979e4dc9a7e73e439b452839a3d89425453c1660d9439b0e68d3244891aa0af91d90e6c39a452d14e048914a4cf9ade19d91464ce93ba49291d619996054cfd37649391de4d093c25e7a155452c2be4528d3644891aa476cbe64c6514b0af914a4768be64cf514f04882be7c7867200391de4d0866e5e796b53b6df1e453412349291d645181a24ce8a6a0d189de32186860489cb935fceda35f97693d8cf626d356cf0d68aae1b39c820518d2159ac2ea7e8565b18f814e296564f03392120895603100840669255ef2828111030caae12f80c13dccf5e3dc95cb01b9e554c7d18e44293164c793124c682a25eb50df59a965a43755376a48cf1370c4ea54d41c30708806009469f5b398aa17798950cecdc21a7833a4c74f1f5d198723c784da5fb54d75ca8a2513bd4d657284ee13c964d572d60263154d760397d213e95c92e9c346747439f24d839e2e94caf5358cae13595ed32bd7aa5ff4c4f3138cad622dd7232e8cf1009c0120098195616c24a1c6581b2c38cb62e457f3546988e5f5e05e60657c7538964a81795d102bc47e2da80ad5ead4d613297c557bd88213198b5522d7265d084c65d345131c9872a22b8159139c4e600344ff522851257d84fe58a451314484fa629548b626961614098ed514c54e1c2530729b9305513d44e5f798661319899513d44e61184ee5e9544f13584ca5ee4dd32a28c6633d434b0d182d2374834950fd44e52284fa50f544f13384ca51344e713997aa57b84ce51455ef5ea988a13e95ed5eac4fe14084d2578572b00c801a06555ab338930d0c9d7f256a431b0c9a10e0c6571f62597d613d98d556ad7aa5ee559b6c68ccd562d34670b93393e1d58a3e1972a13c9599562d71e81f95894c3d30e56a41431ab8141615c06e7be985332e8cc9613ca8a4aedbee4ae582b13396cd5e7c2aa0a7914d595d6c661d85de61755f361695f2140989150dc4d2595538750d93854aed2ba6c0560729a9cb9575cc966ec862156ad60656a850e5e755ab56a84de575581f0f190c90a3c01a0a39a555fcdf4e5e984d25fb530b0d193095faca123169b455f3c0320068185005c016788548f140948d5f0c5025fb57b72d29d3d5ecc47e68557af1cc88de73057ab7d298455e5db460684ef30a789ea3bc577330f8ca2346576f323a181411c2d22779045173c06a173976e852801a79745cf01aa15e3ed8ae27f885e501ad7665d7806a17385d25ac8eba5de576f8529fc24a3d7665c885e25ac45e75d9977a17997212f1d08223992752baddda43c46474a386462f14adb2b68aea77b42e70b9a0c5423d08e74641430ec82e20509b6d5dac166422575b2399d4e0aa8eca3669ad55d5ca0279156074c397ce61584da58157530d186155d1cf1e13a850e5e9573b04d9a5d051c9a6051573362a97ba17698955cbdcd2332571b7d89ae269657170aa9bda3a7d9a23a757132c6805a1d056df13684e251d56bf2b69eed5abd3e21cc94154f5c8264f54c573188c55354c04e354541b012959a5d184da5ca487b2a38879) (ReplayFast.packedGroup 6 0x2a0821e05886e24a7924a06891464f7867a279a0624ce41532978a762b08aba4b793f102ec16202ea0f61b894167ca83a502ec16208782b24aa82960c280ba34c81a2497a1564d540bb49489ae0c2937e0d19e521c892aa0a58c6e2a28cf6197800e0689a8236e8a7616285824fd90ce4a2815202e42b31b892020e9941502ec0fe16aa11627d8cce6c389b20ab82b202e464b1929dbe194421f0588a4a289821e48389ad087d0ca7e088c2483800e162816627c9b56067821e35c8d9a508914a45149f370a90ca483942645181a24ce829e27c4a530ed9c2d1eed3ea05a87b9289ca5228941db0d686c685a81d9292c86a2924dd70ef9c2d292ca4a294c1621d58d325054a4b21a8a270589c2a28987561b883a5289d41e1d5cc6e2a289362ab835a0b38cee68a875525fc8b205642cf2ab835a0b349530ff8402159485305a9d1d0e0c6d25be433334486f5058c332292816229c8a8237582aa1998852281920e84b9c2649690d223083461a09bda3658d9e67ba0d63a58382503897e79188fa2548a264ff485337582aa0588a4a251915a0af86ea4968a52434800e56294222dc81660688da279a9b5635e940e0679bbe2149341375c1624d44333058833250c4b73162800d294c3be5ac4a4b0cc816206f4a271cc93e506fc6e24ca40bb06f80b91bac2a21ba47bf07b96151d7c50e564461f0319cde20f461b3a78365058c33225186e23759f82058920e8628f0e1d781a216fd57e3188c6a2a89f3a25a861e0ba8c968629f821ae8e3e188861a11085be2058b061ef87d61308a5266e9ac63c58a2600385b656a475f292875e0aa89f31999086003475f29c921a06dd02600341636af8a827e08a0225186e206d83d64a78e12182890227c81a2325875e1ae8b7219992ea25182be058868255d970e81b9135058d23a48f81621cc8d125c34b73443955a48649f327c9f2e43b923a493923d06dd2ea25182be7e08a822808aa21b8886a06d8fba0688c9621d82f61b4835a79a8ede16d96d65178d1226f96da2dc99c13eec67e4ba89460af8a822a8835a1b18f6600394622968fba421d4221628d9a38b95e93eed05e72890863618c5a3668cee0d9884a05c90c106dc86a4ba9f82230915e4d590d6199958a06888764a4858e032937206d4f0f49793560d186667cb9bda0688d9655f99ee3168f0e25f89ca0df93ea23e8fb927cd10e27c92194bac2aa0a8910d375c3324cf92ea4dd8d3249493461a08666375537750b925e4d589c60d186667cb93763c352eb4cf89465208d324d182aa34c934619982e228486e210a86c6040800e06781e243381664d3858a0d98da23668d7a38b82166ef80be4fd8a8e57a81a2325887618683367e792ea16f8a2656c55eb19f86f5520d33e4d582aa199942e1b8842a040800e06781e24358166162934e0d988da78a533f4cf8e1234c92525569151384d15e4978e124d5533f25182be1b88c321b182f6068948234c867e454933e4d154830bd81a24579482421558b0a89ca24e0da7e508434f0d3821d1bad3821ba95770d18a720db8d9e6c789d26f5550371d94833169bb1484cc5a5e54dd77cb93763754e3f3258e3d088d21208854233d9914e00353c307884294ddd7ea0684e130d189d21998e114bdcc862a69d1a0b699e5493c2d67034c330d686c66e743336f193764bd920230c833248392590ccd37648083321b8925a49392f77cb81a10ccd3c24dd82aa48086e20cc9c8232692f61b6853a15490d2003902e16281667e399425f395614f0d52a30c53774809351409c3466569a7a40953434ff99764f95093272a0413afc8e605a99952fecebe2fe4e132609a7e6f64c336f1920245692020a88c3229c93423849b9a4248d863168d9a6bc865e0db834649653430688c324218c5a1814c3330c9202456934219d938249653436de8c3248081a245689f24964c331b88c31090c24249052f71b38d214b8c6de15c524372086ce26e9c5d40bc6ce0d6865903bc8ce03b4e3b0d18669058d21a48f924248e82aa0584dd70d19bda5aa8f0d2c5ccd22a08c6a33b4a4b41f9f2e4264a1b07299d9182c90e65b422303388d608845cf2a589ea76788d61dd8d8239f9dfa3d645b30b5867e38e40d750880fa4ee860a03585ce16c948249245b3173942203e93ba03585b2182cd2e50945b34ee83462a09bc684b81a2432867a4bc85c21628db910ac2e286843331b38b15035c5b21738a8240b903250880d634b942672086ce5b389ba3489b6a1818c0a717800e0cc8b4a14e8325035c5b245194221738a8203e924a0d182d234b942629281a23208a1a19e8db267b9b1e3878e2a375860a02f842a4a793de82080d64a084ae15f8f661bd529f57a9c8d292d42234b9bc650946070d686c685a8a8243696ce8278c0a33b45cf16c942234d941516cc0fa4ee439b0efa18505fc44e5ff40fb475839a22a924a03e929e7c786724fc85b2432816a05f81a24ce860606492f619b961505fc0fa4fc929e))) (q (ReplayFast.packedGroup 6 0x31985fe053833e053837a007937e02e41b732a9029053cc6606d82fe00786e210287b226e8c3249440bb05381b627a801e02e86e234b833a81892550d4c46a5c942ef0bb83526e741b731981b5181d52262d87a262c45ff6f1840906dc1b60079252102833f00780ba1b2932640f93467e4833d0c5d52207b968106dcc6606d840a0c5952a00790cd0c5c1b6003840a02e801e05985fe03583164d145ff1b1835a85a93c20568a25102c0ba1b8801e4ca421705982150f2cbd602583ab2d6842e81e8c1d0e1cdba04c9d861274317053866675142430908f6106dc14e34d9152007c01e02e83162a081b684b83a906dc14e34b81b50acca7229d93f106dc1b60ac909906dc1b66f1838506dc31600780ba03581a229c81b50eac0d60ac86ea443431717f83150e6dd0a8078ced0c5c3160ac92190c5c39a0ac83162a0801e2a880ba1b883861b2977281987b234883d626689a632690da181835a53f96ce4909c26296855285a865a657800e21399e24c343870ac93550d8c80e21f42b300780ba0ac833f35c80d50acca820d8833e48382b10d8c14e00780ba03589ce29c82aa317866637f85ba385840a0af9d465b996f6338800e143895d0cfc14e00780ba03582aa6f08ea236994210c5d20e48642b384b907d007c2b200789ee29e89362a8814e0ea8d2e2aea12e67a83160689bc632782ea415935641490d64979402199816a0e192a224787822c184c22048c362968bf20d88ce21d696150c5c14e34b8a7a007a12e0cf8f463d28316435433f0ea814e34b833e0f287163f58fd20c547170ea814e34b833e0f286663c1901e40683150f2d35650086663c1433f0538d2e0ac8faa0cf43ab27b82b229e814e0ea81a26f183ca34b8aba791925e230871650443cb0079b2e3c243ab27b801e6cb82b20538d2e7918f66056800e0cf83aa4358f460c543ab0d1858a170433f4978fa60c542b3294801f29e86e2007929e0ac91ba3f487b90acc01e29e86e24a78f0e0538a7a00783aa0f291ba27b8aa25b38d2e0d6829e05389ea1999a9624d905250090d605a83663678e0e6c79ad277d81a20b2a0221af8c9e0ac85ba27c9a69007c33e0f2801e46e85fe0c593551eeca263d5433f1ee86663da829e05383ca3cb8d2e0cf4f2f0f2801e46e83150cfc14e27a925e50083460cf47bb27b8f2e3da814e0f2801e3ee8d2e1ee4fbb46e8a251eec6660a794021ee90d53dac5fe0f2801e46e915e27b8f5b67aa09d3cbc3be6d443cb27b860a1b889ee0f28f2d3c2c5fe43543cb3c283ca4b991ba3d18a253c2c14e4b983ca34b90d50f2d97627b86e207a8f2e0f286da3c28f5717f93553c2c3ca3c286da0a78f5603393820c04f5717f93e93c2c3ca1b68f090f2c3ca27b86e207a8f2f0f59b513c3d1ba3c28f6a2894f0b3c2814d0f2c9ee29e8aba24d9f7e0f281a13c2cd2e457402b00a92c9308cb5a3084e9f32596691d1cb121d14e1320b9711315cc8a3154dbb08a90150c4ca720c44d7380c814d34fc0fa46a4c6734d814d02eccb202e44132078411057c04e0574953254a0a92dccc6e6344b538159c691f1ca8a1f14a5f5439945292c9ea3d6497753e8cf1259caa680d49132d49c61211c1361d6467b22294e517fcd2e053438765da01a500921e504434f067a029058dbee4b6414f05880ba05380d5074c6de6da414f2979bf62309c2e27b83860d383b605380ba068925a07493fe35c8f05074ca5e02e9e46074434f0e180ba0d3814e29789ee29e9bf61b88aa224d81ea70b83d60d68a5a06883ca4ff816a1b19e1e586867e50c43cb211884a213800e6139b022598cfa16281663c78c6665095f618b8516583961a17f95cd0e1c0ba2979c2e0e183ca434438702e8a5e6fd90d205380ba297839a24481a2496867a45693e636e89e63cb434f02e86ca3488c460568a49053c16202e80d602e8a5e0e18b8e27b814e4348a7a2ae88c224d9b567df8b7206788463d9800e25981660a5834d0e1c14e2978a7a27b80ba1b88aba70b860a79188c249683d625d81d31c5940d053ca5e0e18b8e29e89ee24d8aa279a835a6d58a5a0748192003984e053881a2f78f1d0e1cd7202e9bc62978d3e1b89c2e0f5897649682ea50c80ba29789ee67a8c9e1ae83461b88682412904e4ff921e1b0940e36599d267b8b060e18c36130819e15e857210d85b534fca5e29ea12e02e8d3e02e9bc650c80ba4ff925a4568a763c28dbb456829e4d4497725d90d11e0caa632a8781085c2163d5836535cc0ba34fc6664d443731c9872a0dc46d72a286d5297c0ba1b8932a05880ba03586ca4c98a4b4129f91289c6de7e449f331685f1170c67a36e433f29d91150acc33e2c1415310d84a902ec0ba0549c020ac45bf856891d0acc9ae054421f04190f5054c0ba280821e05882b205486e216f41532a086e2054929e4928346451933a4f782d20a786664ab42b302e821e05882b286290ca49281a21709f822308a023c193f2791940634f92f10acc0ba) (ReplayFast.packedGroup 0 0x33f56d8f1a2cf9a110cec936211414f48793b102edc52567401f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5378642594998538279),(3,44),(5,55650955),(7,33309),(9,53549703),(10,4060747981545087113),(13,42803341),(15,4087236379032089),(18,22859012653),(23,7504533933577),(24,20075359784997),(26,12943196504117),(32,52238241289),(34,27426888329),(35,15146926027397),(43,16036109568655),(44,2273100658525699920039),(45,26757124263),(46,794378413382864498693513736),(48,15145444664991),(49,23380213643801),(52,4902736169602916878),(53,33341614109),(57,3500503712831706249),(58,7225763712521),(59,3805351367162385),(62,55673428),(64,41759377),(70,8775843361131652),(71,13766483845257),(72,28479629388),(77,15285306858123),(80,8774266175176345),(81,2282486160423214726810),(82,7826077127366283),(83,600601787076199717581634065),(84,15967524833416),(86,105667),(87,713739135548108042061222406),(88,59091621),(93,496772189428932916024329),(95,1921853866328222618151),(100,53551245),(102,31869745340),(104,93238),(108,3501489495608205956),(109,31054196374),(110,2995972839059985),(111,34156429377),(112,14321472313991),(116,17554119148703),(118,13352958502020),(133,352233648247958851967868215822),(135,8775229330510481),(136,729963132573255474184),(140,28103238285),(144,34272001681),(159,61978741),(160,20843670148),(163,4277237832504646282),(164,24602028179),(172,28507683357),(174,15489849965712),(175,55652501),(176,17137495516292),(177,1750392832935080982),(179,33476153503),(185,27017947271),(187,7894519030558867),(188,8354456611933320),(190,595841864647957296680346758),(192,37587527688),(194,66974421),(195,5047130628258539537),(196,23376048437785),(197,1737169482601117786637),(198,4439366590967124612),(201,16241463478317),(203,30254925505),(204,11267741357209648),(206,4006951903013445773),(207,1040916718848719931381805),(210,5845323887116),(211,11761417786264593),(212,3392488166030074409),(213,25945780878),(215,16861822545066),(216,2032968233055828383364),(217,19524392069132),(220,62490254),(221,8989020464435365),(223,19657937923086),(224,3393156606152177684),(225,6204085397167757),(226,19662099983374),(227,1172956300338697876497),(230,15146792620229),(231,7826077935573133),(232,34284584593),(233,17483251630676),(234,4440872982695430),(235,17133874262673),(242,4440864526978569),(251,34290909813),(252,39487557129),(260,73151927405050564740650467059048968),(261,1025597568283200200196),(262,44124804),(263,59855013),(264,30645766788),(265,59853444),(266,41759374),(267,20217226874374),(268,20217633197577),(273,15829951401606),(297,59081375),(301,2001149307240846345),(302,40024692234),(303,55405747),(313,16243075667084),(315,4402140014942677037),(319,16243075651629),(324,62496963),(356,923491852253352173572),(364,1172955806864139891208),(367,2301058546927575315088),(368,2291114748952090),(369,32528492178),(370,12943195449397),(371,2182526808952676878),(373,16791486146613),(377,16792828330037),(385,1921998832548505221168),(386,30255717009),(388,25953386655),(389,4263158245243418),(390,1533938094539286540),(391,421703379871963909874706035212),(393,8668436843025046),(401,8741143394734120),(402,16655664114858),(410,4602332414096454673),(414,3912760448536079),(423,8597242517678640),(426,66945719),(429,66945695),(432,9997661133616145),(437,617720801025754946010170522),(438,66940575),(441,13081979732033),(447,14817640532420625),(455,12531013865093),(463,4277237836005866125),(464,11406618723912196),(465,11406963394220548),(466,11406619798702596),(467,6802217978109068),(469,65383071),(471,3392346054689053221),(472,7473476685619369),(473,2106899606564699736713),(474,31328406153),(475,31865277069),(479,8178677567555720),(481,2092666194026312209),(482,15833181032070),(484,572496795310984970644500),(486,17072550654041),(492,130806),(495,6624290736971273),(497,17139792976041),(498,14596634151561),(499,15283963401370),(500,11970669802986004),(505,15970888681608),(507,8776879538801800),(508,29712021674),(512,8775229331034760),(514,3844293517495321745),(517,8776741021372569),(518,16108059989642),(526,11688643994617868),(528,63822540),(532,1533938093599765521),(538,33479278225),(540,8353980148429965),(541,33468273311),(542,14321218848908),(544,16245767637132),(548,11759150178276422),(549,11757088458443790),(550,2290613471667301393),(551,1737170257492674095116),(554,50675353),(555,16383207118022),(556,14321487285390),(557,16383207117966),(558,16383207115918),(559,16383071587470),(564,50675345),(580,2003440556874684456),(582,30251778705),(594,50687648),(595,2093475991198667276),(596,1144919353498197987251342),(597,11970670340647444),(598,3419216088935441),(600,57768045),(601,16383072351374),(602,33481125529),(603,2114708356470792),(604,8601302889474189),(605,64087740),(606,14538715573272081),(607,14320815146638),(608,9857682921242137),(610,1118156606040701152273),(611,29584888986),(612,14521590422153),(616,16042291978889),(618,34274890911),(619,65383064),(621,22279223282185),(629,3826102565609973824),(630,4088064368194068),(639,32002907849),(646,14252498304657),(651,1018473647945519507741355025),(654,7786519121491432474),(658,7444210364093853209),(661,27296102578),(663,8353979338926733),(685,24202299093072),(686,30256771280),(687,30253334161),(688,30256771232),(689,30256767136),(690,64067260),(691,3842183266588712),(692,49156775502),(693,7083676930625537058),(694,8988401173363874),(695,33350342356),(698,7048439728721929),(699,64084181),(709,17144227414744),(712,7930736219359372),(716,5438644695569),(717,61164173),(724,6838850157087876),(728,8213862748890262),(732,65383100),(737,1736990112672209195556),(739,30247042705),(740,4229353627995663),(741,572219426876885858787854),(745,1533938093600291340),(747,4263157299952153),(749,17074301029576),(750,17073763350696),(752,33347178664),(753,7189176131035688),(756,34290130609),(761,4295322534408691854),(766,27021411928108),(768,6561154026616150029),(776,25166254480423),(777,31720030253),(778,61962395),(779,4602449189337400482),(780,15418974351510),(782,6626366317419021),(787,8953906156915894),(789,65398450),(797,26223112801),(798,12117487982637),(811,3753621669412905005),(814,64309892),(817,2199420568770440624173),(818,65399016),(820,17144229513944),(822,4458192573355610777),(833,13288138167951),(837,13449173917031486),(838,66972910),(839,16042560671909),(840,66968766),(841,34290916542),(847,28476211228),(848,203559),(849,7588219999861902358),(850,208749),(851,221977),(852,1894047872303766025),(853,207625),(855,151309),(857,199439),(858,207631),(862,217873),(863,6361902446186609169),(866,33472999081),(868,20280848437264),(870,213789),(873,221981),(874,17142341011592),(877,10103414633011208),(878,37558921),(879,221983),(880,8312863712877064),(881,20287171644479),(882,20149464254508),(883,665327331016819347974),(884,63810236),(885,30254907025),(887,25166254494271),(891,199467),(892,3838469593898505),(893,4440872849528330),(898,213813),(900,22279759104525),(902,211767),(903,215863),(904,204607),(905,208751),(910,4602332414096456209),(911,33468273305),(912,1839195711235432463),(914,201541),(915,203589),(916,208709),(918,8176609665829017),(919,215881),(920,217929),(921,11407790846519817),(922,55936671),(923,213837),(925,217933),(926,170769),(927,211791),(929,2994940296313369),(930,10281332988987913),(932,4263158513679897),(933,215893),(935,17135758038681),(937,7444104811786046486),(938,1201680003164832073032207),(939,28105065101),(940,295536007888346133676176406),(941,199535),(942,32927468181),(943,1750392626507691025),(944,24202299085329),(948,1948973774624793100),(949,98961),(950,7894587481338000),(951,25813917745),(954,16793230977077),(956,2181856928273281548),(958,31871062732),(959,1588262417285523468),(964,17074301029544),(965,64309909),(966,6626779440683053),(967,16240656586797),(968,8316454741559356),(969,17143019446473),(970,4439367835569164935),(972,211839),(973,16040145817797),(979,7257889295342096),(980,59082394),(982,17552513533090),(983,15966584522793),(984,66928799),(988,8354662770101289),(993,8315628494592045),(994,13766481484425),(1003,16798733890084),(1005,32931145365),(1007,10281332988987908),(1008,9998210889430041),(1009,20899189512232),(1014,28096404105),(1015,14038112411661),(1016,30648126089),(1017,4229353627995654),(1018,16243075664012),(1032,1749582217047980564),(1035,34272269471),(1037,16017949),(1038,30253351583),(1041,3418389980396057),(1046,33480855193),(1049,8316453934678061),(1058,4902736166918562316),(1059,1172757472211851555857),(1060,1533938090377750545),(1064,33344831168),(1079,7472301440264725),(1085,8775229330510472),(1086,8211797801738300),(1087,10068163423644689),(1088,1810307725115122786828),(1089,9997656972077073),(1104,1660425014953128468),(1107,9996490889242641),(1109,4313690222970371234),(1126,13211067771932),(1127,34290106033),(1128,17479206497820),(1131,8953903055929372),(1137,8213379964543113),(1142,66943135),(1151,2345768484110763827727),(1152,130809),(1153,30256742041),(1154,19254480744980),(1155,59063961),(1156,33476897334),(1159,2784864855931409),(1160,19253279076884),(1168,66928270),(1169,4186954117812394629),(1176,16042292241063),(1178,13766481746569),(1182,7259538562764817),(1185,59081361),(1187,12941315352629),(1189,4263160526942742),(1190,19535271836180),(1191,7931629033045144),(1193,2199276666343653454990),(1194,65383060),(1196,5912387943879447048),(1197,59082385),(1198,29584632485),(1199,17556937981593),(1201,8775229331048584),(1203,9867114706907656),(1204,16243074091148),(1205,19662099986969),(1208,8988393785081486),(1210,20423391765),(1211,7047339142615684),(1213,2290930479854796317),(1214,130798),(1215,14319463251088),(1216,997568046151027143697),(1217,23380213668425),(1218,1749511364045713928),(1219,8315629300946989),(1223,2069861580121091113012),(1226,34156429504),(1234,15491464528529),(1235,17484865962062),(1238,28105073293),(1241,23794096777),(1242,33344816832),(1243,49369253),(1244,7610893),(1249,16241463466029),(1261,4584398367353776192),(1263,27418237575),(1264,54345369),(1269,7191366692014605),(1275,14183645102673),(1286,8315216177731629),(1290,4583552702767473167),(1293,2254759108830943270412),(1295,7859057091174957),(1299,12942928594989),(1300,16449908334763),(1302,20287171644494),(1305,7859057904404525),(1306,50690224),(1311,4023837646518253609),(1314,3392911073634973741),(1315,14523460508173),(1316,16247773223437),(1323,32927468173),(1328,4186777297999651369),(1333,28507712141),(1337,3912760045882895),(1338,130767),(1341,30252827289),(1343,66937503),(1344,4490904402660700694),(1347,55388813),(1351,4758337853920645636),(1354,34267280017),(1356,16455825729186),(1357,4493904851952564386),(1367,28467802645),(1374,4582916079092530703),(1375,33484271257),(1376,61978817),(1377,61970113),(1381,20193805),(1382,4494186326666609826),(1383,9856644067895313),(1384,30254924433),(1385,2143214871364120891942),(1387,3970394376047501961),(1389,8316454739974189),(1390,2143215221273492738599),(1391,3753621256284446765),(1392,4185967232828887085),(1393,12942928595084),(1394,31853726345),(1397,17143948734118),(1398,27425327757),(1401,34290916545),(1403,4493230702328089732),(1404,2254760379191422638634),(1408,50690211),(1409,1749582216779545113),(1412,60136124),(1416,1736989122284149284365),(1427,1443723641816621580),(1428,8595173534886425),(1429,8597241712372266),(1430,4006951489757084331),(1431,1317165799548658188),(1432,13202740759053),(1435,3392488166030070281),(1449,1089945952003782355985),(1451,7895894745717317),(1455,62246604),(1459,34283296927),(1463,7436843795895821),(1464,25028546304044),(1477,1533938094545582618),(1478,8600685085300936),(1479,8315767545160749),(1482,53552781),(1483,4494186877221950114),(1484,8597242521872944),(1486,7826077127879309),(1492,4263158245244445),(1493,33479302861),(1494,3418735596812817),(1498,4902736166918568465),(1499,34290913481),(1512,1059769127892795383638568),(1515,6677217972756),(1516,61165221),(1517,64309901),(1520,8314788395632653),(1521,1390574301065611674935820),(1522,60132028),(1523,38609037),(1525,1390112808202592697209865),(1526,31326309001),(1532,1390574301208135869686314),(1540,4258096021861596205),(1542,8054282145295),(1546,6202626021271565),(1555,56732325),(1556,33481116292),(1557,65358473),(1558,6803526735174281),(1560,30659676804),(1570,49367684),(1575,2273154701721233337481),(1579,31864463501),(1586,3392910653373043239),(1597,16383071298190),(1618,5984198490590290444),(1619,19670830431770),(1623,8530935485400226),(1624,17075374771400),(1625,25543124622),(1628,3098358543817736),(1629,59087561),(1632,16383207117454),(1633,27836912270),(1634,30253355662),(1635,16383070510219),(1638,9893142582298644),(1640,174877),(1641,12004196973291532),(1642,65392853),(1643,213845),(1644,181077),(1645,17556951106722),(1649,22989052548),(1650,15489719176334),(1653,4475677003494018184),(1655,14183645126737),(1656,17075369240229),(1658,60141781),(1659,211743),(1663,203557),(1664,10316525698324524),(1665,51728549),(1666,166669),(1667,11016496292491),(1670,27432946341),(1672,8425033529643656),(1673,20280848439336),(1674,8354875116201114),(1675,64311461),(1676,199463),(1677,44124813),(1678,187185),(1679,4185544539333010061),(1680,16864779537037),(1683,13353362459780),(1684,24064895629),(1686,32808217236),(1688,48053905),(1689,2051487103507484191878),(1693,2143214869714853450252),(1699,66966247),(1700,8777776389260450),(1702,2092772301059929108),(1703,5921439235773062),(1704,1071499418283345197590),(1708,4087720769235988),(1711,65389216),(1712,48054431),(1715,32805857988),(1716,9857678894709273),(1718,66972862),(1719,66974398),(1722,33484812393),(1723,16455825723560),(1724,64078524),(1725,9893138809500692),(1726,4439684908055106198),(1727,32140284620),(1732,27420338829),(1733,5066204208534424598),(1734,8777913827689634),(1735,215833),(1736,50687664),(1737,4475925569089118857),(1741,65392839),(1744,64075969),(1745,33484288183),(1748,59093152),(1749,48053902),(1752,8989020060222626),(1753,7444104398663094806),(1754,17554119163042),(1757,11757019067589134),(1760,15146524973722),(1762,26759229106),(1763,31598942908),(1764,61971132),(1766,19252869607958),(1767,4041993743646666902),(1769,17136700452511),(1771,64084173),(1772,65398935),(1774,11548799724179985),(1776,23380884744733),(1777,130743),(1782,9998210895723034),(1785,34290919640),(1787,101029),(1788,33484826777),(1789,59091664),(1790,20036262538),(1792,33479305881),(1793,30256763537),(1798,11757088459231758),(1799,59089056),(1800,3970782161138690185),(1801,59093200),(1802,66974367),(1803,59091616),(1805,33479309520),(1806,27417975428),(1809,11757088458445326),(1810,19257708261896),(1811,14252096430734),(1813,7568867561991580686),(1817,4006951489472895620),(1821,4087720776577558),(1823,2356394231619846417422),(1824,66972831),(1826,8177644727994889),(1827,30256763552),(1831,2001853407536631311),(1832,19252876425753),(1833,33479301792),(1834,32140282060),(1835,2300806873320189403272),(1837,3066129304902773806092),(1838,1659510224232135193),(1839,7984500744212),(1841,33193800328),(1842,24202298038801),(1843,28507736741),(1844,4494115958587740834),(1845,26749511816),(1849,66974446),(1853,33193800340),(1854,9999035523676692),(1856,19364911748),(1858,16864779538629),(1861,1071499419523797518348),(1862,19670830431773),(1864,16313948932740),(1868,25953398441),(1870,15967526671012),(1871,59853453),(1872,28389479824922),(1873,4263158245243404),(1875,47270111824),(1877,12185801661065),(1878,9894925791159318),(1879,12426413600422420),(1880,9857682921239062),(1883,34156429364),(1884,62212740),(1885,61196988),(1886,3806589404092940),(1887,29577267853),(1888,25953398448),(1891,3390125655373129745),(1892,23380216818196),(1895,9859949053882897),(1896,30252810385),(1897,50672273),(1904,14041762306697),(1905,8424486197076111),(1906,185097),(1907,30255710879),(1908,2861375151289443052054),(1912,25543392910),(1914,62212749),(1916,15414812553360),(1917,19257700396052),(1922,14041762306692),(1923,27417975433),(1925,65383105),(1926,62214309),(1929,46484105),(1931,12238790613547),(1932,17556681120421),(1936,59081369),(1937,30255718093),(1939,4902736442195976712),(1940,65383108),(1942,11565311006345),(1945,66932375),(1948,3908838338076685),(1950,33484820633),(1951,29968112265),(1953,16930943356054),(1954,3418735867608593),(1956,20218434833926),(1957,32140284639),(1958,20218434833935),(1959,12674015933009960),(1961,8213379965067401),(1963,20218434833929),(1964,8952246238990364),(1966,12814753958238252),(1967,17070112424526),(1968,34156429340),(1969,31320526473),(1970,16378902418055),(1971,16036109831814),(1972,3896785296205881997),(1973,13288138167975),(1974,4204719950711295108),(1975,16448426692230),(1976,16448426692233),(1977,7257891174359055),(1978,16039740007049),(1980,8354738478354600),(1981,30645766793),(1982,61164169),(1983,4041992300807135881),(1984,31316855437),(1985,7894517286255757),(1986,31853726349),(1988,5922471102452356),(1989,55860046416),(1990,30254925972),(1991,130753),(1996,33484804777),(1998,17140997254809),(1999,31319214733),(2001,2092665923316234778),(2006,34290913433),(2008,32808217284),(2010,2199205137617264938126),(2011,4042592983527531145),(2012,8317006100077116),(2015,28239565983),(2016,65389264),(2017,17074570515112),(2019,34290362002),(2022,2180469704667532916784),(2023,57757861),(2025,17074301016232),(2028,7048441742037636),(2030,2291817829405723553434),(2031,7515246648598497292),(2032,32927468164),(2033,33484298981),(2034,34288008375),(2035,10068163423646225),(2036,8248633055847050),(2037,8354456611932296),(2038,62212757),(2039,17073757835401),(2041,17556813740200),(2042,14595962014396),(2044,2291601657314299973782),(2045,66968759),(2047,1984404021099373068),(2049,66968787),(2051,1921998830070982023740),(2054,30256766665),(2056,4169151857939541654),(2057,7930873924063296),(2068,19596870169108),(2070,8951415958417941),(2071,20218437193225),(2077,44124821),(2078,188199),(2080,17556813756616),(2082,7261750340919872),(2084,4088064373964313),(2086,13081979991183),(2087,34285388962),(2088,31998188233),(2095,16383207119502),(2096,31998188177),(2098,7895069034315793),(2099,4185544539601449621),(2100,4902735617156455436),(2101,14536653850295825),(2102,27836912305),(2103,15973969121928),(2104,61164181),(2105,33481150168),(2106,4088064381053465),(2107,17480554693136),(2109,65383095),(2110,1736665005568474495500),(2111,2994939356789273),(2113,10915891057019926),(2116,17488091893800),(2117,23666706056),(2118,34150121593),(2119,16386830994574),(2120,17140329846928),(2123,30256738961),(2124,30251761297),(2125,1996002546301737705101),(2126,22989052553),(2127,23801436809),(2128,3392910798193971749),(2132,33479295647),(2134,17144220045977),(2136,61170341),(2140,24202297252425),(2146,33479275153),(2151,2180107296821870860808)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24848,get4 s24848 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24848 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d8d3247d4bfb4798d2e47a4b870fe84023c84b832d78f961d24b5b460917634d91792d3d78a5df88225e0474b1008bea54d421308487492c9cb26113845e6004b275e6846a60e4b1f2d78b6e3354b1b203800d269da221c24213084820658f485f390954208094ed20bd79a59c9802606980d1d0cd3273991f11a3d00e4158d32410418b01b9f11000c002626410f1ea98b1000db92000405b2cc916d000c002062805a472806e7dc8cfa2d39861016c05a1a3805a06284e60439ed612b417b01380e1043c18a000810e07a868a33c8c6e7338179043c18a139874241c405b0009efa01640a3028810e0c78719166d39e4ee93965eb93c513fca3e33e405b000818a16681ea0169a0605ed61613f952663c98ee7dc98e2013817a2c68d623528c011ffd70655a882e5bf405b16681ea06287fe1e391ca58598ee016882a43e468b46c868a47b47ff000847e16681ea0629a1a549961613f98f27dc9826013a05e35781791d0c74207e47a77f99329016d61663b805a6384797538954a20b953d1d2d4e2083952d166c18a13990721d281fb07e94e207c94ed163e19e53841fb07e82065554197081954d062c59a065859a000807a782818a783907215b857211e917e16391b21a886ae02d916e66391ce0699685180da926c68cd62658b81045c1160478a123ca459b000819216695da180868f105917d180c44a180468b34d884e47846035d9822e018459b064800257680027c0847e5d9822e15b447311c845a60e459743390d234a90d5160c2125e0400b546954e54485963808dfa3508dee0024467689a05d105d8ea11c9525018d5265a198ee37c9865000d89a0008fea00380621198cfe11384163fa80666718f21119c002003806218085823718fea3c8854284e8252119a0be16691ce59c888a5ff46033fa80be1608dc63c8868a0929726113859a1198cfd166c46a13d9931119cfea0929ec614f98121c49fca34493d1105c24a5c941af06b950a11c980106bc46a1199545018d7de000846654940532e184661139511000c05200098c2548806210598b606b8601105cfea3f68f21018cfea0198f227828007092974d000c0520188002001800e37184165ff81ae82f89a659c44170038dc60148062000800613d992a06ba0be2698d1d06bcdba3fa4007105800d000c0523c88fea000868a105824a5c984f65e240030148fea3c88002542819677040030008fea00181970929765001cfea0198ca9000c0620149542552954e06594ee080888a1668e0237e99fe3598fbe000800606b4197014954a55381963279511065cb1e2f381963ef80022fe9e91018d8f23fa80523c880621a38fda542468f3fa8f2213d8fda55240633fa868e217881e3c8806260197fa2f38b1a2ff8eee3529a323818fc65fd854a59c9e9a14f9799018c68e3fa885e20798ee37f8ef667f8062638474b341874346c86ee15298dd1a3c0523fa868e0968252541468f0148f223fa868b0039e0a019841754284f655241972f38dc9014cfea065805235c98b663084165d3822e180d68282f89a5105c81e5ef98be6308bce105860262f8bce3c885422d69821180d8c262d968207f8d1e82f9ee5014c05262644172c79a023a240530658fea217881e0038dc618097de0038fea217881e01484f6347991e02481fa2c9868a60fa05e1058dda3798e4a355874a03689460bf82a60af97051a2cfea00384f638381fa0038f2214f98121c286ee41a46030038dc62308f2218098061508bce2d69799180c00e3718f2201484f653394ca6478b26150983e8178dea3768e4a1d087961e9a05e3788e22067800e1528b5a60487fe30586ee7118e821a3868a0b686023514dff2c79eb92fcc7aa2fc41973fa8dfe3c8813a35c98b662f8196472807e20898b1390c21207e9695389c22e1c64dc764e84f66024b5b2d6854a7ab8dc66044e172d6945a7ab4deb0038f22385993a8178dea3898ad21528d126044e1713d980a2f38a252fecbfa3764dff37f8d7335c97dd33fccfe5e64e0f096978937fceae5d34d7300384f663b4d1f5a084f65a74cff60884f660f4cab7828f21327c5423c84c672ca84020299ec6150806669392a530dc7d62734c230808e421669a3a5b84c1f15691552fcc0562c4951e7729e9d09ac7d609a4b3f01982527b64a533d390c1289e05e81e8c2127ccb423f8405b016850220b8e126828179273cb5e1258d1d09ac26a24a41772c2882e05d49a722291cd257c16e472487f41c91be03390e1213ca8233e47d30a989d21f448470199c6502ec0ce2798e5e6c780b9205c01e41e816a48a480f0129789134d70620584f614084d22a396c2203a0f9205d70613d85025b0a0fa5ed8cfd204d6165f784da619475f5e2875e5c9416305889ee29e9bf670b860a096826e0cf480f57696c91eec502563478313c97c11d6d05a20545f710385f51c5cc5a55f909d1bad3161cc9311199d3961cc939d17fc01e059817242a440b602964a136988d) (ReplayFast.packedGroup 6 0x1cdc6ae0f6450f13d848e1d7850e1c2813a13984ae2ec854a3fa81fa164db9224a90c26868821143c48e04e84e613d8d06123813a13d850e62696160c5c1f25a141fb07e8315143df1e165413b143813a1d08066622413b14384f6123875e1258f2204e80661c6824a061450f123875e12b8b3614344f712380021d784f63fa85921cd9b9233c8f66007939e31b93ba73393220aa975a1ff901a03f82bd1cddb9213d8592123875e12b8002007939e3fa84e62e18ba22ec9a1a20887962458886000801e4038cf231b874a54d93ba2f2866662c8a2664845931238fea0008cfa2a38a8a733801e4e788222308f660358cf23169cbe0078cfa2a280d60aa932113dc59213d848e000801e1d7844a4038f6637a810608a825209280064e58cbe599978282288de4e78c22830880e3108749164c4f6123875e12784ae2ea9d3d13dc48e000801e33c8cfa2a38a8a6908ace13d82520928b4e4e744f7123875e12b8ace12380024ca8cfa2a280d62a38cf26908a3e1d7844a6a3996213d8c2a33e8a8e5768a8a33c99e219544f7316800207a81560078f664e789c623288c209688fe4eb9d161cd873a5e297265d384f616448cb0559f9a232822e2d348cb271878e07a9c4e4eb88ca75e9d1655097fe02584f63734acf33e8a8e12380022a280d60078f664e7901a5d69321163cd921634863364886110bc42e64e458f218858e140a05e64e4863538a05e592442f2b3842d1d0c48e128875d1a2cbfe62d450f1d7849e123d8261d785aa1d785a6372851e37a8f664068dca148800e1239646059868a1d091b1123c75e0038dca146852237a88621128cc22c28e06123850d381c75e1128e0e0258fe6348a119330d69a0269936330990d372d8ee37a8dca0034deb6e48191372d61613a9865218d82663b88620034cc7331963e07b9695331c20a07f9555218c75e21884924b48522331450f5f7850e5854cc7124849a3c280961128cc63308dea124851a4b44863372825e064886233e4dcb1d78492372851e1374dcb1d7844a124849a3df903e1488e0637281fe1699066095901940fc75e11284921268f7e4128096112903e64b8cc2146990940fc096112903e5a88cc2146968d412ce06372903f07f85a616a901b41c801e42c4f7f5508e22148954e2f3867a14794ed3c2d50a14394e11d7c75e3c28f7e406502b3249e79409c06e7f0432b527949a0ca501b3c2875e000801e405d26e3f8df1e8444f7f000801e49b928a33c8c6e31692664a0871a0aa89c63df83ba6a6834647e4f7f0008cf24998c5a31b928a29a9b925e84cc32f38d120ea445f11798e932fc24a5e2411732f8cc2045444f11397bd045d89e045445b56e845e11695453c2d8263df875e3c28fd90cac32a5d34fdb626845a5494f7f609875e5f7844f113989932ac05232a97bd05ec09605e4f0b01b9fc233c475f1d79f1e3c2475f4db9b921d74df322f89251d7c00e3df92d237c8f0a1d7851e14895862f94a472918b613f5c8223aa4df34db8df13aad3fe4fd8d2a5004df30038f7e3f58dea4b485221478cc637c8d124a48d623bb98e675d89a23aa4fd73c28fd31c097653c2d36e3c24fc743791093efc01e4384fbb500939e34c93f5114c26e1144f0b3df8f6a6e48f0a3e991c93eac7a61158b593e9c01e4e744571188262115423f08f8eed3e6d3a64e68d2a4e84f7f3df85ae3df81922a395813dfc5b6095824e3cb8f2a1144f6b49b801e45f4f674f1801e4784f57499917e4a282aa29c89c60d999a22554f2f3008f4e2d6cf2e2d64f4f73985366b74c033008f2f007926d3cad4ae33c4f0f4168cd6282811d3c2cd623bb826a5f6882113fc52e14a84fe2f94f0709380667ec44df61998ee13797dd3a0ce8255044535cd950611497253bdd03e4018d324144eef609952611497dd3abd842602845255348036cd8801358cd6263a4e8b59c845259d4e835ff845260d4e5f60284de6234e4355094e207d94ed383d512552954e53b953a2f38d1202683a9352ce0e54247a3352991d1e7c79e1e89545115d7265cd84565e14b1b0958b19388d50a5528e0f1379519358cd626094e07347992937fd7de63a846e5494dfb61e97f61379911358c4565f74823208992a3589645118c4625694df35a79556143967137ad7f6644850e58d475f09b875d2b6dff61498ada1114d7360084de621446335c84561189509378c4625494dcb5a78dc759c84de59f4d7360095461149839359d91a54f846260c4d63209991d208e00e20a882258e4d5f60d951207f9675352d7fa137987d347d88213797fd33fc54e6da4b9315198226328b9105dc12607b817532ac45254843170c595f9327c47a2694bff07f9681000c84e0008cf22ff8c6e47591923188c6a4788f963168b863278cfa30b8a8e47391ca2329f5a83a90e1327d1e247c8d3251a91b1300deb245d4b833e68d323df432b0ca831e26f40030008cf23008b823c897b61394c032138bff7b09f1e1a24bfb46b8bfa)) (q (ReplayFast.packedGroup 6 0x9dea01843e7018807f7868001018c3e601f95c6018856e08a849d15ad84a63083ca54844d31ac85690f9c07e018856e0e195c501fc06216a807d0e5cf4a3d1972e73486010e4c7a2079407f0e58532348839614c806200385a6000932a01f840a203874234484d256f83e6212868a0f88a8e2ab839229643e7248892a0788bb21a28e5a0f944d31f6942e13488ea23693ea828934d01fc062169932a0e5800204c857a219892224aa12206388a22ec807e491457b0e5806215e806236e84a9163c0ea649457b14485a64ca87a21ef80010e5c67a3d38062003858e203857a16980021ce87fe066884a0f88a8e2ab8396296480f52196de51247ff01885a6003858e19e837200095be3bd87da08c849a1d29b3633288ba180934e30188ce3ee47db83b90cd1cec00e1638689066cbe61eb8a3e066458f000873a163806219e85a61e8837200087da0fa902a07947db0dc87bf2e881e5163c062112978e5cd974216397811e8cc6225d467b15e806200385a64ca86de19e87a11ebcc0e2f78be51e8c3e21a2479742c90d234d90cd19ec5a64ca83720008d1a3268ca2079c0366578191018c1e619e95c6018875f389856d079c67a079908257180020038192571886632b928a23a927a8289271131d47652684c6521474b2ce9fc519ec06216b867a018800e10281e63f895e61a287021d08d124a447435fd987a136963519ec00219e873b219935919ec1e663986574a28bc6420927a23aa0da49c458f2f5867a59941e716395c6014854a018858e571805208f9eca2cf81e5163c656163468b30e9591195ceee098c2625d9458f35880621638eee7398cb21b897661c098de63c8d1250b8d124358d3a3ce8eb62b488862369ea6639458f3588002018858e7f98eee7f78bc20039fa610295be8288596164942e34497661c098dd164c8da7af9411163c0623bb93663f48579152c24a143e1425c941e715b856a1ab9eca04c8f8a07987da1f0a0a284d40630188c027398b59018c062571856e014822a113cede113982105fd8b605f983508fcb2660898ca62e405332a805260840633cb806208f85b513fc4d23d944e76a48cf5134c8e63ee40633cb968635884d2018426b2ca89a209a44d33d9801e34c846e47c40630188d6109ac26a1f5884a37c412758895d1018c5b60188eae602988e0939662592406300085b6026800e01881267ba845111bcf4e7f941273a0824e56f409b2caa0c263d9ef1018c88a4eb400302681260009ed61348cf204984e652b800211b812602684d21c684e608b847a112806262644f768f8719134c09a0498f227b580010ebe11207f985a06b400311b8126000801e02693c60eb84d213d8c8e13f847e5db8cf26cd9e7a3358c5a44a89f64ee82a200f9cbe1669232286a08913fc3ae13d8c8e049809a13f84e61518d1913fcf2a13444f71348126000801e33c8c2a33e8a8e2a29cce4e799e27dc95da19544d30498f220eb809a15184d214f8d25134c09a0498f22151853e0ea43af049800200793c611b809a4ca8cf231b8c5a4ee93220aa9d923a88da673e923213d929a139854613f844a11f847a0eb912a0afa0ea5b497065c294f255a9702134882a1eb891113fc126000801e4f1932a33c8c6e4ee93220aa8c5a7648ea236984f64a69b923ae9a061ff8fb913dd29a3fa446f026812637a84e67b58126000846e33e8dea3fa8a8e33c8b4a007809a0ff900e42c939e05a959207483e111bc1260268dea13980027b5801e42c801e4f184f64ca4417105989906bc1ae5ef952211b98b913dccf26e48c6e3ee84df4c8975a4ee448f1568709119c5561c244476c69e790d5c85e1a29521049c09a145812508cccc639041ff2da8bb906ac7be5a14127049809a4b484764db413b01b9889049d8ee026852e2c6809a04984763ca4127026813a07f83fe003819239781263889d5602984823c18dba828837237185260d58ada06a41270038d720038e5e2f38192207852614a8dfa0498dde08c8f021e88e4e26d41ff026852e07f43170c5950507fc09a14a81fd0eacd224ca41ff2c6809a0ea848211d800e0648d4a07f812510bc96a41684450eacb1a16d431759b978507fdb9213f41ab55e8df904ec00e7cf84dd049ce5e3718d1e82f81fe7b940db09385b5026d826123813a3fa84f61d7812602684963328b4a0c5871a099870a041806e19d83ba0f180020369a1a208913a4fd923e5819331049c316123813a3fa84f61d7809a01b81061c6870a0998cf22d280da1ac8125036c0da22041276868fd5026c48e04e84e613d870a1528099036d86233e409b1d7848e04e84e60c584f61c2827615388c219d81ea000801e11280da163859e3808d42119809a727842d036c00252598be54895fa5a098c2049804e025844a7a68bce37994e60ea8d5635a888e05e80da06a89e641192f674c9379119d4ee11996a10c5c4f6123813a1398d0662696160c5848e04e8fea164875e12384f6143870a1c6810a) (ReplayFast.packedGroup 6 0x5980f20479e7a3dd812903cca0a836826233540eb1d29caa207885a09180f209a81ee59d80ea5a4426b54684da5424247574964253880ea58e40ab000807e049800a2f69e1a3589082195824649a80aa022a0da79e82633248c49091c00a00082461d29ca9091c81e21b886664595421638d5d02ade5a019818e21b886602a41f3049800278685b61158c01049c0020028bda2ca8b5e6bb8c4a8369ca901fc0020029f8684481f24ca85ae8449f86165853a01f8d6227c9a7603c8de2049967503cd54607b969901fdf0a358407b01f80f201e423b08f81337bd8131080c5621c241f31179899052d5c23c6823e07c84ee08e8cb62c38b925a040370198036052818502ac11e6a78a0a02a87dd07dc13260895fa62e8d5254841f308f81f257040e71c9872a25f407f0809555002d2fa002407b5a081f662d400b01f946a01e80020028be2100932a1a380e508ec4f220b420357e820258f41f307c84ed01fc24608e85a601f424708e85a608e800a000851e0dc807a2f8840203986e2358901508ec00a000851e0dc807a2f884024ca80e71d280e5083cf9a5008d2e34c93f907cd5d26069555052c03a1119e59039c602332407b002800201e80e651a8b2a4ca80e22e89e19039e16201ec0e651a80e616b800a01e80e6000851e0dca13e2ca8be23be849a100826a146814a1e88b062e7811e2848b721c3876a0c7887a2938a45052c00a000807a146851e2f88efa09aa0be16598de63998f21648d1250b40f308381f25a540e74ca807a0008b2a0028be2100800e30380e22a38af22e88b9e3248b66300826251f832a152824608e8a122d880f20b7884a05280e50cacede0ca811d098d32a000800a2ca80e22e8807a09885b50c6d4d252f942a51540f328480f22d98c922e78af22a3831a2d892aa0b78362039423b143823a0f786c615d42134a2926683a90f101ec07a51a8211091d47652684f2512421301e80521278c01081d0de4c740e32f8840230387a21a3995d01ec07a0008b2a0028be2100851e3be83721e88b067348b9e2d980e2081884a22f85ae2494207000800a16b851e82f8eee146865642094ba64b96966428232344885649f9f7e47f40e300284020008be201e87a2147837273485b6300809a3ab80e250a84523a040e33a294ed01ec07a014849e844407b4ca85a63bba111018de7a7cc8111002c062000800a013c06e75c400b03883e600285a612b400b00281ea0f9806212480e211286e2003804e1679899013c0e201884921d7400b0f9800a2e88bb20188492038844a1b880022d0800e1e8804e01e892a2498c06221839612d821101ec3fa144820a2dc995e42f859e7338605013c07a0138372079412b3ec9b19038c00a018812a038806e61440e3002812a73980e204c84ae300419708287d904cc45a091982104ac0e215b800a739800201883fa0039efa1e8812a2ec8ba204c8196073815a2dc995e73389163ee82060f284ce61943cb62c882662d4207245963a58f93ee5ab41970fe807a08d85126579c3904cc1320fe87da1a3820a657892904cc07a013412b038800a739873a30040e30029ce603885aa0f940e300280620f984926cd8cca000800e27c8b420fe9dea6229bee0088daa1808c062f7892a22b99de54b963e649983664580ea05b87d9013c3fa04c818e2198512657400b018813a11b8062000804e0388d0204a824606581ea08186e20f2859e00243cb12b9f09081c04e11b80e2340812a09184ae2d6419711b80e2134804e11b80e2340812a091806215b87fe1e5857a065820654685a2551412b608984a630952211683c9038c04e11b812a09180e1002c2460028531091c45a11c412b608845a038c4ae844404f01387ae018846e04a804e1ce856e2d69a8e675868a0919765013c12a07a846e4ca856e389804e038932a1b8859e00340e311b8739013c06211b932a04a856e38981ea60898c254895fa025804e1ce9eae3798d561c680e2091879d04ac56a1eb812915ac67a04a8d021ef844a11b856a1e5857a08195251a2cd1a26c899a6fb87e119ec12a0188002064867a219851119ecb420fe8d1a1a28191065c196592412b04a806211b859615b87fe00384b719e961504ac06211b87be15b87fe112982261298c254895fa04a84b616581667b047ff01e9d011efc46e7f9932a1b8873a4054267099871911cc47254447af11b84d1168c12a1338df5002c5a20028e0235087ae61083f264d47af79c97d5167c59e3808d425f184ce5fc479f6fb86051cecfda609445f117982519ec4ce0819519084d82261298c25488bd6385420b084952257e820a62d457b59295d257883ca538456b15a982114cd5fa21895d111bc57a16b846e4ca8532348446f018857a16b800227c932a34685aa26689b20dd9f0a6818f2e11b8c0684787ea359891658598e61e793d515ec06215e83e616986791a2cc066d8467b00089f22d083fa4ca8d2234685323268ca20dc995e1eb82321e5457b))) (q (q (ReplayFast.packedGroup 6 0x2f837200380021c2853e77a9466131800200283fe77a871a13d83c67b08b2a2ed8b06303880a25d88561f380fa1e68c5a0d092ea6a640bf0dc800e00283fe00087a202f871a6578be22f78b72096824a1db88b643d807e77a8cad036c04e003800a00080da2f88c062f78f1a6fb847e11e827603a8eaa7b0817258540eb36a9b367da40db0029ed600283fe10f804e0dc80be1d3800e10d843a00085723c686ae2d0847a2c18c0e09d893e3748976830890a6268cba313878a50f801a04e40bf1e8809f6a4972d013c00a156870a1a3800a10f80022f68c4a0ff855a151804e571870a4ca87a20039a922c18aca02788b202ac25a522409f26589b2334407b6a48cc9013c47e10f83fe2f68c9e4ca8cca337810d00dc07a1f581f9002c04e02780020029f0a02f87a62d6823e0368461002c04e02780aa16d80020028036027804e02a80f203a8fa903ccbda0dd8bd103ac0aa3d3803502ac04e027800202a87a603a8b5902ac04e00d800200280aa302936e05295c502ac00200280366b79caa2d0854e571404f002804e14e8002002803601380aa03c80e60818c3e14d9ada082cc9a079420716a804d03cc25e21980f1080d3ce00791ed04eca160be40ab013803600280023118c3e14885360148812003404f013800200d800a77a813a1589ade02a838504ec13a00d80020028c0a05286ca159414b311815a1008cfd04ec0020139dea128800a6bf800103ccc46248407f4fb93e24fd88c6502404f027803600280023118c3e02f80f21e5804e248807e01e8562014404f30f8c462f68c0a01380524558402571404f158854e07e804e57140f300280363118c3e02780022f680f204e80525718402154915675d8b3a052800d04ec6de158827a7bf827503cc00a00d8c3e31180022f680f2571840215391563029f6e0bc40f302f800a00d80022d09caa2a3890a622a08201b84ad02fd20200d40ab128849e2d79b25027df1e00d407f571855201e40532f683fa2d0915500dc07e0148036027820212b409f027807e00d800202a871a03c824a02f40f302a809e01f8036000800a1c2854e2f68b5e31281ce2ca95c6125827623d9ca902ac0f2000800a2d780360148b2a01f80aa125813902ac0f2000800a0278bda2d78c4a07380360148bb201f827684588f61f180aa3228c626fc8f66081801e08242070818599082cd3247c40f3000800a0278bda2d7807e014803603c824a12580022ca800e038948903ce1161e880a9027c07e0148036002809e1c2871a15886ae15380f2571820a12b870a1539856571420b0fe80021d28bda2d7849607e8f4a07dcb066c68c626fc83d903cc00200d807e03c800200d807e02f81f621991c507dc002002805201f809e1c285620398b5e0e440bf77a849d027c07e0148036000800a2f687da07d855202f95c60fe820a027806e1258cca337810e2db8cd679e95ed082cbda08288a67718c4a249885a2d78a0a1df41f701f87da02f81fa0148036000800a1d281f6080d85612841f72d78bb2273813b03895c504cda9256640bf002800200d805201f80f22f687a202a8b0202f40f377a84a102fc0521e8800200d800a2f68ef6734407f002853a014803600285a616a807e02f800e1f685220008bda1d28cca72a8cde03c88120fe89f204382323108925043c68e13940bf00d85a601487a200280022f68ef602ac68e734407f00d805216a800a01f800277a85aa2f6874a12a9b3672a8066215886603c88b23128b6e79e92ed01fc7a20008b5e6bf886603981e5014c0aa014807e4ca40ab02a813a02f410777a800102fc0be01484a200d40bf02a80524ca8036000800a2d78bb61c2871a04281061cd40ab0148036002800212b82f22f68b5e3128bb66619ca9014d32a1698037014803602a807f0808009014c03602a800a0008c020148b4204c80027c28bda2d78c4a07388a61f69efa08240533008bda08f8b5e31281ce11340370009e1a0148c0200d80aa01f80be043826609e928a49983c60ee90f245f930a47e410f0148c0200d80aa616407f01f80021d2810d07cd28a47e926649d90f245f8a662778ab60a79d5d047cc6e1db410f0148c0201f811e00d81ea02a800a000800e72a881e04a88c2219885a09c95c279483c603e824604384f25e696726068211043c1f6043952104acc02000827621b9e5203e81563328c5a3d5405304780aa03a800100dc0aa00080367c2805242095ca07e405300080362d0811e02a823900dc11e01480aa000800a08f812a00d417f77c8a5904ad8ae51495c500dc0aa000908201e800a01f811e0498bda49a8f2600d412700081fa0d5886672b99aa1db411f000800a2f68b5e3129aee6619afd014c0aa0008c0201480eb08f8b4208e40531f680aa00280020149f0a07e8c3601e4053000800a2f68b5e3129aee66187da30080aa01491c613f817d02ac00a14e81f216b8002002807e0498bda7868d6242080aa003852219595be03a874a72a9616) (ReplayFast.packedGroup 6 0x4800200d9f0a0138dfe3f8404f000802616980367c2801237f803600985a6002852e0dc801200183fe00086560648c0a301886e2199b1a1f9954279e8ae900ddf1e009800e169800a14b851614980060009e1a03687421028d1206a90d5009c012000808a0189f0a01380362d6802606b4063001804e00d879607e808a009c0024ca95ca00940371b8808a0138012001800a0009f1e405859601c80a600d9f0a0199a9e0189fb20288a0e0269d82699409b530949900dc00a000801202286e20139f1e4058006165807200d95ca000408b002808a11e843e0138006000809a4ca80aa57180b20dc820a34640b34ca8bda02f936a2b881e502ac54614f8d21026c00a022847a1c2853e027408b0138006000808a4ca87960d581fa21989223118199022c04e00480060009f1e165835607e88662698199018d4c6527846a51e404f0028006004806201380a6022842e6a7408b000800a0018012018804e572808a0dc95c62f883fe1d2807a6c68f0d022c0a61519ede25a9a9e06295c501cc1fa7c281ad018c012002804e6cd8cca000847a10f80060ff806201c8372739807a3378c626578be2847800e06695c60c684c621140731d283fe2f680be03f4063004800a013800211e843e10e80061c2855a14f837257180660188c8a079404f51a8006000804e73980aa1f6404f002855a51a80120019ade04987d900dded65714013004800e002852e0dc80020138b6a3c485160ff87a24db995e00d808a2044037002801214b8b6a01380022ca8bbe00183fe0dc8f121e8995e06699824db800e145819208c95be29490cd004c002013800a2da8f122ca8bbe001801201c837273987da00d809a0d599820298c660199ec66a7831a15c860e55f81163b7949901ccb6a3c48b2a2f680be1a3810d004c002013800a2da8f122ca8bbe76080b67b39ec600480b24b1986201c811e33d40b3002800201380067609ece01c88664ef407301c8b6a0418f1101cdece00b8b6a3c48b2a2ef8a0a0ff8bda54c9e966c680b1013c04e002848a121800600080e601c879602ac0aa07e4073002848a12180020018bb273987da01c81f9039c04e002848a12180022ca8b6a00183fe2f680be1a3932a1f6813213983562a3a121013c00a121870a156853e1ac86ae002848611f95c61c6848a0008006013859602ac356026c86606640730d580532198929013c37200280022ca8b6a00183fe07d8c0606440070148006095824e000804e7c285ae3cb8316000805200185ae002852e1498d220978256013809a5e0978e50a9665001c00201380527c28006009caaa0029f1e79980268019ff67398d1a2d687a626681ae0299a65009df1e00280022f6855a02f9ade6b69d762d68ca67b881ad001c00201380527c2800a00183ae4ca4007002804e014800e00980027c28006002804e014800e00980720009f0a2349b2202d86967698712092825a06b87ee22e812a4a293ee07c4073002804e014800e00980027c2855a02a800a2dd80022f68c4a1568052151804e00380267c287a201c8c0206b80a601982527b7811a0398c96334895101cc55a6c887127b7825a07040270009f0a0ff8b6a2ca8bbe07f8a0a1e880720dc8b066578be2131946615c80f20098c9618386d226f8b7203a94d61f09cd503cdb22009c0267b340732da8bda01c8c49001cc0206b800609283525e140ab4caa1121c4824a06b40732dd83fe7e180f26bb4053014800a01c80aa1498d21038d3d200791f102ac072013800a00080aa0389329043c3fe2da8bbe2828131038c74a145800e107881102ac5ae01cc002002805201c8d2214f95c62d09ff601381ea02a4073038804e300932a014837200283fe000874a0418cca1058cde02990265718be214f807a6c68442335811a01c871e3038a5656b9765041c74a0dc83fe2da8bbe28281322f897b257140e31c2805201381ea002800214f86a25718b4202ad5c6108801201b9ece10580a9014c05214b8009014c00a013800203885465718b422dd8bda0ff855a02f80524ca80f26bb80ff1a3807903cc8fe71380e628f84e5038c48e002404f16a804d036c26a53840ab62698f25859e72619407f0158745013c0da000800a01380aa3468b7a0ff8372326995e00389b22669e663489ce68018aaa14f92e20388c0e847807e57180ea03f89b226684b22ed9cc60cd825a01d973a61887e103ac3de522407f112800a11f847a6fb87ea626807e245954264596966498bf264b40e32d0944d036df1e01340bf2dd83fe3118c1d02ac04e0028b760008c46151855a014809f513800d013c0020278bde2f8800a02f932a10f804e0369dea0ff83721e8995e0038b721db80aa22d8cae087807d02ac0be027800a013800e000843e0369dea2f880a9027c00a10f804e02f932a1e883720ff809d036d32a03695c61d280e1036c3fe0dc87a26578b4211f847a2c182762f79bee03a40bf036800e00080be2f8810651340bf002843e01380da)) (q (ReplayFast.packedGroup 6 0x2dc0260048a8284b801e44a93222eb80b648c40eb251801e0a88fc5018c01e44680622eb9311009c026406401300491ed036ca6e0a987326668981004c67200440b70ef9b522679a0e2a08ac670b835a2639fd22b78bde33b401300491b1009c67208080264f4802602d8a06197920e70980ea46c80da03992320d186c24238da235e805a2818a826d480f224d9c262308aa267a92c26139396068976a0ba926e7fc815103cc32270840db00980d903ac0b64838026016865e46c80ea05a80720d186c23678e964c89bc203540734859d4601c40eb4fc93165d49229039c8fa48c921e4eb40db016939d02dc20202d912a02d805a1978a824b0939e05b91b227a93220a7896e3bc836603392323658d9e4e58e7e6c7a01a6b49df64eb81a2261834e6d540b70098201029d9ea5c6405b03680b600780a60168a7e53da12e039920242d40e765d805a53d8a7e4818a0679180a602d80da00793ce48c93964eb8c8e38e40db02d801e0298a7e0168a0679194f684b997619780da0d180e601490ae42e90b61dd9c0242590ca24b89ca7d192f61c540e702d801e0168a0679194f64eb80da02d834600780a601694f665d93ce4f4939602c81a20e389ca70093b9036c0b60078a7e016920653d923102dc0da0298a7e016a12e02d920241d40b703680a60168a0679180b648091d102dc0da02d80a629f805a2818aba23094f665d81a66f1820246f81a232382da19a8a3271f40db01694f646c80b629f805a2818aba2309e4653da12e197800e40680bf16291f247386828358e2a1bd40b70168a7e481916d02ccc960ba8e3e1ae875a18840a702c80a602d805a65d8a7e84b94f62819e462ae88c2007901a4e593ae0699bc602b81a102dc0b2029801e0168a06791815a29f920653da12e19792160078f9e41e92c20599d463d6922d02cc0a665d8a7e016a12e53d92062819e4602a83460078cb22ae88c22a8865e40693d24e593ae31f89e206996a60e382ca068932202686163958d6e36580d66ee926e24d801e4b0984e67a82167fc857e74e40a701694f602991b102bc7762788a9e0b68c8228b9c55029ca7e0168a06791920653da12e65d8012406916e46f91ce0299bc606840a727881a62e5405b0169da218283d228080a602b90e6007912d02bc0a6016860a2809da20ef83d22439bf619780ae00780d643a975244240af43880a701680a61828a0276883d208040a7016860a280890e6fd80a60359da20ef83d2197804e02ac01e48c40a7016890e6fd860a28089c2267899a76883be0f4997600380a6001918e45891a60a98c5e2a782d21e48c7e3209199029c7b219780a602a8d2e47740ab02a8c5e34b919502ac2d22a78d2e470919681687923a4898246886763618e0a17d85f246185ba18940a734b9171016c672016409b25e8d12835405b016809a29f8a022b080a370a83d5026c09a027cfbe44a409b026801e65d901a0279395026d1b2016865e65d80a20269189028d19265d887e280901a29f8ac20f5997646f8a0279191ce0b39b5600391d6067858a0a98221026d01a46c91be47c887e068858a27985b1016c67229f805a23c9e462b192fe26581e2672405b016801e44a901a65d805a026809f033801e19792c24c8816625b409b0079395016d1b2438809a65d907246f805a473409b026820227b802667a815a3e481d1026d0e241c809a08080ce00986da47391d60688a961dd892e2928d82712409b65d91bd022c9d20a8830501ecff20078f8101cd22e0079169019d07a0079061018d2260079165014d0a6007906d013c2d20d18a720a89af66e640371d492c5009c01e004cd2e47c400b5378dc254540070358d3d000c00a001852a002801200080267c28006150809d009c00a001854257180027868013001800a0ff8002150855e155843e0098012122847a571870a79f806626483aa3498cca1a38c62337995e7194013001800a157855600d83aa0028006155855e34980360098542000801212c95c62ec80521f6851201386e6832954216098b5013c006002854257180021d2802610f85560138af6079404f10f83fe1399a926c681f62909bb26fc9b9d004c00a11f8cca001855e1558d2600d802610f83fe000868e31b9dea318995e004819500dc00a1198005009c00a001854200d81ce05685560ff80020099b6a2d09fd5009c00a0018026119932900dc22a11e95c5009c00a00185561578d26119843615080263328c62192402707181ce10d855615080ae2ec95c608d822e1b981a24f193d248ca08a1a19909004c76272b4007009800a004848200d800616d401300080260048036002852e0dc85260018d2216d932a10f8391004c036002802614b852600480060008d224ca87da08c85b614b83720ff843e01e8c060664037002802614b8372149801200185a600d804e0028f067558a0e00083fe064886e21987de2df80b66579b8a3148975013c00a009803600089f20038516204403700985a6) (ReplayFast.packedGroup 6 0x86405b0148ab27c7819605440532ac8672062867201480fa0168696580870a1e885a602c8c960ba86223a7808e06d852a14b87f20a583725609d8e657933102cc7a2192851e13085220dc80b231a9a926c69e7a2e7800e49981624cb40b36fc8cca75d9b19023ca1232582ea25a829202c86220cd82e61f5852e03d85122d4405b19c805207a803e2ac8ed9014ced62ac86720009036426404785c99b24c1403f0498aae00d803e0d686ce011893627e8d2272099ea39a86d5011c052011812a00780d64f393226f08ea236981024b0405300d812604a8ab254a80461e5404f2ac9329011dc2a00dc03604a805100dc12a0078d2a4f3812600d8a8a011808e0b89e524aa87220ab81d9011c01e04a8d2a00d82ce4f34037011803604a81c100dcd2a04a801e4f381220138046340812a0498ab200790064038fba0d680364b0934e4c888da0168101013c12a01181ae007804e7328eca66b8e6e3b18e7e2398126071842a4f0819e06a41c705a881e007975a4c486ea4c18ed26528c5a2fd8a3233c865e3af41c300784dd06bc046048812a2ac801e8329d4e3b292c236681024c84047340812a011a0ed040c2aa04e4047040812500dc77a2a388ee6619b8207781d6250804603d803506ac01e4ea81227069391066c0421c882c1058ca6a23a8d7e3b041473249af904ac8aa049c12a2ac812605183ea3d8412b058819a0a78ab2049814606a87da04a813a00341ab2ac812605183ea6b0419b051809d058c01e4c881471ad8ab219c800240d81620518126426815278580fa0af82a21a6835a19c8652193800e1e88166171801a5f39966622851e227412b2778d9e6c78129065c672062d03600041631a986726c8835a8269b55054cab275b414f2829261051cab219c8002003866e443413b19b914d049c1260719241049ca6a2ac801e23481264ca932269893620b58c321d595020e94133007932204adad20684127234809d047d12e34a9131046c7661f240a700780a5045c01205840eb0049af1039c012104403300c828d02acaae05140a31128f7101ecbb2200407372881a1018cf8e0078ffd016cd9a7c5404f27189d500fc406100902d009c2d63208989004c0267c78011009c026004805a197804e018886a862830a6b7867600782b26f1807202a9cba00f912101cc01e04c9319018c05a004804e0188a023238b167e09ce66b78a82003863218b862a0648f4e72a8f52315930e0fe9f9e30b85bd018c0a26af404f016804e0048a8284b8a0670981262a0865e004802601c804e018a12e0474073013802648380a9018c65e0168012009804e4838a8284b8a0601899ea0078ff601ea09d018c01e03580620d181161859321018c01e48d881601c404f0098012016865e04a80e62a09c0603582be03a83a2046806201387320e696ed013c01e013922904cc01e4858e86442412b2a08026004805a00396ce17f81920f5958d00fc34600780ea00f836e4449d42365412753a891d045c01e4e894ea045403f0fb803d047c01e406921e4eb8c4627f404f007804e447411b0079236013912d045c01e05390b5009c0127c780264808011009c0262a080120e89bc684b916e016919206882da47280e643882024a591d5039c00e2a0805a2a889366fd9c2e27b984e0e7890209b965a31e402700380127c7802502fc8ce473402740691b2009805a0048a825b382ba23080a602f816e1b294ea3488c127ff91cd02fc0120168a825b3916d029c58a41c40670b489e60d18a762a687fa1dd8eb228e8d0e36f92d5004c6720298012014c01e4f440130049f822308a82029805a039805284b89023e980667948c6e4aa80867488ced019ca76007865e4b0817204593b9014c0be0049abe0f59c0200480a602f80e6046801e197811e019909643280520d19715047c01202980be039811a007816a4c892324e58ba64ee411b6af83d6007805a197922a4e29c020d193f24c59bda7d18d9631699ee55f9d1a4d740e702f80a60048a82701901a197805a7e0801e0398fa5045c01e03a861a0d9911a4e38d9e36887fa3a58e7618740bf483801226b801221a901a02f80a6004920e0af805a0ac801e4ee816a21a920e7e088c219780ea0d98d9e3688e9639d816a4838a82007805a2a8835a064943a29687f620f912a2fd827e03140bf029805a3e940a700480be280886a8628a82701805a47290e2464916e46f80b64758c6e02941071cc82a655c40bf47c91b24068116438920e45b8682009801270091d629b920e45b9f82230865e003816e16280be23e91be1cc8106422917e38f81a21bd85c238b8a327ef411700480264649abe0bf83d60168756064800e0af91d605b858a0a9956216d86c621d956e19f81a1043cdda7a6410735e8e361bd40ff069a0d635b816e83440f37428f3633240db39e883902dc9e6036402701691c9004c67208086722a08012007805a009a12e02d80d670b83be4e78a76007865e44a923227a93220a79141)))) (q (q (q (ReplayFast.packedGroup 6 0x43c408f00194f6010802a035915a4a1801203c808e43b40f3417800e0598346065805902fc66e016404300a9976001800e01080be01682d2059829e19b813a3bc8d9e1bf93e502fc00e0018042059802a65d94f6016829e19b813a3678e9602f89ee773965e48e40bf003805a19b801203582be6f096b60f09259010c02a00192864358042129907d010d0d231f997642f89e200382d2016829e19b8bae77d914203e8d8228789ee6d99e46431402b001928601090d672983c241f834665d90be5d590c61dd94f641789e600a800e016866e02f8fc20db80fa287a0f64bd81a102fd05e42f89e6814404329f9c362309ca60f0975653d80060038012010915e43b913e026805a36581022dc80f9010c00665d975672983c229f9c36230800e059802a01080ce016866e25b404300393ea48e93da026805a365813900ac29e01640074a191f200190727908a828549f82438916e01688c200a91ca010802e473809a3a39b427858c5a1f480f9010c19200380da472805a43891be26b80f203e82be041402b854916e79090e25d5804247340074a1801247b800600a808f0f0861100ad97646f9e4221f90e227a8a8241c916e2cc91ce79188f2201899622c819e263834265c400779090e22a0928641c91f23e4800e00491ca036813645b800600b91ce02f81a602695826d08d6e5af88422ce808e079917e2f8869674c835d001c00e03681924729e42004887e46f800600a94dd001c19200380da1b880067fa873258741374a183c240e81a9005dbfa54380162a1813506cc00e01691e219b800219c8f65066c6724db418306081b1061c1865e940f71368199008c02203d41d300881d1082c0226da4207008a09d06cc02206c41ff00899b507ec0226a441f70089b6107cc02265741e70088b0501ac06a1798fb64a341e318b8325021c2b60af80866b341d70f881c35ac977a17b9721063d46e52c85da52840e759580e6063419b58c85da58340e717780e5063d82a559418761d85da617415b1ee9749054c5de5de41435bc98d61779905049d492511411b5cc971e1e0963217695b1044d50e5ce40e778b9895036cfde059895d018c1524018672580405b018805a48680521299345016c062016935601493464648346044910e0b48126426814229e80da4cba01a65d93362269331036c142014934605682966969f1a2d1872e4649bf623089ee29e92ba0038346044910e049909a05982d2004878e27980ce06193367919332064811a039833e536857e14280da08941870698db67f3415b014934605089ee4648346044910e049909a05691064cc9976791932e2cc9335056c2d201493463658d9e67b9b1e0df90fe567819e4cd998a4cb4143464800e0d18112443812642681660d29339049d19200380524d195a20f4891a4ce955e768932e27493321cc81723bf41130149e424d1405b0169f1e4c8405301693227c7935634a9352785805246440634c8805b0079191010d9762cc91bd00ec03a47b80223e4814100ecab232c8125008c042413803a078832e008403b010936a31d904100bca82806402300b901e008803a3e5801e403805a41092b606181f100bc81e018815a1c8802200e802e41090322a0a01a40487323e5801e403800e4d29e4206381723d281124408f6d018c0422ac936a0168f95010c1e2018804205689027e0417f0a98301010c1e2008803a061872a2be893a2b9804207d9f7e19c8c0e07e4043008803a061800e2b9817e010819a16981c1010c17e008803a06180422be8afe2b98c0e07c83da1a58672252864905fc02200e818600380420568aa61ca8afa24e8ae61a581d607d81e630386722a3871207c817d07dc0222b98425079c02200e818607e80120f68f85070c42207e8706506419b00380222b984264c340430109abe07880631c89e520708f95010c0424af83b60ec806200f8b81010c1f60f3800e079815a2a99f3a1c880222bf80422b99e5219c80fa171842606681fe01685ca3de41ff3d08f8e3f3816683e41f707d83e107ec00e4b481d656d41f707981f20569f8223e87227948f9600781f60d18fa107dc01e3cf8fca3fd8ffa2148fed07cc15a1c8872a2c841e7008803a06141e33e5801e40341b70b59d61062d006054c01e3e4414f1ae82ea06d412319c814e0ba86aa2ac8002054805a03e9ec2325894a284896a55f83c64648f9631690720489e862a383fe4169b8e6a441531aa8ab283d81520629ec1077c672000414f0778ab21aa9ec219c86926e981de19c8692078a0f66c880fa053919245b90e20a98c5a27641e30778ab21aa9ec1077c6721aa8ab2016818a83d8151076c58641c41d7148851e0dc41cf1749d5a48241c72e8a0dd070c05a41041230489cbe0a585e20cd9efa47197e506bc12275341ab2a09c1e723891d053ccca5759b4675d814d065ca726f082aa66941630b5830d051cba2839412b2828145049c6b67b0412323991c903ddb626b640b32b885c5023c0ca) (ReplayFast.packedGroup 6 0x26cce25ed863e4e140170058191023cc8e001408b33b9bae2a294d501ec062081407352d85da51c406b01881fe001406706c8d36080405307d87b1013c0124ca403b61b98fe13a962500dc6de72081d23488c0a02a402f07f9be500ad32a07181f9009d5f263384ea582400700980062ac802a47c802e03e80367b081de0149da641c803a45b812206886867a291ce0b68c86003865e013806645f819a076840e01a97ba1c097e1019c10a2eca15a01e8cca23b8cd9013d0727a291ce29889c624b8ab22a491be3b088ea3b182c667b8f323a9834228d838a34587720678c1222e896624a403700a9192009800604881a200a90e20b5802e03e91f23218ab20a99ec219c8036000916e1a181ce82440372ab90e20a9812206882d629889c63e4869a0d68672234864e1e8907212f85c625681b66ac828a46f9b1e316812a3b38cf207c81ad00bc026001802a2ac9e167b0402b00380be00980062ac800219c8027009932246c80e200a81a2321802e00d92320d182da653868634a8dae36c93ce3668e1e01393ba2719aa27749bd9013ca8a4aa8c6e0a58cf6197902100ac02e00991b200a803648c912a46c89de29a93220a7800e19b914100ac0264c891b20138c5a00a8c6e4ee802e0aa9d9200d8ea248c8da60d190366f6404f00b957e013402b4ca8ab200a4027038802634c8065009c0e234c802606c402f00181b200ac066009c026038802a0de81ea0ae88c200b939e23c93ae0268e8e03a81ea0de82ba23c93ae06999764e588c22a0818a00480720109c2e31b8dd20f5820202b8cfa068814e07c407331691b229c89ca25582aa016402f07a80260de82ba2a080e200a91b200480ea316802e010896205a88c203b894e80993ad00bc37a46c8346316802e2a0881e07a8a060048aa20ce805a40d816a585402f07a809e0f5878670b804100ac37a06281ea0078d2e1a082026af808e0f5804200b802a472402f7e088c22808a82007801265d88f246f91ce069a0d635b80d245f81466bc9b8e07e402b7e088c22a0801e004802a46f873200b81a255f8c5a4c18cfa3a68bf639d959620e402f1cc8a6e33d8cfa3168bf64c18e8e3a699ee39d994e28c883100adf82230868200788fa47380fe00340270388012009801e34b82022a0802a7e08a02023809e230804201c808a65d802e47291ce29b87fa01682a60298e7272d40a7274801e6c780ce488917e36281a1022c072038802634b82020238042007802a027916e46f808a47281ba016408b00791be34b82027e088c2023801223c91ce1dd805a010892e02789d20a982be59380b61bb86f20e081a101cc0e20098d2e080808e010801e00a809e2749f822308a8207a801233d8c5a01682a601c91be21f81ba05f91ca3608d866c788f239f99ae38c91ce00389561dd80a61988a220cc889101cc02600780e200a809e34b82020048a8233d805a316808e0109f82230997600b91ca4738a6e1f487fa71d8e8e3a8898639f8d4e22581ee05f402746c9232009808a4dc801246c8a82483809e01c82a229c836a02e8d9d01cc9460d08cf633e8c5a2ce80c63a88d4e01c86be7ee40bb46c82023a59bc2016408b022920e44a408b28091b20098a7224b80e22a689d202e939665d939e00b93ae23387fa0328bb236281a232182d60369b1e3a58d460229c8a0c440db05a801239c883e2fd884d032c8ce46c82a229c81ea3da80ca0338d763b79e4d033c9d26c78e96058921225540bb0a88a0229c878e03393ae791939e199816a42488e202e8a3239c8835033c0ce0a889d224b88d61dd80b60688c963338c5a0318e9a3989aea4ac40b72a68c860b59b1656740270108026023cc6e03a402724d80e2080808e4e780261fd9f7d009ca7a4819bf6230809e241939623c93ae00980ce03680f202d8e5503cc77627a9bf623087b61cb92cd036cd8202dce7e6dd819e6d540271dd80ce27a900a40081a276785ce0b580263608d8e28a89323868e7e39888926ee92b23448c1a3058b8a8418ad6043408f02d8a7a481809e08089ea0048dd26fd88c227b893646c818a036939623e93ae1fe8a7605a80122a8805a03c810204c835a3618a5a39b808d040c2f680840f30048aa20798cfa0038bf668a866e0d09301036d1b205a8a7a481809e033805a40d896d02dc0125f28c727d8408f1fd9cb5019c00606c806640680e202380b648c8dd601040b724b8a9a02391b248c83be2afa13276893ae4e586661dd886a080920e02783122e38e8e29281a1023c01e34b916e21a8201019c0e240680da280860a023804224b837a8628a827e0809e4a7890201680b6007a0fe4e5939e4eb8d0a01940b747280b646f40db02380420808a8234ba12e46c912a2eb8059023c1160034043475801e4ee402b483916d001c1b24a1800e004802a0368192585800602f800d00ac0064a1801253d997600a8042457905e44d915a278808e27b9bf67919dce230913e43b83460e3809a0688e5674c9bba)) (q (ReplayFast.packedGroup 5 0x486724ca804e34840835ed9dea6eb8191008c00e008862e02f4023001802200a8062004862e6b79ada34885463288c9a2fa81e62cb8f5e1288099008c67218b80e6028808200886360219fda0368059021c022576808218b80be030800d020c02218b8012020a0e281d808602fa0ce15183a9020c0a20208156008800e18b80e23489ada78c852202540e3004820e05c8bf9028c02218b80120284083008862e0048082028c0e26eb4083008863601695da0204023008863618b80124ca8d220038546148808a2ca80a21288b59022c05a175808a046402318b8062004932a3488bea00840bf14880bd039dade001404f013808f4808005013c6ca1be804d01ac08e284806a33340e32d083fa4ca8c06008409700a805a02586364e140df5d896ba1779791030c15a5dd408700483de0bb8c32267808502cdac2018862a03085c6778818204f80b1036d75e05496b1034c286033c62a032df8e6b6403f00481be0168092032965200f40cb0479125029c05a00481d5027c05a00483ea07040970508082140869d020c082559409301680120f781c101cc072529408358c85de583407f07d814a346406f2ce820a07d919d017ca1205140573489ada2f681f500ec0a6204400b3c7803a4e180567898009015c07e02093863c780561ea805e01b84ea38498163948476356805a81d96c614a967a07b809205d829e037406f57395de11d9a2e81d96325598e6614a8e4614b955237b806e58b405f01f805e020cf1e02084ea6fb9869020cf1e6fb961d01fd3863c7987258a83f60169e266fb800a63e87aa2c480826419a2e3c5844a11d96f260b80960fc8dda0578e4a0a6807d020dbee63e8b120168c5a020a0765bc8142399809e39185fa68c8dee10c982e14a852e5a2806e64040831ea805a112847660b8b560328b9a317807e0208e45032c7aa3b88ee63928d5626d816e05e40af004884d029c0a613880ad031c0e659580c613398a9031c0e658c40bf348800502edf1e00140a7029961502dd7665cf84e256340b30728af620640af5e995de141986502ac0aa13e84e261140ab57d84ca57740a757784d656c409f106841e00680b1026c6462d640531008051019c6e20194033250803101bcbd604b84b900fd1b600f93c900ac02a3388ce6560402b5ed8ce24e18126027809a2d283fa00a80a6014cbee014402b5ed8ce232e9386049809e026806e68b80120fe8ce62968bee00a40a73398a59027d44252394a9) (ReplayFast.packedGroup 4 0x70a80320f7862a00d401b005800e7f68ce275c801a77a800a008805a03380c5009d5f200984ce50d403701280dd002c00600580620028b42081400b005803616a8082005800e85880220024037005800e85880227869a36002403301a830a0af401700380160088c7a00f8036339804e044803200f80360058ce206480560789ada001404f19c803201a8012428403700f972a00d804e001405726689ba7b49cf5013c05a2aa8a5e3ba80ca175403f018803e0139bae3028056001404f0058022013403f005802218a863200f804f338832500fc016008805a0228c7a01c818e21c403319c801600880320c9403700580220c9403300d80220168ce200c80765439a526c4828219680721cf403333a8ce200d805a004897217580923ba809e2ab80e600c80b208b924206f803e4ed40370088c7a005c0220058f1e0218672005801201383ea00d404f0138242001408719c801201a932a53f804f19c80127c1801600dc022309401701385a60018f4e2aa8ce2008805a00480861e580361758186005808e56c8166004806646c403733a8ce2018863a00d80d2029408f01685d600580f5021c5aa013c08e19c805a0048f2e1038ce2019804e7e18fae4f3404f))) (q (q (ReplayFast.packedGroup 3 0x7803f0008046016401f001800206c806602e830a00791ca01091be00f8059011c0ba40d91b100fc04617a97ad002c00a02d403b00287a100dc00a33e4033002961100ac00a75f40270028cf5006c01a00140230029b91006df1e003801a002944d006c00a003801a0189066301806e1798059006c00a26a801a0f8800a003825600e401b01880ae03a8c0601b401700291d9004c00a2a080ea33e8b3a01e4003000800b0018672003801a0028016004802a2bb803201991b20358202002801600a8022016865e3179d46055802500cc00a005802a0068022016801201a80e6) (ReplayFast.packedGroup 2 0x2a3802601b801e00b801a003800202a8a8e00a402f02e800a4ca801e00c8022301807e005c3fa1008019002c00e0078a8e00e80060189ade739803607c802600c80160028642014898e2c7400b02e801a78697b601783de002401f001801e00f8a0a00b403f019803d00bc06200b401f)) (ReplayFast.packedGroup 1 0x600480ba002801e4ca80223018016))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  intro h16 h28 h56 h64 h78 h86 h87 h90 h92 h93 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u126 (R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109) 126)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24848 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk45.1.2.1.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨Z185,(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z185,Z185⟩,⟨Z1111,(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1111,Z1111⟩,⟨Z2084,(R (R (zp false [27,53,54] [] 0 0 (by decide)) u28 28) u92 92),Z2084,Z2084⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z363,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z363,Z363⟩,⟨Z1378,(zp false [5,23,51] [] 0 0 (by decide)),Z1378,Z1378⟩,bk107.2.1.2.2.2.2,(zb 23 2 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1659,(zp false [9,29,51] [] 0 0 (by decide)),Z1659,Z1659⟩,bk113.1.1.1.1.1,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z980 87),(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1969,(zp false [18,29,54] [] 0 0 (by decide)),Z1969,Z1969⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,41,47] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1186 87),(zp false [3,29,39] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 bk107.1.2.1.2.1.2 109),(m.conC 2 (by decide))⟩,⟨⟨Z387,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z387,Z387⟩,⟨(R u93 Z1506 93),(zp false [5,29,51] [] 0 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,bk109.1.2.2.1.2,(m.conC 11 (by decide))⟩,⟨⟨Z618,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z618,Z618⟩,⟨Z1754,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1754,Z1754⟩,bk113.1.2.2.1.2.2,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1021,(zp false [20,23] [46] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1995,(zp false [20,29,39] [] 0 0 (by decide)),Z1995,Z1995⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z286,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z286,Z286⟩,⟨Z1212,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1212,Z1212⟩,bk43.1.2.2.1.2.1,(zb 11 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1582,(zp false [6,23,29] [] 0 0 (by decide)),Z1582,Z1582⟩,(R u126 bk109.2.2.1.1.2 126),(zb 38 2 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z146,Z146⟩,⟨(R u93 (R u87 Z1083 87) 93),(zp false [29,51] [40] 1 0 (by decide)),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2049,(zp false [23,29,54] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z333,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z333,Z333⟩,⟨(R u93 Z1293 93),(zp false [5,17,51] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(m.sepC 43 (by decide)),(zb 17 0 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1611 93),(zp false [9,17,29] [] 0 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(m.conC 4 (by decide))⟩,⟨⟨Z813,(zp true [31,41,62] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1873,(zp false [17,23,30] [] 0 0 (by decide)),Z1873,Z1873⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120),(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z906,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z906,Z906⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z189,(zp true [11,26,31] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1115,(zp false [3,18,29] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2093,(zp false [29,30,53] [] 0 0 (by decide)),Z2093,Z2093⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z372,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z372,Z372⟩,⟨(R Z1407 u92 92),(zp false [5,24,29] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,bk107.2.2.1.1.1,(zb 25 4 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1675 u128 128),(zp false [9,30,57] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,bk49.1.2.1.2.2.1,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z992,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z992,Z992⟩,⟨Z1975,(zp false [20,23,39] [] 0 0 (by decide)),Z1975,Z1975⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z244,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z244,Z244⟩,⟨(R u87 Z1190 87),(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(zl 41 0 [40,43,45,33,9] (by decide)),(zb 3 0 (by decide))⟩,⟨⟨Z392,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z392,Z392⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [5,30,39] [] 0 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,bk109.1.2.1.2.2.1,(zb 33 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1770,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z1770,Z1770⟩,bk49.2.1.2.1.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1028,(R (R (zp false [23,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1028,Z1028⟩,⟨Z2017,(zp false [20,53,57] [] 0 0 (by decide)),Z2017,Z2017⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90) u120 120),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1222 u23 23),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,bk107.1.2.2.2.2.2,(zb 11 5 (by decide))⟩,⟨⟨Z455,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1599 93),(zp false [6,29,33] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 41 1 (by decide))⟩,⟨⟨Z752,(zp true [31,35,41] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1840,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z1840,Z1840⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z160,Z160⟩,⟨Z1099,(zp false [29,54] [46] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z2054,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2054,Z2054⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u87 Z340 87),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1314,(zp false [5,18,29] [] 0 0 (by decide)),Z1314,Z1314⟩,bk43.2.1.2.1.1,(zb 17 5 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u87 Z1615 87),(zp false [9,23,29] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,bk49.1.1.2.1.2.1,(zb 47 3 (by decide))⟩,⟨⟨Z823,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z823,Z823⟩,⟨Z1880,(zp false [17,23,57] [] 0 0 (by decide)),Z1880,Z1880⟩,bk49.2.1.2.2.2.2,(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [37,62] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z932 u86 86),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1955,(zp false [18,23,29] [] 0 0 (by decide)),Z1955,Z1955⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z193,(zp true [11,31,41] [] 0 0 (by decide)),Z193,Z193⟩,⟨(R u87 Z1178 87),(zp false [3,23,29] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2099 u120 120),(zp false [29,33,54] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u125 125) u128 128)⟩,⟨⟨(R Z378 u16 16),(zp true [14,26,59] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1411 u92 92),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,bk45.1.2.2.2.1,(zb 30 3 (by decide))⟩,⟨⟨Z602,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z602,Z602⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.1.2.2.2.2.2,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z999,(zp false [9,30] [40] 1 0 (by decide)),Z999,Z999⟩,⟨Z1984,(zp false [20,24,29] [] 0 0 (by decide)),Z1984,Z1984⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨Z258,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z258,Z258⟩,⟨(R u87 Z1194 87),(zp false [5,9,23] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(zb 5 5 (by decide))⟩,⟨⟨Z396,(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z396,Z396⟩,⟨Z1530,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1530,Z1530⟩,bk45.2.2.1.1.2.1,(zb 35 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1779,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,bk113.2.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1037 u92 92),(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2029,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2029,Z2029⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z304,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z304,Z304⟩,⟨(R Z1227 u56 56),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R Z1227 u56 56),(R Z1227 u56 56)⟩,bk107.1.2.2.1.2.1,(zb 13 3 (by decide))⟩,⟨⟨Z472,(R (R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u90 90) u120 120),Z472,Z472⟩,⟨(R u87 Z1603 87),(zp false [6,29,54] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u109 bk107.2.2.1.2.1.2 109),(zb 41 5 (by decide))⟩,⟨⟨Z774,(zp true [31,37,59] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1850,(zp false [17,20,24] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 51 1 [50,59,19] (by decide)),(zp true [14,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z164,Z164⟩,⟨Z1103,(zp false [3,5,29] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2062,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),Z2062,Z2062⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R u87 Z346 87),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1324,(zp false [5,20,29] [] 0 0 (by decide)),Z1324,Z1324⟩,bk43.2.1.1.2.2.2,(zb 18 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1625,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z1625,Z1625⟩,bk113.1.1.1.2.2.2,(zb 51 1 (by decide))⟩,⟨⟨(R Z827 u78 78),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1885,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z1885,Z1885⟩,bk113.2.2.1.1.1,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z960,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z960,Z960⟩,⟨Z1964,(zp false [18,29,33] [] 0 0 (by decide)),Z1964,Z1964⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,31,62] [] 0 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1182 87),(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [29,51,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z382,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z382,Z382⟩,⟨(R u93 Z1495 93),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,bk45.1.2.1.2.1,(zb 31 2 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1742,(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1742,Z1742⟩,bk113.1.2.1.2.2.2,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1008,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1008,Z1008⟩,⟨Z1989,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z1989,Z1989⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z267,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z267,Z267⟩,⟨(R u87 Z1198 87),(zp false [5,9,33] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(zb 7 1 (by decide))⟩,⟨⟨Z400,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z400,Z400⟩,⟨(R u126 (R u93 Z1549 93) 126),(zp false [6,17,29] [] 0 0 (by decide)),(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,bk45.2.1.2.1.2.2,(zb 37 2 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1784,Z1784⟩,bk113.2.1.1.2.1,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2044,(zp false [23,29,33] [] 0 0 (by decide)),Z2044,Z2044⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z328,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z328,Z328⟩,⟨Z1244,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z1244,Z1244⟩,bk107.1.2.1.2.2.2,(zb 14 2 (by decide))⟩,⟨⟨Z500,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z500,Z500⟩,⟨(R u87 Z1607 87),(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(m.sepC 47 (by decide)),(zb 44 0 (by decide))⟩,⟨⟨Z809,(zp true [31,38,59] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1858,(zp false [17,20,39] [] 0 0 (by decide)),Z1858,Z1858⟩,(zu 51 1 [59,35,19] (by decide)),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z178,Z178⟩,⟨Z1107,(zp false [3,9,29] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2077,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u92 92),Z2077,Z2077⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z356,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R Z1330 u28 28),(zp false [5,20,57] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,bk107.2.1.2.1.2.1,(zb 20 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u64 Z1640 64),(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk113.1.1.2.1.2.1,(zb 53 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1889,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z1889,Z1889⟩,(R (zl 52 1 [53,54,60,36,20] (by decide)) u125 125),(zp true [31,37] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk109.1.1.2.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨Z186,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z186,Z186⟩,⟨Z1112,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1112,Z1112⟩,⟨Z2086,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),Z2086,Z2086⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z365,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z365,Z365⟩,⟨(R Z1383 u28 28),(zp false [5,23,53] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,bk107.2.1.2.2.1.2,(zb 23 5 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1665,(zp false [9,29,53] [] 0 0 (by decide)),Z1665,Z1665⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [47,62] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R (zp false [5,27] [46] 0 1 (by decide)) u28 28) u92 92),Z986,Z986⟩,⟨Z1970,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z1970,Z1970⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u87 Z1187 87),(zp false [3,29,51] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(m.sepC 41 (by decide)),(zb 0 5 (by decide))⟩,⟨⟨Z388,(zp true [14,41,47] [] 0 0 (by decide)),Z388,Z388⟩,⟨(R u93 Z1509 93),(zp false [5,29,53] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,bk109.2.1.1.2.1,(zb 33 0 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1755,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,bk113.2.1.1.1.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1022,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1022,Z1022⟩,⟨Z1996,(zp false [20,29,51] [] 0 0 (by decide)),Z1996,Z1996⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1213,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1213,Z1213⟩,bk43.1.2.1.2.2.1,(zb 11 1 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,41,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1591,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z1591,Z1591⟩,bk109.2.1.2.2.1,(zb 38 3 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(m.sepC 51 (by decide)),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z152,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z152,Z152⟩,⟨Z1096,(zp false [29,51] [46] 0 1 (by decide)),Z1096,Z1096⟩,⟨Z2050,(zp false [23,29,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u87 Z334 87),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1304 u90 90),(zp false [5,17,53] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,bk43.2.1.2.1.2.2,(zb 17 1 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R (zp false [9,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R (zl 47 1 [46,45,39,63,15] (by decide)) u128 128),(zb 47 0 (by decide))⟩,⟨⟨Z820,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z820,Z820⟩,⟨Z1875,(zp false [17,23,39] [] 0 0 (by decide)),Z1875,Z1875⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120),(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [37,47] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z907,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z907,Z907⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [18,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z190,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z190,Z190⟩,⟨(R u87 Z1175 87),(R (R (zp false [3,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2096 u120 120),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z374 u16 16),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1408 u92 92),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(zl 43 1 [41,47,35,59,11] (by decide)),(zb 25 5 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,bk49.1.2.1.2.1,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z993,(zp false [6,29] [46] 0 1 (by decide)),Z993,Z993⟩,⟨Z1979,(zp false [20,23,53] [] 0 0 (by decide)),Z1979,Z1979⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125)⟩,⟨⟨Z247,(zp true [11,47,59] [] 0 0 (by decide)),Z247,Z247⟩,⟨(R u87 Z1191 87),(zp false [5,6,29] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(zb 3 4 (by decide))⟩,⟨⟨Z393,(zp true [14,47,62] [] 0 0 (by decide)),Z393,Z393⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [5,53,57] [] 0 0 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,bk109.1.2.1.1.2,(zb 35 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1771,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z1771,Z1771⟩,bk49.2.1.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1031,(zp false [23,29] [40] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2018,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2018,Z2018⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,bk107.1.2.2.2.1.2,(zb 13 0 (by decide))⟩,⟨⟨Z459,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90),Z459,Z459⟩,⟨(R u93 (R u87 Z1600 87) 93),(zp false [6,29,39] [] 0 0 (by decide)),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 41 2 (by decide))⟩,⟨⟨Z753,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z753,Z753⟩,⟨Z1841,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z1841,Z1841⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z161,Z161⟩,⟨Z1100,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1100,Z1100⟩,⟨Z2056,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2056,Z2056⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z341,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z341,Z341⟩,⟨Z1315,(zp false [5,20,23] [] 0 0 (by decide)),Z1315,Z1315⟩,bk43.2.1.2.2.2.1,(zb 18 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u87 Z1616 87),(zp false [9,23,30] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(m.conC 10 (by decide))⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1882,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z1882,Z1882⟩,bk49.2.2.1.2.1,(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z934 u86 86) u90 90),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1956,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z1956,Z1956⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,31,47] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1179 87),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2100 u120 120),(zp false [29,39,51] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z379 u16 16),(zp true [14,31,35] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1412,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z1412,Z1412⟩,bk45.1.2.2.1.2.2,(m.conC 5 (by decide))⟩,⟨⟨Z606,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z606,Z606⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk49.1.2.1.1.2.2,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u78 78) u86 86),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1001,(zp false [17,20] [46] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1985,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z1985,Z1985⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z261,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨(R u87 Z1195 87),(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(zb 6 0 (by decide))⟩,⟨⟨Z397,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z397,Z397⟩,⟨Z1531,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1531,Z1531⟩,bk45.2.2.1.1.1,(zb 35 5 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1780,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1780,Z1780⟩,bk113.2.1.2.1.2.1,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,31,35] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1038,(R (R (zp false [24,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1038,Z1038⟩,⟨Z2032,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2032,Z2032⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z309,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z309,Z309⟩,⟨(R u87 Z1232 87),(zp false [5,17,20] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,bk107.1.2.2.1.2.2,(zb 13 5 (by decide))⟩,⟨⟨Z475,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),Z475,Z475⟩,⟨Z1604,(zp false [6,39,54] [] 0 0 (by decide)),Z1604,Z1604⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 42 0 (by decide))⟩,⟨⟨Z775,(zp true [31,37,62] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1852,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z1852,Z1852⟩,(zu 51 1 [50,35,19] (by decide)),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z172,Z172⟩,⟨Z1104,(zp false [3,5,33] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2064,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92),Z2064,Z2064⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨Z348,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z348,Z348⟩,⟨Z1325,(zp false [5,20,30] [] 0 0 (by decide)),Z1325,Z1325⟩,bk43.2.1.1.2.2.1,(zb 18 4 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1627,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z1627,Z1627⟩,bk113.1.1.1.1.2.2,(zb 51 4 (by decide))⟩,⟨⟨Z828,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z828,Z828⟩,⟨Z1886,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z1886,Z1886⟩,bk113.2.2.1.2.2.2,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [41,62] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z967 87),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1965,(zp false [18,29,39] [] 0 0 (by decide)),Z1965,Z1965⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1183 87),(R (R (zp false [3,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,51,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z383,(zp true [14,31,59] [] 0 0 (by decide)),Z383,Z383⟩,⟨(R u93 Z1497 93),(zp false [5,29,30] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,bk45.2.1.1.2.2.2,(zb 31 3 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1748,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1748,Z1748⟩,bk113.1.2.1.2.2.1,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1016,(zp false [17,29] [40] 1 0 (by decide)),Z1016,Z1016⟩,⟨Z1990,(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z1990,Z1990⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨Z269,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z269,Z269⟩,⟨(R u87 Z1199 87),(zp false [5,9,39] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,bk43.1.2.2.2.2.2,(zb 7 2 (by decide))⟩,⟨⟨Z402,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z402,Z402⟩,⟨Z1572,(zp false [6,18,29] [] 0 0 (by decide)),Z1572,Z1572⟩,bk45.2.1.2.1.1,(zb 37 3 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp true [26,41,62] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.1.1.2.2,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,31,59] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1065 u23 23),(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,(zp false [23,29,39] [] 0 0 (by decide)),Z2046,Z2046⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R u87 Z329 87),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1253 u86 86) u120 120),(zp false [5,17,29] [] 0 0 (by decide)),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,bk107.1.2.1.2.2.1,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1608,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1608,Z1608⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 44 1 (by decide))⟩,⟨⟨Z810,(zp true [31,41,47] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1859,(zp false [17,20,53] [] 0 0 (by decide)),Z1859,Z1859⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120),(R (zp true [21,41] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨Z182,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z182,Z182⟩,⟨Z1108,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1108,Z1108⟩,⟨Z2079,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),Z2079,Z2079⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z357,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z357,Z357⟩,⟨(R Z1333 u28 28),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z1333 u28 28),(R Z1333 u28 28)⟩,bk107.2.1.2.2.1.1,(zb 20 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,bk113.1.2.1.1.1,(zb 53 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1890,(zp false [17,29,30] [] 0 0 (by decide)),Z1890,Z1890⟩,(m.sepC 53 (by decide)),(zp true [31,37] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z883,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨bk109.1.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨Z187,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z187,Z187⟩,⟨Z1113,(zp false [3,17,29] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2088,(zp false [29,30,39] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u64 (zu 62 0 [63,60,30] (by decide)) 64)⟩,⟨⟨Z366,(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z366,Z366⟩,⟨(R Z1385 u28 28),(zp false [5,23,57] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,bk107.2.1.1.2.2.2,(zb 25 1 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1673 u92 92) u128 128),(zp false [9,29,54] [] 0 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,bk49.1.2.1.2.2.2,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z35,Z35⟩,⟨Z989,(zp false [5,29] [40] 1 0 (by decide)),Z989,Z989⟩,⟨Z1972,(zp false [20,23,29] [] 0 0 (by decide)),Z1972,Z1972⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1188 87),(zp false [3,29,53] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(zu 41 0 [33,57,9] (by decide)),(m.conC 5 (by decide))⟩,⟨⟨Z390,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z390,Z390⟩,⟨(R (R u93 Z1514 93) u125 125),(zp false [5,29,54] [] 0 0 (by decide)),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,bk109.2.1.1.1.2,(zb 33 1 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1756,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1756,Z1756⟩,bk113.1.2.2.2.2.2,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1025,(zp false [20,29] [46] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z2006,(zp false [20,29,53] [] 0 0 (by decide)),Z2006,Z2006⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z295 u78 78),(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1215,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1215,Z1215⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(zb 11 2 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R (zp false [6,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R u126 bk109.2.1.2.2.2.1 126),(zb 38 5 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [31,35,37] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z1833,Z1833⟩,(zu 51 0 [49,59,35] (by decide)),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z158,Z158⟩,⟨Z1097,(zp false [29,53] [40] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2051,(zp false [23,30,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z335,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z335,Z335⟩,⟨Z1312,(zp false [5,17,57] [] 0 0 (by decide)),Z1312,Z1312⟩,bk43.2.1.2.1.2.1,(zb 17 2 (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z512,Z512⟩,⟨(R u93 (R u87 Z1613 87) 93),(zp false [9,20,29] [] 0 0 (by decide)),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R (zl 47 1 [46,43,39,63,15] (by decide)) u128 128),(zb 47 1 (by decide))⟩,⟨⟨Z821,(zp true [31,47,59] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1876,(zp false [17,23,51] [] 0 0 (by decide)),Z1876,Z1876⟩,(m.sepC 52 (by decide)),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z930 u86 86) u90 90),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1939,(zp false [18,20,29] [] 0 0 (by decide)),Z1939,Z1939⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z191,(zp true [11,31,35] [] 0 0 (by decide)),Z191,Z191⟩,⟨(R u87 Z1176 87),(zp false [3,20,29] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2097,(zp false [29,33,51] [] 0 0 (by decide)),Z2097,Z2097⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u125 125) u128 128)⟩,⟨⟨(R Z375 u16 16),(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1409 u92 92),(R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,bk45.1.2.2.2.2.2,(zb 26 0 (by decide))⟩,⟨⟨Z593,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z593,Z593⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,bk49.1.2.2.1.2.2,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z995,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z995,Z995⟩,⟨Z1981,(zp false [20,23,57] [] 0 0 (by decide)),Z1981,Z1981⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z249,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z249,Z249⟩,⟨(R u87 Z1192 87),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(zb 3 5 (by decide))⟩,⟨⟨Z394,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z394,Z394⟩,⟨(R (R u93 Z1518 93) u125 125),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,(R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u125 125),(zb 35 1 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z1772,Z1772⟩,bk49.2.1.1.1.2.1,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1034,(zp false [23,29] [40] 1 0 (by decide)),Z1034,Z1034⟩,⟨Z2020,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2020,Z2020⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,bk107.2.1.1.1.1,(zb 13 1 (by decide))⟩,⟨⟨Z469,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),Z469,Z469⟩,⟨(R u93 Z1601 93),(zp false [6,29,51] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 41 3 (by decide))⟩,⟨⟨Z772,(zp true [31,37,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1847,(zp false [17,18,29] [] 0 0 (by decide)),Z1847,Z1847⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z162,Z162⟩,⟨Z1101,(zp false [3,5,17] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2058,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2058,Z2058⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z343 87),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1316,(zp false [5,20,24] [] 0 0 (by decide)),Z1316,Z1316⟩,bk43.2.1.2.2.2.2,(zb 18 1 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1617,(zp false [9,23,54] [] 0 0 (by decide)),Z1617,Z1617⟩,bk113.1.1.1.2.1,(zb 47 5 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,(zp false [17,24,29] [] 0 0 (by decide)),Z1883,Z1883⟩,bk113.2.2.1.2.1,(zp true [26,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z936,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z936,Z936⟩,⟨Z1959,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z1959,Z1959⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1180 87),(R (R (zp false [3,27,30] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2101 u120 120),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z380,(zp true [14,31,37] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R u93 Z1493 93),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,bk45.1.2.2.1.1,(zb 31 0 (by decide))⟩,⟨⟨Z609,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z609,Z609⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.2.2.1.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1002,(zp false [17,23] [46] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1986,(R (R (zp false [20,27,33] [] 0 0 (by decide)) u28 28) u92 92),Z1986,Z1986⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨Z262,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨(R u87 Z1196 87),(zp false [5,9,29] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(zb 6 4 (by decide))⟩,⟨⟨Z398,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨Z1533,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z1533,Z1533⟩,bk45.2.1.2.2.2.2,(zb 37 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1781,Z1781⟩,bk113.2.1.2.1.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,31,37] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1039 u92 92),(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2038,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2038,Z2038⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z321 u23 23),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1233 87),(zp false [5,17,23] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,bk107.2.1.1.1.2.2,(zb 14 0 (by decide))⟩,⟨⟨Z478,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),Z478,Z478⟩,⟨Z1605,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1605,Z1605⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 42 2 (by decide))⟩,⟨⟨Z776,(zp true [31,38,41] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1853,(zp false [17,20,29] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 51 1 [49,59,19] (by decide)),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨Z175,(zp true [11,14,31] [] 0 0 (by decide)),Z175,Z175⟩,⟨Z1105,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1105,Z1105⟩,⟨Z2067,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),Z2067,Z2067⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨Z353,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1326,(zp false [5,20,39] [] 0 0 (by decide)),Z1326,Z1326⟩,bk43.2.2.1.1.1,(zb 18 5 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u64 Z1629 64),(R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z1629 64),(R u64 Z1629 64)⟩,bk113.1.1.2.1.2.2,(zb 51 5 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z1887,Z1887⟩,bk113.2.2.1.2.2.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z968 87),(zp false [5,9] [40] 1 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1966,(zp false [18,29,51] [] 0 0 (by decide)),Z1966,Z1966⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1184 87),(zp false [3,29,30] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,53,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨Z384,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨(R u93 Z1498 93),(zp false [5,29,33] [] 0 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 31 4 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1749,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z1749,Z1749⟩,bk113.1.2.2.2.2.1,(zb 63 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,14,31] [] 0 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1018,(zp false [17,29] [46] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1991,(zp false [20,29,30] [] 0 0 (by decide)),Z1991,Z1991⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z273,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z273,Z273⟩,⟨(R u87 Z1200 87),(zp false [5,9,57] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,bk43.1.2.2.2.1.2,(zb 7 3 (by decide))⟩,⟨⟨Z403,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z403,Z403⟩,⟨Z1578,(R (R (zp false [6,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z1578,Z1578⟩,bk109.2.2.1.1.1,(zb 37 5 (by decide))⟩,⟨⟨Z724,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.2.2.2,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90)⟩⟩,⟨⟨⟨Z139,(zp true [7,31,62] [] 0 0 (by decide)),Z139,Z139⟩,⟨(R (R Z1068 u23 23) u29 29),(zp false [29,39] [40] 1 0 (by decide)),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2047,(zp false [23,29,51] [] 0 0 (by decide)),Z2047,Z2047⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z331,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1254,(zp false [5,17,30] [] 0 0 (by decide)),Z1254,Z1254⟩,bk107.2.1.1.2.1.2,(zb 14 4 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R (zl 47 1 [46,45,43,39,63] (by decide)) u128 128),(zb 44 2 (by decide))⟩,⟨⟨Z811,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z811,Z811⟩,⟨Z1862,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z1862,Z1862⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120),(R (zp true [21,41] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨Z183,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z183,Z183⟩,⟨Z1109,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1109,Z1109⟩,⟨Z2080,(R (R (zp false [27,33,53] [] 0 0 (by decide)) u28 28) u92 92),Z2080,Z2080⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z359,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z359,Z359⟩,⟨Z1360,(zp false [5,23,29] [] 0 0 (by decide)),Z1360,Z1360⟩,bk107.2.1.2.1.1,(zb 23 0 (by decide))⟩,⟨⟨Z559,(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z559,Z559⟩,⟨Z1653,(zp false [9,29,30] [] 0 0 (by decide)),Z1653,Z1653⟩,bk113.1.1.2.2.2.2,(zb 53 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,47,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk45.1.1.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62),(zp true [31,41] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z894,Z894⟩,⟨bk109.1.1.2.1.2,(zp false [17,29,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86) u120 120)⟩,⟨⟨Z188,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z188,Z188⟩,⟨Z1114,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z1114,Z1114⟩,⟨Z2090,(zp false [29,30,51] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z369,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z369,Z369⟩,⟨Z1403,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z1403,Z1403⟩,bk107.2.1.1.2.2.1,(zb 25 2 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [9,30,33] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,bk49.1.2.2.1.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z990,(zp false [5,29] [46] 0 1 (by decide)),Z990,Z990⟩,⟨Z1973,(zp false [20,23,30] [] 0 0 (by decide)),Z1973,Z1973⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,41,62] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1189 87),(zp false [3,29,54] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(zl 41 0 [40,43,45,33,57] (by decide)),(m.conC 11 (by decide))⟩,⟨⟨Z391,(zp true [14,41,62] [] 0 0 (by decide)),Z391,Z391⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [5,29,57] [] 0 0 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,bk109.1.2.1.2.2.2,(zb 33 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1768,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,bk113.1.2.1.2.1,(zp true [7,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z87,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z87,Z87⟩,⟨Z1027,(R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1027,Z1027⟩,⟨Z2015,(zp false [20,29,54] [] 0 0 (by decide)),Z2015,Z2015⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z296 u86 86),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1218,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1218,Z1218⟩,bk107.1.2.2.2.2.1,(zb 11 3 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1596 u23 23) u29 29),(zp false [6,29,30] [] 0 0 (by decide)),(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,(R u126 bk109.2.1.2.1.2 126),(zb 41 0 (by decide))⟩,⟨⟨Z750,(zp true [31,35,38] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1837,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,(zu 51 0 [59,35,19] (by decide)),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z159,Z159⟩,⟨Z1098,(zp false [29,53] [46] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2053,(zp false [23,53,57] [] 0 0 (by decide)),Z2053,Z2053⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1313,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z1313,Z1313⟩,bk43.2.1.2.2.1.1,(zb 17 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u93 Z1614 93),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,bk49.1.1.1.1.2.2,(zb 47 2 (by decide))⟩,⟨⟨Z822,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z822,Z822⟩,⟨Z1879,(zp false [17,23,53] [] 0 0 (by decide)),Z1879,Z1879⟩,bk49.2.2.1.1.2.2,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z931 u86 86) u90 90),(zp true [41,47,62] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1943,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z1943,Z1943⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z192,(zp true [11,31,37] [] 0 0 (by decide)),Z192,Z192⟩,⟨(R u87 Z1177 87),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2098 u120 120),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u125 125) u128 128)⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1410 u92 92),(R (R (zp false [5,27,33] [] 0 0 (by decide)) u28 28) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,bk45.1.2.2.2.2.1,(zb 26 2 (by decide))⟩,⟨⟨Z596,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z596,Z596⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.1.2.2.1.2.1,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z996,(zp false [9,23] [40] 1 0 (by decide)),Z996,Z996⟩,⟨Z1982,(R (R (zp false [20,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z1982,Z1982⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z251,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z251,Z251⟩,⟨(R u87 Z1193 87),(zp false [5,9,17] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(zu 41 1 [33,57,9] (by decide)),(zb 5 2 (by decide))⟩,⟨⟨Z395,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z395,Z395⟩,⟨Z1519,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z1519,Z1519⟩,(m.sepC 45 (by decide)),(zb 35 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [26,31,37] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1778,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1778,Z1778⟩,bk113.2.1.2.1.2.2,(zp true [11,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,26,31] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1036 u92 92),(zp false [23,29] [46] 0 1 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2021,Z2021⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z300,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z300,Z300⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,bk107.1.2.2.2.1.1,(zb 13 2 (by decide))⟩,⟨⟨Z471,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z471,Z471⟩,⟨(R u93 Z1602 93),(zp false [6,29,53] [] 0 0 (by decide)),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 41 4 (by decide))⟩,⟨⟨Z773,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z773,Z773⟩,⟨Z1849,(zp false [17,20,23] [] 0 0 (by decide)),Z1849,Z1849⟩,(zu 51 1 [50,59,35] (by decide)),(zp true [14,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z163,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z163,Z163⟩,⟨Z1102,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),Z1102,Z1102⟩,⟨Z2060,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u92 92),Z2060,Z2060⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨Z344,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z344,Z344⟩,⟨Z1317,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z1317,Z1317⟩,bk43.2.1.2.2.1.2,(zb 18 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u87 Z1618 87),(zp false [9,23,57] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,bk113.1.1.1.2.2.1,(zb 48 1 (by decide))⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1884,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z1884,Z1884⟩,bk113.2.2.1.1.2.1,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z959 u23 23),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z1962,Z1962⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,31,59] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1181 87),(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,39,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z381,(zp true [14,31,41] [] 0 0 (by decide)),Z381,Z381⟩,⟨(R u93 Z1494 93),(R (R (zp false [5,27,54] [] 0 0 (by decide)) u28 28) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,bk45.1.2.1.2.2.2,(zb 31 1 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1731,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,bk113.1.2.2.1.2.1,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1005,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1005,Z1005⟩,⟨Z1988,(R (R (zp false [20,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z1988,Z1988⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨Z263,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z263,Z263⟩,⟨(R u87 Z1197 87),(zp false [5,9,30] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(zb 7 0 (by decide))⟩,⟨⟨Z399,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨Z1536,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z1536,Z1536⟩,bk45.2.1.2.2.1,(zb 37 1 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1782,(R (R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1782,Z1782⟩,bk113.2.1.1.2.2.1,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,31,38] [] 0 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1040 u92 92),(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2043,(zp false [23,29,30] [] 0 0 (by decide)),Z2043,Z2043⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z323 u23 23),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1235 87),(zp false [5,17,24] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,bk107.2.1.1.2.1.1,(zb 14 1 (by decide))⟩,⟨⟨Z489,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z489,Z489⟩,⟨(R u87 Z1606 87),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 42 5 (by decide))⟩,⟨⟨Z808,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z808,Z808⟩,⟨Z1856,(zp false [17,20,30] [] 0 0 (by decide)),Z1856,Z1856⟩,(zu 51 1 [49,35,19] (by decide)),(zp true [19,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z176,Z176⟩,⟨Z1106,(zp false [3,6,29] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2076,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),Z2076,Z2076⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z354,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z354,Z354⟩,⟨Z1327,(zp false [5,20,53] [] 0 0 (by decide)),Z1327,Z1327⟩,bk107.2.1.2.1.2.2,(zb 20 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u64 Z1634 64),(R (R (zp false [9,27,33] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk113.1.1.2.2.1,(zb 53 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1888,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z1888,Z1888⟩,bk113.2.1.2.2.2.1,(zp true [31,35] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u87 Z969 87),(zp false [5,20] [46] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1967,(zp false [18,29,53] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1185 87),(zp false [3,29,33] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 bk107.1.2.1.2.1.1 109),(zb 0 1 (by decide))⟩,⟨⟨Z385,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨(R u93 Z1500 93),(zp false [5,29,39] [] 0 0 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,bk109.1.2.2.2.1,(zb 31 5 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1752,(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1752,Z1752⟩,bk113.1.2.2.2.1,(zp true [7,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1019,(zp false [18,29] [46] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1993,(zp false [20,29,33] [] 0 0 (by decide)),Z1993,Z1993⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z277,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z277,Z277⟩,⟨Z1201,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1201,Z1201⟩,bk43.1.2.2.2.1.1,(zb 7 5 (by decide))⟩,⟨⟨Z405,(zp true [19,38,62] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1579,(zp false [6,20,29] [] 0 0 (by decide)),Z1579,Z1579⟩,bk109.2.1.2.2.2.2,(zb 38 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [26,47,62] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.1.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z141,Z141⟩,⟨(R u93 (R u87 Z1082 87) 93),(zp false [29,39] [46] 0 1 (by decide)),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2048,(zp false [23,29,53] [] 0 0 (by decide)),Z2048,Z2048⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u87 Z332 87),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u93 Z1292 93),(zp false [5,17,39] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),(zb 14 5 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1610 93),(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(zl 47 1 [46,45,43,39,15] (by decide)),(zb 44 5 (by decide))⟩,⟨⟨Z812,(zp true [31,41,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1869,(zp false [17,23,29] [] 0 0 (by decide)),Z1869,Z1869⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨Z184,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z184,Z184⟩,⟨Z1110,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1110,Z1110⟩,⟨Z2082,(R (R (zp false [27,51,53] [] 0 0 (by decide)) u28 28) u92 92),Z2082,Z2082⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u125 125) 126)⟩,⟨⟨Z360,(zp true [14,19,62] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1371,(zp false [5,23,30] [] 0 0 (by decide)),Z1371,Z1371⟩,bk107.2.1.2.2.2.1,(zb 23 1 (by decide))⟩,⟨⟨Z565,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z565,Z565⟩,⟨Z1654,(zp false [9,29,33] [] 0 0 (by decide)),Z1654,Z1654⟩,bk113.1.2.1.1.2.2,(zb 54 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk45.1.2.1.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56),(zp true [31,47] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
