import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30245 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205117) (lf 3589) (lf 3589)) (node (lf 46488229) (lf 54089806) (lf 46488229) (lf 46488229)) (node (lf 5912387943877872708) (lf 8738943413551162) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197001) (lf 16377276037156) (lf 61197001) (lf 61197001))) (node (node (lf 11279883) (lf 197999) (lf 11279883) (lf 11279883)) (node (lf 25816292524) (lf 7047752515075096) (lf 25816292524) (lf 25816292524)) (node (lf 13040393805) (lf 16247764342798) (lf 13040393805) (lf 13040393805)) (node (lf 61186737) (lf 9020280684969016) (lf 61186737) (lf 61186737))) (node (node (lf 41758355) (lf 58769443) (lf 41758355) (lf 41758355)) (node (lf 25952611993) (lf 15416289706014) (lf 25952611993) (lf 25952611993)) (node (lf 31765017) (lf 15349992946744) (lf 31765017) (lf 31765017)) (lf 34559356601)) (node (node (lf 10280713976038404) (lf 15419385626688) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17071673) (lf 17069305270312) (lf 17071673) (lf 17071673)) (node (lf 118501) (lf 9019861925654536) (lf 118501) (lf 118501)) (lf 67498689))) (node (node (node (lf 99979) (lf 216393) (lf 99979) (lf 99979)) (node (lf 8468059687) (lf 25817546806) (lf 8468059687) (lf 8468059687)) (node (lf 31329718921) (lf 8739906291539008) (lf 31329718921) (lf 31329718921)) (node (lf 65918635) (lf 13078997006374) (lf 65918635) (lf 65918635))) (node (node (lf 10615537167) (lf 215971) (lf 10615537167) (lf 10615537167)) (node (lf 47008405) (lf 13767020679192) (lf 47008405) (lf 47008405)) (node (lf 42563) (lf 15352403632164) (lf 42563) (lf 42563)) (node (lf 8813030826419378) (lf 16795500060732) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29173822089) (lf 14044985595928) (lf 29173822089) (lf 29173822089)) (node (lf 25684698795) (lf 8738252460682270) (lf 25684698795) (lf 25684698795)) (node (lf 63051) (lf 32002333756) (lf 63051) (lf 63051)) (lf 32831035)) (node (node (lf 12530342511750) (lf 17347405463619) (lf 12530342511750) (lf 12530342511750)) (node (lf 34544644785) (lf 17069855797324) (lf 34544644785) (lf 34544644785)) (node (lf 28627557) (lf 8389841758244872) (lf 28627557) (lf 28627557)) (lf 206089))) (node (node (node (lf 51718789) (lf 210263) (lf 51718789) (lf 51718789)) (node (lf 25682075303) (lf 26893914176) (lf 25682075303) (lf 25682075303)) (node (lf 10891859525) (lf 8881882342146124) (lf 10891859525) (lf 10891859525)) (node (lf 66443981) (lf 14316489177130) (lf 66443981) (lf 66443981))) (node (node (lf 6040083) (lf 219519) (lf 6040083) (lf 6040083)) (node (lf 8470154775) (lf 7471614250740760) (lf 8470154775) (lf 8470154775)) (node (lf 8600133718083732) (lf 16247770634278) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34022484709) (lf 9023448223373416) (lf 34022484709) (lf 34022484709))) (node (node (lf 49102491) (lf 27431573544) (lf 49102491) (lf 49102491)) (node (lf 17071671) (lf 8880226900676638) (lf 17071671) (lf 17071671)) (node (lf 8811378329097370) (lf 17623383081064) (lf 8811378329097370) (lf 8811378329097370)) (lf 6849983639568037948)) (node (node (lf 6587435529) (lf 33862776856) (lf 6587435529) (lf 6587435529)) (node (lf 13578310213) (lf 8879266975478830) (lf 13578310213) (lf 13578310213)) (node (lf 62245541) (lf 16374323247118) (lf 62245541) (lf 62245541)) (lf 206113))) (node (node (node (lf 6977933276680327) (lf 197987) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8386960926004390) (lf 33339535436) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14919441935) (lf 15349980363784) (lf 14919441935) (lf 14919441935)) (node (lf 62773969) (lf 16378886649904) (lf 62773969) (lf 62773969))) (node (node (lf 78485) (lf 47744566) (lf 78485) (lf 78485)) (node (lf 8668436843023510) (lf 8740313239693336) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126687) (lf 15349990849584) (lf 126687) (lf 126687)) (lf 65400503)) (node (node (lf 17055257) (lf 14594747181102) (lf 17055257) (lf 17055257)) (node (lf 25954180767) (lf 12806265531432) (lf 25954180767) (lf 25954180767)) (node (lf 129757) (lf 8174200038640648) (lf 129757) (lf 129757)) (lf 33880673)) (node (node (lf 31587130027) (lf 47737896) (lf 31587130027) (lf 31587130027)) (node (lf 27041351) (lf 7895891256059950) (lf 27041351) (lf 27041351)) (node (lf 61198023) (lf 11429460593700) (lf 61198023) (lf 61198023)) (lf 208171)))) (node (node (node (node (lf 4650039322884967428) (lf 220481) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16241464267940) (lf 66148476) (lf 16241464267940) (lf 16241464267940)) (node (lf 31325523653) (lf 7895892866672698) (lf 31325523653) (lf 31325523653)) (node (lf 29153899) (lf 9023988852385828) (lf 29153899) (lf 29153899))) (node (node (lf 104075) (lf 209263) (lf 104075) (lf 104075)) (node (lf 10774259678340642) (lf 8877339877325848) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 28105874121) (lf 15346762271764) (lf 28105874121) (lf 28105874121)) (node (lf 16386971771056) (lf 16380765699132) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 48049799) (lf 65095288) (lf 48049799) (lf 48049799)) (node (lf 65372857) (lf 6556271619103774) (lf 65372857) (lf 65372857)) (node (lf 56994457) (lf 16385214307384) (lf 56994457) (lf 56994457)) (lf 33484559065)) (node (node (lf 15691169481860) (lf 14183106911304) (lf 15691169481860) (lf 15691169481860)) (node (lf 17070649) (lf 15421642156072) (lf 17070649) (lf 17070649)) (node (lf 117411) (lf 15961199507464) (lf 117411) (lf 117411)) (lf 199555))) (node (node (node (lf 18092549) (lf 216397) (lf 18092549) (lf 18092549)) (node (lf 14914706987) (lf 28501911606) (lf 14914706987) (lf 14914706987)) (node (lf 8177644761352328) (lf 8741143242129472) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16805844557) (lf 16240104994854) (lf 16805844557) (lf 16805844557))) (node (node (lf 27829018251) (lf 199555) (lf 27829018251) (lf 27829018251)) (node (lf 64320165) (lf 15416288133144) (lf 64320165) (lf 64320165)) (node (lf 124627) (lf 16797525927972) (lf 124627) (lf 124627)) (node (lf 16808995413) (lf 16798721298492) (lf 16808995413) (lf 16808995413))) (node (node (lf 7612489329617032) (lf 17068642594840) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 13081846043802) (lf 7190414955148318) (lf 13081846043802) (lf 13081846043802)) (node (lf 113355) (lf 34418262076) (lf 113355) (lf 113355)) (lf 66451131)) (node (node (lf 8104935922943110) (lf 39866392) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410429616) (lf 15421662085204) (lf 34410429616) (lf 34410429616)) (node (lf 30726757) (lf 11289068849166) (lf 30726757) (lf 30726757)) (lf 205077))) (node (node (node (lf 10228231) (lf 218455) (lf 10228231) (lf 10228231)) (node (lf 32128197295) (lf 30115151936) (lf 32128197295) (lf 32128197295)) (node (lf 14654151237) (lf 8881883415887956) (lf 14654151237) (lf 14654151237)) (node (lf 122479) (lf 17615036643370) (lf 122479) (lf 122479))) (node (node (lf 7400970914441363) (lf 30115938339) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24878343847) (lf 8879264022688792) (lf 24878343847) (lf 24878343847)) (node (lf 60999) (lf 15348110221354) (lf 60999) (lf 60999)) (lf 65399509)) (node (node (lf 113301) (lf 28505364564) (lf 113301) (lf 113301)) (node (lf 16545335) (lf 7895889108576286) (lf 16545335) (lf 16545335)) (node (lf 32817757) (lf 17624993693812) (lf 32817757) (lf 32817757)) (lf 17626208786652)) (node (node (lf 14103628297) (lf 24469072926) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336935760900) (lf 8738941802938414) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8601235784829092) (lf 8598062579612686) (lf 8601235784829092) (lf 8601235784829092)) (lf 204069))) (node (node (node (lf 9293627404848132) (lf 209251) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8386960790473870) (lf 33340059726) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 11757088458443790) (lf 16385201724424) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 62771889) (lf 8598067143015472) (lf 62771889) (lf 62771889))) (node (node (lf 76421) (lf 50364451) (lf 76421) (lf 76421)) (node (lf 16257413687) (lf 11978407432222) (lf 16257413687) (lf 16257413687)) (node (lf 126615) (lf 15972895346736) (lf 126615) (lf 126615)) (lf 127609)) (node (node (lf 38679886872) (lf 13426115510326) (lf 38679886872) (lf 38679886872)) (node (lf 25683648159) (lf 17066889341992) (lf 25683648159) (lf 25683648159)) (node (lf 115297) (lf 12112897269768) (lf 115297) (lf 115297)) (lf 33866305)) (node (node (lf 31590276779) (lf 53516328) (lf 31590276779) (lf 31590276779)) (node (lf 52792967) (lf 8883527583068206) (lf 52792967) (lf 52792967)) (node (lf 64868007) (lf 12116655366180) (lf 64868007) (lf 64868007)) (lf 203057)))) (node (node (node (node (lf 83589) (lf 202053) (lf 83589) (lf 83589)) (node (lf 6589011471) (lf 26889195566) (lf 6589011471) (lf 6589011471)) (node (lf 31325523593) (lf 7191381591232576) (lf 31325523593) (lf 31325523593)) (node (lf 29152811) (lf 6908253855309862) (lf 29152811) (lf 29152811))) (node (node (lf 88715) (lf 202101) (lf 88715) (lf 88715)) (node (lf 63794867) (lf 14039194292248) (lf 63794867) (lf 63794867)) (node (lf 54894281) (lf 15347303339044) (lf 54894281) (lf 54894281)) (node (lf 124531) (lf 15969252575292) (lf 124531) (lf 124531))) (node (node (lf 7656975893) (lf 66123843) (lf 7656975893) (lf 7656975893)) (node (lf 95803) (lf 7471065300229150) (lf 95803) (lf 95803)) (node (lf 65385161) (lf 28371355708) (lf 65385161) (lf 65385161)) (lf 9024343486091480)) (node (node (lf 5299825684777029154) (lf 14595960645708) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33849917) (lf 17350626701352) (lf 33849917) (lf 33849917)) (node (lf 124651) (lf 17610473240584) (lf 124651) (lf 124651)) (lf 207763))) (node (node (node (lf 70277) (lf 216399) (lf 70277) (lf 70277)) (node (lf 14910508559) (lf 25818595386) (lf 14910508559) (lf 14910508559)) (node (lf 20748875) (lf 8880507415730248) (lf 20748875) (lf 20748875)) (node (lf 25028547102796) (lf 8598065800838182) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 27829026447) (lf 213919) (lf 27829026447) (lf 27829026447)) (node (lf 32797451428) (lf 6767377047903256) (lf 32797451428) (lf 32797451428)) (node (lf 6128983214411523140) (lf 15348377609254) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13096848487663700) (lf 17623895038012) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 8140307) (lf 14044987168798) (lf 8140307) (lf 8140307)) (node (lf 17205014647962) (lf 7050089782607902) (lf 17205014647962) (lf 17205014647962)) (node (lf 128735) (lf 16385215880254) (lf 128735) (lf 128735)) (lf 129661)) (node (node (lf 14103629349) (lf 25004373016) (lf 14103629349) (lf 14103629349)) (node (lf 35395) (lf 17350639286392) (lf 35395) (lf 35395)) (node (lf 30722597) (lf 12251141530638) (lf 30722597) (lf 30722597)) (lf 214297))) (node (node (node (lf 39654023) (lf 218459) (lf 39654023) (lf 39654023)) (node (lf 32123999911) (lf 27701320776) (lf 32123999911) (lf 32123999911)) (node (lf 62233291) (lf 15343537888264) (lf 62233291) (lf 62233291)) (node (lf 62772943) (lf 6697698719199280) (lf 62772943) (lf 62772943))) (node (node (lf 18969802318852) (lf 42810398) (lf 18969802318852) (lf 18969802318852)) (node (lf 33200369319) (lf 7895063669542936) (lf 33200369319) (lf 33200369319)) (node (lf 114393) (lf 15972893773866) (lf 114393) (lf 114393)) (lf 8883537143515348)) (node (node (lf 16530959) (lf 33874073724) (lf 16530959) (lf 16530959)) (node (lf 16543279) (lf 8883525435584542) (lf 16543279) (lf 16543279)) (node (lf 59095765) (lf 6203737748031496) (lf 59095765) (lf 59095765)) (lf 33873471)) (node (node (lf 14107824649) (lf 27421874206) (lf 14107824649) (lf 14107824649)) (node (lf 7473132551373956) (lf 8739491558756398) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577927) (lf 12114507882516) (lf 27577927) (lf 27577927)) (lf 200999))) (node (node (node (lf 27017941637) (lf 207209) (lf 27017941637) (lf 27017941637)) (node (lf 40815057960) (lf 33878505556) (lf 40815057960) (lf 40815057960)) (node (lf 32132404879) (lf 15346760698894) (lf 32132404879) (lf 32132404879)) (node (lf 67492585) (lf 17616110385202) (lf 67492585) (lf 67492585))) (node (node (lf 77335) (lf 52528712) (lf 77335) (lf 77335)) (node (lf 8739115545) (lf 15414394376222) (lf 8739115545) (lf 8739115545)) (node (lf 23374409) (lf 17622162800688) (lf 23374409) (lf 23374409)) (lf 17345860153)) (node (node (lf 22051) (lf 17343528368182) (lf 22051) (lf 22051)) (node (lf 13219822918814) (lf 13769684058152) (lf 13219822918814) (lf 13219822918814)) (node (lf 15491736383696) (lf 8174887233413128) (lf 15491736383696) (lf 15491736383696)) (lf 17345856065)) (node (node (lf 8245948021818506) (lf 65073192) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14112034373) (lf 8738942876680246) (lf 14112034373) (lf 14112034373)) (node (lf 12674634408839240) (lf 8174890991509540) (lf 12674634408839240) (lf 12674634408839240)) (lf 202035)))) (node (node (node (node (lf 83591) (lf 206151) (lf 83591) (lf 83591)) (node (lf 14911036967) (lf 30110433326) (lf 14911036967) (lf 14911036967)) (node (lf 31325522569) (lf 7895343916161088) (lf 31325522569) (lf 31325522569)) (node (lf 62248619) (lf 12254362756134) (lf 62248619) (lf 62248619))) (node (node (lf 105093) (lf 203659) (lf 105093) (lf 105093)) (node (lf 8527424342803602) (lf 17062862802968) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 59089613) (lf 28362962980) (lf 59089613) (lf 59089613)) (node (lf 65923827) (lf 17618526308412) (lf 65923827) (lf 65923827))) (node (node (lf 14955017) (lf 13424765463576) (lf 14955017) (lf 14955017)) (node (lf 8202774059) (lf 6767927609027614) (lf 8202774059) (lf 8202774059)) (node (lf 47691) (lf 31193878588) (lf 47691) (lf 47691)) (lf 9024343482937528)) (node (node (lf 24607805063) (lf 15421668114516) (lf 24607805063) (lf 24607805063)) (node (lf 5769115597764849712) (lf 15417635553334) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 124579) (lf 8387367857063944) (lf 124579) (lf 124579)) (lf 220075))) (node (node (node (lf 76421) (lf 214357) (lf 76421) (lf 76421)) (node (lf 23802500775) (lf 28502960186) (lf 23802500775) (lf 23802500775)) (node (lf 61710027) (lf 8883531072729160) (lf 61710027) (lf 61710027)) (node (lf 62248621) (lf 12667216490538) (lf 62248621) (lf 62248621))) (node (node (lf 14179607584394) (lf 211867) (lf 14179607584394) (lf 14179607584394)) (node (lf 93751) (lf 7471064494922776) (lf 93751) (lf 93751)) (node (lf 32939281045) (lf 15349988228134) (lf 32939281045) (lf 32939281045)) (node (lf 65399539) (lf 8600955240108094) (lf 65399539) (lf 65399539))) (node (node (lf 79499) (lf 24470383656) (lf 79499) (lf 79499)) (node (lf 42445340733) (lf 8738939655454750) (lf 42445340733) (lf 42445340733)) (node (lf 108187) (lf 16797534316612) (lf 108187) (lf 108187)) (lf 17346910781)) (node (node (lf 7661178377) (lf 27688737816) (lf 7661178377) (lf 7661178377)) (node (lf 102083) (lf 7893829671742510) (lf 102083) (lf 102083)) (node (lf 61196997) (lf 13488094214158) (lf 61196997) (lf 61196997)) (lf 210207))) (node (node (node (lf 43851399) (lf 215393) (lf 43851399) (lf 43851399)) (node (lf 25681546895) (lf 33875359816) (lf 25681546895) (lf 25681546895)) (node (lf 62241485) (lf 15348101308424) (lf 62241485) (lf 62241485)) (node (lf 62758575) (lf 13492657616944) (lf 62758575) (lf 62758575))) (node (node (lf 40184467) (lf 88227) (lf 40184467) (lf 40184467)) (node (lf 8668436978558118) (lf 8880500973279256) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 108231) (lf 15348380230704) (lf 108231) (lf 108231)) (lf 61031)) (node (node (lf 15281266963606) (lf 14042169907246) (lf 15281266963606) (lf 15281266963606)) (node (lf 25954186927) (lf 14179586563112) (lf 25954186927) (lf 25954186927)) (node (lf 66435797) (lf 6203875186985992) (lf 66435797) (lf 66435797)) (lf 26268050971710)) (node (node (lf 10492234942923786) (lf 33327476766) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 101959) (lf 8739766436665390) (lf 101959) (lf 101959)) (node (lf 31247911) (lf 13488899520532) (lf 31247911) (lf 31247911)) (lf 199979))) (node (node (node (lf 13764332424324) (lf 203117) (lf 13764332424324) (lf 13764332424324)) (node (lf 25950510765) (lf 10878088920088) (lf 25950510765) (lf 25950510765)) (node (lf 8389164252630158) (lf 29967808526) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 67492529) (lf 15967641958456) (lf 67492529) (lf 67492529))) (node (node (lf 40185491) (lf 54041667) (lf 40185491) (lf 40185491)) (node (lf 10985779033821208) (lf 12804949570590) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 31769177) (lf 16247773780018) (lf 31769177) (lf 31769177)) (lf 6777925770114281528)) (node (node (lf 87715) (lf 15419384053818) (lf 87715) (lf 87715)) (node (lf 8740698673) (lf 15418957791272) (lf 8740698673) (lf 8740698673)) (node (lf 52837) (lf 12662653087752) (lf 52837) (lf 52837)) (lf 67500769)) (node (node (lf 31856089771) (lf 48846906) (lf 31856089771) (lf 31856089771)) (node (lf 14114132549) (lf 8741141899952182) (lf 14114132549) (lf 14114132549)) (node (lf 12674634408300584) (lf 13491047004196) (lf 12674634408300584) (lf 12674634408300584)) (lf 202041))))) (node (node (node (node (node (lf 5637) (lf 208189) (lf 5637) (lf 5637)) (node (lf 31856089765) (lf 55662676) (lf 31856089765) (lf 31856089765)) (node (lf 5911824443228325896) (lf 7895068232945722) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65393353) (lf 16789594470436) (lf 65393353) (lf 65393353))) (node (node (lf 73355) (lf 201071) (lf 73355) (lf 73355)) (node (lf 91699) (lf 7188490004479000) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 16385203297294) (lf 13040393801) (lf 13040393801)) (node (lf 67478193) (lf 13494536666172) (lf 67478193) (lf 67478193))) (node (node (lf 48049811) (lf 58803808) (lf 48049811) (lf 48049811)) (node (lf 33470902967) (lf 17065557159966) (lf 33470902967) (lf 33470902967)) (node (lf 59093717) (lf 15350798256184) (lf 59093717) (lf 59093717)) (lf 33485083321)) (node (node (lf 20079518696452) (lf 17068653080640) (lf 20079518696452) (lf 20079518696452)) (node (lf 17071665) (lf 15420568410152) (lf 17071665) (lf 17071665)) (node (lf 120549) (lf 13074970474504) (lf 120549) (lf 120549)) (lf 34559345345))) (node (node (node (lf 99987) (lf 211277) (lf 99987) (lf 99987)) (node (lf 6319525391) (lf 26891292726) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701663940) (lf 8880643780942912) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 13491315439654) (lf 61707947) (lf 61707947))) (node (node (lf 9505146761122822) (lf 217465) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 64317093) (lf 14041898588184) (lf 64317093) (lf 64317093)) (node (lf 58963) (lf 15972892200996) (lf 58963) (lf 58963)) (node (lf 125557) (lf 17620136927292) (lf 125557) (lf 125557))) (node (node (lf 12664958429320) (lf 14594741413912) (lf 12664958429320) (lf 12664958429320)) (node (lf 25684694683) (lf 8878989950086174) (lf 25684694683) (lf 25684694683)) (node (lf 63003) (lf 32807643196) (lf 63003) (lf 63003)) (lf 63035)) (node (node (lf 15829952974498) (lf 17347424090208) (lf 15829952974498) (lf 15829952974498)) (node (lf 25953923248) (lf 17344733706316) (lf 25953923248) (lf 25953923248)) (node (lf 30724709) (lf 9023160460562440) (lf 30724709) (lf 30724709)) (lf 208137))) (node (node (node (lf 51726981) (lf 213335) (lf 51726981) (lf 51726981)) (node (lf 23802498703) (lf 27430787136) (lf 23802498703) (lf 23802498703)) (node (lf 14651005515) (lf 8883531609600076) (lf 14651005515) (lf 14651005515)) (node (lf 66443949) (lf 15965762910250) (lf 66443949) (lf 66443949))) (node (node (lf 7088659) (lf 221567) (lf 7088659) (lf 7088659)) (node (lf 5588619561984091158) (lf 7893826718952472) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 16385209588774) (lf 45639) (lf 45639)) (node (lf 34022484693) (lf 9023998516062316) (lf 34022484693) (lf 34022484693))) (node (node (lf 49100435) (lf 28505319464) (lf 49100435) (lf 49100435)) (node (lf 17071663) (lf 8739764289181726) (lf 17071663) (lf 17071663)) (node (lf 113245) (lf 16799286225004) (lf 113245) (lf 113245)) (lf 9024618900871388)) (node (node (lf 14105727525) (lf 41439262) (lf 14105727525) (lf 14105727525)) (node (lf 13578312261) (lf 7190829419495470) (lf 13578312261) (lf 13578312261)) (node (lf 64342725) (lf 16786641680398) (lf 64342725) (lf 64342725)) (lf 198949))) (node (node (node (lf 70153) (lf 200035) (lf 70153) (lf 70153)) (node (lf 8385998717799566) (lf 33876408396) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14918915599) (lf 13487292844040) (lf 14918915599) (lf 14918915599)) (node (lf 62773937) (lf 16791205083184) (lf 62773937) (lf 62773937))) (node (node (lf 55915157) (lf 51211318) (lf 55915157) (lf 55915157)) (node (lf 94777) (lf 8741137873420312) (lf 94777) (lf 94777)) (node (lf 114327) (lf 14526162438192) (lf 114327) (lf 114327)) (lf 64874167)) (node (node (lf 25443865) (lf 15416559452206) (lf 25443865) (lf 25443865)) (node (lf 25684700847) (lf 13218583964712) (lf 25684700847) (lf 25684700847)) (node (lf 115423) (lf 8385306272746504) (lf 115423) (lf 115423)) (lf 33880641)) (node (node (lf 25144153739) (lf 48788520) (lf 25144153739) (lf 25144153739)) (node (lf 5876288089845695494) (lf 8740316192483374) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61197991) (lf 8174203796737060) (lf 61197991) (lf 61197991)) (lf 216367)))) (node (node (node (node (lf 69253) (lf 222127) (lf 69253) (lf 69253)) (node (lf 89647) (lf 24473267246) (lf 89647) (lf 89647)) (node (lf 27030030985) (lf 8741142436823098) (lf 27030030985) (lf 27030030985)) (node (lf 32299627) (lf 11704606938150) (lf 32299627) (lf 32299627))) (node (node (lf 44899979) (lf 218023) (lf 44899979) (lf 44899979)) (node (lf 10774259677545490) (lf 12527360036888) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883085) (lf 15348104454164) (lf 30253883085) (lf 30253883085)) (node (lf 17624191836336) (lf 16793084132412) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 6414433838244998) (lf 65073219) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65368729) (lf 6767377853209630) (lf 65368729) (lf 65368729)) (node (lf 59093705) (lf 16797531170872) (lf 59093705) (lf 59093705)) (lf 33484559033)) (node (node (lf 85543) (lf 15420057501768) (lf 85543) (lf 85543)) (node (lf 17331157561) (lf 17070915889192) (lf 17331157561) (lf 17331157561)) (node (lf 120551) (lf 16236078462984) (lf 120551) (lf 120551)) (lf 203659))) (node (node (node (lf 9710085) (lf 210255) (lf 9710085) (lf 9710085)) (node (lf 14910510607) (lf 30112530486) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701663880) (lf 8881880731533376) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16805841485) (lf 16377544472614) (lf 16805841485) (lf 16805841485))) (node (node (lf 23529856647) (lf 201607) (lf 23529856647) (lf 23529856647)) (node (lf 64320149) (lf 17065555587096) (lf 64320149) (lf 64320149)) (node (lf 108179) (lf 17622159654948) (lf 108179) (lf 108179)) (node (lf 16271067733) (lf 17623358165052) (lf 16271067733) (lf 16271067733))) (node (node (lf 14868143221896) (lf 17343520503832) (lf 14868143221896) (lf 14868143221896)) (node (lf 17205419664554) (lf 7471889933956126) (lf 17205419664554) (lf 17205419664554)) (node (lf 128733) (lf 15352410447934) (lf 128733) (lf 128733)) (lf 65922747)) (node (node (lf 6587436581) (lf 45166616) (lf 6587436581) (lf 6587436581)) (node (lf 17618139967664) (lf 17070929539156) (lf 17618139967664) (lf 17618139967664)) (node (lf 28625477) (lf 11426507803662) (lf 28625477) (lf 28625477)) (lf 206101))) (node (node (node (lf 10231303) (lf 210267) (lf 10231303) (lf 10231303)) (node (lf 32124526223) (lf 33336389696) (lf 32124526223) (lf 32124526223)) (node (lf 5984586550283113540) (lf 8883532683341908) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29152847) (lf 9023989657692202) (lf 29152847) (lf 29152847))) (node (node (lf 76309) (lf 42807320) (lf 76309) (lf 76309)) (node (lf 25684176551) (lf 7894513913724952) (lf 25684176551) (lf 25684176551)) (node (lf 36375) (lf 15349183967274) (lf 36375) (lf 36375)) (lf 66448101)) (node (node (lf 57750676) (lf 30109943392) (lf 57750676) (lf 57750676)) (node (lf 16545327) (lf 8740314044999710) (lf 16545327) (lf 16545327)) (node (lf 24422989) (lf 9776435043336) (lf 24422989) (lf 24422989)) (lf 17419646130396)) (node (node (lf 7663276553) (lf 25005945886) (lf 7663276553) (lf 7663276553)) (node (lf 28642218693) (lf 8879679292342318) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 9023985899595790) (lf 118375) (lf 118375)) (lf 207141))) (node (node (node (lf 9293627408781830) (lf 199017) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 90673) (lf 33876932686) (lf 90673) (lf 90673)) (node (lf 11759150042745870) (lf 16797518587912) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 67493585) (lf 8598479459878960) (lf 67493585) (lf 67493585))) (node (node (lf 55913093) (lf 50415168) (lf 55913093) (lf 55913093)) (node (lf 7664849433) (lf 12803044298782) (lf 7664849433) (lf 7664849433)) (node (lf 8670640303869078) (lf 16247773255728) (lf 8670640303869078) (lf 8670640303869078)) (lf 16271600233)) (node (node (lf 38679904286) (lf 14044993460278) (lf 38679904286) (lf 38679904286)) (node (lf 13219823971502) (lf 14593515615272) (lf 13219823971502) (lf 13219823971502)) (node (lf 33866321) (lf 6697143594672136) (lf 33866321) (lf 33866321)) (lf 17346916961)) (node (node (lf 6556273527833738) (lf 54041640) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 60661447) (lf 6768205708162102) (lf 60661447) (lf 60661447)) (node (lf 60657319) (lf 6697147352768548) (lf 60657319) (lf 60657319)) (lf 204081)))) (node (node (node (node (lf 99973) (lf 204101) (lf 99973) (lf 99973)) (node (lf 14911036971) (lf 27426068526) (lf 14911036971) (lf 14911036971)) (node (lf 31327621829) (lf 7261750335934528) (lf 31327621829) (lf 31327621829)) (node (lf 62773995) (lf 7330466323521574) (lf 62773995) (lf 62773995))) (node (node (lf 105099) (lf 205173) (lf 105099) (lf 105099)) (node (lf 49112723) (lf 14176633770008) (lf 49112723) (lf 49112723)) (node (lf 59089615) (lf 15348108648484) (lf 59089615) (lf 59089615)) (node (lf 30729779) (lf 16244131530812) (lf 30729779) (lf 30729779))) (node (node (lf 6564361) (lf 66160252) (lf 6564361) (lf 6564361)) (node (lf 8471737907) (lf 7893277768440862) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 29981968444) (lf 56988313) (lf 56988313)) (lf 9024343486091448)) (node (node (lf 5299825134215644166) (lf 15420594372684) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17068593) (lf 12530343767086) (lf 17068593) (lf 17068593)) (node (lf 120515) (lf 6909211901459464) (lf 120515) (lf 120515)) (lf 208131))) (node (node (node (lf 39129733) (lf 201041) (lf 39129733) (lf 39129733)) (node (lf 14914706959) (lf 26892341306) (lf 14914706959) (lf 14914706959)) (node (lf 28088907) (lf 7895894745720904) (lf 28088907) (lf 28088907)) (node (lf 25030561155148) (lf 9020278269049894) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 11978432910470) (lf 215421) (lf 11978432910470) (lf 11978432910470)) (node (lf 32797451412) (lf 7048852026711064) (lf 32797451412) (lf 32797451412)) (node (lf 6128138514200037396) (lf 15349182918694) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13097123365570644) (lf 17624163474492) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 15482395) (lf 14594742986782) (lf 15482395) (lf 15482395)) (node (lf 16794286651) (lf 7190827272011806) (lf 16794286651) (lf 16794286651)) (node (lf 114331) (lf 16797532743742) (lf 114331) (lf 114331)) (lf 16809519725)) (node (node (lf 7663276583) (lf 25809682456) (lf 7663276583) (lf 7663276583)) (node (lf 36419) (lf 6556823522405422) (lf 36419) (lf 36419)) (node (lf 26511909) (lf 12663458394126) (lf 26511909) (lf 26511909)) (lf 217369))) (node (node (node (lf 43848327) (lf 207763) (lf 43848327) (lf 43848327)) (node (lf 25681548943) (lf 28506630216) (lf 25681548943) (lf 25681548943)) (node (lf 54893253) (lf 15346490689544) (lf 54893253) (lf 54893253)) (node (lf 62772911) (lf 8175442357940272) (lf 62772911) (lf 62772911))) (node (node (lf 18977855382532) (lf 41453086) (lf 18977855382532) (lf 18977855382532)) (node (lf 25683650215) (lf 8880226095370264) (lf 25683650215) (lf 25683650215)) (node (lf 111303) (lf 16247771682858) (lf 111303) (lf 111303)) (lf 62071)) (node (node (lf 10066995192540174) (lf 13217536180270) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 16543263) (lf 12530312829992) (lf 16543263) (lf 16543263)) (node (lf 59095757) (lf 11288263542792) (lf 59095757) (lf 59095757)) (lf 26268052024430)) (node (node (lf 10488934797427722) (lf 27690310686) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8036082504795268) (lf 8880229048160302) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27577895) (lf 6697145205284884) (lf 27577895) (lf 27577895)) (lf 202023))) (node (node (node (lf 20437077124) (lf 209257) (lf 20437077124) (lf 20437077124)) (node (lf 40818991662) (lf 33344778336) (lf 40818991662) (lf 40818991662)) (node (lf 8389164252632262) (lf 15347297571854) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247633) (lf 13081412925496) (lf 62247633) (lf 62247633))) (node (node (lf 8139287) (lf 53560908) (lf 8139287) (lf 8139287)) (node (lf 16257413673) (lf 17063668109342) (lf 16257413673) (lf 16257413673)) (node (lf 31765077) (lf 15349186064434) (lf 31765077) (lf 31765077)) (lf 6777925770117435480)) (node (node (lf 26147) (lf 13426116558906) (lf 26147) (lf 26147)) (node (lf 13150432353438) (lf 14044563013672) (lf 13150432353438) (lf 13150432353438)) (node (lf 17622443342040) (lf 8315624722817032) (lf 17622443342040) (lf 17622443342040)) (lf 67500793)) (node (node (lf 8245948290253962) (lf 66123816) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 9816541705) (lf 7895342573983798) (lf 9816541705) (lf 9816541705)) (node (lf 12674634408839208) (lf 8315628480913444) (lf 12674634408839208) (lf 12674634408839208)) (lf 210231)))) (node (node (node (node (lf 99975) (lf 211273) (lf 99975) (lf 99975)) (node (lf 8468585999) (lf 33331671086) (lf 8468585999) (lf 8468585999)) (node (lf 31329723081) (lf 8739768852584512) (lf 31329723081) (lf 31329723081)) (node (lf 65920747) (lf 12666679619622) (lf 65920747) (lf 65920747))) (node (node (lf 105133) (lf 211321) (lf 105133) (lf 105133)) (node (lf 48588453) (lf 11980314270744) (lf 48588453) (lf 48588453)) (node (lf 59089609) (lf 29973575716) (lf 59089609) (lf 59089609)) (node (lf 64349875) (lf 15970863194172) (lf 64349875) (lf 64349875))) (node (node (lf 5047131659050690568) (lf 13425302336536) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8202769947) (lf 7190140077239326) (lf 8202769947) (lf 8202769947)) (node (lf 63069) (lf 31197024316) (lf 63069) (lf 63069)) (lf 9024343214502072)) (node (node (lf 31052357287) (lf 17345813477460) (lf 31052357287) (lf 31052357287)) (node (lf 25954185905) (lf 15418172424250) (lf 25954185905) (lf 25954185905)) (node (lf 100003) (lf 8598474091169800) (lf 100003) (lf 100003)) (lf 222127))) (node (node (node (lf 84613) (lf 217429) (lf 84613) (lf 84613)) (node (lf 25682075307) (lf 30113579066) (lf 25682075307) (lf 25682075307)) (node (lf 54367883) (lf 8880645391555660) (lf 54367883) (lf 54367883)) (node (lf 66444005) (lf 9019866489057322) (lf 66444005) (lf 66444005))) (node (node (lf 14179607584390) (lf 213375) (lf 14179607584390) (lf 14179607584390)) (node (lf 7664854567) (lf 7893276963134488) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530564) (lf 15350793537574) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34021435093) (lf 9023442586228798) (lf 34021435093) (lf 34021435093))) (node (node (lf 95899) (lf 26220194856) (lf 95899) (lf 95899)) (node (lf 97855) (lf 8879677144858654) (lf 97855) (lf 97855)) (node (lf 128715) (lf 16248993536104) (lf 128715) (lf 128715)) (lf 16807942717)) (node (node (lf 14107824679) (lf 28494047256) (lf 14107824679) (lf 14107824679)) (node (lf 104131) (lf 8878992097569838) (lf 104131) (lf 104131)) (node (lf 61196965) (lf 14312731080718) (lf 61196965) (lf 61196965)) (lf 215327))) (node (node (node (lf 52240007) (lf 217441) (lf 52240007) (lf 52240007)) (node (lf 32128196263) (lf 27702369356) (lf 32128196263) (lf 32128196263)) (node (lf 8318658068976836) (lf 15348369744904) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16455422287022) (lf 14317294483504) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 76435) (lf 100012) (lf 76435) (lf 76435)) (node (lf 8668436978558102) (lf 7895475986406424) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126675) (lf 15349185540144) (lf 126675) (lf 126675)) (lf 60983)) (node (node (lf 15281266963598) (lf 14044991363118) (lf 15281266963598) (lf 15281266963598)) (node (lf 25954186911) (lf 14591904996392) (lf 25954186911) (lf 25954186911)) (node (lf 113365) (lf 6485350165793800) (lf 113365) (lf 113365)) (lf 26267245665342)) (node (node (lf 5372024291182003210) (lf 33864349726) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20746823) (lf 8880503926069294) (lf 20746823) (lf 20746823)) (node (lf 27037223) (lf 15962810120212) (lf 27037223) (lf 27037223)) (lf 203051))) (node (node (node (lf 26883461766) (lf 204141) (lf 26883461766) (lf 26883461766)) (node (lf 46489261) (lf 11840996260888) (lf 46489261) (lf 46489261)) (node (lf 8389164117101710) (lf 15349981936654) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62235313) (lf 16242520913976) (lf 62235313) (lf 62235313))) (node (node (lf 41759383) (lf 54101582) (lf 41759383) (lf 41759383)) (node (lf 50688695) (lf 13767022252062) (lf 50688695) (lf 50688695)) (node (lf 25473561) (lf 16385212734514) (lf 25473561) (lf 25473561)) (lf 33485089513)) (node (node (lf 91811) (lf 13770118172736) (lf 91811) (lf 91811)) (node (lf 17071677) (lf 17068231524392) (lf 17071677) (lf 17071677)) (node (lf 54885) (lf 7331012052807688) (lf 54885) (lf 54885)) (lf 67500737)) (node (node (lf 45438629) (lf 50419776) (lf 45438629) (lf 45438629)) (node (lf 10890807817) (lf 8881879389356086) (lf 10890807817) (lf 10890807817)) (node (lf 65393383) (lf 14315683870756) (lf 65393383) (lf 65393383)) (lf 198973))))) (node (node (node (node (node (lf 5639) (lf 209815) (lf 5639) (lf 5639)) (node (lf 62218925) (lf 58808416) (lf 62218925) (lf 62218925)) (node (lf 5912387943877872648) (lf 7895343110854714) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17073763371208) (lf 17614231336996) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 79499) (lf 203119) (lf 79499) (lf 79499)) (node (lf 15450533427) (lf 7469964983286808) (lf 15450533427) (lf 15450533427)) (node (lf 13040392777) (lf 16797520160782) (lf 13040392777) (lf 13040392777)) (node (lf 17624191848656) (lf 15968447265852) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 41758343) (lf 58769475) (lf 41758343) (lf 41758343)) (node (lf 33468804761) (lf 17340435068958) (lf 33468804761) (lf 33468804761)) (node (lf 56994505) (lf 15972897443896) (lf 56994505) (lf 56994505)) (lf 34559355625)) (node (node (lf 45435525) (lf 17343530989632) (lf 45435525) (lf 45435525)) (node (lf 17331158577) (lf 17069842143272) (lf 17331158577) (lf 17331158577)) (node (lf 124645) (lf 13487288907784) (lf 124645) (lf 124645)) (lf 67486401))) (node (node (node (lf 6836920372497540) (lf 212301) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14910510631) (lf 27428165686) (lf 14910510631) (lf 14910510631)) (node (lf 7614145052117128) (lf 7895893671979072) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8812479994762410) (lf 14315952306214) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23529856651) (lf 219513) (lf 23529856651) (lf 23529856651)) (node (lf 64317077) (lf 14179337542680) (lf 64317077) (lf 64317077)) (node (lf 109267) (lf 16247770109988) (lf 109267) (lf 109267)) (node (lf 16271074901) (lf 16248963387452) (lf 16271074901) (lf 16271074901))) (node (node (lf 14863981684872) (lf 15415080173592) (lf 14863981684872) (lf 14863981684872)) (node (lf 33738815147) (lf 6768202486936606) (lf 33738815147) (lf 33738815147)) (node (lf 12182188888462362) (lf 34393335356) (lf 12182188888462362) (lf 12182188888462362)) (lf 66451187)) (node (node (lf 15828877395078) (lf 17350645315704) (lf 15828877395078) (lf 15828877395078)) (node (lf 17618139967664) (lf 17070124232782) (lf 17618139967664) (lf 17618139967664)) (node (lf 27576901) (lf 9023985094289416) (lf 27576901) (lf 27576901)) (lf 206095))) (node (node (node (lf 69127) (lf 214359) (lf 69127) (lf 69127)) (node (lf 32124526247) (lf 27699223616) (lf 32124526247) (lf 32124526247)) (node (lf 14649955909) (lf 8741145121177678) (lf 14649955909) (lf 14649955909)) (node (lf 62233261) (lf 16240641865770) (lf 62233261) (lf 62233261))) (node (node (lf 13380115) (lf 83523) (lf 13380115) (lf 13380115)) (node (lf 5588619561984085014) (lf 8738251655375896) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 61017) (lf 16797526452262) (lf 61017) (lf 61017)) (node (lf 66450165) (lf 9023998784497774) (lf 66450165) (lf 66450165))) (node (node (lf 49100427) (lf 30107549736) (lf 49100427) (lf 49100427)) (node (lf 17071647) (lf 8880501778585630) (lf 17071647) (lf 17071647)) (node (lf 25475669) (lf 17623919951980) (lf 25475669) (lf 25475669)) (lf 17626208790764)) (node (node (lf 7661177353) (lf 45169694) (lf 7661177353) (lf 7661177353)) (node (lf 5840188786643076100) (lf 7261198164197422) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 17611278546958) (lf 64342693) (lf 64342693)) (lf 199973))) (node (node (node (lf 9808654857) (lf 202083) (lf 9808654857) (lf 9808654857)) (node (lf 8386960926004366) (lf 28508203086) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 14918913551) (lf 15972884860936) (lf 14918913551) (lf 14918913551)) (node (lf 67493609) (lf 17615841949744) (lf 67493609) (lf 67493609))) (node (node (lf 40184453) (lf 48793146) (lf 40184453) (lf 40184453)) (node (lf 8739122729) (lf 8881875362824216) (lf 8739122729) (lf 8739122729)) (node (lf 126663) (lf 15350796159024) (lf 126663) (lf 126663)) (lf 64868023)) (node (node (lf 25461279) (lf 15419380908078) (lf 25461279) (lf 25461279)) (node (lf 25684700831) (lf 14592978742312) (lf 25684700831) (lf 25684700831)) (node (lf 114383) (lf 11700580406280) (lf 114383) (lf 114383)) (lf 33878625)) (node (node (lf 31590275755) (lf 50364456) (lf 31590275755) (lf 31590275755)) (node (lf 54366919) (lf 8741140826210350) (lf 54366919) (lf 54366919)) (node (lf 62770887) (lf 8385310030842916) (lf 62770887) (lf 62770887)) (lf 198961)))) (node (node (node (node (lf 71301) (lf 198981) (lf 71301) (lf 71301)) (node (lf 6589011495) (lf 25010140206) (lf 6589011495) (lf 6589011495)) (node (lf 31327621831) (lf 8881879926227002) (lf 31327621831) (lf 31327621831)) (node (lf 28628555) (lf 6486041387098150) (lf 28628555) (lf 28628555))) (node (node (lf 53288587) (lf 210291) (lf 53288587) (lf 53288587)) (node (lf 49114803) (lf 12802238992408) (lf 49114803) (lf 49114803)) (node (lf 54894285) (lf 15349983509524) (lf 54894285) (lf 54894285)) (node (lf 17624190787760) (lf 17617720998972) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 78361) (lf 65111672) (lf 78361) (lf 78361)) (node (lf 33470902937) (lf 7048852832017438) (lf 33470902937) (lf 33470902937)) (node (lf 65389273) (lf 17622164897848) (lf 65389273) (lf 65389273)) (lf 33484550841)) (node (node (lf 7394316839) (lf 17344202864712) (lf 7394316839) (lf 7394316839)) (node (lf 17070641) (lf 17072526508072) (lf 17070641) (lf 17070641)) (node (lf 124647) (lf 16373517940744) (lf 124647) (lf 124647)) (lf 205711))) (node (node (node (lf 18098693) (lf 213327) (lf 18098693) (lf 18098693)) (node (lf 8468057615) (lf 33333768246) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701662856) (lf 8883529998987328) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12815647313021004) (lf 16789862905894) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27824823943) (lf 211325) (lf 27824823943) (lf 27824823943)) (node (lf 64309909) (lf 17340433496088) (lf 64309909) (lf 64309909)) (node (lf 109141) (lf 15347303863334) (lf 109141) (lf 109141)) (node (lf 16807938645) (lf 16386939738172) (lf 16807938645) (lf 16807938645))) (node (node (lf 14868143220872) (lf 26217626654) (lf 14868143220872) (lf 14868143220872)) (node (lf 17205419664538) (lf 7894102402167838) (lf 17205419664538) (lf 17205419664538)) (node (lf 113307) (lf 15972899016766) (lf 113307) (lf 113307)) (lf 65918651)) (node (node (lf 7661178405) (lf 23393754136) (lf 7661178405) (lf 7661178405)) (node (lf 34410426544) (lf 17072540151904) (lf 34410426544) (lf 34410426544)) (node (lf 28625445) (lf 11701385712654) (lf 28625445) (lf 28625445)) (lf 211225))) (node (node (node (lf 18632199) (lf 212315) (lf 18632199) (lf 18632199)) (node (lf 25681548967) (lf 33873262656) (lf 25681548967) (lf 25681548967)) (node (lf 11687544482993220) (lf 8883534293954656) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29138479) (lf 12255704933424) (lf 29138479) (lf 29138479))) (node (node (lf 11415071251) (lf 39880216) (lf 11415071251) (lf 11415071251)) (node (lf 33201943223) (lf 8879676339552280) (lf 33201943223) (lf 33201943223)) (node (lf 12041175985327126) (lf 29975148586) (lf 12041175985327126) (lf 12041175985327126)) (lf 66448085)) (node (node (lf 81439) (lf 30115977312) (lf 81439) (lf 81439)) (node (lf 16545311) (lf 8741138678726686) (lf 16545311) (lf 16545311)) (node (lf 32815701) (lf 10188751906824) (lf 32815701) (lf 32815701)) (lf 17626207213788)) (node (node (lf 14107828777) (lf 25811255326) (lf 14107828777) (lf 14107828777)) (node (lf 28641168005) (lf 7472854154121262) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 11289874155540) (lf 29151847) (lf 29151847)) (lf 208165))) (node (node (node (lf 9293627408781828) (lf 201065) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 8737021481) (lf 30120394836) (lf 8737021481) (lf 8737021481)) (node (lf 32132931275) (lf 17622152314888) (lf 32132931275) (lf 32132931275)) (node (lf 67493553) (lf 9023990462998576) (lf 67493553) (lf 67493553))) (node (node (lf 109205) (lf 50366016) (lf 109205) (lf 109205)) (node (lf 16255315497) (lf 13765120643102) (lf 16255315497) (lf 16255315497)) (node (lf 111193) (lf 16385212210224) (lf 111193) (lf 111193)) (lf 17345866345)) (node (node (lf 18979) (lf 14594749278262) (lf 18979) (lf 18979)) (node (lf 13219823971486) (lf 15418152481832) (lf 13219823971486) (lf 13219823971486)) (node (lf 12393708111573072) (lf 6908249828777992) (lf 12393708111573072) (lf 12393708111573072)) (lf 17346916929)) (node (node (lf 8245948290520738) (lf 55617576) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54365831) (lf 7894105623393334) (lf 54365831) (lf 54365831)) (node (lf 119401) (lf 6908253586874404) (lf 119401) (lf 119401)) (lf 197939)))) (node (node (node (node (lf 71303) (lf 206149) (lf 71303) (lf 71303)) (node (lf 8468586023) (lf 27694505006) (lf 8468586023) (lf 8468586023)) (node (lf 28104297097) (lf 7895069038252096) (lf 28104297097) (lf 28104297097)) (node (lf 65919723) (lf 8174891259944998) (lf 65919723) (lf 65919723))) (node (node (lf 53828235) (lf 207221) (lf 53828235) (lf 53828235)) (node (lf 63796915) (lf 14588952203288) (lf 63796915) (lf 63796915)) (node (lf 30253882057) (lf 15348377084964) (lf 30253882057) (lf 30253882057)) (node (lf 6669628066400871474) (lf 16381571008572) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 14955029) (lf 26217623576) (lf 14955029) (lf 14955029)) (node (lf 8471737899) (lf 8878440194268190) (lf 8471737899) (lf 8471737899)) (node (lf 65385113) (lf 28374507580) (lf 65385113) (lf 65385113)) (lf 9024343486083256)) (node (node (lf 5299825683971458054) (lf 17069861826636) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331155505) (lf 12805221676078) (lf 17331155505) (lf 17331155505)) (node (lf 120483) (lf 7331836686534664) (lf 120483) (lf 120483)) (lf 209815))) (node (node (node (lf 43324037) (lf 211285) (lf 43324037) (lf 43324037)) (node (lf 5444222897855681550) (lf 27429214266) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 20223499) (lf 8741144315871304) (lf 20223499) (lf 20223499)) (node (lf 66444011) (lf 8389845784776742) (lf 66444011) (lf 66444011))) (node (node (lf 14177456166022) (lf 219517) (lf 14177456166022) (lf 14177456166022)) (node (lf 32795871380) (lf 7189589516114968) (lf 32795871380) (lf 32795871380)) (node (lf 6128983214411523092) (lf 28363487270) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34022484723) (lf 17624968783932) (lf 34022484723) (lf 34022484723))) (node (node (lf 81563) (lf 17339227109406) (lf 81563) (lf 81563)) (node (lf 42429610554) (lf 7472302250819614) (lf 42429610554) (lf 42429610554)) (node (lf 108235) (lf 17620555857982) (lf 108235) (lf 108235)) (lf 17346914925)) (node (node (lf 6587436553) (lf 26883428376) (lf 6587436553) (lf 6587436553)) (node (lf 38467) (lf 6767929756511278) (lf 38467) (lf 38467)) (node (lf 62247653) (lf 9019862730960910) (lf 62247653) (lf 62247653)) (lf 218393))) (node (node (node (lf 52236935) (lf 211297) (lf 52236935) (lf 52236935)) (node (lf 32128196267) (lf 30117249096) (lf 32128196267) (lf 32128196267)) (node (lf 62235341) (lf 15346759126024) (lf 62235341) (lf 62235341)) (node (lf 62770895) (lf 9019867294363696) (lf 62770895) (lf 62770895))) (node (node (lf 18977856170500) (lf 51199006) (lf 18977856170500) (lf 18977856170500)) (node (lf 33201942195) (lf 7895338547451928) (lf 33201942195) (lf 33201942195)) (node (lf 126681) (lf 16385210637354) (lf 126681) (lf 126681)) (lf 31780407)) (node (node (lf 25677344399) (lf 13426113413166) (lf 25677344399) (lf 25677344399)) (node (lf 16539167) (lf 12805191785512) (lf 16539167) (lf 16539167)) (node (lf 66437853) (lf 8174062599686152) (lf 66437853) (lf 66437853)) (lf 26268052024382)) (node (node (lf 10492234943714850) (lf 28495620126) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8036632260609156) (lf 7473129032030254) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150791) (lf 9019863536267284) (lf 29150791) (lf 29150791)) (lf 208167))) (node (node (node (lf 13764332424324) (lf 199021) (lf 13764332424324) (lf 13764332424324)) (node (lf 20899323730984) (lf 33881651296) (lf 20899323730984) (lf 20899323730984)) (node (lf 7825252091006094) (lf 15348102881294) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62247601) (lf 13493731358776) (lf 62247601) (lf 62247601))) (node (node (lf 14430743) (lf 53516355) (lf 14430743) (lf 14430743)) (node (lf 16257413657) (lf 11980315843614) (lf 16257413657) (lf 16257413657)) (node (lf 23374361) (lf 15349991373874) (lf 23374361) (lf 23374361)) (lf 6777925770117427256)) (node (node (lf 84643) (lf 13770116599866) (lf 84643) (lf 84643)) (node (lf 98881) (lf 14182002491432) (lf 98881) (lf 98881)) (node (lf 17622443342032) (lf 8385993467518984) (lf 17622443342032) (lf 17622443342032)) (lf 34560406241)) (node (node (lf 23801976485) (lf 45701166) (lf 23801976485) (lf 23801976485)) (node (lf 14114132551) (lf 8880504999811126) (lf 14114132551) (lf 14114132551)) (node (lf 12673603213496360) (lf 12666411184164) (lf 12673603213496360) (lf 12673603213496360)) (lf 214327)))) (node (node (node (node (lf 75403) (lf 213321) (lf 75403) (lf 75403)) (node (lf 14914708015) (lf 33868544046) (lf 14914708015) (lf 14914708015)) (node (lf 29180138121) (lf 8880506341988416) (lf 29180138121) (lf 29180138121)) (node (lf 62772939) (lf 8175441015762982) (lf 62772939) (lf 62772939))) (node (node (lf 27425576068) (lf 213369) (lf 27425576068) (lf 27425576068)) (node (lf 48588437) (lf 12530070088728) (lf 48588437) (lf 48588437)) (node (lf 15421268400328) (lf 15349987703844) (lf 15421268400328) (lf 15421268400328)) (node (lf 64874163) (lf 16245742149692) (lf 64874163) (lf 64874163))) (node (node (lf 24870465161) (lf 13426107645976) (lf 24870465161) (lf 24870465161)) (node (lf 8471209515) (lf 7471615056047134) (lf 8471209515) (lf 8471209515)) (node (lf 42571) (lf 31730751548) (lf 42571) (lf 42571)) (lf 128635)) (node (node (lf 31050256007) (lf 17072546181216) (lf 31050256007) (lf 31050256007)) (node (lf 34544647865) (lf 14595417745480) (lf 34544647865) (lf 34544647865)) (node (lf 8530729332999330) (lf 9020686559381512) (lf 8530729332999330) (lf 8530729332999330)) (lf 198921))) (node (node (node (lf 100997) (lf 218453) (lf 100997) (lf 100997)) (node (lf 23802500751) (lf 33334816826) (lf 23802500751) (lf 23802500751)) (node (lf 8247326714725514) (lf 8740320219015244) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62245581) (lf 13079533877290) (lf 62245581) (lf 62245581))) (node (node (lf 7259959083209862) (lf 215423) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8470687271) (lf 8737701899557912) (lf 8470687271) (lf 8470687271)) (node (lf 7755433910044820) (lf 15352404156454) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66448115) (lf 9023993147353156) (lf 66448115) (lf 66448115))) (node (node (lf 41760403) (lf 26222821416) (lf 41760403) (lf 41760403)) (node (lf 8740697655) (lf 7895064474849310) (lf 8740697655) (lf 8740697655)) (node (lf 104091) (lf 16386432490600) (lf 104091) (lf 104091)) (lf 6849983639570143324)) (node (node (lf 14103629321) (lf 30104666136) (lf 14103629321) (lf 14103629321)) (node (lf 100933) (lf 6768204634420270) (lf 100933) (lf 100933)) (node (lf 64346853) (lf 15962004813838) (lf 64346853) (lf 64346853)) (lf 218399))) (node (node (node (lf 43855495) (lf 218465) (lf 43855495) (lf 43855495)) (node (lf 32123997839) (lf 28507678796) (lf 32123997839) (lf 32123997839)) (node (lf 106063) (lf 15349175054344) (lf 106063) (lf 106063)) (node (lf 62773993) (lf 15966568216624) (lf 62773993) (lf 62773993))) (node (node (lf 55913107) (lf 45647406) (lf 55913107) (lf 55913107)) (node (lf 8668024526163094) (lf 8880638412233752) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108183) (lf 28366108720) (lf 108183) (lf 108183)) (lf 65400563)) (node (node (lf 15281266961550) (lf 14179608861742) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954184879) (lf 15416541862952) (lf 25954184879) (lf 25954184879)) (node (lf 66435789) (lf 11425702497288) (lf 66435789) (lf 66435789)) (lf 131713)) (node (node (lf 25144679083) (lf 88104) (lf 25144679083) (lf 25144679083)) (node (lf 27038279) (lf 7473266470984750) (lf 27038279) (lf 27038279)) (node (lf 62771943) (lf 17612083853332) (lf 62771943) (lf 62771943)) (lf 204075))) (node (node (node (lf 26883461764) (lf 207213) (lf 26883461764) (lf 26883461764)) (node (lf 50684591) (lf 6132958833949720) (lf 50684591) (lf 50684591)) (node (lf 107089) (lf 15352397864974) (lf 107089) (lf 107089)) (node (lf 67490513) (lf 16379960391736) (lf 67490513) (lf 67490513))) (node (node (lf 40185479) (lf 55658068) (lf 40185479) (lf 40185479)) (node (lf 48590489) (lf 14179339115550) (lf 48590489) (lf 48590489)) (node (lf 31765065) (lf 17622163324978) (lf 31765065) (lf 31765065)) (lf 33485089465)) (node (node (lf 84517) (lf 14044996081728) (lf 84517) (lf 84517)) (node (lf 17331158589) (lf 17343110479912) (lf 17331158589) (lf 17331158589)) (node (lf 54887) (lf 8175436989231112) (lf 54887) (lf 54887)) (lf 34560393921)) (node (node (lf 31855040165) (lf 52516936) (lf 31855040165) (lf 31855040165)) (node (lf 14112033289) (lf 8883528656810038) (lf 14112033289) (lf 14112033289)) (node (lf 61198025) (lf 15964957603876) (lf 61198025) (lf 61198025)) (lf 199997))))) (node (node (node (node (node (lf 9739) (lf 211265) (lf 9739) (lf 9739)) (node (lf 62216869) (lf 65099896) (lf 62216869) (lf 62216869)) (node (lf 5912387943877871624) (lf 8880642975636538) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120427) (lf 8389845516341284) (lf 120427) (lf 120427))) (node (node (lf 87691) (lf 205711) (lf 87691) (lf 87691)) (node (lf 10770410849977362) (lf 7892177451498520) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 11828556983736392) (lf 17622153887758) (lf 11828556983736392) (lf 11828556983736392)) (node (lf 17624191848624) (lf 16243326221372) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 48053911) (lf 58820192) (lf 48053911) (lf 48053911)) (node (lf 50688665) (lf 6415534129699870) (lf 50688665) (lf 50688665)) (node (lf 65385173) (lf 16247775352888) (lf 65385173) (lf 65385173)) (lf 34559355577)) (node (node (lf 60119717) (lf 14045667956808) (lf 60119717) (lf 60119717)) (node (lf 33849919) (lf 17344721098792) (lf 33849919) (lf 33849919)) (node (lf 117443) (lf 14311925774344) (lf 117443) (lf 117443)) (lf 17694793515200))) (node (node (node (lf 9703941) (lf 215373) (lf 9703941) (lf 9703941)) (node (lf 8468059663) (lf 27696602166) (lf 8468059663) (lf 8468059663)) (node (lf 8177095005538440) (lf 8881056097806400) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121453) (lf 15965226039334) (lf 121453) (lf 121453))) (node (node (lf 27824823947) (lf 221561) (lf 27824823947) (lf 27824823947)) (node (lf 48581269) (lf 14591654406168) (lf 48581269) (lf 48581269)) (node (lf 108227) (lf 16385209064484) (lf 108227) (lf 108227)) (node (lf 16807945813) (lf 16386402865212) (lf 16807945813) (lf 16807945813))) (node (node (lf 14868143221908) (lf 15419375140888) (lf 14868143221908) (lf 14868143221908)) (node (lf 33737762475) (lf 7049677465744414) (lf 33737762475) (lf 33737762475)) (node (lf 114397) (lf 34415116348) (lf 114397) (lf 114397)) (lf 66451179)) (node (node (lf 15829951136902) (lf 21246262296) (lf 15829951136902) (lf 15829951136902)) (node (lf 34410429624) (lf 17345002141774) (lf 34410429624) (lf 34410429624)) (node (lf 27576869) (lf 10189557213198) (lf 27576869) (lf 27576869)) (lf 202005))) (node (node (node (lf 3936775) (lf 217431) (lf 3936775) (lf 3936775)) (node (lf 25682075279) (lf 28504533056) (lf 25682075279) (lf 25682075279)) (node (lf 14651005509) (lf 8741145926484052) (lf 14651005509) (lf 14651005509)) (node (lf 8882779749193900) (lf 16378081343530) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 39660179) (lf 26212320792) (lf 39660179) (lf 39660179)) (node (lf 25684176563) (lf 7894101596861464) (lf 25684176563) (lf 25684176563)) (node (lf 42567) (lf 17622160179238) (lf 42567) (lf 42567)) (lf 65399525)) (node (node (lf 79509) (lf 33874049064) (lf 79509) (lf 79509)) (node (lf 8471211551) (lf 8880639217540126) (lf 8471211551) (lf 8471211551)) (node (lf 25475661) (lf 17624188387438) (lf 25475661) (lf 25475661)) (lf 17626208790748)) (node (node (lf 14107824677) (lf 23395327006) (lf 14107824677) (lf 14107824677)) (node (lf 5840189336398889988) (lf 7894516866514990) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 8386956345506830) (lf 60132005) (lf 60132005)) (lf 202021))) (node (node (node (lf 9291426234108932) (lf 207203) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8386960926002318) (lf 30118821966) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11759150178276422) (lf 16247762769928) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 62771921) (lf 6909217270168624) (lf 62771921) (lf 62771921))) (node (node (lf 55915157) (lf 51213370) (lf 55915157) (lf 55915157)) (node (lf 8739122713) (lf 8883524630278168) (lf 8739122713) (lf 8739122713)) (node (lf 102039) (lf 15352406777904) (lf 102039) (lf 102039)) (lf 17075645566134)) (node (node (lf 25461273) (lf 17343526271022) (lf 25461273) (lf 25461273)) (node (lf 25684696735) (lf 15417615608872) (lf 25684696735) (lf 25684696735)) (node (lf 114335) (lf 6486037360566280) (lf 114335) (lf 114335)) (lf 33878593)) (node (node (lf 25144678027) (lf 52465704) (lf 25144678027) (lf 25144678027)) (node (lf 60658375) (lf 8881878315614254) (lf 60658375) (lf 60658375)) (node (lf 62770855) (lf 11704338502692) (lf 62770855) (lf 62770855)) (lf 201009)))) (node (node (node (node (lf 75397) (lf 200005) (lf 75397) (lf 75397)) (node (lf 8468586027) (lf 25815449646) (lf 8468586027) (lf 8468586027)) (node (lf 28104298121) (lf 8883529193680954) (lf 28104298121) (lf 28104298121)) (node (lf 28628523) (lf 12116923801638) (lf 28628523) (lf 28628523))) (node (node (lf 53302923) (lf 199029) (lf 53302923) (lf 53302923)) (node (lf 48064147) (lf 13214557425688) (lf 48064147) (lf 48064147)) (node (lf 30253883081) (lf 15346766466084) (lf 30253883081) (lf 30253883081)) (node (lf 17623922352304) (lf 14319978842172) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 3361483273) (lf 66143868) (lf 3361483273) (lf 3361483273)) (node (lf 17068248624280) (lf 7189590321421342) (lf 17068248624280) (lf 17068248624280)) (node (lf 59093657) (lf 29980392508) (lf 59093657) (lf 59093657)) (lf 33481405113)) (node (node (lf 5298136284355380230) (lf 14183643782220) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17331157553) (lf 17347405463592) (lf 17331157553) (lf 17331157553)) (node (lf 118467) (lf 16785836374024) (lf 118467) (lf 118467)) (lf 206083))) (node (node (node (lf 18106885) (lf 215375) (lf 18106885) (lf 18106885)) (node (lf 14914706983) (lf 33870641206) (lf 14914706983) (lf 14914706983)) (node (lf 104011) (lf 7895344989902920) (lf 104011) (lf 104011)) (node (lf 25030561158244) (lf 17614499772454) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 27829018247) (lf 212349) (lf 27829018247) (lf 27829018247)) (node (lf 24742807700) (lf 6556270813797400) (lf 24742807700) (lf 24742807700)) (node (lf 15725791765) (lf 15348109172774) (lf 15725791765) (lf 15725791765)) (node (lf 13097123769017444) (lf 16799258171452) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 79387) (lf 13426109218846) (lf 79387) (lf 79387)) (node (lf 17205419660442) (lf 8879264827995166) (lf 17205419660442) (lf 17205419660442)) (node (lf 114379) (lf 16247776925758) (lf 114379) (lf 114379)) (lf 17351060346042)) (node (node (lf 5513169417) (lf 24467500056) (lf 5513169417) (lf 5513169417)) (node (lf 99907) (lf 17347418060896) (lf 99907) (lf 99907)) (node (lf 30722629) (lf 12113702576142) (lf 30722629) (lf 30722629)) (lf 213273))) (node (node (node (lf 37556871) (lf 215387) (lf 37556871) (lf 37556871)) (node (lf 23533014671) (lf 27432884296) (lf 23533014671) (lf 23533014671)) (node (lf 11688645606021700) (lf 29974111782) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12885122300288046) (lf 12668021796912) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 11415071237) (lf 51195928) (lf 11415071237) (lf 11415071237)) (node (lf 24878337687) (lf 7472851201331224) (lf 24878337687) (lf 24878337687)) (node (lf 111315) (lf 15349989276714) (lf 111315) (lf 111315)) (lf 64342741)) (node (node (lf 8138255) (lf 33337202808) (lf 8138255) (lf 8138255)) (node (lf 8470158879) (lf 8881876168130590) (lf 8470158879) (lf 8470158879)) (node (lf 32815693) (lf 5851894024521736) (lf 32815693) (lf 32815693)) (lf 33877615)) (node (node (lf 14105727497) (lf 26885001246) (lf 14105727497) (lf 14105727497)) (node (lf 8036632798268098) (lf 7895066622332974) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 31248999) (lf 11427313110036) (lf 31248999) (lf 31248999)) (lf 197927))) (node (node (node (lf 27017941639) (lf 202089) (lf 27017941639) (lf 27017941639)) (node (lf 20899323730984) (lf 33341632596) (lf 20899323730984) (lf 20899323730984)) (node (lf 32132931215) (lf 15346492262414) (lf 32132931215) (lf 32132931215)) (node (lf 62759601) (lf 15966836652082) (lf 62759601) (lf 62759601))) (node (node (lf 55913093) (lf 51216448) (lf 55913093) (lf 55913093)) (node (lf 16255315481) (lf 14589757509662) (lf 16255315481) (lf 16255315481)) (node (lf 25473621) (lf 16797529073712) (lf 25473621) (lf 25473621)) (lf 16271069753)) (node (node (lf 20003) (lf 15419383005238) (lf 20003) (lf 20003)) (node (lf 13219823967390) (lf 17067426214952) (lf 13219823967390) (lf 13219823967390)) (node (lf 9022690991124688) (lf 7330462296989704) (lf 9022690991124688) (lf 9022690991124688)) (lf 17346904641)) (node (node (lf 8245123388097674) (lf 58769448) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 102985) (lf 8879268049220662) (lf 102985) (lf 102985)) (node (lf 16267907625) (lf 7330466055086116) (lf 16267907625) (lf 16267907625)) (lf 199987)))) (node (node (node (node (lf 75399) (lf 209221) (lf 75399) (lf 75399)) (node (lf 6589009423) (lf 28499814446) (lf 6589009423) (lf 6589009423)) (node (lf 31329718981) (lf 8880231464079424) (lf 31329718981) (lf 31329718981)) (node (lf 62248651) (lf 8315628749348902) (lf 62248651) (lf 62248651))) (node (node (lf 88709) (lf 209269) (lf 88709) (lf 88709)) (node (lf 32664022707) (lf 15413589069848) (lf 32664022707) (lf 32664022707)) (node (lf 54893257) (lf 15349182394404) (lf 54893257) (lf 54893257)) (node (lf 64875251) (lf 16793889441852) (lf 64875251) (lf 64875251))) (node (node (lf 7656974857) (lf 13423691717656) (lf 7656974857) (lf 7656974857)) (node (lf 8471737883) (lf 6556821374921758) (lf 8471737883) (lf 8471737883)) (node (lf 47699) (lf 29985120316) (lf 47699) (lf 47699)) (lf 8777846451450040)) (node (node (lf 5299825684776764422) (lf 17344739735628) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33849905) (lf 17340707174446) (lf 33849905) (lf 33849905)) (node (lf 124611) (lf 8176261622958088) (lf 124611) (lf 124611)) (lf 218023))) (node (node (node (lf 51712645) (lf 212309) (lf 51712645) (lf 51712645)) (node (lf 5444222897855679502) (lf 27697650746) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54368971) (lf 8881881805275208) (lf 54368971) (lf 54368971)) (node (lf 62248653) (lf 12117460672554) (lf 62248653) (lf 62248653))) (node (node (lf 14179603649670) (lf 210303) (lf 14179603649670) (lf 14179603649670)) (node (lf 32797444244) (lf 7259958260816920) (lf 32797444244) (lf 32797444244)) (node (lf 6128982939130169364) (lf 29974100006) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33484564181) (lf 9020693807138878) (lf 33484564181) (lf 33484564181))) (node (node (lf 79507) (lf 17343522076702) (lf 79507) (lf 79507)) (node (lf 21732014455354) (lf 7894514719031326) (lf 21732014455354) (lf 21732014455354)) (node (lf 128723) (lf 17622166470718) (lf 128723) (lf 128723)) (lf 17346914877)) (node (node (lf 14105727527) (lf 27420301336) (lf 14105727527) (lf 14105727527)) (node (lf 101059) (lf 7471617203530798) (lf 101059) (lf 101059)) (node (lf 64344805) (lf 13075775780878) (lf 64344805) (lf 64344805)) (lf 220441))) (node (node (node (lf 39657095) (lf 213345) (lf 39657095) (lf 39657095)) (node (lf 32123999887) (lf 33338486856) (lf 32123999887) (lf 32123999887)) (node (lf 62233285) (lf 15347295998984) (lf 62233285) (lf 62233285)) (node (lf 62770863) (lf 13080339183664) (lf 62770863) (lf 62770863))) (node (node (lf 40184467) (lf 99880) (lf 40184467) (lf 40184467)) (node (lf 6697699689188502) (lf 8739763483875352) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111255) (lf 17622161227818) (lf 111255) (lf 111255)) (lf 61043)) (node (node (lf 15277104901262) (lf 13767291998254) (lf 15277104901262) (lf 15277104901262)) (node (lf 25954186935) (lf 13217510218792) (lf 25954186935) (lf 25954186935)) (node (lf 115421) (lf 8385168833792008) (lf 115421) (lf 115421)) (lf 26268052020286)) (node (node (lf 10492233332311050) (lf 30106239006) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8036632797480068) (lf 7895341500241966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 13076581087252) (lf 29150759) (lf 29150759)) (lf 197931))) (node (node (node (lf 26879528068) (lf 200045) (lf 26879528068) (lf 26879528068)) (node (lf 40818991656) (lf 33887942776) (lf 40818991656) (lf 40818991656)) (node (lf 8389164252632206) (lf 15349176627214) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67492561) (lf 14318368225336) (lf 67492561) (lf 67492561))) (node (node (lf 14433815) (lf 53577292) (lf 14433815) (lf 14433815)) (node (lf 16255308313) (lf 12530071661598) (lf 16255308313) (lf 16255308313)) (node (lf 25473609) (lf 15972895871026) (lf 25473609) (lf 25473609)) (lf 6777679273082794040)) (node (node (lf 85667) (lf 15418170064954) (lf 85667) (lf 85667)) (node (lf 8740698681) (lf 14594320924712) (lf 8740698681) (lf 8740698681)) (node (lf 17622443339984) (lf 12250336224264) (lf 17622443339984) (lf 17622443339984)) (lf 34560406209)) (node (node (lf 46488235) (lf 47798326) (lf 46488235) (lf 46488235)) (node (lf 14112034313) (lf 7895892329801782) (lf 14112034313) (lf 14112034313)) (node (lf 12674634408824872) (lf 13078728570916) (lf 12674634408824872) (lf 12674634408824872)) (lf 220471)))) (node (node (node (node (lf 83595) (lf 214345) (lf 83595) (lf 83595)) (node (lf 14911036943) (lf 25012237366) (lf 14911036943) (lf 14911036943)) (node (lf 31327621769) (lf 7895481355115584) (lf 31327621769) (lf 31327621769)) (node (lf 62772907) (lf 9019865952186406) (lf 62772907) (lf 62772907))) (node (node (lf 73231) (lf 214393) (lf 73231) (lf 73231)) (node (lf 64320179) (lf 12804947997720) (lf 64320179) (lf 64320179)) (node (lf 43603) (lf 15350793013284) (lf 43603) (lf 43603)) (node (lf 65922739) (lf 16383181627452) (lf 65922739) (lf 65922739))) (node (node (lf 24870464137) (lf 13770107686936) (lf 24870464137) (lf 24870464137)) (node (lf 7932237339) (lf 7893827524258846) (lf 7932237339) (lf 7932237339)) (node (lf 63059) (lf 31733897276) (lf 63059) (lf 63059)) (lf 64123)) (node (node (lf 31052353159) (lf 17347405463587) (lf 31052353159) (lf 31052353159)) (node (lf 34544647857) (lf 17069318926408) (lf 34544647857) (lf 34544647857)) (node (lf 117349) (lf 9021511193108488) (lf 117349) (lf 117349)) (lf 201993))) (node (node (node (lf 43330181) (lf 221525) (lf 43330181) (lf 43330181)) (node (lf 32124526251) (lf 33871689786) (lf 32124526251) (lf 32124526251)) (node (lf 105037) (lf 8741144852742220) (lf 105037) (lf 105037)) (node (lf 62245549) (lf 13491852310570) (lf 62245549) (lf 62245549))) (node (node (lf 75283) (lf 217471) (lf 75283) (lf 75283)) (node (lf 7395364375) (lf 8878439388961816) (lf 7395364375) (lf 7395364375)) (node (lf 8600134121530516) (lf 15972892725286) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64349909) (lf 9023994757965904) (lf 64349909) (lf 64349909))) (node (node (lf 41760395) (lf 26894700584) (lf 41760395) (lf 41760395)) (node (lf 17071675) (lf 8739489411272734) (lf 17071675) (lf 17071675)) (node (lf 128667) (lf 16798749354088) (lf 128667) (lf 128667)) (lf 6849983639570135100)) (node (node (lf 7663276581) (lf 33325903896) (lf 7663276581) (lf 7663276581)) (node (lf 11428729413) (lf 7894104549651502) (lf 11428729413) (lf 11428729413)) (node (lf 62245573) (lf 16236883769358) (lf 62245573) (lf 62245573)) (lf 205089))) (node (node (node (lf 52252295) (lf 220075) (lf 52252295) (lf 52252295)) (node (lf 32128196239) (lf 30118297676) (lf 32128196239) (lf 32128196239)) (node (lf 10892381711) (lf 29966235656) (lf 10892381711) (lf 10892381711)) (node (lf 67493613) (lf 16241447172144) (lf 67493613) (lf 67493613))) (node (node (lf 40184453) (lf 51207214) (lf 40184453) (lf 40184453)) (node (lf 8668436978551958) (lf 7895888303269912) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114375) (lf 29976721456) (lf 114375) (lf 114375)) (lf 65400551)) (node (node (lf 7824008685366414) (lf 14591925725230) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954184863) (lf 17340694551592) (lf 25954184863) (lf 25954184863)) (node (lf 113357) (lf 6907562634005512) (lf 113357) (lf 113357)) (lf 33880697)) (node (node (lf 23533541003) (lf 45636648) (lf 23533541003) (lf 23533541003)) (node (lf 19172871) (lf 8739903875619886) (lf 19172871) (lf 19172871)) (node (lf 64869095) (lf 6203878945082404) (lf 64869095) (lf 64869095)) (lf 207147))) (node (node (node (lf 71179) (lf 209261) (lf 71179) (lf 71179)) (node (lf 50684589) (lf 6555171302161432) (lf 50684589) (lf 50684589)) (node (lf 10892384841) (lf 15972886433806) (lf 10892384841) (lf 10892384841)) (node (lf 67490481) (lf 17616915691576) (lf 67490481) (lf 67490481))) (node (node (lf 48050839) (lf 55674452) (lf 48050839) (lf 48050839)) (node (lf 65368759) (lf 14591655979038) (lf 65368759) (lf 65368759)) (node (lf 23368217) (lf 29978818616) (lf 23368217) (lf 23368217)) (lf 34559356649)) (node (node (lf 20079519484450) (lf 14594751899712) (lf 20079519484450) (lf 20079519484450)) (node (lf 8740696625) (lf 15420031537192) (lf 8740696625) (lf 8740696625)) (node (lf 6381115388755739682) (lf 8597649457442824) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 67498721)) (node (node (lf 62216875) (lf 53565516) (lf 62216875) (lf 62216875)) (node (lf 14114132489) (lf 7894518477127738) (lf 14114132489) (lf 14114132489)) (node (lf 65393381) (lf 16239836559396) (lf 65393381) (lf 65393381)) (lf 203069))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc5ae27485b1813c1c607fa04b284824d811ca562968659810c93e354896980fcd9a25f603b1f680ed7c5cace7c56037287a03307f85fa7f0602f237817180acbf244e60273699ef578bc94a78b602324f877e258601f38f9f39806c06204e4fe745c8fe57dccaae09a8ace07d8a1e7649dfe2b9873a7dc82957cfcab67cf60172b082767e6a0131558295803c1c2802c2767a9600737a85863518506070860e159600306d80497ffc26a7d05ffb7d591357fdc7b6420d172420899978ac94a78a5ff3284897d405cac624d8a162b7501340590117fbc1960a55feb0709ea57f9d17e418d1164185fe314181ea1615fdf18382457f6cefa7f5caaa2b943d377b83d17f4c6ae1d15fcf09a9f6d7f2c9522a043d31b1865a197852e0f45fc705280497f0c1c20934e872fd8e863928e8d7cbcac62869f2d7efcdc238a4e872ff8b3a31a8e4e3a15fb32b39fb17eec09e03b5fb727089d27ecc6b67685ec32529ec17ebca7e3a35fab1618feb4508fe93d8d1423d85fa736f8dba2ce5fa306e80497e7cac27e6ce523a3512344c91217e5c4567305f93252897d25dc94a25d50bb42f90b903ec1c625f40f703d801603e5f8f2aa8e8d7e2cd723638b397e1c51a1945f83390866639f5f7f2b08e917dec51a1965f7728a824d7dcc256041809e7cc5f6f2b386be08382b17daca2a7c05f672ab82953fbd0163fb5f0f2888c0638c506f7c3906d7d8c1f207e80493c1cac62868f057d7cc320f75f5b42a9f5745c916d7d4c51a16d5f4f2ae8c823a45f4b14685fe16d5f4736d86823aa5f4307082957cfc1c60a55f3b36d86a63aa43d30f48b397cdcdb61a09ef57ccc1be06b80497bfcac67bf5f2f2ab8ae57cac7ca2155f27458915d41cd07239f91424594f072ab8f062b9480f2039f2341b903b45890397c7ca2a1869f057c6d14241c5f171b2820e7685ef738f8ec67bd8eaa7c4d15e7c3d16245d5f0b41b91623d75eff2869efd7c1c1f60935f0307f824d35acd6a3608b393ded0be3de5eff2aa8eea2b95efb42e90be4525ef73b19ef338f8e7d7bbc1f67685af72b19af57baca0e38a5ee709f82b10c0c05e0c05ee32828ab625e4f9f0348f9e4548f397b7cbd62f489d53cac2ee2f58f292cacb2a2c580a60d25edb01c80497b5cc3204383fe0f85e677998f897b4cbc67b4447704384757a0c01604e4f8f7a08f8d7b4c0b20d44dff274825116acbbe34e85aa37f8dcd7b3cc2211581020eb5ecb1218bc679a500344390017b1c10211183ad7b0caa225f5eb70459eb57afcac23a35ebb78d8f8540ad0a640a5eb711e83dd7accfa63e143070b683057abc8a222c8a817aade360eb5ea72b082957a8cbbe2ce5e9f0fb83e17a6c7d20125e971d8895e1e35e930b681020e98fb644c8f8e0c15deb3048c5d44bca0a2754f2b02f834d020c08277a4e373ca912d389ce2626a8e357a3cfd2437d132437428b0a282860125e8b3ed8f165455e8710e84dd3d3cf4e7a0d1323ff512b0aa81653f6cc422a04faf44c90f11ebc76e22b87ad3dbc7622d7895e1e44f374548fd93c8cf363db41a735981a63c891293a2ce8a2958e993c4cfae3c48ff619a5e7f02d89d579ec76e1eb5e77409912744391253c6d0f63c6900219c5e7331784de79bde6643b5e6b02c8349799d1563f35e630d0834600a8b160f950ff3ca90fd3e9d1523e74f173c58fa5434cafe3ca90d13dfcfd64438f7d797cc1e0ea4c2f30a8c2e2a05e5b1379e573e791523f25e533f284e13ecd1563ec5e330ba847279383122c08b0678c5e4f005801a0d28b160f75e4b062850d791c2ea0c45e3b2e284020ba9e393d5c76e0218b8e1e94f233c88f55790c40278fc2ea2dd9e3b01d831178dd1523eb4fdf4558fdd78cc34a00a83dd78bca0a78acab625f5e2744c902111dc4760f55e230ba80862e38311787d0f2786d1323e35e172d680560c150cb3c590ca2bf5e133189b3f3eb915243a5af72a88a062b855170b8809611183253dcd1723dc41772668f76450908905cc17200a8175451c5e617485ea54547176c39b3e1c59af5410c0922e983253daccaa2ce4f330458c320f94f2f2f38c2632d4997451914a3cb8f324108f6a202899608d5e0f4519e0b44590416aac36e0d59aa9781cac62868efe2b95e032b1891621b88e977fc26a0ab59c767299c62755dfb31083dd77dc6e264e5df31989def3968e562ce485b09f8049213c85a269884d77ac76e25c8b861eb5de730e8c362a05de309b82720125ddf2898255776d0ae2fcd16241b4bef2fc8af22fb5dd72188899774c87623d5dcf2b287ca21b891223a5dcb3949dc70ee865d770ce523a55dbf21b88b576edab26b383766b85db730f83e576cc60a28a8255419cf7a42f9181096c3d60f782763108c462a0424709689ae0914657407915641946531958a7e1945daf3078c5d76acb9a3088c9d769c4ba0d45da30a082b1767ca021778de9766d4965399d970b293b1764c26a0ac410b04281122a05d8f0b68301) (ReplayFast.packedGroup 6 0x4261c308a8de986fc1da25e61bb01e87a586de0d639e61b30569dfd86bc10604e61ab04fa15f248a15d869c20e77f61a301b80e9867c13e0af619b02780e9865d17a07a9085227cc4e227619329d88b601e87a9863cdc61488d41862ca423a9410b0428139861c99a7828809860cb3a85fc87232888e585ec8e685dcca22ce61733969eb585bce3e3698ea585adf3a7fe9d9d84acb1a3685f237c88961081c20684a6167018813a00a80e9858ce463698eca3aa48e377988e221e608b177a089857c7ca23a615b818a15782c8e8d854c7b623451532868efe2bb42130849151853ca1a3bf8add3baca1a3ba8add776ddda258614b7f988cd851d05241d50934249181850c1da368613f080804984ecda684dce3e3aa613326b9dfd84bd08645e8eb584ac51e06461272e187a5265c99637c612321b88e5847caae2b8611b36a89ea24f8d522a69d9e44d913a4208bf21f98961845dd8e79984ed844c7b621888d1819ca8a3b58d522b69dda25a5ec708081917a7c9823d5856d3c7cf1e4265e933918ea9798c7c64265e5f2dc87a5793ced6792cd527675e1721888cd77dc51a16b5deb1f28845769c06601b89796aac0aa27551732958975458cb7a2df8e222728845455cc4e39e51530818049450c89623390564114f6b3098f693a1cee63a1513f1089e91265c9fe265425b0bc825944ccdb6819511b2b39df50c0cb660c051170bc9e61444cb4277a44770fb8475443c2f27a751030b79ec543bc36a6aa42e70b99e49410c37a41050e70b89e5d433c2f279350c70b69e150c7c2de0c750bf0bb9da5144c2e614445170b98515143c2e614343270b783250cbc2de0cb43230b783210ebc2e20eb43a70b883a50ecc2e20ec43ab0b883a90edc2e20ed478b1d887891e3c7621e347931d8879125bc93e25b42ff0b682fd25ac93e25a496324f8961424d0be424503342f90313cfd1323cf4ff344c8ff1425d156425501f455901d3fed1563fe4f8b4558f89430d15643b50534459051421d14242150a7450913d422d162422504b458904934ad17234a508f45c908d402d00a44450a340290e540bd00a40b47c742987c53e0d0a63e04f4b4298f493d0d0a63d04f534438f512bfd1522bf509f454910134ad11a34a4aff4308afd426d0ce2bf50974318afd292d09e29250934288a49423d096292508b4268a49266d08e2665087422899940cd0922664f2742189991f1d0321f140133c980117aacc1e0b88e7276b9eaa43a432b0b78329843c26a842c1f60ac5d9f36a9d9d824ca2a8245ee72b39ee57dac60a7da5ee32529ee17f6cac67f64f6f0168f6d7b4c2ee7b45ecf0b89ecd7adc2f27ad5e6b0bb9e6977fcace77f4f330bc8f3177ec2f277e5dd32b29dd176dc2f276d479f1db879d1eac76e1ea4d432548d41064c956064434f0bb834d0d4c2ee0d443d70bc83d52bacac62ba4ae32b18ae12b7cac62b7434b0bb83490d1c2ee0d143430bb8341260c94a260497b252897921ec77621e47a31db87a11e9c76e1e948eb2b288e92bbcac62bb43e70bc83e50f6c2f20f643e30bc83e10f7c2f20f748ef2b288ed239caca23948f32b288f123dcaca23d45330bd853176cc1fe76c42bb2b382b90abcace0ab42b32b382b124aca1624a60571b2a0557b5c2f27b55ecb0bb9ec978cc3ea78c61072ab9015840ceba7cb60ff2ab8ac628589362b860fb08386d20afcace0af4e872b08d8a3a18e25764cace764497f2838ab625281da25f60f71f389d525fcd9225f60f32888ee63018e2183bc2821b382b72b382b583acee62b08d8a8188e8e3a6a0b1839dffa37a60e301880e5830ca9238f8da6830603f2ad894a076a03d3a6cc763658e99837c9d209360db3ae8e3e39f8c063518e2d408c822275492b2b189293ebcfae40860d741e916940ec7b6775880640e9049834c31a717492b2a9892a2b860c327c8ed683060cf1768daa37a60cb16c8e7d831caa624588b5830d15e39f60bf17ea04d82ec19609360b72f78df182cce4e3928b3982bca5a82aca7e3a5503f450903d829cc76827605f362a05d81acaaa81a60a303293f9827cc6a2ce4ae72b18aaa3bc8ae5826cdf244d916f45c916e3aa5fd72b19fd53f8d1323f86097391869236d8ea9824cdc21828e31823c5da822cdaa37c40fb28480f9821d05640d496724f89656b1cace2aa9ac5820cac62b9607f1ed8809817c616817607b0ba8561817cee6817407f158807e1594f1f00490a63c740fb36680f90c4cb6a2ce407f01f831181dc9ce0924f677828f6541ed0be41e60732b19ac72878ae56abdb426ab83626b1505745c905581bce527de5f5f0bc9f5d81acef240560671a8a059818cdbe2fd8e21817ce8a8178e297bbcace7bb5da32b39da103ec94a2ac80f976edc2a0e89db9817cc7631a9fa5816c31a162602b45f8fc74458fc5457cdea16cc5b24575fa380a8de97b6c1b67b641df0779fa1815cace08382820af605313e87497fcc94a2ad81da7fc45b34589139)) (q (ReplayFast.packedGroup 6 0x794646f1c78ce2655645f64d99222b28ace05c98de917845690f86de506862a64e646b2eb8325919c1028f5646390f86dd917ca662988ace44686e21978def2b38ded3fecffa3f3502f025902d916c43e4ef64572b28c3e2f38cb5914caca30f8bba32d644f0459db5912c5fe3c3643f2998a6290f644727089a2910ce3238a8bf67e2643f146866190ec54616d64370348f3e3f464330c98bea90bd0a23ea642b02781697f0c60e7f064270fd840266464239058ac62b381c2907d386906d3de0b19351905ca662938295904ca662988ac62b38a4e0a581c215086628e259f367ca40f18ca389902c55a0a564072f39e698ffcaca2b3a3fd900c4162b28ace107843666a99068ffc11602c81798fde3f668299b60e1992d8feca2a38c63f78fd99d20e399258fdc37e0e699458fcd9c2664845267663ef1a586aa57c4973158897215763eb0139d8d8f9c0be02c88e98f8cc320fc9eb58f7de1e31863db20a8f558f5cc2210984e28ad83ad8f3c0968f363d312b83dd8f3cba640bc42e1389e560c94af32bc8afa3184f47034902e3d163cb3268ead8f1c7b624188d18f0ca0e2ac8d8625d63bf32a87d6239613b3afa1398eec8322dc806e1ea63b72da8b7a38863b327b89062b6498745f918241890ba23389862b663af04383e58eac06e2dc88321e963a711f83dd6efc1c625e5ab32df8b863a25a9f6ac83860db839e6a75ab36ef83920d89ab16efdbbe6a863a330fa26d8e7c3620db9bd18e6c31a4ee63972e09e458e4c3620db9bd58e3dc421139b558e2d4768e1d3620b193957bedefa37c5bbf0de9bbd42fcbce42f63832a88a06820637f2ef8dcd85cc282196865285c82b57a4cda67a4637b2a38ad98ddca8e2428ad98dcc15a05380498dbc93a8dacd1e2378d0d8d9cab625d63572ad8f597f1c2ba29e89ce23d41d78cea356764826a0ad81d60829fc58d8ca56296865d8d7cebe38f8dea7fe8ea521dc876012635b2828855885c072885614b32687b6218a14a3ad499b2349062266485b8ce82ba0ad820a21663572ad9d928ce826a26b820a0ad897a041807a0126353041816d8d3d0a23e6634b09a8abe0a563471ad87518d0ce4645b62c72b0a2c63a3633f0a082b58bfcda68bf633b09e82020ac633736d85858cce23a1e25ec709e9ec58cbc2027ec632b2b0a32709a82958c8cbea0348f42438631f3218e918c5c3ba194564307a96418b2dfb284fc20a84f622727989fa56761878898df184bcaa68b25e0b1eda1855d9de0a266514f05882b541fc26e21e8a813d6c2760a54f233af8eca6064def37b8f221aa869658b4f23583869a5d94def1a886921a9961125bc9f28c547e324f87e241a907e2fc90823c8913a08d87ee37b47e71eda12d1f8c93e25b87e608d8f5a3c8908245387e11f9c7e61fe908244d8ded8c6ceb27d6df5a2b663172798a0256f63132a58969206c83620689d58c2e30a23a630f2a28969570d5c227d988d8c2c4be23962872dba2858bfceca8bf4f8f0b883013dfc2fe3e386710b5c2d63df84ed895e25608d63073208c8604e516f45b8ad98c0cace1b962ff2a2a1c96a4ca968725a8b6a28e766a462fb1df8965835e0d67bc587b2a68a9e61e62f738fa0e63aa62f337a9efb7be8ad98bbd37e4ec82c653962eb3b294e977ec65a77e86518b9ce523a4a2d6198564307996418b8c77e85162df04084220e962db2498ae98b5c3fe7d762d31ac9dc53fbcfee46162cf2798d522a6a1c98b2c9322ba62c729f82958b0dd9e8afdffa82562bb36d9fab7ea91798adcfb23f362b31f289222155ee31e681d67b8624f30186128938e262728d8e215a25f89788458abcd963a262ab43f8c61864e06a2aa8932320a1927d362a73209dbd3dace8e3a28a763928f695c9c6a61aa97258a8c606370a24d45bd16e42a629f2fd8e258a6caba32088b53dacf6a23962973548de98a4ca2230188458a3c01a03a5fbf1819fbd004d02e004628b04580498a1cb6a3a2628305888f589fcafe406627b30f84a20f762772948add89cce461a58ea9898e2623a2626f04383dd89accb224688ed899c0a6838626333a8e25897c06e79e625b1dd8a81895c0c621362532e28da11f8c7e237b624f3c09f0d747c77e747624b0cc8049432d0ca19a624726b89aa1ab9f51890c6ae81bc27681b45af16b856278c865188fc30688ed02e3e66237287a22d88ccb7e1e95e0f7838ded09fc27e05382ad88bcaae82061472a59dd6851896188ace42423622740c9149888cdb6887d08645e50cb4328ffd886c1fa03b621701e8979884c7ca239620f218908d882cac23518e8d881c07a1e862031ed9e150afc2be87fc14a055804987ecac282a50bf02c90bd82ae0aa7a961f72f7a08d87ccabe87bdde20a55dbf2469dbd87ac52e350613736da135879cd467e761e32e39e79877c1f677f50b741890b5876c07a79e61d7070861609161d3320892e22d8a763a561cf281a03d203c77e2a5880e25961cb7e88969871c072) (ReplayFast.packedGroup 6 0x65c8f2e336a48669764ab3048c61584ce2e0b9961213fa49f2b386861a586aa1a8964a5de9631584ce2e0b98a662989612912c3ee197591b5da96161a0960d5dac68a1a99769584d11613fa4c9445cace19f868a5844e2f0b9a4222998a6227089c638b865e445991a6708dee1c79a1a90ee56216d591b0b98e2e4458a66298865e6468dee1c7a49e1d1a4c91c7ce622b185f617f8f0e1c7591b0b9a422687991a65c83660d5836e680993a69685526998e6e39d9a6e3389a5d646c2e638b999e6879116908a43a6989ece3ed8fc23f8900a6469a6639b8e7669b9a5e3388cee6969a5667ac8c276a591b9129a1a64e855614f83860e0991a67aa54e062863215c850d912c9c2271855215185b67de643b687a4222b289c2271a5123cb8bce697834639d9a66154a439445d11610d84226675117670844e6644e2f38b8e622b1911692a85f691264ab92aa421445e422445a4ab0fd9a1991bc39a0e798b97ded9c268083660e5839a69d5117445a41569de54e65c511738b82e69088a66298854e14e85561969116943a576338a55a37b99c20d5993938bc2e604fa42294a9a1a944a4e61c79f7a69d86123b18e2d7dee5466785a772b18ec2669cebe5f24e2f2b18fdd1c7c5f617e977a1c78e2e67099e266f86fa932577b2998a627de4e2f2b18ace38b955f585978e0b1956138bc66692a870a694471f2b3977a58482c255742e7398a4222b18ace66986e21b7a46215c86221468e2e17f85963c3a52a69da45295ca5760b9995e66399861c7843e3f742e72b182e60d5842e655a55291b8fdf3b0978d0b9c09666c99da94784622eb85560cb99163e88fde0b9657764d99be0d5996d95cd9a695bc3ee9185a7794383f2945a5520d89a8268d8e7269d4e2f669a4162b386e21b7851a27189c216ea4620f2a42238ba53d95ae56a0e8838a651656b632838e629655f01980ed38bc2f23988a622708ac6268830e94a855a3c3a18e9558e2d94fc3ee68659a7669873a1cfa53e67fa422686a416156840e6858e76683653f669873a1cfa42294f8366957a53265b655f90899a61cf873a686a55e959c55a905655f908a53e0e683960d999a61cf873a686830e957a563150a415957c2ea29889c2350840e69fa55a9558b2a6338e76635655b6608e7666265572f1a4d169fda7639d9a7d94fe422669873e1ce9a1a66fa41615699de39d840e6755a1b8fd9a1a95599b60d6838a9565a1b8fda55e64959a790899a694f9a1a135a3f6955a55f64b83660e5991e94b98a5955c3560df8382659a52e62e5a1b94f99a69089a1a955a562957840a649656310299b5957e4220d6838a102a55b8fd995e94b98b1955e422949a556954e55265565576918e62270835a0e2a516169855e94d80a6019834a0398b022c68bc68fe81ce368653794d98bd952c0a60d25a1b956840a95599569529a19956e3f664999b62f6835a0e2a54e6576557954a54a949e52667f654b0e3835a0e2a55594fca662b38a4e17d86e694fa0129526557953a515954d93639c9949953c3460d08bc602998c9952c3fe691654765583560e0998e636a543029834194fca66298a53b198853a90559a72998a622b3a52a66985f614da40f19886e5669e42266999fe10099be94c99fb0d9996d669c40e66959f36789a1a0e5839a0d998da6a0a52e66359a794a8a662988ac62718ace2689a46151855a198824e6698e7266ba40e67e59a72b18ace67c99a594ae4220fe83ea94aa516691855294ca52294983960e6a536029834a2f19a7639c9a8194dd8ce39c98d994cd9be67f83960e698be68da52f0299a8b2f18349691da8a6919a5239a9a3d94ae52a66f9a5268f836639a99fe1549a4594ae5220d99a8a154a5276838e726865a8b6a28e7239b9a85948d9e239c99d5947e50a66f651b68d9a7e39b9a81945d96e6638e7266065139448412914a45694365132b28cba3cba50f943a512647838665f65130db8356651650f64999d20d8995d942d9e239b99dd941ca62293a31d5c8d7223b08ebe5c657235c88eca5c76503647843265364ff02380d193ec452113990593dca4e26885421519f9193cdeb292264ef1bd870666f649f92799be1bb99b593acace19086dd939e4e692fe4be10ea4c192fe4be67064e76419a6210d99d9938d9c21c69a1d357cb623498d5d937cace58bc68a1a0867e58b64db0ee8661935ca6629889c22718ace19685ba1b864d30d280362ce64cf1a9869259264cb2b3977a1a696158ffc49e8ff64c7024a469930c416119845e63aa3fe65764bf105843e10c98f68ff997192ece2e3c364b7029a4b32f3834992bcfce138432b024832992ada1e1c79a6d929c7fe2fa64a366a8422641642b2b28ace041a42905ecaca2b3809e05e649f1bc86fe67f649b2b28ace05c649730883ad924cb9a2fa648f02c810605e648b025846291a648739c9a6d918cace91886e1920c90245b647f1c499b5574d6aa1a695d191ede1a0bf647708c80cd91ccfa6))) (q (q (ReplayFast.packedGroup 6 0xfa83fa66c99da6759a42934a5669035a4315c8b1e2f1833e01299d205f91121438fe243c4d736908e0e646a46244589c627086fa93a85ba91582f22b386de0f283c618885720b9a422686855e158992a65383f26528d726958b1e2f1833e95a9946019911201290ea05f8f361435a570d2a4d20298b6e95a4d732b18d7a35c8f0e5849955690c6fa383991a918a4220bea53d646d1161be8e0e90889c2271977a64685be3ee9a0264e838e0e29917696a52e63051171be8e0e9088a662988ace1b899166469116666da0264e835a0e3838a69d591b10099171be8e0e90899be68683f693946fb383a4222998a622b386fa66f99161b899c29398fba196853694499da92f9919645ce0e1be82e69088a622b18a4e17f999a3c38c863a599d61548556944992664599da2d690c63048f9a43f8c5d666c5fe38386fa0b98a662988a4e67896123cbe0123a346fb0b9a4222988ace29386fa3318cd23368cde3a48f2e1b8a46217f85960fa96126a0998e0d89955584cac65848ece3b49899584cac66158eca6164f2f2b18f2e5de8fba5844f2f3cb8ac6584da1e69b9a561c88ad66154f2f9278f191becace66686fa6988fba9278f2d1bed99a1be8cfe69ea4222b386e291885960fa99860d8994d1bed99a6a3a56e6909a621bea49e584599b2b38aca05c8a66298999a10083ee102a45e918865e3ee9a1e69b9a5e66798f62d681021159ea96cfcaca5e58c9a611599b2b38aca05c82e633c8cfe0fb8a66298a4621978fba697999e69698f62d097fb76b97836cf9ecd592c40a3a451179128fbb445964a1a59611383c4fe3ee8e0e18485f60b9a4222998a62676a51214d977665797821cea57a670578394199e25fe831a60357772f383453eece0e18485f60b9a42232484fe3eea50667897fa60397760c699925e0995d603cac65f38eca5f457fb2b197fa3b297f55e0c3460d08bc602999d234398b20fe83926495777115844a628995d3eecc921ce8ef66708f1a930a3f13c6cace58a86a65dd4e0f38384fe66f4e0f92686ea0b9a42238384fe63a9a1a66d97826768fba67483a262c80a60d0862a66483fa3c699d53eec4fe5e099da9089a1a92698ea38386ea0b98bc60d1a42618adece3ee900219b862a18c99c216999b15e0c4fe66da49a63a8e0e0b9a4222b28ace9158bce66483460d2a43e02998b20e899d2332a5061d285a666c86326039782050965d3c6cf1a44458d3684838e0e29a7a94b98d1383c4fe38358e7666846211298e5666d8e21159959383e49a90898ea66d995e0dd99d2383846211199da9149991383d9b6908995e0dd99d238399da637ccca1d64e0f92698ea657809666da42268686ea0b98bae3839ece38bc3f66644e0f3ed8fba3c590020cb866e15c857a188a30267042e738b82e51c7c11605e42e738382e690898f266f99fa8ffa4ca687999a637871d67ed9be94c99fa67f63ff38399be0b998f290885f6666a52a95d99f302c8341666e4222998a626878dee196865e0f185368ff817a64258df10a841e65ba3fe6664e2f38382e69088a662988e2e628a48e67c98e20d9835663b98de17d853694a98f695ec65a37b59f3923a4220b98e0e38b98a22998a6267ca50e90aa46e17d853694a865a37ba57994ac53617d8a662988ace1ce86e694a8661903ca622708ace8638d4214a86e567ce42a923a4220b98e0e38b98a2642a58667c8ce2903a58a9568e760da98cd903e4226428e0e27089c615185ba0fd8a6629886628c0874567ce4220b98e0e6288a6629889c22718ace94a99f21d28e6e962854616ea40d962da160d99989961e4220b98e0e38b98a2923990a960c54e905648f90882e63838e2e62898ea657a48e96098b20d7837264999b6154a51e6778ce239d99d5960ce0e0b9a42a63a648f65799d20dea42a62c58a32b28ace628a48e63a58a393ea58263f8bc60d1834a17d80a663b839662865830e6839e63b98a295fc5f695064fb2b28ace923646f93ea46e632657b630839e69665731bc842a58464fb0e7839668264e76708a662989992197862a592d64a445c686445564b2b396121aa9649932ce0e398a4222708ac62718ace1b886de918a4ea0f1a3fe05e85ba17f8f0e94aa487642995e62c835e649590b64283560da98a5642d8aa0e0991d38bce0e0b98aca2b3817263a8e2e1b8a46293a871a90882e63838ace2b2817263a941e2b38aca05c8e622708ac627184da524948a3268ec2641990e9158f0e17f85b938bd8ea63d86f238b961210aa4e691598e1584cace9328f2f5de991938bd8f62998a62639865e107a4c9383c2e6398a4222b289c22b189c62b384fe05c98f238b990239d8e72642990e3c38cfe38398fe63b83a20e3837662898de63880a60fa85460d0a46216d4e2f2b38aca05c98f213f8a6629883f2331a46263998f6197a4fa1bda4c90b9ce2e13f8f2e0b996126878e2e2998a620fb865e50686665074f2f0b996126878e2e2b283ee66784561119a62) (ReplayFast.packedGroup 6 0x169862a05e843a1ba8a5e1d1875a0cf99b667799d639d8b523ee995e0dc837662c99d28ee8cfa67288b6673888e5fa85da6214fbb12684b212d999263a97fa676433f1058fba0cf925e3fe913e39d849a0d39a164468396635525f12d8cca644433f68383960d998ce0cf99813eec4163ee8ffb1398ffa19c513f962a55a39d83666834e0f02c83f61324d7332b8d7238388ca3eecfba39d9a0e0e6836669f8bc66604fbb685a58a0e68bc669f48cb2b388ca5f786a65974e0f68098e20d98bc665c48cb2b388c935ccace67099de67599da39d8b523048c5e43d900219b88cb1a68692591462b66f99fe0e683960d99a3662f842a65b45a705e843a147c6ba1d145136998e76697450f3298c4910ec17a908851e627850e558843a6708512585a5662b386da66f8ac68fd86f212685a6664841266c8ce232186326788f2260045136278ace147843a67086da66f850e558817a9088ac644fa3f61bc849a12c84b6169999263a99da66c856218c862a38297fe3b099e110ec50e627851e908843a144913e3834513144a422147989e143843a558817a2b18fba8fd86f212684b2169841215785623398c8a3388c860208d72232995665096123af8ad66144fbb908851e627850e10e956205e8ac64978332905855a3ee8f0e15682ea06d955e1039a464c24513908851e627850e10e89c227185b6958851110ecace1b6843a638513f143956227089c6497913e90e525f143a422645a41544fc30e0ba817a2988ac62b3833612684b6169a566159a18e44f930249782c6070923944fca622978b3a31c8c49383c50e558989e147817a908a3f61bc843a0bb851212684b216984121588b7a3828d92383855e01c87ae2328d71383d93664a992218c92e631ca445232c37e2d9805e67f999663b99e618c913d144da020df9939143d89e147a4222b3991a905854e155851217f86da1439939144cac63ee8f0e23285125848ebe3b09851144cace69b99561b6859614448cb2b18f0e2328e0d646d89e1478ace67086da17f8fe2585cfba585591727089c61bc854216e443b2b386da6709a020d9839610e591364499660db9a09644c3660e6997d638da020e69a59627c17a2998a620ee8662958989e2988a6605e83ba198852a0bda43e908a3f610486f22da8bc60d38036628cc722ce589f2988a6605e83ba94e433b2c7833a012580f64998b20e499d15f5c0a6039578b2f1834d598c9be2688bc6339884a30256172b18f0e678a51e5845563558871a91f556366f872667f511b029809e1314e0f1c69a51232cec6584451f05e8a662988676771a4ee232867605e89c22718e0e44685be16d82ee0cc851e557e4160748122012511b05e89c2271a41614e81d206d812217082ee8924fe32998a4e8044fbb2988a4e3c6cc863a54e0f2b392e61a6925d37bd66a1df966135cc9be27089c6268993e671837e68148cb2b3a4de933a4de2b396321c7c69a5f546fb7b39eba0c146f31bc99b6649835a65746f31bc991e0df99651bcc3660d5992d144c356663450f0e183560e09a5a10ed972630842b2f1833f029834d0b9cc1e0eb417b05ea5820b9833e1be84d6908850e7de843a10a841e1449966661995a0e6a45265f451310e9776900450f0cfa302188817a0fda4110f2c3f6198433f90886fa135833e17d83ca628a4fa05e875a0b9843e10883f69289996332839a66842e705e82e62998a4e9028a62293840e3a594390f2c33e17d817a27189c295885b90f1cac68ba94ed0cfe4221be833e13583c61c699f90f1c33e1bc817a1be84d62998a6214d85961968fba938433f1c786f215c817a0c3830a0ba86fa13582e69088ace67e88ca1b7a46293a86220f183ca915866e3ff8fe2143833e9348d22903851235e9b3e67d450f0d28b1e2f1804a05f850e679839a67b48cb27089c65de85b63ee8522680839a0e59a5a6308b2a955471f96081791bcc17a96089c227185be16ea4ea918417b1be84d69089a1a9448d7295d86f217d85fa05e8356940871a2b18ace557417b90886fa1359a1a1bc85fa17f85f635ca50e2f6990a95d85c69448aca2b18ace62799861c78dee1b7a4620f1817a638871a5e39616558978a5e489f23698eca07988ca8614def5de8fba65c46f390886fa1358d7295d9a1a0b98ace3c6835638386e265c86f237b4e0f1bea42235c990a3c68356135a512661871e95d9a1a0b986ea1848e0e37b471f10f8426638871e6564def2998a6265c8dee188865a19b853e14e8ffe66299127868b6201583053c6e4221be8d72135a5769449a1a0b98a662988a4e940991e4468612383993a37b8f1a196865e14f83fe3a5511b2b386e295c9119383c4d6686873a951a5066034d7335c83460d08bc60298e0e65191170e798a5383c3860e0a54d35cc4d668685f6165977a3ee993a0e1838264546fb38386fa646a46235c83ee66d4d73383991a918911627189c21bea4ea16ea4560bc8ace1b783ca0f186220b98d720c2830e)) (q (ReplayFast.packedGroup 6 0x5ca4ce304a8ace1aa8ce25dea3ed338cace57a86a257b463301f812a2998a62293810e8b583d61968ce233f829614e854a18c4ce32d48a662988ac62b38a4e3a48296070854a691985659d82c6566407f04a8ce201f873e1404ce304a89c730ca26d01fc07e78c8a4e2988e92338a5520bc8b5204a89c6268810e11d83de4008b2a1ab8596095a536949838a08c951d338c07e9159e320bc8b5204a810e11d90021ab85966cf96fa634994d01fc2f22998a4e11d8642926807e1cfa4d644fa012338407f04a810e0f78b060bc8476190a2d629789c229389a2449913e1cd807e38c8d9278f855e01c911e8ee813a34088b5447c12a26f89c6447513f2b386e217fa4d5449c12a44987361405127293810e8b58a623a4812a0f78b222c182f211d8642268807e368a2167919125447c0c244751270bc812a2988a4e04384768b583de1908e922c18b22157a142158511f0bc810e01c83de2c9a001445c65e43dc10e8b550430bd82f21984c4b3128b3933cc2de4104ce32988ac62938cf2338462b18a980d400c3463fecb160f74fd715382953eee34e2f94f1366399e20d5836a0db9956636866e6a04e372998a622938f2d38bce2e38d99460d6997d38dc3760e3991d38bd966682836264b4b5304a8a662b18ace2938b520a54e0f01da395359cb067914ce33a58f0d2d8cb3e2d98b622d69a726a1807a1eb4c7304383d52d4c1c22d494f60b396012d4c2c20b29551232c59619ccbc60d14517349851519bcb76189463329889c22b18a4e2688e9692e462701a9e4510ee56a10e992d169c68a19f965110ed8ba0e49a0905ecf423e5412b05e84f604a432f0cb83c762f838264d432f2b18ace0f1838264e832e64a43c72b18ace62d98c20cbc6268e2412b04a8fe204aa42210e8a62299817a8b485f60f185a60cba58262c99de66f86ea649980e2d8804e0c18f92400833e1cea51e19c433f66f833e6708ce294788c90cbc5a60f1843a04a85f62988a6605ea2d29088632960990a104849a19b838262f98c2635832e633466f64d8d6664e46330f1843a04a861217da42229889c229389a2103990a0bb862a2f18b6a0d3801600d966231c8c8a2ce9e7a350853a7e4462b18a98ca0e09945169c3c610e812a9088a622938e8e3a5873a1038ce260385a618ac38644545a70f1a4222d4838263243c710e812a18485f62988a6605ea2d229385a618a86320f18ef63a343c723299c21ce83c66784633169862a67799be10e812a05ea50a39d873a6758cbe383462b169843a04a85f6908866e18a8632691840e38d463310e812a17d8e2e05e873a18c462b10e812a38b866e1698a6205e8a4e18a873a3c48e9632e8e0d3c4c43a04a85f62988a6605ea2d2232a58264e462b1698a4e2988e8e10e812a18485f69088a660a5854e0f1862938bc43a04a85f62998a4e38b82ee029834e2c7829606d955d38dd95264d8e6e18a4e2f04aa422960a50d35ccbce0d34d672988a4e0fd83fe6548e960cb99492d4c43a04a85f62988a6605ea2d26519a36696840e35c466f169843a04a85f605ea4222d482fa94380a60d38bce0e1866e2988a668b48d661ce9a5a35c8e0f90a83fe1324d732988a4e69f8e962324d6719b86ea105a51a3fe4b53908843a04a85f60be838619b835616986122988a4e10a998a2d4873a3a3862a39b83c52d4c43a04a85f605e86321d4466f95d842a68d463310a8cca90a84cd18ad9560d58386663842a6a045a73f8812b10e812a143cf021d643c32b28a5e2b18a4e23e888e22d98766208906618433f67099de675832f39d88c904ac43a05ea42204aa3f61bc8bc60c280a6147834d0c2c30a0cb99260e298b10cbc3960df98a50c2d9b664b838262e412b1038129094c6761d1412b90885a618a817a10e86ea105832e151812a67599b238b8c1e18c8f120ea412b0cb85462718a661568192908830a0ba817a0cf83c214382522f1833a2f3a46e344812a8f64253156854690885a618a8a62299817a10ea2d22b189c62b389a20d380a6094a38a8bb866e6798632665466f17b85da4d7450f0f0876e0cf832e15189c6299855a064830a0ba817a0ef849a1288e0e01243c3908843a0c3832e156833e26f89c6268875a093a26691b8bc63028cfa212433f908843a05e833e64483f690a98de131433f0cf83660da98b90cfd9660e598a90cbe422169862a0c382ea10e86ea05e841629889c229389a20cf895a93d89767e48d421db81ce0cb83c22d4866e683836666043c32988a4e3a5862a299a2d21ba8a5e35c8b3a0f0850d2d4ca62297849a12d8c4a8998b3a2f1a46d19bd912962913e2d4866e6799966349836a35998ba449a3aa43d887e319466f0d999623498d664498fd6139432f2688a4e25d876e2708a623509f922568e96908862a299817a10ea2d21ba841666d99de67599b239d8b5234988ca35999c24478e363e9900619b863266483c20ef849a2ce81de6578b9602285760cb433f2988a4e3a5a422) (ReplayFast.packedGroup 6 0x7bd592335489e6369868a645a13a1c4a0e5647cab609d991b07682950a7c8621ed880240d9056420829e234590b802807264259173698a963549ef5644ca162478ae1643ca9e1df88e1642ce52772865e0f38139641c6c681b59032ab8a060769f9163fc20e1b49d9163eca3e62c58f72a5a2f9063c20a063804963cd34e63bc2ca4de58eb0bba4d1639c2ee95558e30dba3cd637cda68d758db27ca2fd635cef2864411b2948119634caba874480f278880d458cb6a458433b0bb8339633c682933576b1aa9769080c2020ab55c325b95c134aca0282249472518d291f1c7661f158b73b398b5338ca8a338479738f8795632cc3e8e958c3280a2250c0c5f689142db0b6830111dc2f211d58bf07d9fb1271ca0627158bb2879fd93bacaaa3ba58b7391867e62ccda63aa487723c88ee1f6887544bc94a44b48e33549fa225848cf24187b6233411b04688e1457cda64579ef1450c86245058af15b855e34d8da162ac2822b38e522ae8a81629c2820ab589f1db8ab686f534b4d28ede3b593054d2d30a3b8934961dcd8a3a250732778a9a3548ed641c8969618c60e1d1580f0709f69600d1767c98e79400cab640057ff47b813646d57fb1db8776831577b285891e8474aa32818aa225d575f1db974f2818aa286f50ef43b9aae0de83926f2572f1db90015cace5e2a04b633548b615c9cac20768d9a82a56073bd9605598c1c23d656472b2913d582ca2603b560758281c258156170098b0e791561336a85de1f855ef57b920d582c0260108b0e57b9606076a3063a285561d684fe04ea19248356072b08026010829629fa3063a455ef0b1919d57aca7e3a450ef6d09c6a0d79c0d3c4da9e3c490ee6f183826b0559b3bb8612362a2621d646471918a81558c6ba1d4555f0c287514c7e3ae10453133948e91497c4fe1d6513f2b087762538276449ce522a0510f246910d447c8fa39c910e44789022429311447d31e241930d443c76e1dda299400ca126ef4fe33b48eca4c14f7f23f9d1d3cbcc863a24f136a79ae26f8835e70a4e731db87728a44e3728a894e1dc8dc207f89d538bc30a1984d931ac8751359d2fa1df92fd33fc10e4434ce32778ad92d8ca9a86d89692d4c92277a4a4f1518651271caa225e47973b19f451d0d40205093e91bcc9f2819462b0458c3e8f4433f0b193550cbca028afa0890c2c10e8b586b27b542fb90882fa01f830a1bca486943832e1cea42a0cf8ce233284cd0cfd9c264e835665c432f04a807e0c28f120be86f218386122998a62293832e3cb8b510cbcac63b08ebe5d6430b0be807e04a8a6229389c618a830a183832e1d08cba3a48b622d4432f01f89c618a82fa0c285f61838a662988a4e1ce87963f8829614e865a0cb833d1e5cef60be474301f89c618a8bc60be830a17d834e00d82ee2988a4e1d08e8e35e8d968278e911d0c07e271862a2f182fa0c285f60d3802a005860e184812a1d08b522d88b6a5988c0a1e581392d8cb620f1474301f89c60f182fa0c2860e04a87422d48b63954a5360e0a5212d4cac62b3960a55682c65d7474301f89c618a8bc60be830a17d834e00586122da96623399e7a31b87410f1c3c666f474301f89c618a82fa0c2861204a8d161d08c8d271c2fa01f812a02989c617d860e10a834e2c08b162f38b521ce8cfe2d88d1933fc2fa2718b521ce8e352d8cd0e323892e03d4b5302982fa27185f60d38bce2c78b160d082ee01f812a2998a62018a42a132810e01283e21498659271c2fa01f9a1a8fd851e10a49c300587af00a81391d0cb6a22b966118cc07a2df87ad144ccae3298b3910ec69a1a9943d01fc07e13e82fb2d4812a4fd407f01f8676338407f0be812a01f851210ea49a643863263e8ad61d08cc66418cea64398ee2b289c22b189a263f8e3237897ca32698891d0d90e63c8a622b18a4e3a4990239c975d18ce49a64398ee63c8a622708a4e2688cf63408e9264098fe38c8e72378976101fc2fa01f851392698f501fc07e1cda46110ec07e1cfa4610f0d78e3b297910bec07e2d4812a4fd82fa1cd873e4fa813e2b289c226883c210e8456639999666b851238c99a23788c9a5d245132f185120d293ba64880a60e298ad10ed9aa111998610e851265398d24ee45132f18b7679180160d2443b6849a8e2b289c22b389a269e8e32378974a05096050f0ccc63378cd24ee843a0f084466658376668443b38ba4b610e43c32938a623a489be2689e222118512660a51665e83c265d45132b285110bec12a01f8aca66782fa64e93ea11584466989972144cbce0d28cb60058d650bec12a0be93ea04a8b524fd8aca115844669899722f38cd232d93ba2ca977617d843901fc12a271807e3388a4e29885123a4807e04a9a1e6979a6e39c8aca2b3972e5d3960a326814269898f630f9eb5144c63201f8b5204a8a662988a4e1d08296076810e0f5977a19685421528cfe687999a64e85122d88f7d33fc07e338c12a2b38ce257a97261a6977a)))) (q (q (q (ReplayFast.packedGroup 6 0x59e8f5a8d58a565a48d5276791367d5a13a19d86a2580999a589567b59e969e2b08ef6596a09645e90a66709d9d59ed65a825917a4298d2a7678d4635495e25a48bde78b967953fd14a35f94fe68493793d3c66a0168f4d684da1217781ee36a887e1a9a01e38f917a85a8fea3518d52161850615a94da2ad8f1f78b8f1d684e00a53a54ff53f937a684a38969dc5de36a90a63fa9d9e699c58635185061595a131779a1153fd37a699a01e38fa16a45e8d4635490a66048d2a78b94fd699ce42807a16a45e8d4635490a634a94da9069e2e2f794a9452cd7e4eb8d7e4529379691cef61d35a133698a021a68e4662c917a53a90a63bd8ac237a99c30a58d467eb54ff6018bde5b654f32b287ca44b514b35f914a53c945617d8a0221f9a128e28da61a68e4662c917645e94ea2fc90a63bd99c27a994da29fa20a69954f351585f653c94fe3908266280887e369869a84e917645e888a42994da37a8ab63518e79452cd7e452945617d9a4613f9409691c75a3bd94e953fc87e684a389452cd7e53c94fe280914a8e28da61a6a2f553fcd463549e2e53654f317ba419452c87e6849455054c15223c815e0124d7f35f914a69d89f236a9a825408a8e2428ada42c90a669190aa7d5887e53c95123bd99c254299ca882a09639494fd53ccdaa54090b24299a4621f9a9e83394f16a7cd46354950a2ad9e9d691c5c66915a8327c9a828de890a4e75a8342c90a634a939e2f7938542bd0ae290904a2265a770b189f22a39a562b690aa6a19a766a05a8f2ad8981695c90a4da514b35f9a56452934d67bc77a257a255452d14a67b9a7a7678d466a393b567be00a4ed514b67b9d9e4529a7b6a1913567bcd463549e2e4ea514b17789f2767914a42ea37a23e89024e98f5a29499ed695c2c669e9a826955a8f3bda2c5695c2c627c93820679a8642aa37a69593756a1df56825a3856a0e00a4e05a7b0b19a7a27c9a7244da0ce9065a7f2948a7a0a55a7b3518d5278b937569dd0aa69cdf568075a4782d94f1690c22a41c5a0f22299b745da13935fd9b64d399b66909a0e78b8d7e3678d46282989e2ad9a45698c69645b5a4727c91a2691a37a23e89024e982961f28a7a239a3be85d5a4736990b24298dea17b938566dc9f221f9a466829a120b18da62a3936a66d9361691da0e2ad89f22a3887e7b88a0a78b989e3678d7e6829a1236982c68e18296465869a3918a6629e8272778916e08487d223e890244b9372372a17909bc26e0815a0f6839a46690c87e4e485f6684a38627c8a8e4e79a422429f59691da466985a6f17d9fd1691da4621f9a1268251174458e91691da566875a0f6919a0d699cdea08aa311597d8b284e8e46597559362ca13a0b18e465645a4769193aa698c2c64dd5a4717d887e68489f22a39a4623e8902695934e4e593a63699a4245d917a2fc90a669893b63bd8ac27a9875a29e8a7e8848cc63a45a63354a1c28105a5f1d19a5b13f9389690ce463699a41695c9f22a382c68e1869a0998e4662c91762fc888a65293822208ef67a9896229fa209691c87e68485f627c8a8e2b690aa7d59a1e369a3863919a4389c98b219d874613e938d687c9f22a38ada42a9f568e19a1b1a69e91685c9025325a1317d86ae68585f61ab9a11685c51a19483f61575a131468652157810e01d8139683d392682c2c64d75a0713e8751680cef67e75947248994567fc1c207d9dfe18399da7c1809e018960967ec1da2ada32567de1ae77f418f09a9d920ad810606359ef8848c9263759e7764867684e4f4f3d381a1678ce3e45b59df289a031676c1c27f759d728999d301885be673c0a603b59c707099c5222df262fc8a9e2798d52258888a65259cb242877e7768ad9671ca1264e9f3e64f9de139ed9c67e4488b2228e79671ca0a7a74f1f3d5898121ac90a45b47bf0ba855d1eecd467fc419f282a03d066c966067819a6529086258886621a87be1ee8d563528f1d670cac20768d9a7a759b724299b31a6a34166bc12e87b55833518d52640958166aca162479f29668c276394a4d9667c5b239e599b09d9dc5665c77225389d541fc03a255907d664c526064c1f2064598f26789ba093598b26aa0dd0cec33a0d359870bd82ee16e470766187061bd9cb2731895e6e85987660871a7349ba62579ccd660dbae741895e745597f269a07565ed97a1c48726732597b72a871a73f597765d87121c0872672b597765d9ca21c69ce565dc7061bd9c9d65cc8562128b7279e5967027996301880ed64ed0022ad8a1264e595f483940a04b9de1656c26e0bd85322cb9de1655d4ea0b293b5654d3aa0b294d9653c9362b8594b24f8a96422480327e8a9e1df8d52036df2220040d70358002036594732ca211650c26688a4b632798b6134dc56e1578d3614c41530549dd149ad26a49b804964fc1fa037824964ed93a2e1a2161e943cf0f383ba04e593b0719e29227c89e87e591719f8666645592f1b39da164adeda7a95927369868a) (ReplayFast.packedGroup 6 0x21a1e13c9d5263c993823be9fda2858aae2ba89da8b68cf63a28e923518e3a29f8e520a5819636985561d3867654698b245d917a2fc90a68c48de62f7959d3c9d5265609fda3be8a162ab8aea280a2da33d8e8a3a48d4629f8e520a581963698f2617b9a9259e55835498aae3c2a0fe2ba80f634093e658094b1549caae56893827f68efa56487522768a161718e7619da2da549951954ac93e2a59801549d3625609369546d52a546952624f8a9660455a32ab887e568965e7f68efa39d8a161d480f656d8676171a2da3698a023c9967a24f8a96584946652898130998e46600c86242498b159ed47256094a53c9c1e64f6893e4f393d64f188621ed8266391994a3c9565f3c2a0fe03d93e621f94e288194b2584c77e0329b39580cbde0329b45292d08629255832f7958156ddab21e755a33c28759066ce461a698b245d917a2fc8199564cefa1d655833698e461a6a09939dc2762b0a00a14e8e75553d06e8c4553b0418165220cab62609e2e220a1b9492d24a21954472c08dcd4d0c3420d180ba7b7533f2819ec284989c5492cf0a8e051172e1a1b939dce52198865a0c2873a3a44b6304783e5265c642104462f2099e5d097c62e097478f279a0411d0c05e2d9878e40a8f96763462f076874217191161ba829a18b81963c2a0fe39d84fe49285f62ab8aea23e8d526308b6236994a64f68bde0328995492c0f663081966d29cda15385f670483824f093da4f3935207b961139dc1da1d085c60658e752d8cb625604e77369a2ce50147431ba829a18b8dde1d0451f13c851d377cf0a49745af1ab9fd214685ad1d0d1161ba829a18b8aae3c2a2da2ba875a13e8cf6340924a1d08dde7558e7676047430a681721d09b95445cdd239881da15581d22c886ea0a6862e2ab81963c2a2da820875a26784fa13f91161888302492933e4ee85da54e533f17785ee2ea96c9492c29a05c87426da511721f8e624458d3239751172ab8ac6042507302780e5268ce3e2684b232c18b223684fff10493b93dacd525364f1f8d88f593a6c06235fc3ee3fd4d4b2e1a1d9219c6ea0a688652decab61548f1d268d80284e48872688a81220cb7a2df8981097c6ea0a6862e2ab8f0a83fa3820a5825e22085c62218d4a2d8cb6235493752d8cdaa6308b61352cf0a8e0a0fe69c91367678d2a3548d4a2f794a5352cd524f64b6337a9a7244d48871ba829a18b8f0a2ab829683fa382097888217d85c66308da6511990e514488321f875a1d384fe19da1662208e3e84e9176222954d220c88217b93b9220dbaa0899b0118bcd7e21993ae4d3862e06588861778b624ed9a0235198da2204c57218890232689863ac4b6327c8daa2a393964ed91a246a8ef62b09a7a7678d463a28e8e31d8e3a29da0b21a4916e23e89028ef93a5221d3b64e485f63bd9a5a1d6462f18b934e36a8196177a2ce220462f18b93921ab85f6697462f4e58e3e39889f22a3819618b888307693a918be04241c888641a862e7d5965d219cd7e21f8b6221982c6315888209d8d4a4e0488335f8b6221981960b189f22a381da4dd893e6a1906a42a89668dea386220826639190928254d57240a379315c1960b189f22a381da3daa01d219d37a35f8b62315887e219827653a8d4b3bd8ac26808e524458e921ac90f61528661219cb621778a0235f8c5607b8daa06581da1a98ffe24f8a96872924a3528d568e295ee3518ef62b08e9a480920a4818266391a0967af917645ea0b22fc994a3fa90862e5a2fa2188866162809a798524b36a85de2a58a028728d56352893e1a981ee4d0933e6068266391a09645d917a2fc994a4298fea421a2fa218886634a858a0268ba27984fff1a985de28081ee36a9812825917a4298f623fa971234a82360de8589315c1962a78c5680791762fc81da25ba04256f4c5736a8196177a2ce07694d92d8cc562d89a09221c9f22a388852d8cd7e3158ffe2d8511709d8ef6394990a44551676678de93ffc6ae21f81d2146865269b84fe3fdc10e04e4b630b18b6217d8196076938269186ba36989f22a3a3864d693760998e4689c9a1e45d8bf265288822594b6317d8e620b189f22a381960768b6219d95923dad1762fca0424dd4b631d184fe4d5488724f86f28108b622219f1a2924c5735f8c5656181963da958e1ab81da146a24225b95be19495ca2a5a04241a9f5684e95521aa83ba55d4f6b492924e06582661a68e4662c91762fc81da25b95be2a5888a652a3128be95ca2188d465688ef62b08e9a56d89221f28f69315cd7e5808c56515a24253a4c5735f81da580862206594da2eace3e3698a9e0798a0224f8d52810a2ce2d8906a2fc9f1a17b8c563149f56420913a459a13a3a98baa3799ef21aa866a3ff8ff6437909e2fa87b6327560306581da8e2869a09981e62808e4662c94da45d91822a58bf26528f7a8be885e21882a652aa1aa53354ff0998e42683514b1a686aa5df4d7f35f914a53f950e59e9602802969d580d50e)) (q (ReplayFast.packedGroup 6 0x21b891a8ef9dbe31e8c6e66a5a0f21ba269682c8aa22888e5680c33613359c342aa37909bc1b609b491321b891288459b72b2a3be66acb3a77b9fc9220cd9a07688823a247d71f589d5419d0660a94c572a38c5540fd05e40f8805664c6aa5e3597f2df9e79657d00a3ea594f03e97050a7c77e0a7594b369a09963acbce63a428706c8285649cda683998b55cac51a5ca59230daa4c5644c1de78b590f0bd82f2194590b0768d9a2209725201c7b623f8805640c0b20d358ef07b869e8164f6708d8f6681f4de745e90a637958af84e95a341b878d459cda638f88e2066888e459492b027804916cd9020b280fa24a98ae80d975216c492b0b280fa64095a245e90a636982c24db98ee24a959e630937637a8a9a1c49925479c9e68a5479b27e990d16cd1ee512946a479879a52e89e62a68d5256585b27e0479b400993a1e699c5641c9fa87d59030b280fa52f813650258ef3518d52640937562bca1e592584753894b21df94c50a1c28666441cb0728245604cd527e058072af9661600c5fa7c057532ab96615cdcaae3d6572b1b1a3155b6c0b2059552b1df952a59ec8fe880565f09d9f3d592caa6592478f2a6878d592c9322b8559f24c9af52a0c9b22a055272a69f81424d00a3e6425f2a4819b27ca2f103ec19a03e825e21f959d097c25e549948e06680fa21f9092567e0fe64e509306680fa2ab952680d9662424959e1749451567d4a627e967a4f65527097952603e819a80d8aae598a2362878ae236989263bc871e51882663918eaa45d95826528862611471f1a9871d54ac262414552703e819a2ab96622878ae288d868a2a5893e2498ef26489525424e0fe03e50771df90532798a96258454741a90767d590521518ea93d3cdca83d4d970fd8ff5227cb7e1e740fb0668d9603e8a2607092067fa993e65740fb365909206680fa53694aa1df80fa5368a96279893e0708ac27fa966229e8a7e09c947662d8f4e45d88624128bf25338962351a1fa3a3889e23ea30632f806265f88e5492c7e22144d97097949236594ea64894d9365c19a21f8ab65cb8d967b892066714d9721f9939313cd9635e8b3911ae02a11a485f2179089066c25e492959e066964a54a8c4e81a9369313d37223f89fa2188aae3bca1ce4dd893e2a5877e3d393623949f9e35189623a4907631390522254f4f0998f4d592d52a584caae582cef28b6559f097959e492552b066952a4e05603311887954ae0fe54a55a31a2a13954aca9e567819a54a98c24dd936a1df8d521a2a13a41b8961567c19a4d9552b21f933d2eac99278547e31dc9e99066c2c206646633bca31d066e0fe1f885de066887e09d933e2ab82960658baa39482762ab94423bc99061468e9243d86611f8c19a54a87e2065a0091f8d52a066887e4cf948e52081e62808da63bca1e61f8552b066887e4cf8aae09d82960658bab52686222ea948d4cfc1da2ab8a06885933d066c2c206651d324787ca285a25e66a419b0669461367cc92884419b3678aae873819a09999125238e461a6952a522419b52091da474819a5234d9f0b08d9d054c7ca0544d9f3679499066c77e2a5893e09981e62808da60664d9f3678e3e518959e5234d9f21f974e6408d9e2818aae653a1b9567d5821a6917662c559736a85d237a524b492825e63b959553fc862652524b0b0909139fcd5239f509309794913dac81a3024f4f391909262d42634189075097cdd2097826262e8aae2878ae280d81c218399da598824e7d9806207e80ee656882a159855e40082ea2e29de22cb8da13c9dede0d349972c78b2e373999525ccb2e2c987765ca4263097887e09881c21838ef61d68ac2091829666380622998a7e5928109098c87e09781c2098860e1d699da0188d7e01f998e13f84fa04e802a04180ee289a0324d097324ee85da71d9b6a50c844670f488b279a1c9219c8f633588e9098c26253a473f0418e99151ca422264263097860e09843cb07c960a093426309781c22a7886608686ea21f8f26188897219d873e1ab83ca159850656889e63548e3e84e91762fc9f26222878e2589ef20988f4d0f2c87e07089725988a5609d8dd2502899615183c9265d8ae1578c7e2654f272198f6a21f825e070998a67680623c9856615b924a19d8506219959e56889e653f95825f696da84e9ffa83355a336997125fba13a17681ee7ea559f19d825e2a7a0322768a2653699b62fc9582258877e601524b1d184fe13e813a791802a00e8b022c2834a14c81fe16f4f2709781c267680622a7886621f8dd23518f261d1924a04894da27994fe2fc89621df95824bc92ee6018a2664f824e07c8049560c266390888953fc67666d524b19d973653f97513c9d9da070806213f9e3a04e98ae157802a00e8b0a03b99de14c4e9b027816525cc7460918e9a3c7486709781c68d58ab65cb8a12400887e219887e64e825d219dee264f9f3e183a0be671995a0ba8971097c25e4928f26219552751f9812535551b) (ReplayFast.packedGroup 6 0x7d98fe64b85b251c489b422906226388d51fbc89a3ae87ee80a93a9226c7ee4ea8ad222694e27bf94de80f80fa52e489b22687ee4ea85b228b94de28682c280c937528bc7ee2ef93a9226d4721fb93aa0b097524dd41771ed814205d90391fbcaae81d94de7d2945236a85d283f94a627e905e5388eda63e85b2827868238fa13651c9376652917645e918207a904a3d88f5a06582361ff87ee1fe903228b8a3a226a05163ed05e5389f4a514906245f8795417e076537a0fe52989fa2ab9f4a5148daa80f8ae658294ba26b8a1e53288fe7649dfe4dd87b6218867604f81ea234905e4188ece421917e63e5f4b81d94de47f91fa083826a63f9d9277f9f1650b867651c8da662d8ece3919186404a0364dd85ea82287321999406538813604894ba64a815a532903a83f94a534acdc27d2467b02f834916cd45282694de11b867a84d917e16c90624ea8d2a4dda09f07da00277f88fa24c892604fa0fe52e94ca84494a534ac666514867a82694de174a13646190121cc917a3fa90a607a8d2a6f8836e4f6609b11ba0772ab9e0511bc46e5368a92514867a39086221ba99520b3937607da10e070824e77f89da28994a681d86d5822c4da4f6607705894ca24198ed11bd4da0b39376185846d81bcf06536606747f91fa5019f633f1812e0489f61800ca1e8475f772b4a002538995211b9a1707d8fc70708d9f1859f7511bd4da65482ce4dd81f677f813e84394521a08ed284d917e3f18a9238f8e621ba94de3c389f217498ee65288fa2f6a06650b86d6601966252e8a52685846e24294a511bd3da136831a367846d819c48e12f8d19816d9de5296053501813652e60431b2a10d800d4da80082ca7a693a9777c20e76440df07e80de777603f04d940580ae2360b09375800c2ce4dd58d709a82ce7fa9375396c9323208ef22aa8e923a298d629d8e597fec91a76fa17e8ef8c7a2ce5fe73638b6a3895fdf08382b16efc9028de9bbe42a5fc30f786b20f85e8b7a291017ebc49e2f19e69312c94e2548a6a29b8c497ead3764f680ca5295fa32dc87a979dc88e1fd8789003c00e0684d632579e9679d8d617e4c9ae1679f790eccc1e0ec5f8321090217decf2a0d380ba2755f4778783050c2c48e12483094d2d34a7c8d3024d18eda4ce5f037c09f225f28eda5e35f233b78ed65e45f035f497ce3b897957bee4f2763542b23094297b6cbae0d5902d097ced60975bb324f9e092efceda16c45ab00a801a03b430b1668fbe3818bbe16a8cea131830a187823e7b683fa19b430b3ef85aa33a830a1315a1f3b28ebe53a4d3b00a801a03945ab1668fbe3818bbe0189bb21318d3a187823e687883e16a4d3b1668e062ef8d3a8df883e2c28c0934ec73a34545ab34e85a9687c59a3818bbe3028d3b2c28dcd16ac59a3818d1616aa37e34b8d3a0fd9a1d6ecc59a3818bbe1cd861e08f9efa1009ed96e6db9a015805e6ec5b9b6e6805a6fc5efb2ef866e7b6cdce34ecd2e34e85693efc5a210a4f4b41c809e843816905ec05205e80d1051c1027b381463d28fbd3eacfaa3f09ec30c9800a0eb5ebb3c2a2d9453c6c24535eb763d82622345d8376088d17aac9ce2699fc17a7c09e8d45e9b09a9fe9760d05a4129d81798c24e8868245797d35677ec2c24e258f363c936577adb221fe9d31776c0420098139008c03e008813921cc87223d5dd300b803a05b5dcb1ac9bc505ec17a0b65dc727c9ef9760c77e2265ccf09981ee1a382a572acb422e9a4a5728c1f667681c277f80628d2a1ad646cab66465c772aba325310cc420f85c6b362a26170fe32a07d81be67d4e2f09d8e2d70acace09a9a5d6dadb6a1b95c13180a04d6a1cdbe36e8b3a35a9a852eadf564158c9a2ea8ea52bbca1a2bb47db23988ee1f6816538aca2a38a5c0f025842e0c942b709a82b56f8cdb61625bcb2b093116f1c4f21d15bbf2a3a20d63bcdb63b4916d28fcdaa17698ed05dca4628f81760a95baf3ac9fe62355bab1fe87896e9c64276d5b97186a3f96dac61a28a81fe76c9f6a370a0927ef854a94b85b9311cc460f75b4b16d8dca6d15a5b69685656d1e54a0955b437fe87956cfc276049813677e5aaf3b99f0d613ced23b0984d60bcec260b585b6ab8ede616595b00c803e0594a7b09d9959046ca7a04651632889161684c9de8c3593f371a1e963dc9e263d427b289993d080c27a0804b633118b6166dca22893504307aa11940ec8fe8524e9723f90392e1c6ba8144a8321b8e524108c822468a826848e962e199b560bced260b585b3b498593a0ce3e3a05aaf3b098596a7c5d644c509b7c38a228364d4f3538d5a4264e5b2e188b52a0ce5a3288a816a4c036010877205988e96a1cbfe3895a6f3c086121d24a832b2886e2468a828484bab2408ba9680c6c668083d1548c5ea1799521300cc0269b5a8301d8d9569ec6aa84e5a7366693f569bcbfa2ce5a5f253a259696e2521575a47320892e22d47bf0bd87bd409cf524095a1f7918569684caca))) (q (q (ReplayFast.packedGroup 6 0x45b5bd72ad81c68c95bc777f8ace00d804226598fe05b5bab3548da68bd5b6b2189eb56d1ce4a86348832b08d9a076898222088ae3a248cf8ec8c9a42a90567d5a18a2335ad741a905659e5a6b27e8d528b85a673b486863154c3b0769e2921ecc3a21e498f2a389022635a071a58c9a3918eb5215ca2221555d71a586aa57559d72d29ba9674cbae308844a7b059537219c4e1119b7962ec32690b8be5568cece3698eb1538dd66724844a71754df2a68d5280954db3b094e5367cec252441b307c81b236754cb87f84a68ce52a302c849e0d0529f07ea1b100fc03200f816d222ca96222525b4a792a22ef925952ed39a529c0fa521548f35992f5514c1fa6aa542f03e93d1501d93a1e853db0d3823a7b753ab0bb82f213153773bfa23547fc1fe183a03267689aa67551fb152a009417c0fa5eb4eef712835a6fd4e7788f8789396d5a284d4a2f31da2ad0cac04e0ca87ef7ac9d8d16dc432327446f07d98a50f2d0567d59e162648ea501fc60637085b5019ce7617b94de019846e523905e4dd8a0201f86761ac86ae1ad942e5148da64ea81ea28b94e20f28eca536a06a3968aaa52994ba05da2da53243cb28b94e217b94de417937611b948e019807e1ab945217786b64ea86b250b867639d87ee44d9d9e3519f9a2aa83c928bc06611b948e01f85ee537905e4dd86ae51481ea1ad93aa1ac942e69e917a3fa8eed01fc5ee537846e5238e76019874e4f691fe50b85f6514875201f8a2e4ea8a3e3fa917a69e91f928bd3da514942e0c68e7617b94de019846e52382820ac89ae1a88a2e3af8eca5389fda53651ff11b948e39d9a0547ee016538505f11b948e39d860e1d393da11b948e01998be4ea85ee53786761ac86ae50b945228f8fea45ea13a47e4e77019905e39d97525364e7747f85ee53789f239d945211b948e019905e62f93aa07b8daa3ae8ef653886a6807917a4298fea80151ff17b94de39d945217693d947ee00e538505f11b948e417806611b948e4dd91fe47e82c64ea86b60a082b68cb82b2041820a012812e5014e7711b948e01986ae17d83021469df61948e7607f85b6372874611c9b4539dd37611b948e39d905f3c294d9291c6ae146865217d9df611c874517bc46e523861201985ee536a0664dd905e29194731ad874d3c7c1d23c7505f11b8f025234df33f189d23c09b9517bc46e3c1948d019c46e5238066536940617b94de1848ddd17bc5ee3ae846e523940601994da3af8da665494e22aa98ba7f6a06a8b68f2e3778aea27694a67ea94ca35185c623e9e0e81f45ef41794de654947245e90a6369940601994da11b948e47f91fa2ab85ee37c8a0227e9376529860e07080de66b45ef4f6806653685da17b945280d9375654d3da01994da11b948e2f794a663ecf0a841547341794de3699472391846e52394068258eaa89c945219d942e17d9bc5635c6c2681505f11b948e019a06d412cf0a84b486b0a5818f074818d019c46e52391fe47e80663b08eca53894de1848e85019d47221a9452825917a3fa90a636d86922b4846e5238066171860e18493da4dd94de570a08e07a82c66a7858a4ea942e0de83620db86c213e9bd66b582b601a9071019c46e523806650b84fa51c886a514a09645e8fea4298db61a48f724ea81ee0b19376070875a3c094de27c93da1769a668334f731b08745019d47221a9452825917a3fa8692019937607a8eef6a793d921ac46e523886a07f846e52385f651c9fce07099da80c93aa6628a261a699d201986ba50b486b21a937539dc46e21a948d291c2c64ea486b0b19fce4ea43cb0b194d9019c46e523947201994e239091fe47e860e070a06653783ca4ea9f727c1a34a8c994da2768a2652e8a86369886a52943cb81994de11b948e6768062070860e01994e251c91fe47e940604d812252e8a9e29183ca0124a4703e89f211b948e18380de529890a2b690aa7d59a19019c0665378a46369846e52381f662e94da47f91fa80f9c3e8ca9dfe52e81223159f3205694c9291ca4611b860e5234a4711b948e3bd846e523874e11b948e62e94da80f94ba2a3947201994de27c84163918da61b9916e242a059019c46e52384161868eee0199b6a1d3406711b948e28a861a07d824e095806607d91fe47ea03e70f9dfe06b812224a4a2f69a934271947ef7d587ee3f9846e5238da662ca2723ac8a4638e947239d945228b93aa62f86b60a093767f8865939dc46e52386ae39d9d0128bcfe63dc81ee6f884620a947ef11b8ef6523446f1fb94da11b98d6654498f3268862261a3c9235ca2a81745b33218ee661d446f53887ee23594725368ede19985b250b868611b94de62d9186404a08a1cc85e64f6446f53887ee235947211b94da2a48ede0b293aa0839dfe0b3937619985b250b868638f91fe47e8dc21829f6a76c81be06b809e012814e532a3ca45d91827c990ba426a3b252948d71fb94da65482ce7c59f764dd45b31fb99521fb94da5388ede0b39376) (ReplayFast.packedGroup 6 0x3979c2a2ab9a5d782c8d2083a19d77edefe760c2ce4835c6b07aa2228255bb31db87762af88b5697c2ce4d159ef010803608398fe05b9dfd5efce525ef58a31df9b395f1c2761b657bf2b3828269757bb2b1913d459cd522a48ed627c91655ecdd9277f86c28d457ab8439dfe1b0816d5e9cdc22b3820e66557a318087495e6ca6e29889d55dbcc122d68c5e787a3e957aca5a57a56b731f98a15acc48679a4adf2aa8add402d00a3f04b472d187fa7a555730fa8625559c8a65014f672789f0a63d42ab1fa82aa2ab9eb93cbc41232e8f110aac26a1fa8f0a0aa82ae26ba22d203c55238842ab1fa8f0a81995721b082aa04f87ea3c2975a171a38284ba1061af86763c18aae88b97420a59566276a0120658f2e5ea880e7ea943a62b9435203d7a2203976e5e697ba5ad81ea2f78f65203c80e62b97a5203c8062038bde5ac544734b944636857ab5ec97aa62b97b55e8d7a25f197be278880555cc7ea3c2a12e2aba22e26b8dde5d0556f0419e828d448071ed877e218880682188d1559d56655a957255b8a9621887b676057671ed976620147eb1ad86c250699fe1fa4f6318381cf073a0491fadc6a1b087ea3d8935a1b097d250e86c250d86be1b0867684e8da645e941642985de479942367e80653d8c6be1b086765dc97ca55d9bb25f347eb71a86c250ca32a06586be1b0867667e94164d68db639189f607a806650d893e2a28eca17798b2636916e652917645e88fa2f68bf23d8908625987ea67b942171acf021b086121d684fe4fa55ff57f876e8f05bb328085de3af9baa67e97c157fca0e57f57d33b28ec25f45b4708a98ad1efc60e1ef59f73af9ba9434c2de2eb90d15d1daa60da9bc140ec6121d64c571a88c553bed17e4189679266d4123bc94123be903a6b19efe4d5940e88b81ea36a8a0226b9dfe04f8999582c1621b5499b8e0806624f8aaa2ba88fa551960a84b94024ff87b6218899940ed03a4fb4efb50499d65049efe79793f63be974540ed41240e98fe7bf8ef25d14e972a58e9535ecd7a6d159d72878ae540ed03a80d935540ed412675903a77e59d7504903a4fd8efa7bf97472b4938a84b974540ed9d64fa86862aa9f165519efe3bc960a84b940e4fc94024ff8da63919039675dfce4fd575b28797573c2a22d5d1c17616b93fd564c9366bd555b07d992d551e0fe4fe4e87058a0ed2a9deb28fa45af03e940d0a7c5f616b41773ae8e8605da1064fe417705d8e863ae8aae8b6940105dd7563a1829e3aea2362ab81762a98ebe3b38da655693f65d695921d384fa33d86764fa8e9238e903905dce862ab975627e829e3aea08226b99f64fd8da6817959284b99d65d0874e13e938a19d93ea07981752a9ce865d195462a989325d657473a18a1e5d58eba81c9fd62a9974567dcece5d557473af9745675d3fe3a18eba84b587b38f976336d86a240e57575d5940d5d6ce863ae8ae95d5e1023a140db278877e23f87b6036574b4ff890a4fe573f2aea2a557dd45203b4b8707f854a16e425707f82562e1a5494a6cdbe2fd8e313a1ce865028ec2504529707a9a9d1d5c4fa1b087553a1d73e57d93f64a692965d6829e3a1573f57d8ed24fd55f75028eba0a7875a71a95f50cfc33e4e2573b01499d5085c036011821666547bf07087bd57edc1e6d7844671b555316597750a7ceba5549f2e0a7555357e93f63b4973a0a78616554573b50295fa0b393f557fe3c23618ab26aca159075c6c207555fb184829f0a7940a57dceca503554b802a32a1b94d9313e8d91550c9228844b1b2db8da22c68c090a7e0523ae829e1baa236187429f81493f65528eba2ab8aea23ea22e27689ae405a2368e0904a7ae97424fb93ba55097565ce95fe36a829d550d3ba24f973e36a95f6550829e53d55f736a93ba07aa0a257d93fa36a93ba0a7cbde0a755f757d95fa2f79e095d0c26a67d80720a5573f555976261e973e5d0974a0328e971df8e95552d40e81493ee3ae8aae2ba88fa4fda22e27689ae405a2368e093ba36a904a582a07e4fe8bde0a794f657f95fa07a80ca6ec429f4ee81ee019893e81b95460a7954981bc93e032a06d81fe32a07499f581bde0a500605317da0517c2df0a08d606723ea059817cebe504605b2ab8ae95d6cece3b49759814d40e3b393f580fd6be5ab8ede5ae602b229862d809c8ea32d60172dca1b962ecba60dd809611198b9801c48a92c5fe327585a23c95f9b2e99f9933ccb9a2fa90d63e9844a33c5f9b2faa42e5455f774278c9d125c062041996612584d224481397a5c05a7a5430b33483097dcc0a208e80e5134c48e3d2430b0c284d17d2c3622e9809690c5f071228349145c18a1455e2f01e87a678b9e797b0cba662e5eb701ba231409d02606a5e2b4378fb5783c95e01681a70628d2606953133219311740e23a0b65c6701880e970fd4529575ad76b598f5290e13e2754a3736d88cd28cceca27c890628ca3c6415906242a917e2b68a3662c4a3327c8da62908a32)) (q (ReplayFast.packedGroup 6 0x47d8a8a27c822a25a8bf244e9d9e471422b2a2813e065822a8d2898a338819a42a899236a905644788d1262c90247b48cf46a82fa23392e626282fa46a88ce11b91f607da10e77f867604f8baa28c92e92ead1aa289846e37497a5233d27e11b91f62ea922e36992424c28a9262789ae28292f6233992e4aa52432ac97bd48bcbaa1db90024964bab11b8ad23748baa5ef8f0e477922611b8b2e3748b0e5ef8da2019927e11b8d5249082ce4a0966248b5283556919d2eacace44f846e47d8da64a18baa4c29a664a092cd2ead27e47d846e27c928635590aa7d58baa26b99e54a1cb2e11b8dd22c38ace44f8da22b48f0e2af927e4cb92fa4c88d5249092b64a0c6ce8439259490d1f62c98b1e1058c9a32d9d89459cc9a1a18eb12eacabe2a18a5649f846e27c8ace47d8da644f91664be930a2408d5638f90aa45b8baa19d9a724aa51672b3913e11b8da62a18a5649f89f247d91664cd932238f8902699916e4b086766669291459c46e2b3913e7c58ace374899607d82ce495923249085d2459527f3b2846d449c0ca47850b723f91e13a9cac61dd894e2aa912511bc46e483a0764864d2b62a9325262c2ce48d49872408a8e26289922b690b6785446f34a846e48643cb2a3886226183ca3a990aa2628ad949bca2221445ef13f9a6d11bc46e0be91ce47b926e3c091f62408ad21db91aa58195ee48990023b08e3e36485ee33891be2ea90a949bd1de11b8c5939cd13e4894d2b486846e39c8d2a489846e58191a934ac46e34a8e7331691dd34ac46e46a92622b491f639c91c657b86ae07f8d2939ccec22a4a01e46090ba8ec8e72478446f498804200d846e010803649691de1ada33e1d5816d498c2fa4734e7324b8e71397ced23b0930928edf1626548b732686a26e3446f11b955a05b42fb0be8e5d1facda627c8e463b29a610beca3a47d87ea22d82fa3c28aae2ba88fa5d7884a4128066478922669a91ed455d27e4a1928269a928d0bec2fa1fa95ed22dc2fa5818a391faca3a5d6876e40082fa47d8da639182661db8776483806627c8a8a3b2893e66c9bbe686960623e91ee45d92262af88b67c98d5245542fb46a8a3a0be862247d894e01080362b3826a7f3926249b97b21fa84fa05b9dfe0ad89ae0aa989e25c8abe4ca47eb7f3826a2b3862225389723918a862ad8abe25b932a1fa87461d485c63ae8da64b592e24d1932e1a4a4814b5d2d64b793321a49ba94b5d7fe1a492da45992d55ffcda66ea916e24093214cace465ff8da63af9a061a5917a46090a642e932a4b7898e4b5532b25b932a355924e79293314cad2424ca9d9d5ffce464b893464cb86923b2898d5eccb2628e8ef6635862201083e62b0a32a1db80261dd97b20ad82aa8c197fe6919dda13f875a15384115ffca3a3bd8026010a3063a298d600d8b1e7f383522c98cb68ca82fa47d80ea15697fe46b8c9a43b57ff2c78b0e30257b3010803605b526f28e80363c2926e88b57ab25c9fda49bc9ae5ec526b2a28065498cb8628eca3a498a0fe483526347792624965267282a365498ca3a47782fa28997a6316484b1db80261dc80362858936212525b0b3919d397c2fa4864a3b477926e47882fa28e8eba3bc975e496921a2ab8b2e1888b263979c2a2b48026011804200d92624cb80fa49a52632ab8b2e1888b263979c2a2ef92626459265496caae2cb86222c98e5e70a81364964a3b84b8a3a88d919d28eda5e2ab82fa47d99ee88b8aea26b88fa77f813e48689fe1ed97aa2348a3a21892d63b39c695ead06245f98b55e9c1f66f1526f478920e5ff91f649b91de0be89ee35590aa7d598b6486532b351876e4ca8d524c8933b0769a8d49bc2fa3f8d1de3b38fe24ce484b039884948fca0a627518f35492fd2a8c9c61568aa1382c20e0ae4df312e816d1e0c9de67242fb1e091de37c82fa46a91be1d5cf02184875537cc2fa37c91a90bed18e0be95ed37cdfce0be919e47d91c607a8db6681917a3fa9a9e46b4b8707d923d0becb860be8df2070861a18880462cb857214c855e1599e3a382875937ccdf22e1523f01080365ea4b871e091dd0bed1c60098b0e38d812a79182f9095cf021868a2a3709f6a0958b867ef518f1e08f06477478349b8782467511f21892d51e0d3761e04db32a7893e1df89e2650904641a889636bce6a25847834838782316c2ca46a47833b4926e18891f62c98b2e1e08e623908a923979a1619f826a70a8ab62af924649089de24088622638d5663b916e48b90aa48c89921b4905678247833b48ace49b87824958e364b8a09646090ba447876e33890024cd47833b4926e47d876e1d7a3c2685918e4918e4619f89de2a2911e33898ee45b90aa48c8db236b9f565e98eae8f28a22325922e48f8ee61b49d6e1df87824908afe32090ea3169d7540fc77e27a9ad659e822640f511f47d890623e911e39c931949bd26e697c2c246a526f2cb86222c9926e3988e5e70a8aae760526f1888b262cb82c277e926e) (ReplayFast.packedGroup 5 0x6019261085d75a08a829a11b8dd24988b2e2c782822c3975e3688aae0a78dce2b182162858f5a47d8026010803603a88d221f90b604e8c0a0d3915613f8dde1538f11234d04a47b48cf477828208a846e2ef92251d7cc866f242fb2aa8e5219842830a0822a0be82ca48342fb08a960647742835ee926108ac2fa0a091aa08a92f22ab826a2b3894e25c875e26b8ae51d7c2fa0a0894e46a8ace09a822a4bc8aae25c8ef246a826a0be822a0a092f22ab894e2b3897211b88ce48d875e4b985ea3b39c2a38e9d9219d98b245e90a62808da637a8d4600980421f0e3063a2475f46a82fa08a82824bc8aae09a8ace25380365ea4283233822a46a8ace11b8282493913e4d188d27f39fb24b789ae36a85de62793321d781961e1cebe8b3475f08a828211b91aa2b3913e2349fb226b989e4cc9fce4b786b61ba9346233924e46482fa47d875e3d6a34a81193261418ebe35485de28098de3258e3e2a6893e36a91e6238913644e878625e9f261f09ef225190c9234c28208a91aa2b3913e4d1846e233924e2808dd24c09f2217a88d24b78daa26589824cc9b4247949832b3913e4d1876e2ad89823519b42565499749392de36a930217a8dd27c89346065a2ce0769331234df1646a428346a9f160a0484b35498dd0a0c8d211b91aa2338a3a26b82823a9964a374876e2cb8b0e00da22e212989e3ae8f0a4bd8da24bf923a4c292d23599c6635490426cd48d311b88ce2348dd21ba861d234c46e23391aa47d8a3a26b88d288b8d0684748d35d7964a0a08ea62ab8ae223e8936630802600d80ea2cb8dd22c38da22e18ece2b38f5a065997619d86ce26591562ea91262349afd2ead23239692452e1c5ea174923128ed1aa010803664b816e629499749593364b892ce369931a24f81ea32687b6421917a56848cf46a8ace11b8dd207d88ce2658a1e28e499746a88ce62f81f608a8ace11b8dd247d877625393023698ece7c5955a7bb92de26592ca19d85d22768a12289916632693324c5917e6ea90624d1967a34a48cf46a822a0be92f22c7846e37481f62b38a1e6658b2e373826a07d804200d82b20ab86d205b422b46a822a2334993171a0b908acb860be822a473497b36a81ea420497725d855a25e422b1ada33e7c5822a010803605b846e13e802600d80ea3748b1e2c387460d38c0a46b8f1214da316791422b08a8d461db9266498822a11b8ace234c0663548e7108ad23e467806649886b611ba33e7f3927e))))) (ReplayFast.packedGroup 2 0x46f4f78ec24f9429f3e28fce139428312ba44d08ad67659a8d5259c4217233822a08595ee0a79262597821609d828208a846e47d8026010922648391ee0198ed627c898a35586f242a81967d58f5a295813a8b49a7a46f429f))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,18969802315268),(4,5857004023020260356),(8,53565603),(15,27694548623),(25,108628),(31,8774197058561174),(32,32936921749),(53,18151616032777),(54,2093335735418264137),(55,27026076295),(61,52506761),(62,8812358572575),(66,4511425704498387076),(70,8424348892370575),(74,114349),(81,3910831606341126),(84,1125845420372546715985028),(92,27694546063),(93,88193),(94,2538021812703750),(99,13357122403989),(100,12252776573075),(102,1182775522677467684920),(103,66431689),(105,2237908869945502212),(108,65352339),(114,24736239749),(115,28636689046),(117,7507628783387807),(119,7507624615810182),(128,41756302),(129,24602290323),(132,6838365632402564),(133,105667),(138,2328764796420014506014),(145,24736245896),(148,25952346175),(149,17142070472345),(150,4006951485453719178),(151,2256065247200976952),(152,174927),(155,93843),(158,27017947271),(159,27824827531),(160,32126883471),(161,49099411),(162,6838640511356036),(167,39342596654),(170,25954172462),(171,21381065870),(172,25543128214),(173,49888910),(174,25543126158),(175,917894696594268122326148),(181,6605672566814),(182,39209685029),(185,20493045880330),(190,34016163501),(191,39217811493),(192,29175936695),(193,39217809924),(194,1168576905856796413467785),(196,4367839247170372770),(199,10347922430381574),(200,10351222040580135),(201,10351220965264902),(202,1840990801406741001),(203,4511928658193945),(206,3284789289625914500),(207,23126945889),(208,24473325190),(209,30917876903),(210,30915776134),(211,30917873286),(212,15829952974470),(233,20486200776202),(234,20492646374443),(235,20492643227146),(236,20493049026058),(237,10492234943714826),(240,4475465347226697774),(241,7858231651104809),(242,2310143074791104077),(243,14043917932164),(244,2125489689980095513754),(245,12805221734026),(246,16105367754923),(247,16103756617354),(248,16105367230090),(249,16105367754378),(266,31320526473),(270,25012239903),(282,6903389177123722254),(283,33881653800),(285,25684435627),(293,12186880646793),(308,3717205771950822020),(323,33470902448),(324,8531072653024930),(325,21043878585877),(327,13287603134125),(332,16655125669522),(337,3147479865665548224574),(361,7190414955151935),(362,52500105),(363,8737561233103391),(364,66450093),(365,6597182617747481127),(379,33470905517),(393,30646815369),(394,32123213455),(395,16039743163012),(396,62236869),(401,2309849960702910756523),(404,25550480554),(405,172869),(408,17419641141421),(411,31317904009),(412,31320530087),(414,30922333351),(444,4406374609231892),(446,3912343030603268),(449,4402422453604756033),(453,4619017030480200200),(455,6768205708164639),(463,23395376777),(464,5782117830693),(469,33470897823),(471,34426156717),(480,2309931074535594569),(481,4406377427791892),(482,11406618723912196),(483,23381431069204),(484,11406619798702596),(485,51303973431),(486,1182847685960446284344),(487,15696548434117),(488,14595962014340),(489,15695473642116),(490,15696547383940),(491,27425574532),(494,55915125),(495,50677401),(496,17626207163524),(497,14256690570497542),(501,4439684908055109270),(502,4294759446740548746),(504,7085755747341444),(505,577219053496151985912854),(506,4263987181024815),(507,20285677914628),(512,1155104911853104697926),(513,813190783305485917192),(515,4620463863264015013),(518,4439755275993715350),(530,4406376354851384),(531,15970888681608),(533,8776879538801800),(534,6838846670838916),(535,14685849613542426),(537,17688741645454),(538,7753918981947034),(540,16386830994574),(541,2198916836179791387780),(542,16451657373322),(544,67238613),(545,8811240487490714),(546,1182775522675853127700),(550,2010854102992199558378510),(551,16315023724741),(557,4294121644736929294),(562,16037322251431),(565,17419498767513),(568,605618015212231013468216),(569,16383207118022),(570,14321487285390),(571,16383207117966),(572,16383207115918),(573,16383071587470),(580,31998188233),(586,3500503231390880388),(600,11970670340647492),(601,11969020535539732),(602,11970670340647444),(603,15421656855129),(604,4547454501514998938),(605,15147331848357),(606,7444209951776992793),(607,127701),(609,4511792034520653),(611,2310142179021192239),(612,14863981638165),(614,59070588),(616,2310249386379098174),(624,53565575),(625,30254925972),(651,67238629),(652,4263985434360846),(653,2309262226120535599),(655,10915477798539807),(656,595841864647958121852769412),(657,25953136303),(658,577218729236978143343638),(659,16861822276773),(670,12531010440324),(672,4565397637255755418),(680,30254925989),(681,20285677914633),(695,17626202222800),(696,30256771280),(697,66437848),(698,34418833616),(699,34425127632),(700,48883879500),(703,7011619336587609122),(710,8883537141147848),(712,17350658479828),(714,31586864777),(721,11407790846519817),(724,15971963998916),(728,27295046827),(734,14664677542548),(751,16808968735),(763,24755145314344),(764,213845),(768,8530729728574626),(779,8354875116201114),(782,64073941),(784,17273598334602),(785,13973452838538),(786,4295746193206367394),(787,8918513877615778),(789,2310001441532833327),(790,26213925441),(796,25010198699),(824,24206461151824),(828,1025689331325168799241),(831,31455797931),(845,6556962062936210),(846,39917193),(848,17212950832818),(850,32939022533),(851,3728498226572526126114),(853,12393708110519885),(855,13097123768985125),(856,1108916346948230064644),(858,4566420599288202402),(860,32125832838),(862,66447031),(863,27426903684),(868,34410428079),(869,27425327748),(871,15418966473280),(875,3138274755487652162116),(876,610339731838715503605279),(887,30249676973),(889,6904026559683809368),(891,1958964517782580133918),(892,8423243593356422),(895,8705408049162376),(898,25549422222),(899,62216357),(905,17625670340792),(906,9024343486066841),(907,8812405492381362),(909,17140997254809),(919,17343530992225),(925,3523669570898436),(926,8600133716504724),(927,3507191623460580272700),(928,13378874292353084),(929,27832180383),(930,34426185964),(933,3102076522762760),(934,11978432910473),(954,34022474448),(955,3752846776486359593),(958,26334344288841),(961,65389249),(964,8174891275718697),(965,203559),(966,17419646122157),(967,25550476421),(968,8881879927550522),(969,4006810749037784198),(970,52260007),(971,2207562549546965864489),(972,16311526184591),(973,199475),(975,203529),(976,207625),(977,11439874102266884),(978,7261056580260484),(979,4169151857939541654),(980,204565),(981,27432946341),(982,57767572),(984,28639048342),(985,785376304128700459016),(986,1173420042735694469767830),(987,22280833894933),(988,13287601299103),(990,219935),(991,3753896878680609340),(992,207649),(994,201509),(995,20075359522853),(999,10384342939601924),(1001,199463),(1002,7317582353863036967),(1003,187205),(1004,201515),(1006,10317281478887464),(1007,17005032066697),(1009,65352342),(1013,29576481434),(1014,4241209726855632538),(1015,4041992640100859950),(1016,17072546218113),(1017,211767),(1018,215863),(1019,196407),(1020,203577),(1021,27425592964),(1022,15897598187146),(1023,16241463478312),(1024,55937177),(1026,188203),(1028,222017),(1029,34418833609),(1031,201541),(1032,2273154701721233337481),(1033,22345110530564),(1034,207685),(1035,7015973801487),(1036,15102216357055510),(1038,34425111216),(1039,3876132708717081),(1042,59087553),(1044,11971017158466116),(1045,211791),(1047,2069716404444506119199),(1049,13479879285156878),(1051,196437),(1052,20438651524),(1053,11971017158466121),(1054,219989),(1055,4511848055745124499),(1056,14539266403634198),(1057,14820741380344854),(1058,14680279306769434),(1059,14539541818414106),(1060,188197),(1061,7083676930625537058),(1062,3509375628426553374780),(1063,199535),(1064,208745),(1065,215929),(1067,12428548212038212),(1070,220001),(1071,32125832847),(1072,201581),(1073,39220169237),(1075,11980319313541),(1076,7335878853892539431),(1079,203625),(1081,20493049027627),(1083,4295601049061874729),(1085,62217387),(1087,208749),(1088,20492642438671),(1091,34011454147),(1092,25030561684073),(1093,32936923333),(1094,8385998717784711),(1096,203637),(1097,13770078564873),(1098,6732192562353286),(1099,8670639898856598),(1100,10911011032551958),(1104,1016519721563463126084),(1105,12527377613369),(1106,7894104549654047),(1107,14250881662618),(1108,65389264),(1111,1182847685823949731896),(1112,9024342274187465),(1113,13449242089390639),(1115,1182793535769634971710),(1116,17281394518724),(1123,3825926647516031552),(1140,4187377981426866377),(1145,6777926045398510136),(1150,34021406387),(1151,25953922713),(1170,1097584900187107843707012),(1174,26212352577),(1175,34410426541),(1178,55624285),(1179,8776878598490248),(1189,21310432104985),(1190,17625666924728),(1191,27824829063),(1192,24472538767),(1220,17626200897197),(1223,4259643996797229732),(1230,64072388),(1231,30254930120),(1232,7825802244218023),(1234,8883534312603777),(1245,65389209),(1258,16378903742094),(1270,1050361397102347095970438),(1281,14045668520580),(1288,81492),(1290,7259952758676495),(1291,7186424264675359),(1297,8883537412729014),(1300,4439367835569164935),(1308,17618139181215),(1315,3826243866034473536),(1321,3681701507733946399),(1326,3681703570264342592),(1330,3500962348770598532),(1334,17072528882296),(1335,4406372993367100),(1336,4620071603609303087),(1340,16933634019990),(1343,14680278366460442),(1349,10351220562611727),(1350,28507736741),(1352,7188073526886969),(1353,6849983638756688443),(1354,2183831177381321289),(1358,23395376774),(1360,31998186697),(1361,59070536),(1362,17411710999700),(1363,13483597802805780),(1364,16449639111847),(1366,25144671897),(1367,17624046330027),(1368,17618138128559),(1369,14389265904260),(1371,14183638325391),(1372,15691842144905),(1376,3848456388750651717151),(1380,59091657),(1381,6777925769841639991),(1382,66450113),(1383,59091661),(1389,9024613790093509),(1392,8741145934869076),(1396,6556271620414504),(1397,12803045613096),(1402,34426181787),(1403,30115967007),(1405,2272956331817724875396),(1406,3176526907431739439),(1407,17626208512674),(1408,14183645927050),(1410,3735749041336172175),(1412,66437839),(1413,51206309),(1419,12806291751487),(1424,8738252460667415),(1425,34011449019),(1432,57767577),(1438,22967089928777),(1452,30916562575),(1453,8530935482505890),(1462,11979644804746),(1480,17350652920360),(1481,66443477),(1482,25146777261),(1483,29583836825),(1485,59078292),(1486,22279223282185),(1487,34011454148),(1488,15145710468758),(1489,2996169743511343652),(1490,14045661938257),(1491,59091652),(1492,59078297),(1493,59093185),(1494,59081369),(1495,59091651),(1496,4297932587429423),(1497,558052381683405743467528),(1498,13218612805151),(1499,4370504641169929),(1501,32125836455),(1502,59088585),(1504,49018590735),(1506,31320526470),(1510,17281662946454),(1512,9020487663181977),(1521,13219822910619),(1524,8883527584367150),(1525,22454276740),(1534,16248049867459),(1536,29039080084),(1537,53835417),(1539,65367705),(1540,3507191623387966636603),(1547,8880231465402952),(1553,8881057728362565),(1555,8881056099123796),(1558,8883530000298081),(1560,25953919129),(1565,34426188524),(1566,4403485703695919),(1576,2364718857424806908424),(1579,8606197251092),(1580,26268052025918),(1581,51302924859),(1582,2165429059816541711),(1583,25953123993),(1586,16447756654218),(1587,13219145481783),(1588,17418830582468),(1589,34410421919),(1590,4265293523480596),(1591,4406377165926456),(1592,14105726479),(1593,8530729735642279),(1594,8531073467243687),(1595,1127002028172003015735),(1596,15418974089240),(1597,23376050819604),(1598,59085505),(1599,48062111),(1600,30917873295),(1601,13238136257932841),(1602,66431692),(1603,49903267),(1604,4403021346264126598),(1606,109210),(1607,109243),(1608,10351839844781577),(1609,2310108301523973688),(1610,8914999500674182),(1614,28641955993),(1615,17212682106551),(1617,27836125871),(1618,2310143831646960696),(1619,4042411690388639775),(1620,4185333223974271023),(1621,17347414390849),(1622,23396695183),(1623,188199),(1624,52499078),(1625,52502153),(1628,1996074744839839223940),(1629,25549692993),(1630,17616928309313),(1631,16315023723140),(1632,4402422449830132796),(1633,16929735394966),(1634,33200091796),(1635,28368253588),(1636,4041992635655683615),(1639,6795940444041697372),(1640,17411173080749),(1641,4475464104235286574),(1642,566865534806481813436712090),(1643,7753916700240006),(1644,1182720738959646815775),(1645,4620461523577443009),(1648,14504770435850317),(1649,7508316108960388),(1651,26887393924),(1652,10505161318092839),(1653,66437785),(1654,50672264),(1655,52784793),(1656,1182847578965163417662),(1658,6597182546201040399),(1660,24473325199),(1661,4406373401263160),(1662,109215),(1663,50675353),(1664,576527182403976295619310734),(1665,26266698544687),(1666,16387099433670),(1667,27836898958),(1668,23380216818196),(1669,65355417),(1671,33881653881),(1680,1155123525211240034841),(1685,7047332818623000),(1686,4548370807283344532),(1689,4158432319144495),(1690,2256062974621686345),(1693,1989816060385804337033750),(1695,104084),(1696,53565093),(1697,2365749662171540320418),(1698,31318429318),(1700,7332601489349790),(1706,4439367835568378503),(1707,17419512419000),(1708,34426178245),(1713,17626202193561),(1725,59091664),(1743,14113043211438),(1745,4406372992578073),(1746,1021786922087167075103382),(1754,785430559880025483278),(1765,9024343482925721),(1766,13491067975685),(1769,8422214419961482),(1771,1182721195461249104910),(1772,31730014915),(1778,34426181819),(1781,55918233),(1784,10911423485725718),(1795,10351221367918095),(1796,28639063705),(1807,2272956331817724881545),(1817,26883461766),(1818,2308944878365339161),(1821,59063956),(1832,25949191833),(1834,6489025786398395913),(1843,19661703626254),(1856,43638870053),(1863,3753896878814827068),(1891,20079519484420),(1892,49888918),(1893,17063668138561),(1894,17072545414264),(1895,13238136269205017),(1896,25550470806),(1897,15147331818117),(1898,12885122159762475),(1899,25030561155115),(1900,33468265096),(1901,16448965138058),(1902,1097289300864635915751974),(1903,16247378778820),(1904,17418838718651),(1905,1182775521852833964088),(1906,13288006049453),(1907,27836912270),(1908,27694540431),(1909,11687544483519044),(1910,53577388),(1911,49901215),(1912,13353362459780),(1913,8425243860378778),(1914,4618591518413066812),(1915,8847113526539938),(1916,2125489689979423114394),(1917,13081847623334),(1919,41757838),(1920,15489719176334),(1921,65389276),(1923,4370915757680149),(1924,20561781114956),(1926,203557),(1928,51730597),(1929,203589),(1930,185131),(1931,16798207543956),(1932,23801450149),(1933,199467),(1934,64316069),(1935,61167781),(1936,61170341),(1937,30646815364),(1939,6777820214174445081),(1940,52089347112),(1941,156455),(1942,20280848440360),(1944,7613593002780804),(1945,156453),(1946,30915776143),(1947,187185),(1948,1145665438431517629480),(1949,5840507096467247620),(1950,15696548432516),(1951,4439367835568381575),(1953,10703685583397416),(1954,3736558609911311),(1955,185137),(1956,26268051733563),(1957,11407790176242197),(1958,66403993),(1959,27694538377),(1960,4458087161577702562),(1961,66401428),(1962,52265625),(1963,8812409389685402),(1964,151333),(1965,16313948932745),(1966,30256766657),(1967,34426189044),(1968,2165429058339360262),(1969,23932512403),(1970,31319215759),(1971,40026002959),(1972,16036111404687),(1973,62223531),(1974,7634448828943),(1975,8142874722520726),(1976,55939717),(1977,25543126155),(1978,9024343486081720),(1981,2255959553416133692),(1982,2003119425784651268),(1984,4548369567645762094),(1985,16454871502470),(1987,17625670849208),(1988,196477),(1989,49114783),(1990,215893),(1991,17137095488148),(1993,213885),(1994,8177645703238280),(1996,6836921314907270),(1997,4406030335506487),(1998,26268051992095),(1999,55915673),(2000,57750681),(2001,49015704068),(2002,1895035234691074575),(2003,34426189005),(2004,8668437381475990),(2005,211839),(2006,13484423646326864),(2007,16309915047562),(2008,17137233380505),(2009,59061396),(2010,33468265108),(2011,25952075418),(2012,24869933700),(2013,13694362858331182),(2014,4439649723683007655),(2015,34426189036),(2016,4439755275991592073),(2017,25550483114),(2018,8777776389260450),(2019,17626208790753),(2020,4439649722871139991),(2021,4293623424367744527),(2022,1895035234288684559),(2023,34426185915),(2024,16040144767620),(2025,8777913827689634),(2026,14595412502537),(2027,31317642895),(2028,25953123990),(2029,33202468511),(2030,26881102468),(2032,8246431608559242),(2033,8388131031955086),(2034,8812821709165722),(2035,50687647),(2036,13288006053552),(2039,25549422234),(2040,2051487104609277521030),(2041,17625668504248),(2042,66401433),(2043,57750549),(2044,64072345),(2045,7444104398663094806),(2046,1144845566909757894263970),(2047,57753241),(2048,59089049),(2049,32124522118),(2050,66418324),(2051,66418329),(2052,32941109914),(2053,31326310597),(2054,27425576073),(2055,26268052778527),(2056,6128983214411520585),(2057,2208609392785905769614),(2058,31327619716),(2059,16452052139151),(2060,56716953),(2061,59076249),(2062,14251827466884),(2063,4547522941264616488),(2064,25146769049),(2065,29712021170),(2067,28636704409),(2069,25146769038),(2070,67224272),(2072,17625670340312),(2074,66437833),(2076,34418833561),(2077,127713),(2078,32797451427),(2080,34418833624),(2084,17625667169945),(2085,51304756791),(2089,8918308121838754),(2091,34021169307),(2092,8918925657080994),(2095,55930521),(2096,4406377162504248),(2098,6795940444041689148),(2099,6777925769841634857),(2100,4617535428354661929),(2101,12006683782985788),(2104,39916166),(2106,17419504551074),(2108,17419512441033),(2110,12599194104974),(2111,115401),(2113,67224265),(2114,25543128217),(2115,49888921),(2117,3522841842567684),(2119,59093200),(2120,16383207119558),(2121,16863704746628),(2122,8883537140631764),(2123,67224269),(2124,56966798),(2125,26268052782135),(2126,51304002110),(2127,6836922120737924),(2129,2092772303757417028),(2131,33479309520),(2132,11757088458445326),(2133,2365749485080650286242),(2135,27836125838),(2136,26267105918011),(2139,26268052812398),(2140,6697905176271007),(2143,31595798214),(2144,2236207380934359090338),(2149,6903672443376266777),(2150,13764333998724),(2152,13770376155782),(2153,48053902),(2155,27425578628),(2156,27824827527),(2158,30655221957),(2161,4511425704498387093),(2165,65352328),(2167,41759374),(2171,7753915220167812),(2172,7226149638835332),(2175,3500961729889246852),(2177,28507738309),(2183,13483735240969238),(2187,67224280),(2188,16313948932740),(2189,67224217),(2191,43646994948),(2201,43856009),(2203,31452649643),(2205,17622441763019),(2206,16447085301386),(2207,5858697831980762146),(2208,8388132652801695),(2209,34426180325),(2210,3500820990655270020),(2211,13764332950150),(2215,17625670340280),(2216,33473004215),(2218,27983484602444),(2220,15971963998856),(2221,156459),(2222,13479882648216598),(2224,4511930268806681),(2226,3501596766979822724),(2227,2310249386641485844),(2228,8809381025897114),(2230,34418833615),(2231,20486201562639),(2233,2365748637694059689098),(2235,17072536498296),(2241,34019284100),(2242,7332601490144943),(2245,13081846046381),(2246,1182721196700620333118),(2248,970295055908100901892),(2249,57753236),(2250,66403988),(2251,25953123987),(2252,10315903189158404),(2253,10911423485731862),(2254,49888915),(2256,1182720738959646817339),(2257,17618139177119),(2258,53821076),(2260,27694538374),(2261,55932564),(2262,8177439543233672),(2264,29712021162),(2266,9023448244117647),(2267,1211106722651470253088911),(2268,3735817413582200452),(2269,12393708110518857),(2272,67224277),(2273,12803068969530),(2274,15418168782906),(2275,3428586088799426086),(2276,3428939450392531495),(2278,23099891239),(2279,6203733590430247),(2280,32123738283),(2282,31326309001),(2283,31455796395),(2284,12393708111568457),(2285,9024343484254936),(2287,31058927306),(2290,13449242626260015),(2293,7634449879050),(2295,20149464254540),(2296,31856088719),(2297,14321487269511),(2298,20079519484425),(2302,9024343482921113),(2305,32123735695),(2306,32941099674),(2310,30104637471),(2311,30106267688),(2314,58531465),(2317,10736186660490244),(2320,2365677498128617009314),(2326,11972099985423),(2329,7634449879055),(2330,10351839440555526),(2332,39607098408),(2333,9292596612697092),(2334,53310672933),(2338,20218434833935),(2340,12674015933009960),(2341,20493314315786),(2346,25028816324684),(2347,52626218024),(2348,32123735686),(2349,32123735689),(2367,9293627406422532),(2384,24473325193),(2386,30915776137),(2397,7858231926880297),(2399,13287734988425)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30245,get4 s30245 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30245 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c05a260487760888755eecee65ee5ab32d0a4a9451c6ea45151933b59191604ca9a60459f727999f52aec9ba2ae5a9f0de9ca9686c77268653470139345447c0524474a5f01ea029046ca5e046430b3ef83096a4c86e7fe5a8f643818d33cc37a33c4e2f3948e2d054d822054497b2808979604ceda6045a872d39f4967ac45667a5a6b23f9a69532c2f25325a7b2728dc68605167230846249f4efb3268efa4594dcb1499ec51f5caca37287d5658c8626585a1b2c38b2e686592f1dc877664b5a7773e9c721159b6569ce382019596323fa1513c6cf1a65858931b6962e746584f6138ec66245a671288cb55fac0f66c857b73268efa8f249873268986699570f5ed97ea0c6970d69be3ae4c957af5eb97e60c697055b3c8ea0854f1b17385e25b3480727888fe2014a5b2968a7e3c65a631ca9ce536fdfa69104dbb36f8dba5ad5a5f1a1868a589560f1a1960d695c6861a09771691c68219f97d9686c5121dda2820855a031ed88fe6da4b533018b5167bdd366fd836271259e72888b515dac68619f977d583c6ea1a0976a583565319e85b9593d64e1df965119ec9d67b78679672e3ca53f91751b4c6d27f759b78358969666cdc21b181fe1829f5159fc77e59f46ff74686fe73f599750d84da4f8401b0f7801a791597f6d79f9671b596356185ca54b457b7279cae15e9c1d09fc27e0568049650ce620be89995eac3566fd517f1f38cb5226c862326a3ca45d889a45f4c5736d8c553a3ca5229d8e8d3adc266391869a3ad4a47246973e6ac97a90c0ca4618386ae0c042573c0825538ac60a3708e29095c61a28a929a095593f1a5a16164bc8f6085592303d9b01645c4b279a411f047864525dcf5625d4d2f1688d2d1e4dd021e458f36c89c0a0e49d5563bcd6a3a258c308382ad62ad3e23b39895612d84e61258a73b096f1627ced23b397c94a2ced24a258975bd8eca5bc4dcf36a9dc534bcd2e373585f0248ba68c8585b723843e6d658572f19901608c7721dd88e60854c430439ed63108e915ffd2ca21157fb3858c09495ca9649557bf0bc851276d56ab0178b667be4d773458bba3474ab32ac8e4a35d8e8d144ccb20858511452d6aa452869658957bb362a29d5ecc4ce0f957ab29da3be82c57a710b9c155b1cb762e0a3695b0ca2a4a68d6a6a18e295aad14a59656a787f885959dcbf635a56732c0a12959ac4fe1d1565f09381f234d43030c081fe77d851a6d255d70fba36129ec55e34d829600b8a79574d5d6574564b59196a61a496a9591c6961a896c1419c61a1d64eb723988ea324813e4198eb5581c68263b558b0aaa1094eaca9a38f8ec617a8da6354a0ca47951474ea914617885ca56256032b09dc157fc4da1cc55c309aa13e86c9929568e0b27af49b726d9de67e951532499151554d8f255482ce0b093ad554d4920b19399237c4ae02788de54cc11605b53ab4ea951e45195314ead3aa5b185de5bd53ab17391465b453472d383927635333308844a0eb532f6088ed2617512b02b91294cac422262a2b6138496f570896e27789ea571532710481754c8cba67a2463b746863a738531b0bb82f2130463b18e9c914bad2ea6ae531700780ed4bad2ea71350bf42f9c5d4c0c4461159c554bac3926f052e75918215254cb5a7d18c6106ac22606a432310c8321253c43e13843130bc895225383114b8d9320e19a310c4cc320c452cf0db92cd4b7c59612c99f14b6cbce12d83510c8cbae0c852d7109a4954b4c95e01950fb40a90fa4388af22fa52cf2e99c0d4b2c06e65f52c32d383622e98be94adc4ee0b380d54aac432648529308f80f5498d26248e985a614528f13f81754a1c83e65849571fe970124ac06225389560418929221c99e22152830d7927f2eba48a6578c9d498cdd2498526700d8042059526348e8eca3af9855495c9e2808524324294e548fc77e625523b3b48ece3b1989948dcec653b432b2eb832948bc2da2659d25192cdc21b84647192864547dcdc67a851cf1fc8a55464ca9227c9f5a42d50773549075455c2aa8434df304188de02c8df12aec9d27e4414711581452a0caba2a048e32a688e1295c05e295513f3b995fd2d7cb5e78340db2a580d9447cb5679d47832a387811e4cb661e4510f12d9551432cb5e7a550b73afa16d418c4aa6e94d631dd8d61046ca6a0464e0f1038e0d047c11e5804c470478c45410d7fa0854ea7443821539cd3aa6804e5b07a9a752a0d10e2a048e327988e1359cf0266d49732538971268cebe268433b0ce8341358da9208546632aa866134ac68a1c74b7b0768b791e4c05e1e44c9736f8bc68fe4bab395993d2e1c70a7a14b1f2af8ab679e4a572d9a3320b64a3b029a005285c07a18c88ae8d6a23112ec4ba90149972d69d8d262c42204082e5260cb5e3584947251898276e839a0e59ac1260c9466ad9c1a0e79c39251c946260836a0db9af9260c9466b3837a72949470d983760dc9ae1234da564de48cf2d6a3e9038ca260388249) (ReplayFast.packedGroup 6 0xbe800d0f4caae40589268da96c62bb8d7630242fb0bea2362ab901603d9b228e09e068b693e27ea93d24f393e60c6da6a4f5420b102a2362ab901603d820a0fb84026c89c0a63c835e0e29c5e73f86722329f85082c3ee1009d6272484fe88d8aae40580f66c8862270288ce3e19e360ec81026e29e062baa2da08281727c59145095dc5e304927d003c2560529f16095814a00398d652486ce7468682515400f095814a00386b651ca34662f82b613f898285c853a3d68a528d8956e04198ca550400f5248256052800e6ad9cca140875e6859ab66939a522608f1a28893427179a561cc900e7d59432515831a1e5971d003c14a18891466ad9cca140821a0709bba0fb84021029c927029d6243180563e18f9278d8f5200383b1095c25605242d32ed809a0c9425709d9a5209582d255493ae11d86c6746990e135860a28aa09238d929a2ff83d111dc2d24eb9696554945652493de172861673f42576939a520b4955209593ae1b881fe5a5864a1828a2a14696510b4c2d24eb875a18496950b4c4760b444d71a28ded11dc4f650242d72fc92550b4c2d2095867655482766939a527cf82d652d9d9a6e3966e5a494de5a78ac2394a00a4c4a1c50b5c2d21b882550b4d3ae0b486ae6eb9c290b4d4324eb82d25939b890b4da4e69482a274693de5a594561cd831a73f9c5e175934228a9379095dd1a0959a5e6644257697966d052c2560a6826a052a22e8168aae88da0fe26b8a0624982967649dfe881810601ca19a04e9b220b4841612f848e12c9d667329c5e4aa836a91c42d30a580728669b2274c9a4e694a35202280b271782d20b59cca65e836a1539c0a3f6817a33995d90b5db2274c8d0233784767559d667249dea2d28cf10b4db220829cca0da82d5082db2213f8d021009b4263c951d052c25613598fe135825609a9a4a3cc9cca0b48f826919d1a082814a05881561298216724872652f947648194564de94ce391a09636d81ea218917645e8fea64a858653a863e2a79089082cf826918f3263584166e29476515937a82581ea173917a3fa9dfe6f8820a260937a51585ce73f9cca1c79b220da93dd1c7d146039812e1c74f8363594910b4c256135826a0a6821a843a1de7cf84b2052816205584be1299c5e0859d6672482de2eb8c22452920a52f920651580660b48a967cc8f828c98ac253a8d4e7cd514b09584d610591565244f3313e8f321239d1a69194913ccc4f613e84166e2a1de5249a464518f1a7469cfe1209c5e1c789834de80f65889b211c7cdd21f78c067559a867029e22154854e14d9d3275a9bba7388d2626044d70958f321359cca4b6961a5da9d1a65e859650c9c5e10c841a6c044d70958f3250c961a5da9d1a51d914a4de871e3919d1a13593de1789cfe1cc85964039c5e7d5844a3ab514b09a9a4e6949f3e452806653994de7fa94e9586cf327f39491529c06241c52db8698f33529965673287520aa90be72492da3cc82823439d667b496194b6db8a4b69dfd595d4a613f965667c9c5e50ca39a5cc56576939a526e29dfe0ad89ae0aa934271784461c752db082843e10b9d664b69c5d593d45667ca0d24f7561b10c9c5d576ddea755550309b8049529c6d6746976a6bf978d1c7c4767244257095871d050d39a50781425225147451861e73f4def60c80fa614471f1c78aae83fa382781a20674c95025298ded540e3828819d3288d967e706471f6e9871e52dda4e694914a554471f624871e59b514b28a8dc28249f6a76c8c0670f503f0709551095d03e57695023c1914a74686e68a8825652d550354095db13e9039540cf064529d1a1b986068a882561d697ea543503f70e8aae88da10688ba2da281a20674c903e50984fa732875a03d9b226f182266ee854e702838250b93e1509c1726e28066509877e6ef503f841a22e281a20674c89da2ab8aea8b6a236595964e391903e13e9cca1d68752171867603d994a6c89dea0e795d940fdd3254081726e2903e73297ea34080f67469d5677a86965865c3b5a593ad70adbaa180875a13f9c29653d94e4f85c2b676a0320188a2616a8139588d4aa03293dd52de41a03d9b224de80ca52a5427509814252d503f019939e4e993a2588843e40f57eb1cd97e9588d61a1df96215a5db8e539471f1b6871e746567f0b09bc5529d4a652556575a1967e5a5564f5939655706d3a2019877e4e75bc74df80fa4db5bbf03e94ad5fadcfe08c97e96ebc6061d350bf106842210990bd6ead4be03ea2ed6e9d3ae6e39d9929fcac27fa99da29f80620425b8f03e94bd540d506542877e5405b6b19f93953f6c4124c78b623f64def37b96656d2c6a284d5b434f280ca5205b3745e8fea44c5b0372482827595aff1a586a25f65a7b3bd925d53cc92269e94f16becc9a6eb5ae31b0914e0589fc5143c4fe1435ad71ff9cb542fdd6642f9b896b3dad272d87f672c5ac33219dc16add43213693dd57fc5e657f43cb24083c9559c07a55945b72eb85b5)) (q (ReplayFast.packedGroup 6 0x342996628e864a6e240f30188d7e7248b5a3078d0275580f21f7882a74c8cde0b69d663e690a292440f33409d560188d7e7248cde7598b9a65980ee6e280a67a29c5d035c0120189d620038ad273280d603c81827518256755836e0e69c5e73f80a61549d6a0399ff208f951a11d9bb9095c0628ea866e74c83f62d5888e7248c1e31890ea43c9e36789898a6e2996641c87de070878a0169bb9060c0626939a523659c920609d560db839a088dc5e73f80a6062df7203b881e20e9fe1060cc1e20f928624e99660298cce22e9b8a7179d66262900a16d40f32b480f23479d461b89d6103cdcca0188d9672480f21f7883e1729d566e281020eb40f30188d967249cca758893a22e83a66e280f22629d563438fb632a8cb23c5818903cc66e4a18cce0fd80a675994e209540d773280126939a5270280d60df83860d59cfe7559c5e029842a3ef859e7e0806217e80f1035dd62702801200380d60609d6270280d61f79d460889d328ea8d1d088c88e29541831f78b5a69288fa20a883e74c9d5601782da1d08f923e689de3388f5243f90a242a90b22fa8bee4298afa2e78ba231790821bc91e6088818206840d775880d67518d1e1b8e3aa74c888e4f440d72b4893a75880627329c0a22e80d63438caa32ca36e1b89d3250180f51b8db8a7559cca70282da3e18fa6062d2ce9529c5d035e3aa3339d3275982da3048f8642785b6034d9ce71740136c880d201d80d61009e4275586e20de83a278e9e227919c5e73f9d6a74c8b0278c8536153876201496b27249ce26ee9b8a0b881020628b4602380111b8c4024ee464b4c89c5d035c0d26c8800e73280d60e783967559cfe2dd854e1548b7a6ee9d6a78b84774b49d31035cad20358d1e7589d562d09cca11d87de1729b8a638932a7179c9204383f689e9d669249e8e25345cb7589d562d09cca01d810604e83f67248c1e1729c5e37c8d0d172c41a2e98bea4288fa911ddcca758a36e17240d7732807675880d619284766e2464b041807604e83f67249d467328d1612e93d2717890210693d632c93bd10dc88e52740d773280766c88ad22979d3201480d61f7864a6e2a4fe3ce9e362628435192cad26c880d61f78a5e74c805201d81063339d661929c5e2f19e6a17b87766518215192c0923e792a917bc2ea02c950261540d703585cb6e2807611dd32a10dcd9672440d72dd80760ba810624e8cce04e88ba7598c120359c5e2f180b26158c0a645826e17b85fe01286fe49e40d74aa995e16d40d36c89d620039c0a0349cca10d804e0e088ce3e58f421f78b5a03582ce84544376c89d62702800e0349cca0e088ce3e28fce3e690a23e58f422d6804e2b484761729d5610d9dea93fa4924b09b8a7598df271744377589c0a73283822338f8a3f38f8678d807a10d9c92104898a86b9b8910dc07a1e88ab60439cca6939a5224e8d0e8da88da32c9db66e28646746843613845cb0039c0a732838275888ce3e58f423e28fce11d85ca7248cce759842613845cb73283822338f8a3f38f863e98cce75992aa717894e7eb9b8911ddcca751820a4ad40d37589c0a2d69b220349d4617288ce11d8f863e68a5e01e909e43f90a27558d7e724864a1f7a4923379d65192dd462b4a12624e9d6a33788ba76b9d662a48e662e6a49276a8be627b8452375916d172cd0263c447774c9d466c88b5a0b68f9a4288d023379d5675987fa92440d37029b226939a5223e847674c807a03498f20d7838a805882e2049c5e73f99722f18aba44b85a24d08f2613d87ad034c8fa2d69b2201388ce3e58f9a3d090a21728b022dc9d561ff9a9e2fa80d27178b9a0229f0675945cb01e9b2286e9e7a1f78a0a034808a02380926e29c5e7b284867caa35111ddc0a2d69b22013a23e44743af8f59d6611d84e23f48fca4379e360eb8af62be8be911dc42210684766e245872e0840618943ab1fc87890e9c06a7ee42fb2dfa1b9082c7fe1fd9d568059d31052ce067de400f003a2362ab814a40580f66c8820a0be83a673293ba0e0839e7029e3e75543a70e98cf681643a70be841688d8aae40580f66c8862275893ba0e99c5e121848212284726e286527599c920408c120ed8fc243f83aa7888a4e74c8aa275a9faa25784d71509bb90eadc0a63c8b5a340a0163189d462239d310e9c35e0de9c0a7909d550bec41688d8aae40580f66c8862213d83ba7329c920be83a60e08e0e70243a77948fa678da2de0e983aa6e2800a2be8c220c99d6611dc4ba71742fb7249cca88d8aae40580f66c882761889d6210490e60ba8f563ed9e3674c9e263f2911e751892608584e20da83960e79c5e73f9d562f18b7614d9df1082c00e88d8aae40580f66c8820a0be9cca11d93b90bee2362ab901603d85023c1a22e7aea3822baa20626b8d0274c9742755942677a939d082c00e88d8aae052901603d9b220829cca0be84776939a520e0836a0e5839e7029c5e73f9d5619c8bc62dd859e1688c0a28686790bec14a) (ReplayFast.packedGroup 6 0x77c00a21f9ab243c9e1a70293466c890de43a8fa60bc81de71783624b0899692282da1f780566e29d320439bba027876e7cca1a1077dc0a4d19b2200184722ca80eb0fba26d034c00679080d1035dce23db8d2689f40d37589d66001800a0349b227028b5a304887e0359c9203a9b8a7849ecd03acb5a65987de20c9d3292a805e3eb8789035dc0a2d68c1221f9a4e69483ee0438abe096841611e84726e29c5e2eb8d02751a4aa2309f7643a40d37028b5a75980060349c920359c5e53880920d78bae2a98325035c04e2d69eca1be9b89034c0060fb80d2717835e4ee40d304380060fb800a11c93ba0f586720e29cfe16585926cf40070348e0e00140d37029cca0349d560e180ea7518006002887e03540d30018cba03440f322c88a27b5864630c82f243d810e01888ae2da80f2133809e0a29eae66a8e562f09a923d240f32da82f243d80a610a9fae07740d30018e0e03a9d460019cca002887e70280d27558386035c8ae4739d31034dc0a7329d6603c9b8a0349eda71740d37329c0a03c9b8a0018b6a75980d22f1842a952820a03584ca0df859673f420b03480a60bb80ea6088006077c0627b5828a39c40f37329d6600180d2002887e0779c5e0d588ae0829d327248a561f780f1082c3fe4ee41df03a982200180d20029a4e694842a0bb80620419966084882221089d631b8dc630040eb0778005004de2274c4007001801234740070048006034800a75880ea75541872e2851103acb42732887e0619c5e0db8ba603a9c920fd93b9061c06a029892e03b40130348006004866d03acc1e106a2aa3ea400700180ea34740077589cca0029c0a2d6887e0619c5e0d5820a75982226e2823a7248c1e1068c6243a90f278d9e1a0b98006265423b0048629088c42e40b84e279b8af1082c3562d6a4aa10c90ea43c8fa6786a46a0008995061dd627329c0a2d680d2002887e2f1a54a06184ba1289b8a7248c1e7848989061cd1603add627329c0a2d680d2002887e69280622299d32017820a75583862658a561e48f863e48f9a1f78fa63d490fe4289ab22bc8c663189d662f98a9a3078c163069c9239f88de456916a6e2908e41e92ce1e39c5e06181a2029821a03a420b702805e7589cca2d68bda0609c5e0d5899629587923e18f9a2788fa643fa4aa7598ffe23e80c6692810e2379b8a10b809670382d20c78bb22029036420858215f9d1a4189ce1060c0a64a140d30608e0e03441df22a8009060c1820048d1e78f80d1060dd620349b22732800a21f88a674c8b560049e3e755839e77a90fa5ce40d30049c0a7329b220e093b9004c136002400f2098f55002c00e004800a03481821619c09060c0d2102800a018813a33a9d560418d7e72481823318b4e7519b8a00a9a4e6949d66230845676a910a43781de0e3836203b8d3a73f9c5e289823a08841df2e68bea1f785a9060ccf6034ce0e03440d7732a46672440d300280d67518062034813a04181125d293fe240a15e50040d300280d67519c0a73280620ff812272480d275583862d3820a1f7818274c876e18c8b7e2c782420779c5d090c3861068241077c2ee0299de20778295090cb4e2e992c243590da3e98f8a0c980027634183732805e060841a42f841e8459c5e746859665e420b2d383860189eb68c19d3201787f23e387420608f9a256841e428984684594de2fb40d30ff9c928ea9d320348cba75940d30189a4e6948426034882221081820df835673f9c5e3ef9f7227541833e3817b3e2a4ad034c06203c835603440f33e38f8678d9ece6599b89035dc0a73280622b480f23fd80d503ccad20ff80d772480f23399d562d3838603587de20aa49274c90da3e28f8d035c4263399d560e1893a7ad88ba74c9daa4248f8d002ce0e0609d5663c80d67519b22002840a6939a52776802205e884e01e8b7e2858b1e04287ce30aa0b2323418333a8009035ccf6002ce0e6c89cca70283820139a4e69480d6751800a75587fe2d3985e71782ee060884e1db807a18c8b7e2858ab61f387ca1f49de230b8b3a2ac8c8e04887e26448d3241f41837559cca6c89d46702838205ec7fe4f3400b7329c0a05e87de0e0804e32e9d664ee83fe72484268f584e2002a43505edcca7519c0a805820a32e9d327598b660e0a3ea05e93fa3e1800a0ff9e364b59c91035db227329c0a0e0804e3399d562d380d61f79d8e2d383823e690a292480f33309d65035dc0a2d39b2273283823309d660be9d3277aa4924368f8a0b64013004806203580f21009e3a04e9e2275a85aa34e9d321f7821a0709bba25790ca016902503cc0627589a4e6949c0a03c8182755838e0d89cfe7179f7289980a6090822317e8f25060dc0a0609d462d6a3aa74c805e22382221f78e75088e3aa74c888e0188d7e7248c1e6598cd26e28c625e09d65060c0626939a523409d560e3836208840f37588b5a03c9d461b89d5606087de3428a3a71792c24368f8a0bf41837559d620188d7e7248c1e))) (q (q (ReplayFast.packedGroup 6 0x69f88f508ec182343418b029806206241830608d15088c3560df8386018810e02799660398222713883e34542237eb92a20689cf2165a10d033c0020339c020e09b19033c0ce345417b05e9aa60e79bf905ec3860e09b11033c006000800a4c98d0e0339aa60e59bea08c8221033c0063438a5e033800200293260e0837e6c59b0a6bc805e05e823312688c905eda962d69b061c2830610f829d033c00200280064c9810e12781a24a880b20d2820e2c583e61b29da1002d7460e083566ae4003345800a0009ad27309bd20339b5e3438a5e0609cb25aa9c1d033c00200280ce6b440033458006082800a0009c026c682326e08d0e297818274a9c560b6842e05e423300280020339b19034dbca4984003001817600280026ff9aa630480d26d48d0e10f818220f9bc249f88ba24ea23603d42233a89bed034c00a00080ce6a94003001800a4c980020348d0d06acb9a2eb9c4d034ca5e06a82220349b7e5aa9d25034c4322eb8a5e2d680d20b6902e6dc42237119b560b6843e3e28fce08841ab29781826c29a960b6843e3e28fce2e184de6c1872a12688ca6bc400300081a908bcea274341ab0029b16033c09e4a18d0d000cb5a001800a4c98d0e297822e08c81aa10584a603380d20b6899674180022e19e5691a40d33048f9a3e290fe3f380d1033dc460339c4108cca5e2d68c122a182926e6823248b41ab297812e4c9810e0bc82420b6823a3e690fe06a42436c29c463a6883e027843286691be7cca32508ecb5a30482da22482333e18f9a3e28fa643f8fce3178e6a08c84320c89f3613742336ae883e659422f7eb8d0d082c13605d41ab2d6a4a9068c49e5b6400b0028d0d05fd2aa10ca471013c88e72c400b3458006002820a7308bae72f8c122979cb21d89bd22d6804e0c582de4c981aa48b976e0ca9c9e3e18f9239a857215d857a2bf8f527319c9a348854a1909ba214c822e05f81a1082c00a297820a00142231cb84e906aca5e0829bd272c9cbe730804e48b8b5a1d88c123e48f9a434976e3d490fe3488e6208e8b6e3858da2155895a06a9ba1082c20a7569bfe4aa804e7ac922d082c2226fc9c022d58c124aa84323e88fa64308fca034cc5e3b184dd022e0b27df400b00182420029c1e6f09c527159b562339e66253400b29780064c98bc60228416126800a6f49bfe6fc9c026d482326fb84e23048b56014870a3f49e723cf8e6a93f9c061f78b6e5fe400b105804e002922e3e68f8a43f8fce1389cb20348b662db8239034cbc666f9cbe66e9cc22ae976e39a9cc63858c0a34b8819002c0d2002820a7308ea272b40d36dc9b5e6e09b6e033c2da7998b85022c08a6f49c029169b51022c006013808a23282562cf8b6e8fa80ce3e68f8a43f8fce0348239095c6721688bc60d280ba02f80060958c0a38586063a2825b4f28ec64f9425724d883611b979a7df423b72f9cc27318c1239a8c5d033db7e08e8e6a6e1408b2f1834a0228a5e00282da3e58f4201380cd090d3267eb9c1e6f09c52088c8ce3e28fce1cb84ed033c22203342336f49bf27009bea6d48052253808e3f48f3e91d422308882326d9423b6e0976e6df400b0139d2673a9cb22d68009088c20a08c9c9d082c2da3e28fce2d9804e253a1161ca9cf9034c94e744870a845400b1caa115001c0d20018cc600240ff27580d70189f71004e3e60d2400b03480060029d6203f9d562d0887e0779c920b88c1e0829c0a100801278e9e2275a9d321d882226c88a3a7178ba603542237889d320de83a25ce9c5e73f901a443854e14d8f366ee9ce218e8515004c20a702840201d81de7248c1e2d0887e0049b2228e9c5e7888ba674c82221408cde75187f27e69b8a1cf9ca241c42231009e2274c9e3a75a8a3a71781de724841612584926e281025458fa23ec901e0ed8f6e1358639004c20a702840221f82227178cde7519a9e436901e5ce8011088c0c61228bce0d29e220229d3277a973a0148f45082c1de7248c1e21f820a6c88a3a71783620779c923078b42318a47a43c420b2d0887e8f79345077c47e30f80e903fc0d23348005034c0d238380d20029c0a0779d5603f9c5e22a88ae0829d4674c902a1fc90e24b0420b2d3887e22a88ae7519d3201783a903fdd660779d562e69c0a2d380d2001800a21f80fe72488aa22b9d4674c805e1fc878a406902a42790e267a8bea6e2820a63c40ff03f80d1077c0d233a800503fc00611c90f5035c37673f854e14d80d66ee40d37599d623048006002887e0349d562e69ab243a90f278d909e78981de0889b2201a823a717824272494e27b393323279b8a03f88ba02784d28d4424355c83ea2e28b8e4ee9d6a74c83763db9cfe1539bb908ec06a6939a5278c80a67249ece6e296b2121907203ba54207f8a267b742230779d66002887e6ac90f2789973a74c80061009e21077dd66002887e6ac90f278690ea78d8fa60019c0a4d19b220779c927b39b8a0829c5e0d899d1082c486027a3522449965) (ReplayFast.packedGroup 6 0x5f8b1a05e825905fc26e2ab90168e0a20688d80f62b1810e0bca05a33389262e4821605f823e15a81d2084804a820899e26989aa03085c2047828108fc51a14897bd069d2622ab90168e0a23603d93260438c3e3248092347817a249887a05f81a6351967232d84aa0ca96e65bb96e25bd952a5ba41a72ab810e15b85620a381b6418a08226a89ae22185be1938d3e14c417f30f8bce6994093333a059016c3a20dd9ad2707806a5f540530fd8c41003c54e016855278b9cb1000c00234383b634380920008d160149cbe001817e727a0761d6800d02ac39e0e6400f3438d1601d9e3e61d81220fd9c6e301893a22e82ea2dd80aa6b483960039cb22fd9cc206983720a79c1d069c23e0698ed25c1429f66f829e6d7990217b8e364498e5e493429f0238145069c23e613877e60b96fd05fca5e05f40930008d0e0ed80023438d160149cbe0018092069882605f41a70018f5605fdcb2016c54e0169ba1024c75a34380020ed8002345805200180921539ba20a483ae24da2363d580f672c89c61549ad27ea895e731405b2d5805a154853673181a672640933438b763459cbe727817e24da23630280f62f19ad270783727309c1e2eb80923d59cb22d580763659c6e11283263e890c276b8ec60c5417f3438b763459cbe7308c120ba92623988ac23a49e3e2978e4a39383f672c817e24e9c6e2d58c0a22e9dae2e58bc643a9c1e427844a327416b0a796f20a796fa3b596f5022d2623f8808902bc16a02b9e7d021c08625f87a9014c0520008d0e0edc13678f43af4988005068c11606843ab7dc87590e9d82e60a40ab7ee992e03b80f602aa23628a861624e887236f439f3b48ec6620439b60e8ec260c43972838ab625d43834f88eca4f7437f6c282fe611436b4f5937203294a10d9da1e53694ed0cac70a69840530148d0d052e23684180f5014c0520528d15090c0ee03d8a2a514414b4a1883e02a809e03da2360708241036c55a7a94053052800200180da01483226c4836e6ae43230e7836a7134053001800205280da01d805218b8d1502bc0ae05a40530149aba6c283666bc855215385360b4c2fe6c79a9a2d79aed014c36a0e59c527119c360148b56154854e14d9c5a6e79c32069c95e39a81a50a4c5523a2428b5f499a65f340db34380da2dd85521539e2e0a286123a293e23af93e50a2ce8a345872e08fd6e608f96f9036cd0e1d680d905fc9220858c01036c17e2f682ea49e96e63458a5e08f96fa3a298767df8e4a3668d46393989630096ee24996e203696e908fc23e5bd8c0625f96e25bb8ec21df96f26c2a2366d0951d08fced65bc892624d974e5ba96e269a96ed05fc72a6bc9cfa05f9c35052cd0e000807608f80060a285523a2829236582ea2f18b7678f8c4a1539e2e04a8b7a05299da18485f63028672345893613286c2687a2ed052ce8a0b4870a0199982165814a187a23648e42d33a282d2165814a0c7d49a0c5cebe52543076df9b726d39b866d882e739a8b5d0a2c076365829206082a20b986ea0a29e363f284e50a2c28a0e59cfa71c9ece6d942e71cb82920ba992e2f18b760228d1601d8d960608b762f18a5e0b980763658c0625f84e652180665208fca1df9e367499b722629c7d0bfdb1639a9b1d0b9cc0a24d92610b7cfde5e542d306084ca507429301d810604e82d234380b25e285f60a442d31d682920a8c2a26c4839673c42a30e7839a6bc42932f185ee08587762dd83d25508c0a16c8257397920d08fc0020018d0e3459e3e01d812a2dd8d960ba8bc6312823e1548e8a095985619c818213282920a8814b2f18e1e05242a31ba861e88d829f4f88eda3b8971d0a4d3ca67682aa1848c0a24da41d095cbc62ae85a217f8f6908fde3e0488bc601d8d960958232645823e1c29ce5095de3e04880762dd8d961ca823e060872a1378fd23fc8a5e2f1875a095428b6b29b162629a95095d6e60958dd2302a10662542575bd85f2301897e5b89b425bb877e6c2423f2f1991617b874a49e42336d99cf64ca9c71060d85a10984226e040cf7219d4a4ca9b79000c00608280ce08f9cb608c9cbe7308c126f480020609c1e8e79cba8ea9cb2064c05e2238951060c00608c80624c9810e08f982203399ba66f9bd200082f2029818203980ee0129de272e8a267cc819207c838e3c98592727423f08c80ce6f480020959c1e8e7835a72e9c9e4a1809e08f4257033823266e99be6f48002060818a72e838e72742330339ad200180ce4c99bd2000835e707839272e838a72782327eb99be2f18aba6d782ba08edcae1d482a21c39399088df3287c40cf001817604d8002033822208e9bc28e783666fe9bea095809e4a18d1508ec00603382227009bfe304993264d80024c981826fe8b9a0e69bea0629bf608e9b5210f88c2327909e3f2872e139423b0298062043849e4a880e60688b2a81083e5088c00600093260e1837e0d5822208e9c4e70d8257345823f4a1883e02a80f688d823e090c93a)) (q (ReplayFast.packedGroup 6 0x712405f01793021129b81016dd3e7209cee7128eee016407f13d8175017dc8e1189b59016c44a80f405374f9c826c39bf6750844a0d78e6a5af400f74f87167209b766fd9d4273b845639a838a5af4003014800e0308006000809234789321088aaa3a4809234789260859cba81a8e523a2805a2e2a0b22f38d8a3d59cb272ea2360a480f67279ad22518de2255405b0178185014c00e2ab9e06003a2360148d1e24c89360309cba72f8002001807e0178f5672ca3820219cc61549c9e378805a5c5970a1df9701021cdda39a823a48f9885017c41672f8b424c99bd212884ae8e0a2067079b5e72ca39e2e9809601787ee0c9407f88d8aae24c892624d9cbe01f8f5672c80f66b487fa034808608ecdda39a9871034ca0625d40877318b2259c8cb501fd326043823e01340530008092003404f0c78ece48d400f01f800600080c2014804e72f842232b8cb2329800e34782160e780067318e6a389807672e8b420858dd266e99be02187de288892e3888d962729fa671b8b8e0b88c1e72c88521d8818a7078ba62f890d64368afe4078d264329c9a14e9ba1021c08672c854e14d9ba22d79c9901fc05240e800600080c2014800e61d804e3479cbe082829e71b8c1e01d9cba2d08dd201f87de28883222488cb62c19e46048837e25f97765469c1e0dc8ba66d78be278a910101fc0aa095808624e839672c8caa32883160e7984e731877e39a805760b986d003c00600080c2014804e01580c2003405703080023339cb672f8052001804e301808672c888e61d83b602a404f4c980561289c1e12b9b5e02584aa1059cbe6f48b5a30f8dd21088cae32c821663b807e72e8752013407f8e79ec1013ccb20858cae12a810e30f8bfe3338c062ce9cb6013807e04d83e101fc27677b852a196404f02aa01601340574c9a3a204d812e0619bca0438c3e72f8422015a34601f9cba1d686061869776707a39e907407f2ee8bfe33380d23588b3a01f9776707970e3b097ad015d3268e8813604b81866f29cbe6f48b5a37480aa0349cba347825a08e9c1e8e78ba62f990da3e29d8e0b693460159cb26b49ba220a929108ec4ba5dd910e6d7a05608e425b72e9c9e0e38259034cbfe3338c0672d87a6013408b0d79ad1014c00610880020148cae3298cb208583663138e89003dcbe0038005014c00600080c2014842672f9cba2d0808a66e99be10a9c6e0349b5e0d995ea3a28ac23a48e4a0a48b8a7799c9e37898ba63a9c1d034dcba8da80d21d693e21548dda731442b0a78089109c0c20008006014808a72f800f1d683b62dd800d022c1866f28365014c00610880020148cae0228a2e498405303080020148005034c4ba7a79c1e0de9ad1014c4263479cba03499ba66f84223f8926257a8e8a2b082927798b8a01d9c9e3139e462e58bce32a81367078376014442703484222ee8b7602240d30348185014dcbe2d09bca061893a1f78bea43690c22b09bca3989cbe76b805271b44230ba82f24c941874c98c3e69b40db35b9ee9030c00200180c22b08e923928e8a0368186108435710983560db9bf9109dbc20e19c4d061c2ea06144230368cb20858cae2b08e9230d8e8a4c982f231340db3a28ac23a48c366f29a6e57a80d90f0d89e0f0441b78f9e461848d8e38943eb712888e71143d72038e31021cb8e02143d350e8ec250c43a74e08ec24de432328883210c5c3a61df9849030c0c240e83150e7c2ea7e2407f1ab821214b807d0e6da3a68a888e688437f37085fe7c3437301d82ea7749e9e49243230c892990cccace2904317030a0760c54323154a0610c5c17e001430784f9dfd0a7c3f68e8417f1cb80cf3679499030c0c200180ce4128365033e12e49840c3033817e00080060a78cb20c180c20528365030c2160ba800201d83162aba22e26989ae1d680c21d443170d980050c1c006000817e03383060a7c29e34783166a08322052828a92d82310c8c0760ba83662aba22e24989a626b875a1d48216030d10e030431780b826a1d683662ab8fd50a7c29e841836508cc2326d6841a6d5430712f875108cc4225e940cf05f800200192622aba23640580f60a78d1e249821608c8306001926288d80f63d582ea01da3826a080ce1878552153831609683220df43170858aae0cca1ed0c1c2ea12e84be01d810604e830618782120c385361708dc614443070a8832a0c542330019262000817e2ab90160a78d1e24980020a78006498a23603d8f566a082320dc80ce187855215385360c1a1a61b781421c299967428dda745437301d82162ab82ea12e810680b826a88ba13e0a589aa764854e15085ba1b542334988aae09d837205c8fd6033c2a208c80ce1ca8de25bd4373498a2367c5861e0a8872e0c5d6fa3af96f50a7cbba2dd8c09030c54e030a1ed0a0c28230f8b62809417f00080064c9810e05f836608fcc3e2b18aae88b899e7ae875221e84aa7f086464c741a7183a41d05fd26288d81a61878aae405a38203d9326) (ReplayFast.packedGroup 6 0x180024a38006000803e00340ff6de83626d440d72b593dd01fdd366fd83926c3403f0048cd2498809200f8a3a122977617f829d00fc012024926237481de3348cde01f808202180620358e2600f873e685907100fd9520b6803e2d383620619c167149b56716810239a9dae43a90f278d91220ec8d5e1889c3216386d5035c092021806249880d61cf90720b7826a09640930248ec662940d7020926202a99520b680fe11b822e0d88e1a37e80d665b9c5265a83ea275881644540ff021846d004d5ea3a28ac2902801100fc03e6d584426d6403f116844e70540132b08e922988a6e3a2801213f84fa270a4b213f8cd236289c200f806229f80e500fc0860e040132b08e9230d8a76337803e13d801200f812e13d8ac23a28cd203f8d8a0a442df65999e67a7429362a80861cf9ffe41c40ff00f84f60778ac26f295ea33482de0b880fe0a481865918e0a57441876db9c421119c7903fc1de334808603f99520b683628e39c1503fce8a3608e9230d8a6229b95ea46f818626d98ee2f282e638680fd0b9daae5b080f50b8dbca57a86d663086dd0b7d8aa0f08086654822e0b680d60d89c166d5844e71082ae1b742db6f39bc21119b5108bc22e02f40132f3801232d403f2b08e9230d8e8a1409dda0088cae313400f000800e3a29e3a00080064a3803d030c9c2041953a04e80728ca403f0038002001803e342817613d8ac23a48e4e6f28e8a33f812e0488d8a030429f0a79bfa6a983a26fa429f0b6838a0e39b110a4d6ae3b496b9061d2c63b492a5030cfe262a83c203082ee0a781860a442db73c83926bc42930f0829205a82d37539c861159b790a7ca6229ba266950a54a02980ee07f883a3d342930bb8fe20c186dd030c086030805d00fc002001800e05d84f62b08e923928e4e29d9bca3a295ea8a198e6340982213d8ac233f812e048829e36196763018df63859fa20a4803e65688e627399861b582b10a4c8ee01782910a7c3c201780961b5912a0a5854a0a7a01216e429f60889ca47d88e600f42934ab92ba4af8f7e4ac427f40f8295096df3e352423b3a295ea804422f0dd83626fa407b0d183422c08016791400f0038002001840201d8d7e270813a041807a13e9e461068b020d2805e0a2407b00380027908d0a001926201d840204e81120419e4278e9e22389861634e807a26989ca0f541ab08e82d206a837a7529d526ed82e673741ab7149c5a6e782e670c416b05a83926c69a961199b0505adc026d484666fb408702192e9051c3420d1802a3fe400f001800201f800d021c22e0d8837a6a9400f001800e05d4057186a41d003c08600180020038d0a13f80567569d4a6ff9c8a2e68146374816a6c580c26df81aa1159c520d8a03d05acb4e0e48fba4d1414705a9f020e484566c580c26df405700084fe02180060038d0a051805606a805e02041bb6b29ece6a541ab048812e13f81aa950a09289941ab020808e11b81aa28881ba824834608fc6164a641bb0bb992e0c1955106ac93a2b280d28248a2a5018f2a4d08a6a01e40d30e980ca02dd82e52a40935c78ed25be408f6b29b1a1159a95020c2de3b18ed25f340570038d0a0308dd2048812e13f825606e809201587de2488a228d480b6214846e43b81aa0df86d608b8b422f890da430808e03480828d58d4908bdbfa6c4835e71340d339a82fe7018392754405744a8256034846e08e80aa08b805625f805908edd226c2837a711422f3b180cd024c09680f80923a890ed025c22e0259c561109c8d08bdc7a744844a71041bb0bb818767c80b2540414700084fe0eb40d386e893a1e895662c48ab6554827e09a81ba0a540c365989227a740bf7139bc20e39c35025c45e1149c15024dd0a710837a6c1408f3048c5e4448b5a6fe40870018096000407b23d926e24e405b0c5877e613400f340800e7569d3a6ff807a7228c2201684fe13e89c26a29c5211280866df88c245992820d69b1673d806218380e5021c4fe27084fa756953a0aa822d016dc8a3088d0274e9a3e68e805a10584f62708086714808e6df88c245992820d69b1673d806203b882221080d60c289d5023c48e08b4087120822d016c5023409d3a68f9a3a04b8086714844a7c0a03e301835e0d69b160169cf5021deca2f1a54a6df9b1602388c2051407b0039bfe3409d3a756810e0fb8d7e270806201e9b1674987f602184fa43380ea31c8c467148c0e030835e4599b7d021db166ff809211c9c520d7926230193cd003d28e00340532b59431003c07e140809604b8122340926202a8bf6301a0160e6800e0fa80522239bf274a9a2671f844a80f835e0d69b0a73a805b03d80ee3818e1e514405368b805a3818e1e385805257d80f5003d26260882ee5ac8672952834a370821200b80be21d800e2239d2a71f9b721159429003d26268b808627582de3878e1200340c354c816623989ce7ec40970fb8175024c3ee140405f0179c5670584566d5408774f9c82115844a6dd9eca)))) (q (q (q (ReplayFast.packedGroup 6 0x30c801a0f1817a2f18b6a6a28672639831247d802a02e867a0f98e122ea40530c783660008cc600180125dd831e0008cba01486060a4846d014c0023308cba309831e004816a02d817e6b49ad672e401300180820358012014823e4984053001808a12282ee004992e02980020208cf613d8c76320a26602f80622899de201488467cf92c9014cac20bb89b226f8bd682c8109004c0d60149262000808a3838cf602080d6014809201f806e22b884e00480b501bc08201480020228e0e33d80d60018482024807e044829e1028c8e2708b160d3a092167806d014c0d603080020228c822b08c6a31d80060bb8e0e33d80d6122992e020913e0b786322f5884e23c82da01f80124cb80523b494a9035c4fa0224097180874d022c2ba0259262020800238380060bb82ba02598aa05e80a683880620c282a28c18c76321808a010810e3948e4a82ca1de144833606140970ae8082001800202580a6383806283899ce0ea82fe2898d1a22a80d613286ba0b997220a88f260c2d2e266e42ff12d97a235c42bb0208006025823f029a0e2029a09228a823e0d342a368d99be0e19935036e09283840970208002383817a0c7846d016c05a02d40830a880c200180820298062025408305d800233a8ce600182ee32e992e0a880820338c0602d8bc632283fe5ad8dba02a82fa1329ace0ae872a1659cea03680590aec0b65e2801688c817e6b34083001800232e992e02042a30a883660008cea40e42a3000800633a8c8632089c25589789096d4ae49094c1020cb6a0bb8c6a02042237009b521159bcd077c0a628a93d9006cc320fe8b820064053014890a2409825044c0022df8112004825906ed0f606041871b684c9044c9a6272a3b5022cc8202240d70ff80d501bc2ba554405f288806e2114007000817610380060008cba33182fe017817503fc26a5f140eb1dc87765b3400b0b98091001c002383800a000811200188aa346408700aa28d001c00600081123208c8a31e800a30c82f202180ea03f84fa06e9f5d03fc0020448c82322800a02480fe14040eb03a9261044c11200281860bf972240e8091061c0020018c3204483f23238cf600281867f9916200080060fc800a02180f616a861a7d780fe024408700180020028c3202180ea0244187061972106ec04234e9fa66e541130008112000800600281b903fc006000a3e20a880fd06ecc8603580860b640eb13e80e9061c0d6021400b0008e0e00240c30618ece03041a71ab86ba0f6400b000800a044c11200140f335a95a1002c1a600280020018ce660881ba0ff81de0008cea95d8c322da8c8e2fd831233a8ce660880f1077c00230c82f22da8ce66088081069c00a00092623218c8200180d7043a019002c0d6069800a0018002339982255781bb30180023398b6a30c82f20248c8244f83165b9830a22796ee74796e1069ccea00041137b58d9243d40d70008cea035955e00140d70008cea00298a9030ced2539409730180ed022cac20424007001807b3838001014d82a23f983d001c0060148002017cc8611b4053001805201780024ef81de11b8c82030405f017800601484c210582aa0698759014c05e001800233d805213e93bd014c0d601e40230498221001c0060bf800a01781ba01780020088365001c002001805d008cc8231a8c8631d800695d800a0bf802277689c20188ac277880ee8c18bfa300811282c9fc9001ccea33d84fa00199ee1cd8096014405f01780890c2d8aa0c58c065bc96e624296e1022c31e02440832b08309017c05e022831e020832213680cd0c8dc1e71b844a730431f0b980010c5d8aa2b0928a0c2408b02282d90c2cbf659da155022c05e00082fe339808a72d97aa71242ff0d59c1e8e79cb9022c05e05d84c60008c8a0b988fa0bf8d19002c08a0029c1d0bfd26230199660be80b60029acd0b9cc8605d405f000805e0b8c40a14042df35aa155017c05e0b684f60008cea1258085017c05e0b782e103fc0fe6d542e3000808232185010b7c00233a82de6d59b526de83620b642df0a882db4f28ed24f742a30008cea33d808601899ee0b688c213d8ad648182a253342db7159d4e0d89c010a8c876683803a04e4183060997d0a4c2a272e9c9e0e89ad105ec17a6f49ad20e49cb900fc29e165803d06ac1aa38a400f0039b0d096d26221580b508ce0923258351003da966b29b120039b1a40299e908bc0a26aa420b10b9e5a4b341df08c95f906ecc0641980f506acdf63849022090408b002808a6f441875258eca524416b28888567ca917d040ce3228880f502fc062673407b7129c821129d3d01dc0b254c400702f822e73c835a6fe4003000820a001403f05a9d4e6de8466742400f06e9b19000c002001928e00340130049d221ff9b09004c7f21fd9b11003c03e00180020038012334840201d848a01e9e3a49885fe3894077001803e000800e004800210080767889e3a334800627092620248e26153853618580e606a403f) (ReplayFast.packedGroup 6 0x19411f03e9569003c5f60d089ea0868a9a0a28aae09d829606581363c18ac6171854e0df96423c2a0fe7aea22e052a05a1d4800e26782360478f5e1048bf2339896a05e8e6e09794590dfcda61e1434317d895a0a28f0617197520c8432b1aa99f50c8d3820d0937d0c2d38267d937d0a2c28a0ca920e0d3428b0d586120c886ae19d830a2af8ab60ca85c60d883760a294ea0d983150ddd69a5a799f65a4437357195ca67d95bd0c5c3160dd432318485f60c84337571950e03e95a90c8c30a2af832a0d8830a811853a0cd83220ca83820df43230ca830a81185068d883220fb87510c8c5c63ae838a2af8ab60a286aa0dc83220ddd7f267d97ed0c2c32a0c286ae04d8f5a184819617183620e1991e0dd837f589969a0df969d0ddd4ea0a283660dd43635c883610e1c3860e2c60e543438706585c60a2860e64795ca5718ebe0ddc3160dd97f10e0c32a3ae837b04d821a6ea428b5f2828a417430b0c28f5a18481960ca85c6647853a19483ee1d48eba0de94e90dfc31258f437b086a2ee0ddcda68b380650c2c32a0dd860218195ca54395c63af83090ddc32a171860e184991e55d95ca543958657195be1a799f50dcd88203e98990d8d94e578435b531890a52c432b0ca83571ac83ba8d8865214e8f590d4d34e7ce935d0cac32a0d492260d3435318483520ca9fce0d391be46b91c60c492190d4c32a1849fce62f85c667e834e46f924648c86a267d92510d3c12e7ec89ce26e89ae7ed86b664381220cc43434d7935a01986a267d432b17d83420ca834b0b193b50d0c32a0d043370cd87510d0c60e4e0432b184832a0d083470b193910d0c32a086a2ee086a41e0b183124e343375758f590cac5c6183935e4d48ec24d683164d3425f50d83164ec414736989f62a481463548326238866a637825e304888e2d5a2aa40143273698e3e3af8d5266791e50c8c1ee1a9a2ba807431f4a586a23fba1350c5c1ee6cda01d0c4d2961a88fea45ea1390c3d39203e94490c2c0fa04d95a90bfce528b442fb00b93150b9c6760b8c19662b406b01a82450b7c2f681e42db2b48f223b0981d073c1ce091806a00b8d361898b0a14c9a59025c6c202542d352b8a36534406b0938a2603b801e01a8d350aec2f62c482ea2cc8da215842a350e94ee64f947d0a7cb060c38c7e4c7429350e93e64a5945d095d47a825945901bc08201b420b0db8209077c1de7d340f323f80f1001cebe001405b3af805901dc49e01d423f2cd9a1908ccf5a29e4223600965d077cea629141bb058821687f40033ae800106ac90a52041a73698ef9061ccb26b841731a68e3e2a681ee36d893e05c87e5060c2ca4e2417f326846a8f2417307b893e09989e21ed90862928f762319ccd05bd3820b3949905ad43a05894d5051ce3e3b09a42001411303980f903cc77e2a580f1043c8621ed88fe4209046225410b2788e95040e0724d940f31ed9141039c86223f8db1036cece3b195cd024d62e02440d70768065034c0d257340870b095ad00cceae3ac8e3e3918db65f7401700580367194017719808600580320278305034d51203e95b102fe13e76440bb0328f6502dd4ba52540ab7c48e8101bc06e4e6409334a8091025e33a5a940936339631023cd52019408b567933d020c68a6da407f4ff85ae4e2407b32f982101bc69a518405f36da1961e5405b2798d522a699b5014caae76489ae2b8403f2aba1322b8401b4df82c24ec401323c88ee2698a522b8400f52b80ca4df400b6f1934d001ca9a35489e64574003001800a003800212182e20038002002800612180b20c78cc633d84fe5ac99f22c08b162f58c8e848817205b820e1af9ee5002c00a001800e000803e018810600494a60bb892a018a42a00681fe06aa091006d4a60bb892a90a99020778c95002c00600380b2014800a6a2831e01e817a024400b05d8002003805200184b2383800a0168092498817a30180b63398dc209583360bb8c8a5ad82fa6b3805e164860a3858e1e0069172350405f0ca80cd016c006002833600080520bb805e3f88059017c006002833600082ee3208c8631a8c7677680f1002c0023838006003805202c978a05e8009006c0d20069b09016cd7a8294053001800e00fc75a4b78751006c05a02a40138c19261003c006000801200380a600f801a952a5426a28bd60148cf6498a09203d805e03940530038006004801a9508b2a000858600f80a6014828a5c884fe01b81a64338096039406f0299a8a28e82220b4a57e0e39a75014e54a2f480a66a2a5421818232040403f001800e0298012000801a952a5426a28bd63208c8633d850289980be7048a265ff401b001800e0048002006a54a2f3803e95f875900fc1ba0f0401b001800e02980129509a8a036400f0c78366014831e0048006000806e33a8cf611b83d200685020fc840600382d20e48221006ccea13f801a02382d20e48e0e088401b006803e051406f014831e0048006000992e0bb846e0f48182)) (q (ReplayFast.packedGroup 6 0x49740a700c80a604a97f262695c603782225f2831e5c6412b029803204a817a08881725f697f65fb958609781f36d199f505cc22205e817217781ea08e81f25f3981a7a4917a3fa91325c7422300384f23dc41f3177823a67d97c20c7971105ec00e1ad966905cc12e00382ba493834e025823a0dc85da54b412b029945602994ea029803204a85de4eb86a60d0415300c812b04d8335029c0a651680a653b803200382ba029812a4df812e48680960e193e104ac0a6037c0328bb40a704a945e04a80a6037800e0ae812e01991c6025834e505943e09586966d1412b02980de04b800e0ae8032177812a48980960d3823504ac4fe02980de0199e4e44d9f56003874619da135037c0324e0813600c800e13f874619d86b60aa806b49a806a1fa9361029c6ea029834a0d180661778d528b08145029c0324e08da625b800e13f82522a48e3e45b81362a4806b84e91762fc80664db8d52414888e268403304b87be04d80322ad972e671403313f800e1d68eba6188676048813667687be070812e05e80a601a86e60379e6203b82fa2768d360fd911a3248cb204a83620e2803245d917a42981525fc988e626969a61a817262241530e081525fb963e56097e5054c5da64199f6619412b1b980a603780ee0be8d360fd911a32c8c923ae812a53b8e3e53083ca534406b070a1de07d809e01a412b0298eba1b980de04a80ee0be8d360fd911a3248cb250f944a5138e460f240a7029833a07c806904acdaa1b989f249a8eba19d80de03b82fa34d83f64468c9204a835a8c6412b0888065037d98a663812a28980de09380ae12f81f22488151088cd5267d85da4f387824f440df28980de088824e0fd81f2131804a0a8ccb2085417b003875a3ae986219d99da070998a663812204d87be7aa812a04b98be0a19dca598873e0a4804a2948a86037945221989da05e83620a897f2626987e5f2986a61e98890a8c30e0e0a13a45e90a617699060dd83165e7417b05e945a0b4943505ec17a517944a505944e38f898d05ec2a20d68ada42a8fe64f9817a4ed42a301999f617693be4f48c564f542931dc87760859266219425f1a486965dc423b1a886925df41133a69dce80e8111052cda63548de684e411321b8865003c00e2b08ef63218239015db8e4eb400f18481124f98112015800e04d860e04b814a51f94ee7f3945e7f38da618399fa171825e1a48e460a894ea50e82922ab9eba3fa94d645e9a050a8d57e0dc95b22ab9eba83f95ba5d895a5097c5c608dc3220a88fee0a441130159fce00384fe04b99fa171811208d825e49c92765b496ca025964a67d425f1a483424f8423700384fe015860e04b811267e85c605282367f3945a7f3825701994161a599f508dc00e13f805604d860e04b8112052823639082563ae87520aa825e0d994c22ab9eba83f94d25d894ad097c05613f800e183812e044814a08d8ebe095d9fa0e185c609542377f399fa08d4257019869267d42371718321052c4fe08f86c202582b60bb82ea0bc931a41c8f2d044dfce18399fa09a85c60448aae3c282966358752065867608d96de62b96d5044c6ea4f181124bc92ee025825d044c2da51e80660519361015c14a015811205293e5044c14a13f800e171860e9078ad22ab9eba63e8f0a412a3821d4867604495e667d95dd044d3c64f893d24f593ce0448065052c61209594ee09593b60958da60c28eba0d98aae7ae98fa5d6904a820814a8e094d652c938253189da611a20603281e663197650c2c00e51f830a17d945d0c2c69a3918da63aa917a429990652ca0fe1838355095c2563af93b20e381360958ebe0e4425713f813617d860e0e3800e0c293b23908266530825645da2ee2ab9eba3c2a38253494fe019430b17d860e171830a4e4934e8b086920cb99f63518bde0198c3a282939d0c2c5f61838e42171843a369830a1d486e60e580fa67d9a7252f43973908a9227c82c64db994a66c8bda23e89023468cb24dc430b17d860e3c2873a6e38da617189f20b1935e0d4830a65281ee45e80663fa8b7a8e485890e4ceba0d994c22ab9eba63ea38253494ae03980650bfc1c67b882fd0e3c00e183839251e8eba8e28aae7ae98fa412a3822ba88fa519946e51a838e0194393183800e8e1947a4e580fa8e2904a51a438f1ed8bde200438b605965a03e9809015cf0601543870c794350e0d69e03e98810d5d3820d294e90d0d9f601943130d293810bfc27a778428b0009d55097d81656397da0c4977d08dd36250f947a0c4941905ed43a5178a3e53b400f00382760bf817a08d86ae1ce954a6f2854a38b42370038e5205e827614f865905ec2760038e525809f9e1ce83fe197400f0d5800d02ec9e6212400f0a2800e7ec89ae5d5400f0a2813602e800e4f98f064e18ad24f88ebe50b40bb2ab82760a587360fb853a194400f05e828a2ab800e183813609d829606593821718f064ed94ee2b481e653180fa3aea10602e94b1003c00e05ed91e) (ReplayFast.packedGroup 6 0x76f8cc668240370038026010803604e40a757b91a900dc76e0858abe76f811200382162b28b260108b0e00d8c8e2af81763c080a6059815309aa34625c41131db8216003973e77640470858aca38d8b2e01181122af81525988531054c112601815105dc2162468cb260841531858216044813605e80262af8aca38d89720a3961608c411308580260549822044891e28a86160709e61044c042009813a00391de0448176060cc5a483417b18581c23628565000c722000417700980462cd81ba87741530a8811328a82161db80261dd8772010803618581c268581663588b5221988f6333a3fa03b8dfd029c21624680e9025c00e015407f2b0877a25989620658d460a5863282b406b09a914e08581d5015c06a019805601f82c667e938901fd35601f93f601a8066400876e0718a122ad91b23d899da0a581fa7699de101fc06a0198ab601582ca076829609a938901ac096029807e09d806a4fda10a19d81128039412052d4de1c499f5044da16503407f01f940e02980964fc806a4fd98b645d9f266048151029c06a4fd8182015407f01f80966859389025c05601a93f60b3935501fc06a4fd82ca015406b01f93fa01a99de025406b029806a4d540a70259fce4e2409704490aa7d593ee0258276015817602982c6807814a4d540a74e280960299412051d2e605e40a702598be04490aa7d593ee05d9b4a05195361d584fa0299555051d3ee05d811242a9f566d290b2429805679393ea1d5940d044c09601581120b1814604c812646c91b68b29389051c05605d81120b18ce223e809627791b246d938a4ff9fb28cb86b60ad8d56273940285f8186053a3720f78f1d044c0964d598be4e2807e4fe93ee1a9935602598064d581760158ce223e93ee025895a4ee8112359940d044c27617699f605240c73918db605140974fc93ee36d80562778a8a24f8176825869245e91828d08fea04488ba240821646c93fe073938a03193ea04c8095073cf7a07b82660a988be40c41130158a8a2778db605d86928d088fa8259176391807e24f94024fe87ca044938a051c1ee099885e3ad411305da09645e8fea06193ea031dca24d592964ee40a736990aa42c9f5642980c617191e501fc05601f8112077407f01f9356029826a7db86ea4fb81462f793b9051c05605d85de1f78a8a373832e241974a4fc81465008a8250440a701f87de05d940e3c081ce09a9f6e07793ba4fb861202941df01f9355073c33e01541130b19389031c25284e407f01f811250081760158a8a8ec90aa7d587de07099da183998e6628062031810a4ff8abe60182964fc8a661a6a162090940d044c07e0a687de01589de2a281762b281c2676860e663998a0188242503811236981fe0c091fe4fc86ba66c88fa07c9749044c7de2b299da18381c2663998a018824246c807e0a68062070996603b85aa27081fa683811260181de07341f321b824e09189a61cf88e901fdca24e2406b0b1805701a867607c940a01593f63c18aae05d91b246d807e09a886907cd40a015904a4fd406b07c940a2ab938a09a8296065940a01593f63c1899a50398ae01a41f350280564fd8f0605d829a412807d015d40a2ab8056781940d037e33a06e82b5015c05617a940a266806a4ea86f667d4057502899a01597522ef922a09d806a2ab899a53d82960b99a8d015d40a01581f22ab80de7ff95f1037c0de26641f3502899a54f80df19f86660374057015940905ec6b66a3a329054c26a052dfea504412b2a499e1037c99a537806b01995461f78089015cbbe26640330b291a1003c0320039a7900cc00e377800e143806a01580327f393b101ac12a01a805605494e501ac05601a80327f394ee0d280dd01ac1520b1805600c9fce003937e7048e3e147817a019943619d86ae51e826613f875a04d94c267294d207099da7aa873e69f8865015c12a00c9fce003851e04d80560e084fe7f48312704823649a943a53194b207c947d015c13600c9fce015806a04d8032003851e7f3817a19d86ae052a04e2a482120b193a24e7938e07c9395084d36a4db935a4d881f324287e9052ca9227c80663548e3e369a13a05289a245b91762fc89621fc843501ac13600c9fce01580327f3813605e86ae003851e13f875a0a4867608d806a2529ee2282812208e82c64e8938e4688e3e084898e07c93a508eca0a252936e465935a4d88212390898e4dc81f30a787d653c406b01981f201a935908dd9de00cc00e3778031088c31e4f741730bf9f3d00cc032054c00e14340df4e0921e4899f61029c5d6032992100cc0a667e80de02999fa00c412b003812900cda1e00c945600c80a6003815205c969e088867605e422384e917a0768e5905cc15200c8379054c15200cc00e04a80320d1817105ec00e59a403302980320b1800e076991e4e586928588e5a45e403300c938227c80a62ad800e076991e04d8e7a351a41e4d8a0ce39091367d5835105cc0324d740a700380a604aceba))) (q (q (ReplayFast.packedGroup 6 0x50880ea71d81962ab9e0601da00200f805204f867601e815a0be98ae484407b62b94c24df82625344077508801671d80722ab9e0603a8cfa2498cee34180b201082f2084818201d9e9e3c4807902cdc7601c82ea084829a01c82ea08480b27a7854e251807b4f4831a4f840178e08066064826a2aba08226b82b219d9c76065a0fe005807a62b94b101ec0ea83f8016025811e71d8aae82089ae064949e09a82b219d89da0658ece01e825e3a28e3a351954e62c401706480ea2aba082276a072025811e005936e17a81a2531807a6508e8a51a8d463b39925068caae09aa08226b82b219d82e271d40170648aae82089ae77f813e83fa07200580ea71d80728e087a28b68096047819663d877e41a90567d5996206894d63b6836a6ce41a30648aae8b68096047994262d946d064c0ea83f8aae781a2da8e08aae82089ae77f813e0199c7606594ae5309a02534411f2ab9e0683f80ea521949652089fa047949a3bc9ac6584a3824d9948a08e8065047dc76475817619d8aae7819496065826a62b811b6468065045c23253540b377480b102edb424d940271b19f85004d83a60d9666019832a5e1400702e8116009801224988ba45480ea0478a76046825e3a681a209490f66a08d125dea0166bda0021ba8ad200682f617981921c684da019800650e41930a09aea6b79ae66a89ada30481910a0c2820d79c2e70982d670842836f79be60b59bd9047c252249801202e81162ab80ea009873e6a081a21f6a2da2498cca3c4a0020bb40bb02e89a6249a11d02ec92623a8a522b8892623c811e3ae8a1e28188ea294a14e3249e020a080262b4801a00282c217a80b9047c9260b988e9036d4fa55e80da04740bb01980ba4ed428300489263bc8ade0b689a632a99420a04027249803e71d815a00942ff67d899262b415f0c99495004c92632c815e00442fb07481b601242d70b5865644742f74f282ef4d482c24e1415f0578aae0bb402706d81d200942ef0bc812e05481b600942e7294a2d90b6c8f223b89a689d42d722387f624340b304180b201242d301994821df94850afd4621a5941d0aec1ba08441ab06a949103cd67a03c905a39a82d5098c9ea2a588061df9962089826225942b724099c1031cdb607b917603191790a9c7ba019408f274808e76442a32a48da67bd8702830420737282061b5429f36d9af904cd17a3fa81310a6c1b606e40a71ad80a5031d0861ec80c5015e316015429329680550a3dac201542675ca8055097c66201542576688055054c152015412f04b8055094c3ee01542430ef805508fc3ba015423b3698109087c2f60ba81c2185855d042c8fe1df8a9624f810a77590464139ff67c6821e63d423705da32904ddfe636281367af41331a0a335008c132008409371d809105cd4a634e8211003c00e05c4233003a371008c00e00842170038331084c00e0c141f300395c1077c00e7e941d700382bd071c00e829418f003a13d060c00e532417b00388d505dc00e06341670039929054c00e66b413b003885904dc00e82c4127003a0e9048c00e7cc41130039de1012c00e01240bf5e497e222d9841029c12604c800e02f408f37086d501ecc860154043104805500dc122015402700382f28a2400f009800e5d7920d009c026003876e4008ad2029402767e800f0858042249a05a0108216003892601e400f01090420038b2e00d8b0e0448da2085876e24998223368cca474808e060802601991e247b877e1c69cd5023c21601089266088cca044808e0099225023cb0e010904208591d22cb80360448da21db9d427549d2e1fc930e2239d5d009c0360239219003c00e04e8041003c00e04481c64c2400f009800e00d918e4c1400f010800e04d813b4108c8a015413707192f9003c00e02580363af9305003c04200d8216249982232481360038f0a4c192fe4bd90b641b9075003c1360858042249887e2cb80362c38112368876e2c99d7a75f888e7618c8e003948d04de0fe010c11200d82161dd80964d2920e03a81364c293064bf92fa35487824bd994655091be3c38c92010413704d91be483823e3164137044922603a91ee483813a27c813600d8112025934a054982223e8ada42a9f561a1a139054c13a025811200d8c923c3808e010d20e464876e00d8112025934a2cb8b0e3689d7a105920e04d888e76190f60109c9610789a104ec03648641370448a8a2a4933503ac136015404300d8112025934a2cb8b0e368804205e9cd9010c0363c34027044800e009804204e82162b2891a05d8abe03a98226ec92660598cbe0544183489811302591de07581820448ad200d821648680fa47b89160b0a00246741d707591a9060c0964778182075c2163a981c64779e9a46782ce584920d044ceba0858ac28b6811200d8fe1071c026010800e04e404727ba37500dc036085915248340370118035061c5b2015403700d91dd011c046496417b33d8cc6608403700d800e7768abe059c2161db8772) (ReplayFast.packedGroup 6 0x4dc917602c8a322fc936e4da807e634404f68498da41a85d27d5935e62d9f164d840330b280324d3826a013937e64680660528d521bd82a1013c0ea00c804e4d7879646090ba00582ca4d3826a646806633889de4658ad24db8d56234812e4dc8a2230181728ac404f00c82ca4d398fe4d6820e77f919609b80ea04b936e08c80b24dc403300c804e843a1de6f58676019814a6859212070826e012c5fa04180d2091809e012404f00c82ca60393b2013a0be052806500cc2ca1ba8ad2005808200c939236d879645e90a60229d9a028cfc606c861687580a20348109022c9f2174959647982a5020ca9238f826a843a1de6f5867601989de68581c27d0a34a294814a07d86ea2b4945a48494c258188fa240825a53480e21f2a30a0818231014c22e044404f0208266014401b19d80de50740170258016030801a3b48ec606194e9006c096475801603380c23ae817a3628a2e44f8e8a3a393ca3208c6a52181de83c81aa03d80ba0b495b66ca893a3398cf63308e223899b2e6b69b32269836e3a888f66af92de6c940173aea3820138eba2bb80660018096006949a03a94860138eba249893652294820b480f23a78c9a50780a602280164e6408b019949a039808a51840a7278893e2a79ff6043906a36b408b07b81e6510999a4d9401b001809603a9486475804e3ae8eea81a801a44f88fa249948235180660b4948a278a145013c0963ae804e2aa800604080960138eba00180ea81a94965219482369888201980a6249808a52240a73aea05901ac06a02591d901ac06a0b2811501ac11601a91da0498136472806a476811602992223b7812a47c91a61d9876a843a1de810955a19d813e470829e46e413704d919a01a91da4698192685921504dc06a04d91d9029c06a47681160499e9a469406b469806a48580a65669221029c0a647291a60459fce47089421d98ec267f919a27d9c69029d1a60459fce470812a47c918a250876662f81460299fb2466922247a81e236d89f63b090820ad406b04e81167f391c209a918a250876646e958a0aa806a4668236019897a4889136793413b04589f23b2813904ac11604a921627c91a609a89421d98eca06091ba058a1de83e919a4709c6a3a191c9060c12a4858da60458eca27c91a609a918a1d8813a4768136466a10e877929e053812206491ca1b2a00a470922217488e2060419309a98b645d9f267a6922260481837cf806504ec11625087667f391c267f919a07a9c6a04e91ca051922104ad1a609a918a04a91da45391ba060919a7c7a1de06f81ae08c41830459fce47089421d989f607a959a488813b36d86a23b0a21e84d41370b3811504ad1a60459a16049c2ce4664117482809600191d9042c03601240ff2b0827d03be33a08c8139036c17671d40d301881c9032c68e36da09666c81ce46040b33b48985022c9fe04240773b08129016ca9a0c940273628ee63a297ba0b78135006ca1a7e38e8a8188e4a07140070028ece001a23681d8019002c026001801688d80ea2b4805a4e0800a4658a1a049405b00182c2009a2362ab901603d801603a93b64e8939e4e180ca28b88821e798a201940272ab9e0600940531a286864e3401b0058019009c006005a2360068ec60018aae405801688d80ea2b48da600285ea0b093a24e7879a69c400702c802608f80260018efe01d8eba2b4808a03e94d23bf8ad23ae807602280fa50d8ad23ae807602280fa1a2805a38f97b6014408b02c803e4e386865d48089016c0260018efe3bc80b200f80763ae80ea83f82762ab8ad20a580720f3805a5a8962a5a381a65a0405b03e94ed009c0b25d48ad23ae807603680fa3bc803e4ed803e02280da01680762b48eba03e80d202c803e1a080260769735009c02658e405b03680b209d8aae7fb8059034c0b200f9752034803e02240db02c97523bf803e00640d319d9f8658340b300f80b21ba806e022cef22b48eba01d8efe00680fa4eda0fe034808a17a87125379509034c0763bc8efe3ae8ad2006a0fe03e808a0d093b502ccef23bf80ea800a0fe335892633b8d0600f993a8818a1e1baa0361b699760709f6629c827202b870601940af2b180ad01ec6760bf407703a807a0198ef23bf86ea2b18076287a00283f8cd62498cee341a20600f81c280d97527d986da29c827265d870602bcb2259c94461549f7a02b97b2010408729c80fe07f824a093806203b859a514407700f80ea01e80663bc8efe02196865a2950617a99f61a1868216980760999635021c0ea01e80663bc8efe3ae80861a28ad202c82c203440b354899f5021c0ea3bf808501ed59202240772b480da0b0961d014e0fe00f8aae014a2367818019014cefe52b403f00f8aae781a0fe52b805267e8096047806671d8196016d8ae01686ee0df405300f80163bca0fe52c403f67e80163bc8eba71d80720658aae781a0fe03a8052019921e61194c653b81762a598f6369867615188fa23f81b6045803d014c036)) (q (ReplayFast.packedGroup 6 0x533403b01986820528076685804e01489ea24f805e173879645e8fea07a9be22ed809a2a69202481918640491767c98bf238f857201a812e03a94be00494761999526142803e1cc8d5a3148afe3539096435910601187de1ed98f61df87a216d82267419d2a6c2803a01640471ec800630187c62f894fe68c9d0a73c828a18f805a3809c860908215004da1601380120889431010cec600640230228059000c01a011802200280ba002801a0248076007800a51d98fe50c8e3e000820e023804a777867677f80624569f568f294ce0568041018c00a19980ea52f8a9e63f9432083804a777867677f85fe09b812e426823200197b6533404b17f9985008c07a012804e0b38021012c07a006800e02e9455011c01a7c5807a02e9f16008c01e515401b00880467c5801a517404701893b601f9955006c0224878062006943a027800e87781f653a804a53180b2535929e053812201180e20a18231011c09e008806200394ea01294c609d9f3e01989de2a280160019846242804642b9605012c09e6018021006d55a0258019008d21e018947e39180aa013800e53a99566f5a10e87780662a289de012945e0169606105815605a802224094c5012c0aa013800e0189956487804902ac21a027c01e00640971b380d9024c01e53a8bbe4eb826a7c586d251d976a19994de046408736697264ce88ae642407f003807d01dc01e539808601d80ba53b407702194e601d9d95010c26e010400f025800d01bc09601b408f025808d021c096525407b0259441018c096526405b02586d5006c096006405702580fd001c0560018059015c09652040131b3990e1b38276015852604b8036004405b52a805a01880770b39e9a013406352a80ba52c405b4e782ca52a40531e585ce07a8131012c26e87781c2012404304b810900fc0aa1e5403b025806200d955208484be037402f025955100ac2ca51d401f001800b0258009006c16e53a401306381d5003ca1e2b9a23680080ce33b801200381c22878aae2b18296663998a09180d201440130ba82f2010400f003a0fe2878aae2b181c20219f41003c00e070975280d8091003c5c64dd80ea83f993a800892688d8cee33e8cd6033803e3ae8a1e2ab8ac62b481c27d0975280d8a7209c80ae003824a0629966133801a0018012050822a03e80bd006dd727349d166e49c621c68209003caae07081fa054400b005800a2b4800e03a8aae78180b5003c03e002c00e0078009003d1d6554801a01980ea003401b554801a00b80ea01e401b52489de2a2893e554939a510802a36d86a6031949a518807609d801a0279495006c0d6016400b0029bd66858066525802a035a34a01e400b475812e00e800a1b3801a022400b510800a50780c20619499030c04e00580f100ed1d603780ee00e409f81d955203294424e686a681d949236d893e0618a8a277949a03180765188276070805b52482962948abe521890206a948a09e994654ea15d00bc02e81d980e554402f047801d002c02e09a800a046402f00b9495002d496005800a03d8029002d49600b804e5258016002949a0059492035801e8d29442016948501ec0c22b494865258da600591d600380662a580e652680d635487825208a2601e939a040944207f824e171809e057888e23841031a999f617693c901ec1f601ea10d039d1d600380660398029030d49204780c1003dff2400800e44540e75258102675949227c94862a380e64e68da6005a00e51899b267781a9040d49600580f700b800a007df1600740e7810801d032c97e019402f3748016002955100ac0ca0618ac200591d6039939a09a829601c80f600a802e07c82ba002803903dc0e64e6826a475803605940e701380160b1800a52440cb06194962799442005895a24f91d680380ca5189e9a4e6802202d926a03140cb061949651080168039462825917a42981c209e948264193c9031ce46005869236d916e23ea09603280c6522403b507948a51094920058c56039401f006946209a949247598fe08380160af941e0ab8e4604b8232522898e039401b09b803a00b826a475816609a81b60a5949a510801e5248abe2ad948601989de03d801a52240f78ce960a08040f30c793c9006cdb600591d62408c560068075016cdb61778d5201688e2223809d035c0d60658dd2498949a354878e2fc913a070804e5549d9e5109f1663f82be62b40e703a9485002c03e03a8ad200280c1033e002341a235030c01602d40bb0b38031029d3de0b29385027cda62a28eca066408301385e217393c101fc2c2013c082005804e4e0803201f40830259365013c0964d980822b4804e5544083005807f0029379013c04e00d826a7a981d23628ee61f0404f09a811a4df80324e08ac209a8296065807246581761ba81b60138d4601f80821b5808b06e803608440832b0828d01fc0324e08ac209a8296065804e3518a8a06d895a27c919605d867601c820e7c598fe77f93624d6813e08c98b6) (ReplayFast.packedGroup 3 0x3a803652f82120ae81f22a5813e50c9ab653395fe226863605f4013007800a004806e00680763698016007800a0009e9245e90a6008806602989e61798dea351829201540230218001006c01e006802e08780a1006c01a007800a000826a7a6804e0b39ea6481807206d802205d401b00085fe009401300a9395003c2ce51d4003000800e086801e00b400f013800e006920600480a201d401b00280320064013000800e4eb800a2ef8019000c00a00680ba010800209a801a007991a1a08572019893e0528076685804e27a805e004803a26b8a2277f9d92001805a1ed8162))))) (q (ReplayFast.packedGroup 2 0x13800a36980820b3888a52f4013000800609d9f16015400f00191fa000400700480220199bd6013801a01d801e002800e17a8a020058e4619f994a0b380024f78bde0678005008c01209a801a01d8016007800a0008ac20a580727a6804e06d82ce51d92064f78e4619f9e924619012) (ReplayFast.packedGroup 1 0x1e00180022b0828e0008d8a0048076000803600182760038ac2095a2e63ae80ea3518296065991e7fa8066)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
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
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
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
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  intro h8 h16 h22 h63 h70 h72 h78 h84 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30245 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 29 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1133 70),(R (R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1858,(zp true [28,31,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2666 120),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 54 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R Z1248 u72 72) u84 84),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2051,(zp false [6,53] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2885 120),(zp false [27,30,63] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1445,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),Z1445,Z1445⟩,⟨bk43.2.2.1.1.1,(zp false [27,30] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 59 1 [58,63,27] (by decide))⟩,⟨⟨(R Z906 u22 22),(zp true [31,47] [32] 0 1 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u16 Z1631 16),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1159,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z1883,(zp true [31,38,59] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z320,(m.conC 8 (by decide)),Z320,Z320⟩,⟨(R u90 Z1341 90),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [17,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2942,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z611,(zp true [11,37] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1503,(zp true [14,26,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z983 u84 84),(zp true [47,61] [32] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1669,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z1669,Z1669⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1179,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1179,Z1179⟩,⟨Z1944,(zp true [37,47,61] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R u120 Z2774 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 62 4 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1377,(zp true [11,26,41] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨Z2206,(zp false [18,53] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2983,(zp false [51,53,63] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u63 Z1579 63),(zp true [14,35,61] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2328 109),(zp false [51,63] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z1001,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),Z1001,Z1001⟩,⟨Z1745,(zp true [22,28,61] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 15 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 0 (by decide)),Z139,Z139⟩,⟨Z1196,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),Z1196,Z1196⟩,⟨Z2006,(zp false [3,30] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2869 120),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1412,(zp true [11,41,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u16 Z783 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u63 (zu 63 0 [62,61,47] (by decide)) 63)⟩,⟨⟨Z1072,(R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1072,Z1072⟩,⟨bk43.1.1.2.2.2.2,(zp true [22,41,47] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u94 94),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,(zp true [28,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 54 5 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1276 u26 26),(zp true [11,14,61] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2076,(zp false [9,18] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R u120 Z2889 120),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1452 90),(zp true [14,22,28] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.2.1.1,(zp false [27,54] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z932 u84 84),(zp true [35,38] [32] 0 1 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u16 Z1637 16),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1163,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨Z1887,(zp true [31,47,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2742,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z342,(m.conC 0 (by decide)),Z342,Z342⟩,⟨(R u90 Z1348 90),(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2958,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z615,(zp true [11,59] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R Z1513 u94 94),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z988,(R (R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1183,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1183,Z1183⟩,⟨Z1960,(zp true [41,47,61] [] 0 0 (by decide)),Z1960,Z1960⟩,⟨Z2787,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z455,(zp true [47] [16,32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1388,(zp true [11,28,61] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u63 Z1585 63),(zp true [14,41,47] [] 0 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk45.2.2.1.1.2.2,(zp false [57,63] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z1005,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1005,Z1005⟩,⟨Z1756,(zp true [22,31,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2574,(zp false [6,30,57] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 48 5 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1200,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z2018 u47 47),(zp false [3,54] [46] 0 1 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 Z2873 120),(zp false [23,30,57] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1420,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(zp true [26,31] [32] 0 1 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1615,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1615,Z1615⟩,⟨Z2435,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(R u63 (zu 63 0 [62,47,31] (by decide)) 63)⟩,⟨⟨Z1083,(R (R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1083,Z1083⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1151,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1151,Z1151⟩,⟨Z1873,(zp true [31,35,37] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.2.1,(zp false [18,23,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 57 2 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1284 90),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2081 120),(zp false [17,20] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2893,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z568,(R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72),Z568,Z568⟩,⟨Z1466,(zp true [14,22,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z958,(zp true [37,41] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u16 Z1641 16),(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 38 3 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1167,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨bk45.1.1.2.2.1,(zp true [35,37,61] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2757 u22 22) u56 56),(zp false [18,30,57] [] 0 0 (by decide)),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z346,(m.conC 7 (by decide)),Z346,Z346⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,22,31] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,(zp false [18,24] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R Z2970 u26 26),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1517 u94 94),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z993,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1187,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1187,Z1187⟩,⟨(R u70 Z1979 70),(zp false [3,6] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2816 120),(zp false [23,27,30] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,(zp true [11,35,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u63 Z1590 63),(zp true [14,59,61] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk109.2.2.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u63 (zu 62 0 [63,54,30] (by decide)) 63)⟩,⟨⟨Z1009,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨Z1779,(zp true [22,35,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 51 4 (by decide)),Z182,Z182⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2038,(zp false [6,18] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2877 120),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z512,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨Z1430,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1430,Z1430⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1623 u127 127),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R Z2483 u80 80),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1093,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1093,Z1093⟩,⟨Z1840,(zp true [26,31,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2649 u56 56),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 34 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1155,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1155,Z1155⟩,⟨Z1879,(zp true [31,37,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(m.conC 2 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1306,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1306,Z1306⟩,⟨(R u120 Z2089 120),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,26] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1471,(zp true [14,26,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨Z979,(zp true [41,47] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1647,(R (zp true [21,26,47] [] 0 0 (by decide)) u22 22),Z1647,Z1647⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 41 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1175,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1175,Z1175⟩,⟨bk109.1.1.2.2.2.2,(zp true [35,59,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2764 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u72 72),(m.conC 6 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1360,(zp true [11,22,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2201,(zp false [18,30] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u90 Z2976 90),(zp false [30,51,57] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(zp true [14,31,59] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z997,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [22,26,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1191,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),Z1191,Z1191⟩,⟨(R u70 Z1989 70),(zp false [3,23] [46] 0 1 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2823 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22) u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1408,(zp true [11,37,61] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.1.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u63 bk43.2.2.2.2.2.2 63)⟩,⟨⟨(R Z773 u80 80),(zp true [22,37] [16] 1 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1600,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1600,Z1600⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R u63 (R (zl 62 0 [63,58,54,46,30] (by decide)) u47 47) 63)⟩,⟨⟨(R Z1067 u22 22),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1784,(zp true [22,37,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(zb 53 2 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1229,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1229,Z1229⟩,⟨Z2047,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2047,Z2047⟩,⟨(R u120 Z2881 120),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1439 u26 26),(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1627,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩,⟨⟨Z1125,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1125,Z1125⟩,⟨Z1849,(zp true [26,47,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 29 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1134,(R (R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1134,Z1134⟩,⟨Z1859,(zp true [28,35,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2671 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 54 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1254,(zp true [11,14,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2054,(zp false [6,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2886 120),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1446,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1446,Z1446⟩,⟨bk107.2.1.2.1.2.2,(zp false [27,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨(R (R Z908 u22 22) u26 26),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u16 Z1633 16),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 1 [59,47,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 37 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1160,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1160,Z1160⟩,⟨Z1884,(zp true [31,38,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z323 u8 8),(zb 59 3 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2946,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),(zp true [11,41] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1506,(zp true [14,26,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩,⟨⟨(R Z984 u84 84),(zp true [47,61] [32] 0 1 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.1,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1180,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),Z1180,Z1180⟩,⟨Z1946,(zp true [37,59,61] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨(R u120 Z2775 120),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 62 5 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1383,(zp true [11,26,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2984,(zp false [53,57,63] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u63 Z1581 63),(zp true [14,37,59] [] 0 0 (by decide)),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨Z2329,(zp false [53,57] [46] 0 1 (by decide)),Z2329,Z2329⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z1002,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1002,Z1002⟩,⟨Z1748,(zp true [22,31,37] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 1 (by decide)),Z141,Z141⟩,⟨Z1197,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),Z1197,Z1197⟩,⟨Z2012,(zp false [3,33] [40] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R u120 Z2870 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,(zp true [11,47,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.1.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u16 Z784 16),(zp true [22,47] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1609,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1609,Z1609⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R u63 (zu 63 0 [62,61,31] (by decide)) 63)⟩,⟨⟨Z1076,(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1076,Z1076⟩,⟨Z1807,(zp true [22,41,59] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 11 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1148,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1148,Z1148⟩,⟨Z1867,(zp true [28,47,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.1.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 9 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,(zp false [9,23] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨(R u120 Z2890 120),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z559,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),Z559,Z559⟩,⟨(R u90 Z1455 90),(zp true [14,22,31] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.2.2.2.1,(zp false [27,57] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨Z936,(zp true [35,47] [32] 0 1 (by decide)),Z936,Z936⟩,⟨Z1638,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1638,Z1638⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1164,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨Z1888,(zp true [31,47,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2751,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2751,Z2751⟩⟩,⟨⟨Z343,(m.conC 1 (by decide)),Z343,Z343⟩,⟨(R u90 Z1349 90),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2960,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,61] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [30,39] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z990,(R (R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z990,Z990⟩,⟨(R Z1676 u80 80),(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1184,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),Z1184,Z1184⟩,⟨Z1964,(zp true [41,59,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u63 Z2801 63),(zp false [20,57,63] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z459,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨Z1391,(zp true [11,31,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,27] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [21,47] [16] 1 0 (by decide)) u22 22),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u63 Z1587 63),(zp true [14,41,59] [] 0 0 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z1006,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1006,Z1006⟩,⟨Z1768,(zp true [22,31,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(zp false [6,57,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 51 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2022 u47 47),(zp false [3,57] [46] 0 1 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2874 120),(zp false [23,33,57] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1421,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(zp false [23,53] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 0 [58,57,51] (by decide))⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [26,37] [32] 0 1 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1620 u127 127),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u16 Z2455 16),(zp false [3,23,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z1089,(R (R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1089,Z1089⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1152,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨Z1875,(zp true [31,35,38] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 57 3 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1286 90),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2083 120),(zp false [17,23] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1467,(zp true [14,22,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨Z959,(zp true [37,47] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u16 Z1642 16),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 39 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1168,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1168,Z1168⟩,⟨bk45.1.1.2.2.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R (R Z2760 u22 22) u56 56),(zp false [18,30,63] [] 0 0 (by decide)),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(zb 61 2 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [11,22,35] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,(zp false [18,27] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2971 u26 26),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1523,(zp true [14,31,37] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.1.2,(zp false [30,57] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 61 0 [60,57,53] (by decide))⟩,⟨⟨Z994,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,26,28] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1188,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1188,Z1188⟩,⟨(R u70 Z1982 70),(zp false [3,17] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2817 120),(zp false [23,27,51] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,(zp true [11,35,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u63 bk43.2.2.2.2.1.2 63)⟩,⟨⟨(R Z750 u47 47),(zp true [22,31] [16] 1 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1591 63),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u63 (R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47) 63)⟩,⟨⟨(R Z1063 u22 22),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1780,(zp true [22,35,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,23,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zb 51 5 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2043,(zp false [6,20] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,37] [16] 1 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1431,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,27] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,31] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1624 u127 127),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R Z2484 u80 80),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩,⟨⟨Z1094,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1094,Z1094⟩,⟨Z1841,(zp true [26,37,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R Z2650 u56 56),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 35 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1156,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72),Z1156,Z1156⟩,⟨Z1880,(zp true [31,37,59] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 59 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1335 90),(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2092 120),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z589,(zp true [11,28] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1474,(zp true [14,26,37] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨Z980,(zp true [41,61] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1656,(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),Z1656,Z1656⟩,⟨bk113.1.1.1.1.1,(zp false [3,33,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 41 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1176,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1176,Z1176⟩,⟨bk109.1.1.2.2.2.1,(zp true [37,38,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2771 120),(zp false [20,27,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z351 u72 72),(zb 62 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1362,(zp true [11,22,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2202,(zp false [18,33] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2978,(zp false [30,53,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(zp true [14,31,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z998,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,26,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1192,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1192,Z1192⟩,⟨Z1990,(zp false [3,24] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2839 u127 127),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1409,(zp true [11,38,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u63 bk43.2.2.2.2.2.1 63)⟩,⟨⟨(R Z774 u80 80),(zp true [22,37] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1601,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,18,27] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63)⟩,⟨⟨Z1068,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,37,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zb 53 3 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u120 Z1231 120),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2048,(zp false [6,30] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2882 120),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1440 90),(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [24,54] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,35] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1628 16),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩,⟨⟨(R u70 Z1127 70),(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,(zp true [26,47,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2659 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u70 Z1137 70),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,(zp true [28,37,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2678 u84 84),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 54 2 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1267,(zp true [11,14,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2060,(zp false [6,57] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2887 120),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1449,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1449,Z1449⟩,⟨bk107.2.1.2.1.2.1,(zp false [27,51] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u90 Z926 90),(zp true [31,61] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1634,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1634,Z1634⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u120 (zu 63 1 [55,47,31] (by decide)) 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 37 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨Z1885,(zp true [31,41,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2731,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z340,(zb 59 4 (by decide)),Z340,Z340⟩,⟨(R u90 Z1343 90),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2949,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,47] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1507,(zp true [14,28,31] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z985 u84 84),(zp true [59,61] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1673 u94 94),(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 42 2 (by decide)),Z88,Z88⟩,⟨Z1181,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1949,(zp true [38,47,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2776 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1385,(zp true [11,26,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.1.1.1,(zp false [18,57] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2985 90),(zp false [54,57,63] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u63 Z1582 63),(zp true [14,37,61] [] 0 0 (by decide)),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk45.2.2.1.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨Z1003,(R (R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1003,Z1003⟩,⟨Z1754,(zp true [22,31,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 48 2 (by decide)),Z161,Z161⟩,⟨Z1198,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1198,Z1198⟩,⟨Z2015,(zp false [3,51] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨(R u120 Z2871 120),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1418,(zp true [11,47,61] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z787 16),(zp true [22,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1610,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R u63 (zu 63 0 [62,59,47] (by decide)) 63)⟩,⟨⟨Z1077,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1077,Z1077⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,47,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1149,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨Z1869,(zp true [28,47,61] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.2.1.1.1,(zp false [18,23,27] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 56 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u90 Z1281 90),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2078 120),(zp false [9,30] [46] 0 1 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2891 120),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z565,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1458,(zp true [14,22,35] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk107.2.1.2.2.2.2,(zp false [27,63] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zu 59 1 [57,43,27] (by decide))⟩,⟨⟨Z941,(zp true [35,61] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u16 Z1639 16),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1165,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z1165,Z1165⟩,⟨Z1889,(zp true [31,59,61] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2755 u56 56),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z344,(zb 61 0 (by decide)),Z344,Z344⟩,⟨(R u90 Z1353 90),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,(zp false [18,20] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2963,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.1.2,(zp false [30,51] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk109.2.2.1.2.1⟩,⟨⟨Z991,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [21,47,59] [] 0 0 (by decide)) u22 22),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 44 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1185,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Z1185,Z1185⟩,⟨(R Z1965 u6 6),(zp true [47,59,61] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u63 Z2807 63),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z463,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),Z463,Z463⟩,⟨Z1393,(zp true [11,31,61] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨Z724,(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),Z724,Z724⟩,⟨(R u63 Z1588 63),(zp true [14,47,59] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z1007,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1007,Z1007⟩,⟨Z1772,(zp true [22,35,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 51 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨Z2025,(zp false [3,63] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R u120 Z2875 120),(zp false [23,57,63] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1422,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨Z2242,(zp false [23,54] [46] 0 1 (by decide)),Z2242,Z2242⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1621 u127 127),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R Z2456 u47 47),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2456 u47 47),(R Z2456 u47 47)⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z1090,(R (R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1090,Z1090⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2628,(zp false [17,23,33] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1153,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1153,Z1153⟩,⟨Z1876,(zp true [31,35,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z283 70),(zb 57 4 (by decide)),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u90 Z1287 90),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2086,(zp false [17,24] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2916,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1468,(zp true [14,22,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.2.1.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z960,(zp true [37,59] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1643,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1643,Z1643⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1172,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1172,Z1172⟩,⟨bk45.1.1.2.2.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u120 Z2762 120),(zp false [18,51,54] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z348 u72 72),(zb 61 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,22,37] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2178,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2178,Z2178⟩,⟨Z2973,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,61] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(zp true [14,31,41] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [30,63] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z995,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [22,26,31] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.2.1.1,(zp false [6,27,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1189,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1985 70),(zp false [3,18] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2819 120),(zp false [23,27,63] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,(zp true [11,37,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk107.2.1.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z767,(zp true [22,31] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R u63 Z1592 63),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk109.2.2.1.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R u63 (R (zl 62 0 [63,60,58,46,30] (by decide)) u47 47) 63)⟩,⟨⟨(R Z1064 u22 22),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1781,(zp true [22,37,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.2,(zp false [9,27,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 53 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2044,(zp false [6,23] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2879 120),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1432,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1432,Z1432⟩,⟨bk43.2.1.2.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1625,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨(R Z2485 u80 80),(zp false [3,23,54] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨Z1122,(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1122,Z1122⟩,⟨Z1843,(zp true [26,37,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨(R Z2651 u56 56),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1157,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72),Z1157,Z1157⟩,⟨Z1881,(zp true [31,37,61] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 59 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1336 90),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),(zp false [17,30] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z599,(zp true [11,31] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1477,(zp true [14,26,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z981,(zp true [47,59] [32] 0 1 (by decide)),Z981,Z981⟩,⟨Z1658,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z1658,Z1658⟩,⟨(R u113 Z2521 113),(zp false [3,33,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 41 4 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1177,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨Z1939,(zp true [37,41,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2772 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z352,(zb 62 2 (by decide)),Z352,Z352⟩,⟨Z1365,(zp true [11,22,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2203,(zp false [18,39] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u90 Z2979 90),(zp false [33,57,63] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1573,(zp true [14,35,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.1.1.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨Z999,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z999,Z999⟩,⟨Z1731,(zp true [22,28,31] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1193,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1193,Z1193⟩,⟨Z1996,(zp false [3,27] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2867 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,(zp true [11,38,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z775 u80 80),(zp true [22,38] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1603,Z1603⟩,⟨bk109.2.1.2.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z1070,(R (R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22) u72 72) u84 84),Z1070,Z1070⟩,⟨bk43.1.1.2.2.1.2,(zp true [22,38,41] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(zb 53 4 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u120 Z1236 120),(zp true [11,14,22] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2049,(zp false [6,39] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2883 120),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1442 90),(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,63] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 59 1 [58,57,27] (by decide))⟩,⟨⟨Z883,(zp true [31,37] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1629,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1629,Z1629⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨Z1128,(R (R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22) u72 72),Z1128,Z1128⟩,⟨Z1853,(zp true [26,59,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2660 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u70 Z1140 70),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,(zp true [28,38,61] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2681,(zp false [17,51,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(m.conC 3 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1275 u26 26),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2070 u56 56),(zp false [6,63] [46] 0 1 (by decide)),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 Z2888 120),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1451 90),(zp true [14,22,26] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨(R u90 Z927 90),(zp true [35,37] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1635 16),(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u127 127)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1162,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1162,Z1162⟩,⟨Z1886,(zp true [31,41,61] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2734,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z341,(zb 59 5 (by decide)),Z341,Z341⟩,⟨(R u90 Z1347 90),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2952,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,47] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1510,(zp true [14,28,35] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1182,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1182,Z1182⟩,⟨Z1955,(zp true [41,47,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2785,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11] [16,32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1387,(zp true [11,28,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1584,(zp true [14,38,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.2.1.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z1004,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),Z1004,Z1004⟩,⟨Z1755,(zp true [22,31,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 48 4 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1199,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2017 u47 47),(zp false [3,53] [46] 0 1 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2872 120),(zp false [23,30,33] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1419,(zp true [11,59,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127)⟩,⟨⟨(R u16 Z796 16),(zp true [22,61] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1612,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,23,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R u63 (zu 63 0 [62,59,31] (by decide)) 63)⟩,⟨⟨Z1082,(R (R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1082,Z1082⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1150,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1150,Z1150⟩,⟨Z1870,(zp true [28,59,61] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,(zp false [17,18] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R u120 Z2892 120),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z567,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72),Z567,Z567⟩,⟨(R Z1464 u84 84),(zp true [14,22,37] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨Z957,(zp true [37,38] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1640,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1640,Z1640⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1166,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72),Z1166,Z1166⟩,⟨Z1890,(zp true [35,37,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2756 u22 22) u56 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z345,(zb 61 1 (by decide)),Z345,Z345⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [11,22,28] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,(zp false [18,23] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R Z2968 u26 26),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z618,(zp true [14,31] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1516 u94 94),(zp true [14,28,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩,⟨⟨Z992,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨Z1678,(R (zp true [21,47,61] [] 0 0 (by decide)) u22 22),Z1678,Z1678⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1186,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1969 u6 6),(zp false [18] [40,46] 0 1 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2810 u56 56),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z474,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),Z474,Z474⟩,⟨Z1394,(zp true [11,35,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨(R u16 Z729 16),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1589,(zp true [14,47,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u63 (zu 62 0 [63,58,54] (by decide)) 63)⟩,⟨⟨Z1008,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1008,Z1008⟩,⟨Z1778,(zp true [22,35,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 51 2 (by decide)),Z176,Z176⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2032,(zp false [6,17] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2876 120),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1423,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1622 u127 127),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨Z2482,(zp false [3,23,39] [] 0 0 (by decide)),Z2482,Z2482⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨Z1091,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1091,Z1091⟩,⟨Z1837,(zp true [26,28,61] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2648,(zp false [17,23,39] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1154,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1154,Z1154⟩,⟨Z1877,(zp true [31,35,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,23,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 57 5 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1293,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1293,Z1293⟩,⟨(R u120 Z2087 120),(zp false [17,27] [46] 0 1 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z579,(zp true [11,22] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1469,(zp true [14,26,28] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z962,(zp true [37,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1645 16),(R (zp true [21,22,61] [] 0 0 (by decide)) u22 22),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1173,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1173,Z1173⟩,⟨bk109.1.1.2.1.1,(zp true [35,47,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2763 120),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u72 72),(zb 62 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,22,38] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2179,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2179,Z2179⟩,⟨Z2975,(zp false [30,33,63] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,61] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1541 u22 22) u26 26),(zp true [14,31,47] [] 0 0 (by decide)),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk109.1.2.2.1.1,(zp false [30,63] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z996,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,26,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1190,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1190,Z1190⟩,⟨(R u70 Z1988 70),(zp false [3,20] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2820 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72) u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,(zp true [11,37,59] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u63 bk43.2.2.2.1.1 63)⟩,⟨⟨(R Z772 u80 80),(zp true [22,35] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1599,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,17,54] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u63 (R (zl 62 0 [63,60,54,46,30] (by decide)) u47 47) 63)⟩,⟨⟨(R Z1065 u22 22),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1782,(zp true [22,37,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 53 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2046,(zp false [6,27] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2880 120),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1433,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1433,Z1433⟩,⟨bk43.2.1.2.2.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1626,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R Z2486 u80 80),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R u70 Z1124 70),(R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,(zp true [26,41,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2653 u56 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1158,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1158,Z1158⟩,⟨Z1882,(zp true [31,38,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,27,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 59 2 (by decide)),Z300,Z300⟩,⟨(R u90 Z1337 90),(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,33] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z605,(zp true [11,35] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1483,(zp true [14,26,47] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R u63 bk45.2.2.2.2.1.1 63)⟩,⟨⟨Z982,(zp true [47,61] [16] 0 0 (by decide)),Z982,Z982⟩,⟨Z1660,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1660,Z1660⟩,⟨Z2522,(zp false [3,39,63] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1178,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨Z1943,(zp true [37,47,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2773 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,(zb 62 3 (by decide)),Z406,Z406⟩,⟨Z1374,(zp true [11,22,61] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2204,(zp false [18,51] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R u90 Z2982 90),(zp false [39,57,63] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u63 Z1576 63),(zp true [14,35,59] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk109.2.1.2.1.1,(zp false [51,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z1000,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Z1000,Z1000⟩,⟨Z1742,(zp true [22,28,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 10 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1194,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1194,Z1194⟩,⟨Z2003,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2003,Z2003⟩,⟨(R u120 Z2868 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,(zp true [11,41,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z776,(zp true [22,41] [16] 1 0 (by decide)),Z776,Z776⟩,⟨Z1604,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,18,33] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u63 (zu 63 0 [62,61,59] (by decide)) 63)⟩,⟨⟨Z1071,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u84 84),Z1071,Z1071⟩,⟨bk43.1.1.2.2.1.1,(zp true [22,38,59] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z194,(zb 53 5 (by decide)),Z194,Z194⟩,⟨(R u120 Z1242 120),(zp true [11,14,28] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2050,(zp false [6,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2884 120),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1443 90),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R (R Z905 u22 22) u26 26),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1630,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(zp false [3,27,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u120 (zu 63 1 [59,55,47] (by decide)) 120)⟩,⟨⟨(R u70 Z1131 70),(R (R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,(zp true [28,31,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2665 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 29 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
