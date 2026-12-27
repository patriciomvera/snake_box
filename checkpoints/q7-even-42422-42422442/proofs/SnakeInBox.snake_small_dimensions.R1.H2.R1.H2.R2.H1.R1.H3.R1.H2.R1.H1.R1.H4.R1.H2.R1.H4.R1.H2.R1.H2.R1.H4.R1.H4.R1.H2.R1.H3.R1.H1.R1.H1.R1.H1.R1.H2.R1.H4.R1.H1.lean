import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s22622 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297870661063897497616) (lf 90117) (lf 90117)) (node (lf 130304007577765) (lf 9298077849736501100602) (lf 130304007577765) (lf 130304007577765)) (lf 123709085556881) (lf 132507057660081)) (node (node (lf 13624500363) (lf 136350717116456) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675118133396) (lf 846754804666581004) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1810643) (lf 16980599019)) (node (node (lf 114910844690577) (lf 139653010145376) (lf 114910844690577) (lf 114910844690577)) (node (lf 140200686117051) (lf 104466222415934) (lf 140200686117051) (lf 140200686117051)) (lf 7852564517) (lf 3490079)) (node (node (lf 126455112851590) (lf 139649520484396) (lf 126455112851590) (lf 126455112851590)) (node (lf 59928551710733) (lf 114361021104176) (lf 59928551710733) (lf 59928551710733)) (lf 62129722466349) (lf 3408225))) (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (node (lf 62125695639569) (lf 9298239989218691383372) (lf 62125695639569) (lf 62125695639569)) (lf 102762089264516544363790356) (lf 139104933028083)) (node (node (lf 918828891648401546) (lf 1687630) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2039991) (lf 846773496364531724) (lf 2039991) (lf 2039991)) (lf 8389369941) (lf 1139548161054703836)) (node (node (lf 10671546503) (lf 123155906297886) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 6494019616045590200356) (lf 175926223028272) (lf 175926223028272)) (lf 6912794663) (lf 3326251)) (node (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 16376103028) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605) (lf 3244397))) (node (node (node (lf 9597689991) (lf 9298077826646756917264) (lf 9597689991) (lf 9597689991)) (node (lf 132503030800529) (lf 720652915320127496) (lf 132503030800529) (lf 132503030800529)) (lf 103367511432038938879508502) (lf 8121147447)) (node (node (lf 927828394254614662) (lf 112162668904506) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911211163) (lf 792721504877281294) (lf 105015911211163) (lf 105015911211163)) (lf 1827023) (lf 1148555359906676926)) (node (node (lf 1302559) (lf 9150512888952648220702) (lf 1302559) (lf 1302559)) (node (lf 11953940565911115702276) (lf 134151425392676) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 136905372803303) (lf 3440961)) (node (node (lf 15637749897) (lf 131955220676686) (lf 15637749897) (lf 15637749897)) (lf 131405532684431) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 113260301500446) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322962) (lf 90169080578056) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 794713) (lf 1693419988264484952)) (node (node (lf 97316511015053) (lf 131955086458956) (lf 97316511015053) (lf 97316511015053)) (node (lf 139101174472877) (lf 792723705108496420) (lf 139101174472877) (lf 139101174472877)) (lf 876645) (lf 3326223)) (node (node (lf 105563922088080) (lf 7084387486198430908456) (lf 105563922088080) (lf 105563922088080)) (node (lf 5436383241) (lf 1098981674580869162) (lf 5436383241) (lf 5436383241)) (lf 8255266859) (lf 3408207)) (node (node (lf 26941055131661) (lf 7822257256844736544822) (lf 26941055131661) (lf 26941055131661)) (lf 6510223437) (lf 62129722695729) (lf 92368640737296)))) (node (node (node (node (lf 1138821) (lf 94567664025616) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 9150666026733141884986) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1008921229322190992) (lf 1085498367919390896)) (node (node (lf 3020038157) (lf 100067101294636) (lf 3020038157) (lf 3020038157)) (node (lf 34638307581975) (lf 792721504743063564) (lf 34638307581975) (lf 34638307581975)) (lf 2056415) (lf 17114816699)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (node (lf 140200551866551) (lf 134153036365940) (lf 140200551866551) (lf 140200551866551)) (lf 15638241477) (lf 3227941)) (node (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 12617924658) (lf 59928551661581) (lf 59928551661581)) (lf 110016382146554406048989228) (lf 3514795))) (node (node (node (lf 10000375941) (lf 7600878292670588829712) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914660876304) (lf 9298276037806919712880) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9003002018649834406036) (lf 139104933028053)) (node (node (lf 17043571204107) (lf 2031736) (lf 17043571204107) (lf 17043571204107)) (node (lf 2040001) (lf 936852085981970444) (lf 2040001) (lf 2040001)) (lf 1024093) (lf 9335178535360133824700)) (node (node (lf 483355) (lf 139648580960286) (lf 483355) (lf 483355)) (node (lf 106115691421873) (lf 846773497975144484) (lf 106115691421873) (lf 106115691421873)) (lf 15638257831) (lf 3309873)) (node (node (lf 11342766217) (lf 116561118134336) (lf 11342766217) (lf 11342766217)) (node (lf 8707800064226900869260) (lf 114362363281476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 10134610055) (lf 9298113855443775946768) (lf 10134610055) (lf 10134610055)) (node (lf 1080961228892078224) (lf 720654014831771656) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2023641) (lf 17114800375)) (node (node (lf 44531361898509) (lf 131953878499386) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227824150620029082) (lf 12617629710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 10551960982613777367054) (lf 9150666011339979096094) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125358554316997) (lf 96768163708966) (lf 125358554316997) (lf 125358554316997)) (lf 136905372803241) (lf 3547567)) (node (node (lf 1342130966965354539) (lf 138552693194836) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 8781650092566125265038) (lf 1144046262788374758) (lf 3416479))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (node (lf 2007219) (lf 846773496096096264) (lf 2007219) (lf 2007219)) (lf 16711885013) (lf 16712016089)) (node (node (lf 114908697059465) (lf 123159127523406) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356244535) (lf 1044925284241702948) (lf 35738356244535) (lf 35738356244535)) (lf 1925349) (lf 3227925)) (node (node (lf 10773348923201055662084) (lf 7527136365566029725736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12101532535098593296452) (lf 127554758180906) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 15906726091) (lf 3375445)) (node (node (lf 59926403964941) (lf 7822347328837284118582) (lf 59926403964941) (lf 59926403964941)) (lf 53331750395921) (lf 111225344864161882050265136) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 9371720687753653223440) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 9298077853035035983936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1080987069898653840) (lf 8255332403)) (node (node (lf 81000834017446539126980612) (lf 123156845821996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388647) (lf 6493992581253686394892) (lf 12282388647) (lf 12282388647)) (lf 1663131) (lf 14020088513050675347548)) (node (node (lf 1243039678052057092) (lf 6715371534432717832222) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1144019871287689398) (lf 13959954512) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 15906676901) (lf 3211559)) (node (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 1062957276816310340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639725) (lf 3228003))) (node (node (node (lf 13221666949) (lf 7527136352371890192400) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766697) (lf 14161412144) (lf 106114751766697) (lf 106114751766697)) (lf 729111) (lf 16712114389)) (node (node (lf 87420906365067) (lf 105565330604086) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 7231979437793722482700) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 14093884496544902398014)) (node (node (lf 12550660251) (lf 8264961087021922041886) (lf 12550660251) (lf 12550660251)) (node (lf 106115691323553) (lf 96768029491236) (lf 106115691323553) (lf 106115691323553)) (lf 16577781927) (lf 3309875)) (node (node (lf 97318121808009) (lf 138551351017536) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 129757942218856) (lf 1695823) (lf 1695823)) (lf 9298226494919463764140) (lf 3539313))) (node (node (node (lf 13356032135) (lf 9372080975723843518480) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 792721504474628104) (lf 1466419) (lf 1466419)) (lf 2023623) (lf 17114783975)) (node (node (lf 26939175837705) (lf 112163071557696) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953559227) (lf 10738630676) (lf 12953559227) (lf 12953559227)) (lf 1585320401457315920) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276964839556) (lf 12617826342) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1117020816129425576) (lf 3424585)) (node (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 53331750412365) (lf 1144045712696983758) (lf 3539325))) (node (node (node (lf 5033517067) (lf 100066832859176) (lf 5033517067) (lf 5033517067)) (node (lf 1548437) (lf 1062952875280138248) (lf 1548437) (lf 1548437)) (lf 1007709) (lf 8389615731)) (node (node (lf 88520417976457) (lf 139651802185806) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956087) (lf 11141382182) (lf 69823350956087) (lf 69823350956087)) (lf 1990891) (lf 3440925)) (node (node (lf 11611185285) (lf 8855355982071061905448) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 936852088397889584) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3490133)) (node (node (lf 59926403915789) (lf 8265096208204882935862) (lf 59926403915789) (lf 59926403915789)) (lf 7583965201) (lf 132507192107241) (lf 116557896908816)))) (node (node (node (node (lf 1409392645) (lf 112159850332176) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 8265069198701746569292) (lf 62126769446957) (lf 62126769446957)) (lf 1744981) (lf 66528306159701)) (node (node (lf 112711552868493) (lf 1490998) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577388711) (lf 6494019602851450667020) (lf 16577388711) (lf 16577388711)) (lf 6510321741) (lf 14020088513050675347548)) (node (node (lf 2080563219) (lf 100066161770526) (lf 2080563219) (lf 2080563219)) (node (lf 1581121) (lf 6494001601647080685604) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3162411)) (node (node (lf 57727112224777) (lf 105565599039546) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 15570796648) (lf 112713566560397) (lf 112713566560397)) (lf 132507057823917) (lf 3228009))) (node (node (node (lf 2617319431) (lf 9298023783451228373008) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607917) (lf 1728700) (lf 132504104607917) (lf 132504104607917)) (lf 778263) (lf 9298276040563618513108)) (node (node (lf 711647915559436422) (lf 136351656640566) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11585104749883086422042) (lf 8707800028486463782924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 778319) (lf 140204578824383)) (node (node (lf 1279072873453092876) (lf 9150422816960100646942) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953460897) (lf 12617809956) (lf 12953460897) (lf 12953460897)) (lf 66528037642281) (lf 3391803)) (node (node (lf 128104447385737) (lf 136353133035596) (lf 128104447385737) (lf 128104447385737)) (lf 100949364644900102929465358) (lf 13503584177088541573222) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 100066161770526) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308953267) (lf 6125057697579801018376) (lf 16308953267) (lf 16308953267)) (lf 1777753) (lf 13872496543863466164312)) (node (node (lf 10035389090457605750796) (lf 136352327729216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16980091067) (lf 96766955749396) (lf 16980091067) (lf 16980091067)) (lf 1013431976714764448) (lf 3244301)) (node (node (lf 106113677910161) (lf 138549740404776) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503843527) (lf 8707655929791062081578) (lf 15503843527) (lf 15503843527)) (lf 7315742795) (lf 3457357)) (node (node (lf 1053944578930204810) (lf 139654889193596) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 7583965263) (lf 62129856946225) (lf 3441023))) (node (node (node (lf 13624254603) (lf 113260972589096) (lf 13624254603) (lf 13624254603)) (node (lf 2007189) (lf 107761266884616) (lf 2007189) (lf 2007189)) (lf 614427) (lf 8523833451)) (node (node (lf 114909770817677) (lf 139652204838996) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823216705567) (lf 1044931881311469616) (lf 69823216705567) (lf 69823216705567)) (lf 7047258149) (lf 3359007)) (node (node (lf 1324114369164148775) (lf 100067101294636) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 13758980235) (lf 12617908272) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 3391835)) (node (node (lf 95119232770189) (lf 9371954895824997842998) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353743) (lf 132507192074417) (lf 138548129792016))))) (node (node (node (node (node (lf 90119) (lf 92368640737296) (lf 90119) (lf 90119)) (node (lf 130304812916909) (lf 8855364999165921312826) (lf 130304812916909) (lf 130304812916909)) (lf 132505178579089) (lf 132506789224625)) (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7231763265011608305676) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 136355548954736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 140200686117047) (lf 107764757299268) (lf 140200686117047) (lf 140200686117047)) (lf 6778560549) (lf 3522847)) (node (node (lf 1035927981128999046) (lf 8265060173910305767468) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928820162629) (lf 127555160834096) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005) (lf 3440993))) (node (node (node (lf 10000343173) (lf 139647641436176) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446929) (lf 8855446074954330406990) (lf 62126769446929) (lf 62126769446929)) (lf 102762974726248130400632852) (lf 16712114419)) (node (node (lf 918828891447050372) (lf 1736788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953510057) (lf 8707655913298387664908) (lf 12953510057) (lf 12953510057)) (lf 761941) (lf 1139548161054703804)) (node (node (lf 12282224791) (lf 131951999451166) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 846770199440212004) (lf 175926223028272) (lf 175926223028272)) (lf 16040927463) (lf 3178801)) (node (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 127556100358206) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3342701))) (node (node (node (lf 10134560903) (lf 9371864802941729341456) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607889) (lf 846753704886501384) (lf 132504104607889) (lf 132504104607889)) (lf 1777875) (lf 7986896951)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (node (lf 138001528610987) (lf 103364831592462) (lf 138001528610987) (lf 138001528610987)) (lf 2089183) (lf 1148553160883421374)) (node (node (lf 10551960965571011592206) (lf 8265096195010743402526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 846770199574429734) (lf 125908377247941) (lf 125908377247941)) (lf 132506789404841) (lf 3473729)) (node (node (lf 8560081976655523119240) (lf 138552290541646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8781650092566125297862) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 92368171745412) (lf 116558836432926) (lf 92368171745412) (lf 92368171745412)) (node (lf 1548467) (lf 6494001586253917896712) (lf 1548467) (lf 1548467)) (lf 8120967257) (lf 1693419988130267224)) (node (node (lf 114908697059469) (lf 136353133035596) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091053) (lf 103365100175396) (lf 16980091053) (lf 16980091053)) (lf 876647) (lf 3375377)) (node (node (lf 123156108132496) (lf 7527109343968265453608) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047159877) (lf 12617859114) (lf 7047159877) (lf 7047159877)) (lf 7181262891) (lf 3440975)) (node (node (lf 59926672416811) (lf 8855274924974350483510) (lf 59926672416811) (lf 59926672416811)) (lf 7583965261) (lf 62129722499121) (lf 94567664025616)))) (node (node (node (node (lf 1204357) (lf 7527046280379342618640) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 9372026955618059157562) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1080978823360118928) (lf 1085498367650955440)) (node (node (lf 5167521805) (lf 102266124582956) (lf 5167521805) (lf 5167521805)) (node (lf 11437512784544503578646) (lf 103364831576076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056403) (lf 16846315707)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 1540256) (lf 140200551866527) (lf 140200551866527)) (lf 15638241445) (lf 3309861)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 882809993186279486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091627) (lf 3539297))) (node (node (node (lf 11074117765) (lf 7527109330774125920272) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333661712) (lf 1004407180440879124) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 9002984002601856041108) (lf 16980582645)) (node (node (lf 43432789811215) (lf 2064508) (lf 43432789811215) (lf 43432789811215)) (node (lf 2039977) (lf 1062952875548573708) (lf 2039977) (lf 2039977)) (lf 15101305045) (lf 1139544861982818492)) (node (node (lf 3959676955) (lf 6863008537417445982238) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421857) (lf 7674638258362913259556) (lf 106115691421857) (lf 106115691421857)) (lf 16577847527) (lf 3326257)) (node (node (lf 15637749927) (lf 123158187999296) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 129755526299716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167084) (lf 3408241))) (node (node (node (lf 11208351879) (lf 9298239956233342550032) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564863632) (lf 846754804398145544) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1777815) (lf 16712130791)) (node (node (lf 26939175854089) (lf 136351925076026) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227824150619963546) (lf 114358739402766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12986944728738600517712) (lf 3293443)) (node (node (lf 86441664369572064459407374) (lf 9298275992726942973982) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 116561924366468) (lf 855787294433984550) (lf 116561924366468) (lf 116561924366468)) (lf 1117024664621465828) (lf 3342661)) (node (node (lf 1342130966025822218) (lf 139652204838996) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 8781650092016033906830) (lf 1080995317913796814) (lf 3441021))) (node (node (node (lf 2885787659) (lf 138549069316126) (lf 2885787659) (lf 2885787659)) (node (lf 12685041813) (lf 8560081958509419560968) (lf 12685041813) (lf 12685041813)) (lf 16711950553) (lf 1121531563521933528)) (node (node (lf 97317584773263) (lf 131955220676686) (lf 97317584773263) (lf 97317584773263)) (node (lf 35738356244511) (lf 1098968479770247204) (lf 35738356244511) (lf 35738356244511)) (lf 1990885) (lf 3293461)) (node (node (lf 1315106069726666756) (lf 8265006128515753967656) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12101460473105837752328) (lf 134151828045866) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 15906726059) (lf 3391829)) (node (node (lf 26941055082509) (lf 8265069186607118663734) (lf 26941055082509) (lf 26941055082509)) (lf 62127843418129) (lf 13577312605488510795824) (lf 105562780467216)))) (node (node (node (node (lf 80273610948740) (lf 100065222246416) (lf 80273610948740) (lf 80273610948740)) (node (lf 1450033) (lf 8855365002464456196160) (lf 1450033) (lf 1450033)) (lf 696403) (lf 9224480056519836713138)) (node (node (lf 95117487743115) (lf 131952938975276) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819292327) (lf 846766899294666764) (lf 12819292327) (lf 12819292327)) (lf 2056347) (lf 1711436586065756268)) (node (node (lf 14295408773) (lf 8855193846986918133790) (lf 14295408773) (lf 14295408773)) (node (lf 9371810785588751548574) (lf 15570567272) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16443547845) (lf 3227943)) (node (node (lf 57727112241161) (lf 131953610063926) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 13154877508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307900154029) (lf 3309923))) (node (node (node (lf 13221798021) (lf 7600923328666862616592) (lf 13221798021) (lf 13221798021)) (node (lf 97318390276241) (lf 1004407182454145074) (lf 97318390276241) (lf 97318390276241)) (lf 680007) (lf 16980549861)) (node (node (lf 87420906365063) (lf 112162400469046) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638576115755) (lf 8707718963693170966540) (lf 34638576115755) (lf 34638576115755)) (lf 16980353237) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 9371765731446508404766) (lf 12550627475) (lf 12550627475)) (node (lf 12953559217) (lf 1044938478649671716) (lf 12953559217) (lf 12953559217)) (lf 15503777959) (lf 3424567)) (node (node (lf 128104984289445) (lf 139650862661696) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028331806735) (lf 134156257230956) (lf 61028331806735) (lf 61028331806735)) (lf 9298240007367613317292) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 92369580261406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1378164161762451474) (lf 103364831543304) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1630359) (lf 17114783927)) (node (node (lf 44531361882121) (lf 113262583201856) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115557187757) (lf 846770198366470164) (lf 106115557187757) (lf 106115557187757)) (lf 123709622460577) (lf 3293449)) (node (node (lf 8191210140627843104910) (lf 113260972589096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 8560226090190170095654) (lf 1630279) (lf 1630279)) (lf 1117024664621465768) (lf 3244363)) (node (node (lf 102266125508746) (lf 139653010145376) (lf 102266125508746) (lf 102266125508746)) (lf 62127843434573) (lf 1974385) (lf 3359103))) (node (node (node (lf 9597722763) (lf 102265856147496) (lf 9597722763) (lf 9597722763)) (node (lf 2007229) (lf 12617580552) (lf 2007229) (lf 2007229)) (lf 761883) (lf 8389615723)) (node (node (lf 97316510998665) (lf 123159530176596) (lf 97316510998665) (lf 97316510998665)) (node (lf 69823350956063) (lf 103365502828586) (lf 69823350956063) (lf 69823350956063)) (lf 133056612319460) (lf 3473693)) (node (node (lf 15369347237) (lf 8855446054063609479208) (lf 15369347237) (lf 15369347237)) (node (lf 12175328513094859710474) (lf 1044938479454978096) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16846250155) (lf 3359063)) (node (node (lf 97318390292645) (lf 9150539923744552026166) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192721) (lf 132507192107217) (lf 123154966773776)))) (node (node (node (node (lf 2483134469) (lf 116557896908816) (lf 2483134469) (lf 2483134469)) (node (lf 62125695672337) (lf 8855365009061525962828) (lf 62125695672337) (lf 62125695672337)) (lf 64327403610133) (lf 68727597867109)) (node (node (lf 774698310208405636) (lf 1523770) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653868811560468630) (lf 846770197829599244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389402717) (lf 1711436585663037532)) (node (node (lf 2080563207) (lf 102265185058846) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028272) (lf 7674593222366639472676) (lf 175926223028272) (lf 175926223028272)) (lf 7047274535) (lf 3195179)) (node (node (lf 57727649128457) (lf 116560715481146) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 1099008064067895404) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597) (lf 3342697))) (node (node (node (lf 2617368583) (lf 7600977371862391160848) (lf 2617368583) (lf 2617368583)) (node (lf 132503030833297) (lf 1540191) (lf 132503030833297) (lf 132503030833297)) (lf 974919) (lf 2023543)) (node (node (lf 927820697673220230) (lf 138550679928886) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399583387) (lf 114358605185036) (lf 103916399583387) (lf 103916399583387)) (lf 1040479) (lf 140204310388927)) (node (node (lf 156136825372692) (lf 9371783745845017919518) (lf 156136825372692) (lf 156136825372692)) (node (lf 869299194305052832) (lf 8707718976887310499876) (lf 869299194305052832) (lf 869299194305052832)) (lf 7584161833) (lf 3350935)) (node (node (lf 11879653513) (lf 138552156323916) (lf 11879653513) (lf 11879653513)) (lf 100949364644900102929432590) (lf 13503521126143666995278) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 102265185058846) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550824083) (lf 6493992579054663139336) (lf 12550824083) (lf 12550824083)) (lf 6510288981) (lf 1693419988264583272)) (node (node (lf 10035389090457605734408) (lf 138551351017536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 139100906021037) (lf 855787293226024980) (lf 139100906021037) (lf 139100906021037)) (lf 1013431976714698912) (lf 3293453)) (node (node (lf 123705863954577) (lf 139649252048936) (lf 123705863954577) (lf 123705863954577)) (node (lf 126457663250566) (lf 96768432144426) (lf 126457663250566) (lf 126457663250566)) (lf 7315742763) (lf 3490125)) (node (node (lf 128655344099466) (lf 7084387493895012302902) (lf 128655344099466) (lf 128655344099466)) (lf 5436465169) (lf 62129856913457) (lf 3473791))) (node (node (node (lf 11476787339) (lf 116559507521576) (lf 11476787339) (lf 11476787339)) (node (lf 12684927125) (lf 114358336749576) (lf 12684927125) (lf 12684927125)) (lf 1007643) (lf 8523833403)) (node (node (lf 114910844559501) (lf 131956428636256) (lf 114910844559501) (lf 114910844559501)) (node (lf 69823216672799) (lf 11812470832) (lf 69823216672799) (lf 69823216672799)) (lf 7852630117) (lf 3408159)) (node (node (lf 1324114368224616454) (lf 105564659515436) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1053955576194228362) (lf 104465416306736) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727060930667) (lf 3490139)) (node (node (lf 130303739125925) (lf 8855301948771138011194) (lf 130303739125925) (lf 130303739125925)) (lf 123709085573265) (lf 132507191877809) (lf 139647641436176))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084306408210998558736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304007577741) (lf 8855392020763685584954) (lf 130304007577741) (lf 130304007577741)) (lf 132506252353681) (lf 1085498367919587536)) (node (node (lf 1140957195) (lf 139649252048936) (lf 1140957195) (lf 1140957195)) (node (lf 34638307680295) (lf 846758103201513484) (lf 34638307680295) (lf 34638307680295)) (lf 2056413) (lf 17114816755)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 140200686117023) (lf 114361827065936) (lf 140200686117023) (lf 140200686117023)) (lf 15906709733) (lf 3178789)) (node (node (lf 126456052375686) (lf 8855355984270085161004) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388872717) (lf 129754184122416) (lf 44535388872717) (lf 44535388872717)) (lf 110016824881924623630630988) (lf 3473761))) (node (node (node (lf 11074084997) (lf 6863008529720864587792) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132547092496) (lf 9150593980134220103758) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 9003002018649834406084) (lf 16980549875)) (node (node (lf 918828891648401540) (lf 1835104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711688375) (lf 96766418878476) (lf 16711688375) (lf 16711688375)) (lf 8389369933) (lf 1139548161054572732)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (node (lf 21475369008) (lf 7010528450110397169700) (lf 21475369008) (lf 21475369008)) (lf 16577798375) (lf 3211569)) (node (node (lf 97318121824393) (lf 139650460008506) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898132676) (lf 130854635290686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130307497500845) (lf 3162479))) (node (node (node (lf 11208302727) (lf 8855364976076177129488) (lf 11208302727) (lf 11208302727)) (node (lf 864788446778294416) (lf 7674476113383164837896) (lf 864788446778294416) (lf 864788446778294416)) (lf 1827033) (lf 8523800631)) (node (node (lf 9346855575561) (lf 116560715481146) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010609527555859234970) (lf 855787292823371790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1826975) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399830) (lf 9298167906335885885470) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 7674638259462424887334) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803301) (lf 3506497)) (node (node (lf 1400875) (lf 139651802185806) (lf 1400875) (lf 1400875)) (lf 8191291231262545068174) (lf 140203773485263) (lf 3375485))) (node (node (node (lf 92368641532038) (lf 123155906297886) (lf 92368641532038) (lf 92368641532038)) (node (lf 1466533) (lf 8560036922513145774088) (lf 1466533) (lf 1466533)) (lf 991321) (lf 16712130793)) (node (node (lf 88520417992841) (lf 138552156323916) (lf 88520417992841) (lf 88520417992841)) (node (lf 1135012671898730668) (lf 882795697656070180) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1594336947366314084) (lf 3408145)) (node (node (lf 123158188531870) (lf 9150422822457658785832) (lf 123158188531870) (lf 123158188531870)) (node (lf 7046995977) (lf 8707718980185845383210) (lf 7046995977) (lf 7046995977)) (lf 16040960235) (lf 3457359)) (node (node (lf 24741897609229) (lf 9150422830154240180278) (lf 24741897609229) (lf 24741897609229)) (lf 5436448785) (lf 62129454063665) (lf 1179664)))) (node (node (node (node (lf 1138823) (lf 8855211853688846254096) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 9372062984415078187066) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8855446076609906966672) (lf 1085497268139327664)) (node (node (lf 42334217707533) (lf 112161729380396) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512784544503480342) (lf 10738565132) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1728667) (lf 16846250171)) (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833759) (lf 12751994942) (lf 140200551833759) (lf 140200551833759)) (lf 16443613413) (lf 3326245)) (node (node (lf 57727112241189) (lf 113261912113206) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 1098982775300456510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057873101) (lf 3162467))) (node (node (node (lf 13221601413) (lf 9150422809263519252496) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333628944) (lf 1004407181514620964) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 9003002017000365523092) (lf 136905641205973)) (node (node (lf 9961376916589078724614) (lf 2080894) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16711688361) (lf 1098981672567603212) (lf 16711688361) (lf 16711688361)) (lf 15101305037) (lf 2089087)) (node (node (lf 10671579283) (lf 7084369466302363254814) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 8560081973902582349860) (lf 12953575601) (lf 12953575601)) (lf 16040911047) (lf 3162419)) (node (node (lf 128104447402121) (lf 131954281152576) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 127557308317776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855504637150434525356) (lf 3457393))) (node (node (node (lf 13355835527) (lf 9298275985030361579536) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564830864) (lf 81372987424776) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 2023635) (lf 17114783987)) (node (node (lf 44531361898505) (lf 138550948364346) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224218816401005428890) (lf 738678309751390228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 105014166282391) (lf 94569274638376) (lf 105014166282391) (lf 105014166282391)) (node (lf 125358017388676) (lf 1044938478783889446) (lf 125358017388676) (lf 125358017388676)) (lf 9150666052579048063144) (lf 3375433)) (node (node (lf 1342130966965346314) (lf 131956428636256) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1712209) (lf 1144046262788374734) (lf 3473789))) (node (node (node (lf 5033271307) (lf 139648580960286) (lf 5033271307) (lf 5033271307)) (node (lf 16443220147) (lf 96766150443016) (lf 16443220147) (lf 16443220147)) (lf 136354476007636) (lf 2056315)) (node (node (lf 114909770817679) (lf 136353267253326) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823350956091) (lf 11007164452) (lf 69823350956091) (lf 69823350956091)) (lf 1925351) (lf 3375389)) (node (node (lf 11611218085) (lf 8855301938875533361192) (lf 11611218085) (lf 11611218085)) (node (lf 12101532535098593296392) (lf 855787295105073200) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 16846282987) (lf 3424597)) (node (node (lf 59926672416805) (lf 9150512902146787754038) (lf 59926672416805) (lf 59926672416805)) (lf 7584096337) (lf 13577312605488242360368) (lf 112159850332176)))) (node (node (node (node (lf 872488965) (lf 102264245534736) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 8855446067257749012544) (lf 35737416605737) (lf 35737416605737)) (lf 1745107) (lf 2007157)) (node (node (lf 95117487743109) (lf 136350985551916) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819292311) (lf 7010501415318493364236) (lf 12819292311) (lf 12819292311)) (lf 9224371956932425629850) (lf 1711436586065756252)) (node (node (lf 116558232961156) (lf 9150341752166807830558) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287689374) (lf 15839002732) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16443547813) (lf 3309863)) (node (node (lf 26940786647049) (lf 138550679928886) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 13960183888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104396091621) (lf 3342691))) (node (node (node (lf 1105927) (lf 8265006115321614434320) (lf 1105927) (lf 1105927)) (node (lf 132503030833321) (lf 116011228954686) (lf 132503030833321) (lf 132503030833321)) (lf 974931) (lf 16980549845)) (node (node (lf 113810124972175) (lf 116560447045686) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751532957909018) (lf 104463000387596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980353229) (lf 14093884494345342271550)) (node (node (lf 12550627467) (lf 7084387480700872769566) (lf 12550627467) (lf 12550627467)) (node (lf 12953559201) (lf 1062952877159186468) (lf 12953559201) (lf 12953559201)) (lf 1908841) (lf 3506487)) (node (node (lf 11342749833) (lf 113263388508236) (lf 11342749833) (lf 11342749833)) (lf 100949364644900102929465414) (lf 1957999) (lf 3375481))) (node (node (node (lf 1122313) (lf 94568603549726) (lf 1122313) (lf 1122313)) (node (lf 1378164162030886930) (lf 1044923083607834632) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 2023575) (lf 16577781943)) (node (node (lf 44533509398541) (lf 116561118134336) (lf 44533509398541) (lf 44533509398541)) (node (lf 139101174472891) (lf 93468420816916) (lf 139101174472891) (lf 139101174472891)) (lf 1013431976714764496) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 123156577386536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 647239) (lf 127554489745446) (lf 647239) (lf 647239)) (lf 1117024664621449384) (lf 3375437)) (node (node (lf 128655344107691) (lf 138554572243056) (lf 128655344107691) (lf 128655344107691)) (lf 44535523155985) (lf 62129856946281) (lf 3383707))) (node (node (node (lf 10403029131) (lf 105564391079976) (lf 10403029131) (lf 10403029131)) (node (lf 1351829) (lf 8560145008904202862600) (lf 1351829) (lf 1351829)) (lf 680011) (lf 8389615675)) (node (node (lf 114908697043081) (lf 131955623329876) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576148511) (lf 11409817642) (lf 34638576148511) (lf 34638576148511)) (lf 7315726437) (lf 3490077)) (node (node (lf 1026915284316102788) (lf 9298239969427482083368) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13893214411) (lf 1062952877964492848) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3424599)) (node (node (lf 97318390292621) (lf 9371900852629469298742) (lf 97318390292621) (lf 97318390292621)) (lf 123709085573325) (lf 132507192107185) (lf 131951059927056)))) (node (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (node (lf 35737416572945) (lf 8855446073854818779212) (lf 35737416572945) (lf 35737416572945)) (lf 64327135043605) (lf 68727597867093)) (node (node (lf 918813498284261508) (lf 1572928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581239) (lf 7010528436916257636364) (lf 1581239) (lf 1581239)) (lf 794717) (lf 139105067245805)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028272) (lf 8560036937906308562980) (lf 175926223028272) (lf 175926223028272)) (lf 7449927719) (lf 3244331)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 15839232108) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 2617434119) (lf 8855355968876922372112) (lf 2617434119) (lf 2617434119)) (node (lf 106114751733905) (lf 1827004) (lf 106114751733905) (lf 106114751733905)) (lf 581655) (lf 8523817079)) (node (node (lf 927828394321764490) (lf 139650191573046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001394393259) (lf 129751768203276) (lf 138001394393259) (lf 138001394393259)) (lf 778271) (lf 1148555360443678942)) (node (node (lf 156136825372684) (lf 7527136360068471586846) (lf 156136825372684) (lf 156136825372684)) (node (lf 1613893) (lf 8560226089090658467876) (lf 1613893) (lf 1613893)) (lf 8121032745) (lf 3375425)) (node (node (lf 15637815465) (lf 139651667968076) (lf 15637815465) (lf 15637815465)) (lf 131405666967695) (lf 140203907735787) (lf 3506553))) (node (node (node (lf 92918464454789) (lf 105563719991326) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308986035) (lf 846766899026231304) (lf 16308986035) (lf 16308986035)) (lf 729173) (lf 1693419988264583256)) (node (node (lf 79724190736521) (lf 139650862661696) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953559213) (lf 1062952876085444628) (lf 12953559213) (lf 12953559213)) (lf 1013431976446263456) (lf 3162383)) (node (node (lf 123708011454623) (lf 6863008542915004121128) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047012421) (lf 882808892466692138) (lf 7047012421) (lf 7047012421)) (lf 8255299691) (lf 3539277)) (node (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (lf 62128917192783) (lf 62129856716849) (lf 3506559))) (node (node (node (lf 13624270987) (lf 123156577386536) (lf 13624270987) (lf 13624270987)) (node (lf 16443220133) (lf 134149546344456) (lf 16443220133) (lf 16443220133)) (lf 104576584825608356753915930) (lf 17114833147)) (node (node (lf 97317584773257) (lf 136354475212896) (lf 97317584773257) (lf 97317584773257)) (node (lf 106115691405495) (lf 103366039699506) (lf 106115691405495) (lf 106115691405495)) (lf 7315693637) (lf 3440927)) (node (node (lf 100066833784966) (lf 123156845821996) (lf 100066833784966) (lf 100066833784966)) (node (lf 1679437) (lf 107763951239216) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3318163)) (node (node (lf 130303739125901) (lf 8855355991966666555450) (lf 130303739125901) (lf 130303739125901)) (lf 132505178595473) (lf 132507057856721) (lf 86871082516496))))) (node (node (node (node (node (lf 1106053) (lf 8855193839290336739344) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 8855446063959214129210) (lf 130303739076749) (lf 130303739076749)) (lf 1080987069898670284) (lf 1085498367919587504)) (node (node (lf 1140957189) (lf 1409068) (lf 1140957189) (lf 1140957189)) (node (lf 30239992635415) (lf 81373255860236) (lf 30239992635415) (lf 30239992635415)) (lf 1810587) (lf 17114816747)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911309471) (lf 129754989854828) (lf 105015911309471) (lf 105015911309471)) (lf 16443580645) (lf 3195173)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 134152230699056) (lf 59928820162573) (lf 59928820162573)) (lf 110016824881924623630630956) (lf 3490145))) (node (node (node (lf 13221568645) (lf 7527091316375616405520) (lf 13221568645) (lf 13221568645)) (node (lf 11216124835161333661736) (lf 9150593983432754987092) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8117540287063797563540) (lf 139104933028069)) (node (node (lf 1171471) (lf 1966192) (lf 1171471) (lf 1171471)) (node (lf 1581225) (lf 882808890453426188) (lf 1581225) (lf 1581225)) (lf 761933) (lf 1139548160517701820)) (node (node (lf 253979) (lf 138549069316126) (lf 253979) (lf 253979)) (node (lf 12953575613) (lf 8707628904894762926116) (lf 12953575613) (lf 12953575613)) (lf 15638257863) (lf 3244337)) (node (node (lf 128104984289447) (lf 112163071557696) (lf 128104984289447) (lf 128104984289447)) (node (lf 8117504253868195217548) (lf 8707800059272789360708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127393965) (lf 3342703))) (node (node (node (lf 13355786375) (lf 9298086833846011674640) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564863656) (lf 76974940848136) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1777863) (lf 16712130803)) (node (node (lf 26939175854093) (lf 123157785346106) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150620029098) (lf 1098981672701820942) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1843297) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 9371954882630858309662) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377182341) (lf 8560081975002093977638) (lf 125908377182341) (lf 125908377182341)) (lf 132506789388457) (lf 3522881)) (node (node (lf 1342104577746755594) (lf 131955623329876) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 8781650092566125297806) (lf 140203773452495) (lf 3391869))) (node (node (node (lf 92368641532036) (lf 131951999451166) (lf 92368641532036) (lf 92368641532036)) (node (lf 1466517) (lf 91268592222216) (lf 1466517) (lf 1466517)) (lf 15101272277) (lf 16712114409)) (node (node (lf 97316511015049) (lf 139651667968076) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 936838893184614436) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3178773)) (node (node (lf 123158188531856) (lf 9371783751342576058408) (lf 123158188531856) (lf 123158188531856)) (node (lf 7047094281) (lf 107763548586026) (lf 7047094281) (lf 7047094281)) (lf 16846266603) (lf 3539279)) (node (node (lf 59926403964965) (lf 9371783759039157452854) (lf 59926403964965) (lf 59926403964965)) (lf 62128917192781) (lf 13577312605488510992432) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 9150359758868735950864) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 8855355995265201438784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1080987069898670224) (lf 7852679219)) (node (node (lf 5167751181) (lf 113261241024556) (lf 5167751181) (lf 5167751181)) (node (lf 12819292339) (lf 6272631652368769122316) (lf 12819292339) (lf 12819292339)) (lf 2056395) (lf 2072701)) (node (node (lf 5704425477) (lf 92369580261406) (lf 5704425477) (lf 5704425477)) (node (lf 864796144299327646) (lf 13154648132) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906676933) (lf 3162407)) (node (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827885064449117683724) (lf 12752224318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057873069) (lf 3195235))) (node (node (node (lf 11074183301) (lf 9371783738148436525072) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645356941328) (lf 116011094638640) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 974937) (lf 16712114405)) (node (node (lf 9961593089371192508422) (lf 102266795671606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 136352328237224) (lf 12617613324) (lf 136352328237224) (lf 136352328237224)) (lf 16980386013) (lf 14093884496544902529118)) (node (node (lf 10671579275) (lf 7600878300367170224158) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 8707655926492527198244) (lf 12953575585) (lf 12953575585)) (lf 16040911015) (lf 3227955)) (node (node (lf 11879653541) (lf 136352327729216) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 129756331606096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368015970476) (lf 3482023))) (node (node (node (lf 11208417415) (lf 9372062961325334003728) (lf 11208417415) (lf 11208417415)) (node (lf 8855301943827363070096) (lf 738678308946083848) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1728663) (lf 16577880247)) (node (node (lf 44533509398543) (lf 139650460008506) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227823600260169882) (lf 103364831641620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 100066832859176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125358554259588) (lf 1062952877293404198) (lf 125358554259588) (lf 125358554259588)) (lf 1080992019110461608) (lf 3408201)) (node (node (lf 102815948431499) (lf 136354475212896) (lf 102815948431499) (lf 102815948431499)) (lf 5436465229) (lf 1144046262788341966) (lf 3506557))) (node (node (node (lf 2885804043) (lf 1376296) (lf 2885804043) (lf 2885804043)) (node (lf 1548453) (lf 855787292420718600) (lf 1548453) (lf 1548453)) (lf 761931) (lf 8523849851)) (node (node (lf 114910844559503) (lf 138552290541646) (lf 114910844559503) (lf 114910844559503)) (node (lf 35738356211743) (lf 103365234393126) (lf 35738356211743) (lf 35738356211743)) (lf 1990887) (lf 3391773)) (node (node (lf 15369314469) (lf 9150449844055423057960) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 882808892869345328) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3473749)) (node (node (lf 59926672416781) (lf 9371873831031705026614) (lf 59926672416781) (lf 59926672416781)) (lf 6510223377) (lf 13577312604388730732592) (lf 113259361976336)))) (node (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 9298239982621621616704) (lf 35737416605713) (lf 35737416605713)) (lf 1990867) (lf 68727597867123)) (node (node (lf 112709673787525) (lf 139649520484396) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282290327) (lf 8707601870102859120652) (lf 12282290327) (lf 12282290327)) (lf 6510321749) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 9371702681051725103134) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 16375873652) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15369543845) (lf 3326247)) (node (node (lf 57727649128485) (lf 139650191573046) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 1062977068025610344) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949) (lf 3178857))) (node (node (node (lf 1006706695) (lf 8855301925681393827856) (lf 1006706695) (lf 1006706695)) (node (lf 106114751766673) (lf 1540179) (lf 106114751766673) (lf 106114751766673)) (lf 679959) (lf 16443547861)) (node (node (lf 113810124955787) (lf 123157516910646) (lf 113810124955787) (lf 113810124955787)) (node (lf 11585104751532957843482) (lf 107761535320076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 794719) (lf 115457101795695841518534718)) (node (node (lf 156132396138508) (lf 8855274911780210950174) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115557105825) (lf 1098981674178215972) (lf 106115557105825) (lf 106115557105825)) (lf 8121098345) (lf 3359035)) (node (node (lf 15637749925) (lf 116561923440716) (lf 15637749925) (lf 15637749925)) (lf 100948774286038799349235726) (lf 69826572574799) (lf 3408249))) (node (node (node (lf 2751602697) (lf 1294366) (lf 2751602697) (lf 2751602697)) (node (lf 12550856883) (lf 10738532360) (lf 12550856883) (lf 12550856883)) (lf 9076798002143725928598) (lf 2039929)) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685107373) (lf 846773496901402644) (lf 12685107373) (lf 12685107373)) (lf 8302034753247350751392) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 131952670539816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 843847) (lf 846773498377797674) (lf 843847) (lf 843847)) (lf 7449976939) (lf 3391821)) (node (node (lf 128654404575370) (lf 139654083887216) (lf 128654404575370) (lf 128654404575370)) (lf 6510223439) (lf 62129856946257) (lf 3408255))) (node (node (node (lf 11476770955) (lf 112161460944936) (lf 11476770955) (lf 11476770955)) (node (lf 2007205) (lf 7674728314962298044424) (lf 2007205) (lf 2007205)) (lf 1007691) (lf 8523833459)) (node (node (lf 97317584773261) (lf 136353669906516) (lf 97317584773261) (lf 97317584773261)) (node (lf 69823216705591) (lf 103365905481776) (lf 69823216705591) (lf 69823216705591)) (lf 7047258181) (lf 3522845)) (node (node (lf 1324087979945549830) (lf 9372062974519473537064) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 15772262603) (lf 1098981674983522352) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610) (lf 3359067)) (node (node (lf 130304007577771) (lf 9298167919530025418806) (lf 130304007577771) (lf 130304007577771)) (lf 132505178595533) (lf 132507192074449) (lf 136349106503696)))) (node (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 9298167931624653324364) (lf 62126769446953) (lf 62126769446953)) (lf 102762974726248130400632900) (lf 66528306045013)) (node (node (lf 7527046280383705464964) (lf 1671244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499305) (lf 8707628891700623392780) (lf 1499305) (lf 1499305)) (lf 6241820749) (lf 139104664527037)) (node (node (lf 10671546515) (lf 112160789856286) (lf 10671546515) (lf 10671546515)) (node (lf 21475369022) (lf 91270471270436) (lf 21475369022) (lf 21475369022)) (lf 7986798631) (lf 3309867)) (node (node (lf 11342766245) (lf 131953878499386) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 15973449838) (lf 130306155323533) (lf 130306155323533)) (lf 132507057627309) (lf 3195245))) (node (node (node (lf 4765048839) (lf 9150503874056812068880) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607913) (lf 1099000917376532542) (lf 132504104607913) (lf 132504104607913)) (lf 974871) (lf 8121147495)) (node (node (lf 927828394321764486) (lf 105565599039546) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015911276715) (lf 134149814779916) (lf 105015911276715) (lf 105015911276715)) (lf 1843423) (lf 1148555360443547838)) (node (node (lf 156136825323532) (lf 7822284265248361283614) (lf 156136825323532) (lf 156136825323532)) (node (lf 5704884293) (lf 127554355527716) (lf 5704884293) (lf 5704884293)) (lf 108807751488355205487820840) (lf 3408193)) (node (node (lf 128104984289417) (lf 116562057658446) (lf 128104984289417) (lf 128104984289417)) (lf 131405532717199) (lf 140203907735783) (lf 3539321))) (node (node (node (lf 756683911430455428) (lf 112160789856286) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213631667) (lf 8560027915313891016712) (lf 133603213631667) (lf 133603213631667)) (lf 8120901717) (lf 13872496543863466164312)) (node (node (lf 88520417992845) (lf 123158993305676) (lf 88520417992845) (lf 88520417992845)) (node (lf 16980123837) (lf 12617678868) (lf 16980123837) (lf 16980123837)) (lf 843877) (lf 3293455)) (node (node (lf 123708011454609) (lf 9371765736944066543656) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094341) (lf 1062952877561839658) (lf 7047094341) (lf 7047094341)) (lf 7449960491) (lf 3359055)) (node (node (lf 26941055131685) (lf 7600896327959819272246) (lf 26941055131685) (lf 26941055131685)) (lf 62127843434513) (lf 62129722695761) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 131952670539816) (lf 11476885643) (lf 11476885643)) (node (lf 16443023509) (lf 720654015100207116) (lf 16443023509) (lf 16443023509)) (lf 1827037) (lf 16980599027)) (node (node (lf 114909770817673) (lf 138553498501216) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115691405471) (lf 11946688562) (lf 106115691405471) (lf 106115691405471)) (lf 7315693605) (lf 3473695)) (node (node (lf 126456052383911) (lf 138550008840236) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535388921869) (lf 8560226095687728234544) (lf 44535388921869) (lf 44535388921869)) (lf 68727060930605) (lf 3375457)) (node (node (lf 97318390243469) (lf 9150503897146556252218) (lf 97318390243469) (lf 97318390243469)) (lf 132506252353741) (lf 132507057856689) (lf 7526983229984559317008))))))
set_option maxRecDepth 524288 in
private def p22622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339e2618ce699f7121424382c8991b13146464c598612316267cc63d05da322a67bc701028933d61de80bc98cf319c1904cf3897e3382678cbd50f6d320e31e8c8298ef12dc231849b18ed1ce63e4873899df104c19f841e8ee71f543b9844099db193432884f299d732741914c8f88f6323a3a3c7490e8d1f6e3ed87658f5e1d92674c59b08060eaa673c67d0d7d0e6631a8398999b12f417d8ccc99cb118c24e84cc99c712dc320867b05ee1ac464c84cc99c3101426d4cdf85d20c7a5ddc4c506162eea66ec4650a6e1982264c46107da132266dc5290a9d0f261fe83c899b319bc6474cc5895a0ffc26a4c7d85aa331262fc13b18be31f266ac4c519a933363378ccd00f1335e23083ef0995335617f8bba885312cc2144cd38faa1f4c6484ca98e7a1d143ea87890df21e1c6548144986b105461a47038e921c0a668c4ad0802135a399c7bb0e65333e325864709e533365e48c8e98d331a40a24ccb8f921f1c34b4cc98cde3222663c67b1911331634186a499871cf43a287d50f121be43c3814508e61332644c2f119123242633cc670fa53306261830502a2124c35f4ca5994a1be265fc6870d0a13ca64dc4170d0a184a380c70119360c8265ec4c30d120c2c3624cbb882a12c42144cb9882a10a265bc5050b55109620a8424996b1e243c34c4b8aca17c46254cb3993e1332033c12902750196032800700cd32c625786a498eb151463a4c298a4614146144caf8142022c5574ca988621332311c6230c5e13ca313c64909861884313867d1951108e2098422995b19d434a4cab84ae0b22654c6bd194f16f42df84f2994712ec6514ca58faa1dfa63ec4bb18f9328e266877f0faa31f637c87d318f931fe2548c7e99432edc64fc31f193b1e1c64dc7890e8932663bf8c978faa1f4a64ac683192712d42cd86a6992312ec32282f10d61323e25d864505f61ac2646c30702462eea63fc2f318fd322e3588c898fa61f5439e831e8de312fc3784c878f921f1a642c4bd05d604ac0a2476b8ed61d3e3e4874e990712ec3378c650d6232063e387c90fad31fe25d866f18ca1f1c3e486fb0fae31f60a2843f0d6131ee34486490edb130c18086be8de311ac636442388461db43dd86f1027531e629186bc98ef1a542668bd197a21f1a63ac6490986150427986870b7a1af2639c47b0d2931c630a869498df1e2438046ef8f921bba636c4af09b11ef63c387890f7931ae1778bb918d30c7c37c8c678faa1cf2632c66f0d29318e0938bb90276318637c8c5f8faa1bb262ec01f02d114ce03b85b28a6314cc298845698b715c42e44c598d12315e32986be984f14cc6134c5589da314e022818098a301dc04d4c4f8a0a1532626c5090aa1312e28285ac9893038404d4c478ad601dc0fe81d8988b0894606cc0d0e0d1a7e34f850d0b61310e29785c8988301fc24a40a58a1a1a92050c0a1001202921d7c52f0ae20ebc0c24c3f8ad6075261ec55f186d30ee29481a7181d30e60a0830e9293111c2248948986f01bc0e54c35895610a2619c07b03ad0e6625986a480eb125403a8399014530c60fa8c2f80ee074a616c32d0499161e2ea858698571c1c6068226985317c42a74c2780a2060a3ccc7b30f3130962b285aa826704d409980128daf1f0c36b4c23896a1a92610c71d0d922fca60fc0c70449307609982c88e1f1c3c3e08c1b8e46089260cc5110b55305e602822c87430e8c1a8439787420e5c24a46e78dce1cb63e0872c8d57123c1d545878aae14642c384e50f3a1f043c646a38d4612143554c158a46153a609c587044e3046606879e8f47156c3d14c0f80960602606c7c30e492fee0be817f001a13b40ed47a380d60e24363c5890f3a1b1c5fd46cf8d9e1e8a3cac7c10e1d1c4e3ce85888d931b24389452d89ca1b3c3ca43c1809a0f04296835a981716a4604c5670ad21252603c227180b1c3c3e0872298071c4438dc7c30e352ff60ce8c0302ea139c2748bfc9807001c004818109da075a600c56b03ad1b5638c86d497ff00cc28b834c8dd700cc28b834e8d9b044436686ea8e331f0438c4bfd83020ebe00681d687530ebc24183a88db71df436d4bfb8e32072a5fcc0330a2e05d25fbc7a10e131ecc3844bf58aea02040ec47918d921e4427245b38ae2075a2d7c5af09d216ca5f9c03b02f52fc63ea86f8817f110437e87bb0ee902f605e800d017d2fbe5f88bef07c60f3c4224bf187e20f941ed8a1a97df20ec1ec883c97db00e45f5c51b02f52fa631e866117cf0c8c3dc87bb0e81252625f84d30d7a123c1e1491390ce14dc43445558aaa245429b89128aab14ec29e89488aa71554273855297cb088c4534be3897e1054233845694bf06440c48a5e97c312fc23584d897bf12fc1fa837507892f7603b81f501352f6e2b885ca8d771aec2e64bd98d1a1a2c2794bd79786055c2b7c12f002515b62b7856d09292f563e4876a97a71bbc5e8c7c90f012f3e1b8838c887310fc21c86b0979b1a2436045cf8ae2076a2e6c5cf09da17325e5c6b117931c043c487dc856b04a415a4bc78aea1252163c2bb00fe0762162c2c709260b125e2c5190abe16ea5e1c11f025a055a5e0c5070a952efe2d084f2977312f40938bb8977b16442d184f2977704c40a84bb985de01e25dbc4b708b6125c2664079823a051203ac07500f212525dac0290139) (q (ReplayFast.packedGroup 6 0x1ccc6378c8f8fb2323a6f1c1311955378631e865c9b5b13a40eb4b7d8d120b2256cc0ab1b5a0ee23a5c74b0e19171e5be841d15b117162e385c509e5377e287834c9bbb190432f47038d7a1afc2da82e70e060eea03cc12700f1376e09381449adf04746b74d75893e2f3c6ba841e8ecf1e3433047038ece1c0c0a34dd988821f626d8c6ed17e21d7c0a1cdb10285375e28983489bab1c0c3df4dd3996a13326e8c0730135373e3c6865c9b9b1a243624dcb88ee0e4209dc127027535662ca8d589b930dc43ba4dc7805a0d2a6e2c02d069f144c1a74dc386aa335a6e0c34f0a1e0eaa6dfc04b030934de29e8d369b7b1a0c16c86a88e27139438945598ab21dd26ddc0df078936e633e8db78c921af26dac5790d41097e12f84169b67145c1a84db1887a0eda6d7c2f5025635a26d6c479028536ae2b285ac9b530cf430a84249b4f0c340a84da5805a0d326d1ccc50d21368622a81509b3f123c1d64d9d8eb21bca6b7c12b1add3656337863d1b29366e1858d998d121afa6cbc43f0cb936562db86ae9b27123c1d583a5005a0d3a6c8c479071909663278259082d363e23b86ae9b1b11ec3584d8b97e2325c647cc8f00f1297e2338a5e9b1319bc6c3c63d0d5d19661ae86589b0b04c40ab4d838a0e2f0427786388ed71dac20f4d8180f616ca2b6c63d0d610efe2b683bf06f535fe1aa83b69afb14342d54d7b88d613726bcc46b09a935de64c84cc9aeb1d643b744218f02132a059c49f067e02cc2104d73823e004a6b8c66f0d6133c6678841e9adf19ec17a8bca981b05a4606822e9adb11e41db4d6b8ada172a3bcc0050ef134e6284834c9a5312a465647bb81ca01743dd4ce58ae20762671c67d0d79335e1b883b49987109465c8113069932a623b869698bb00c41a64bed8a120d22023c04708ad2f5e085842a94bf12ac26a47d587a615f43e4c38b076a1d7c3aa47c3896e330a3e0c4b719511eee2628bd68f7304ac69c47b3843e34a23d7c46319c51e8e0f487a28f4f12dc66b47a58a0631723cfc4a918c91e6e25b8ce48f27063c52f478983262fb20a3c4bd028d134625b84d0876f12e41db441f8826107a267c4b7099d1ac625d86b0829712f40a54143897a050a0a4c4bd02911ace25d86b28d5f12ec35746b789761ada1ddc4b907750ed625c83b4877312e41dc447d8f1211f237ac7890de91ba63d986e88da31ecc36847778f861dda383c7c30e0d1e3e3e1879e8eb31ebc3ac44418f7611023c6c7bb0f711d4e3e487528eaf1f243ab47758faa1dd239bc7d50e6d1cee39d87a68efb1cec3cd474b8e761d2a36fc77d0dbd1b4e3be86d289cb1f04272477b8f821e9236ec7c10db913963c684e48ef31e4c27247778f1e139223ec77b08f91dd63bb847c8ea71de423e44418eea11021b9c75306e5132625b84c89ad304740a2c4bd0289132e25b84ca8d6b12ec35a4c79898631e2668c4bf19a1359e0af8cf298db130c6364bcd8a5e2f6a309c4c31799105e20b861289b712fc26d44d9897e136226bc4bf09ad135625f84d4885b10542164427882a109a215c41508550f1626083c489bb12fc26e43c789820f1a1e1c4c107850f2e26083ca8d8b130c36246bd89861af2360c4c30d8105562628154829f13140a74151898a05420a9c4c502a51afe26186be8d87130c3614d09860e34226b2c67d1a25358e1818cfc9937193464d4bfd83e62ff25e1c4c51785055e26281569ac30dd41d54d5f8042017a6aec0ff00c9340624d866f0c7a340263cc65118f1356e33e8c569ab3162c6764d578952019a6aac1271999354e3e7875b8f121d6a662c7710f9d1d3e25f8cc486d70d545e7836b0e9e1d5a6a8c50b0a9d02ce3b58368816302c40598012899b12dc2664d0188c634026a7c6410cb931de33a8c769a03340434a4d4d8f6e19622f4c62b0cd61a8429a85790bd1352e13886a49a2312dc6884d4985d631a421886f89a8f1a0433f84f28ea31eec3a84d458b2a35123a4cd2b06351bde3a486f699c312bc6704d458b1613ca67cc4bb0cf633e26a1c6610f6a1f4e3ea84bb0fa61ac26a0c4bf18d932ce24e84b705da32ca397c7b30e5d1ef63de86609a7f19ec25d82f70c8a1ac269ec49d0cf634ee09482f91947328c218842f1795338625f815b19c134e6231867b05f2328a69bc6410cc1315e262830d18ad0f2626285c3016a1af422883c88843104c2104d35811604f2699c12719ed34c625f84d909aa34be20281609a5b12bc6914cf7897a33da37cc4bd06461cf43a087d50f761be43dc8145087e1982695c6ef0e7d34a629c8b828273129c09c4d27821610a623484288847128c21146cb843e0c8a002c0050efa1b2a03cc4bd05f601e262cc4c318b1349637786e48ee31e243b8475f8faa1d7a691c68305b218ac3524cab8d060b646554d218042026a68fc5ed192e1ea268ec66b193631d268dc47b08e204ea214c415085134663a383249a1b12dc68647ad8f5e1eb268bc4b50b361a8268ac64b0a8219aa1adc35b08ad344e26186490d7d10a631484289a2333943c3c7870f12343e3a283249a1b327c6724c69897a31a2680c65d0f8f34043e34d0b990e1cfa5e5c4bb1795322e25d8c8a9a131314091813102ad341e25986a88273022c09c4d0586ea1252681c6ed027934063e487b699ff1bd43c487ce97972f2c0a24cfd8ca6) (ReplayFast.packedGroup 6 0x1c6c0e54c9f8076146c602c229180a05ea627c4df09c616225dfc06b0395286e01080dd1cdd0f5e1f083d714352d562b285a8969f11a4259862908492d3619f83e3174d2c662e0835907852c16282850d0cd5161e27a858694c7012c7324a5b893a327c2664a5995422ca40f88b74941307540ed8077042127fe0138d3893cb15ac28881fb0b5916860fc802b0145153628785130d45094612881970322066c52c4251941206640c68a62816f19f416f82510b4213a43608ce70c9a19442a682a713ca0cec22884550c661a943518483090e12bc5de8d590b96221c05b89ff0a66281e5038b7894132c6452d4a07967207ac55740b782c628240ab80b703ad279613b86a30aca3a524f1c5c3081218322a6c2df19ce194432682510a9a2ef4705454d8a9a27922d0c4b50b421a9a2a6c9e30a9927961288a070cfa0b7c36085f51c15278e12884e905be339c328864d08a219f436081dd13ca2efc6ac850d0d4a120c58289e301412c1616f89e50a1a13a42888b0516873a0c59c4b058cfa0b7c352848303ba339c32884510d8230cc2e583c51406281e15382489407040458549e585be382a4f1ca030b95094612882df19ce19f43608ced0aca1a8c1348b8892bb25744f18a9b03ce2a4a4f1c1e91cf525765558b3503ca2d7a2a6c237110d11d628886a284a3339c6b182a713c6257416f867d0d820944582854d0aca11d24aec25105be0b146b2867d0d82339c328854d054e313c4f2895d1ab221cc50389a0941302841248e26940f267c29c8b4c9407038407d83c493ff0cec71380f91b75279633e86c10a9a15946738ced056219f4360854d0aca257416f8399160a094467386511ac618cc2888281054e258c0c189e503b227f600480110229258e003800f0229153658282df0cfa1a9c25a8d631aca339c360839912ba1a8c257825119f618cc74686510c9a0a9c4f189e5110e2d3c653854d13fa16044b189ff0a722d524fec9fd140a2824503845f011e171450183d11ca127967488b4293c719440bf495d8cfa0b7c1288ce70d82358c745895d0d4e1a8c67d86331d1a0a14744898692bb339c328867d0d8235944ae82a7189d25761538ce7160a19f436085651d16094416f8d651ac611d41628b99050a3a244ae89e51ab214e44f14c4f8be2313a23ac4751b7d3a562888cec9d2714440ba4b0585be339c32686510cfa2c145de86a69d230acc5a54b0585be339c328864d160a2ef4747c2770d452c1633e86c119ce2c142b285a319d92c1616f825119f619f43608b05041608442b8807703b52c1611c823716093a362b88cec960b339c16f86a30c6612d4257864d0cfa1b042e2840d17de0ce45824e8b85be2e3a744c2b316c5381622d8e0481b7022c06d4e87893a11ca742c3f509a93a0e55781e516c53a0629b8b989057023c044882a9cff37f42a64e7d811e02244134e7b83e22c8a672c07719c939e65e9813c88431bbc2104e23962a07a457a42c797ea15c416384949b7f15c40ea4b1983262c62239c4630a721ef4266413f8a5e36fa09bc13708e604fa70fc6ad1c3e388a73bc463099939d636086c30ca232fa739c499099539c60168e6f80e60272736c077013939ae2048e698c1a0ef43034327864e2c2a733c4e90b9539960c286510a5e1b12709c11d0c82118c17d8e131bef37dc2664e218f5a17aa37fce210f0111d616282c9026a075a1dbc6ff0eca1bf425e80ab06aa110423a83b69cc7119c25584d8876b11dc1da4e618f1a337272fc33509b139762428487059537b617d8ded00f1396e1978afa823f00a401684268163047c058456f8a0a070a058c0b1023e05540a981210add396667686c29caf017402d80129cab01cc05d476d8d121db2729c15905fe0cea728c33f092e2f3c3ab84209c9f123c1d24def8262054a096cdef1ad1047e096811f02a12efe2b28bbe9c9b12d42d386a69c970ef42064e4980420272723c59d0d4d373e6e786fc9ae704846b94e3b895a38ea722c3fb09b5390e6d084d9198311242258cc09b43121c24283051b42390618286be958312b45604e3f8a6e2c4a71ec59d0d4538ee20084da9c7315f433a86969c6f0d5405f4e3589e216b2719c47d0f9d1b6638486d89c63160c34b4e2f88961362716c59d0421389e7138e2f1c5a2d5a717c1df03d62a6a716c1e51541389e5948e27164538ae0ef81ed16bd38a60f38b749c4f0784549452788c6149a712c59d0415388e32288b891e711c4266452788be23ca292c5270a4a115a710c757072137f62838dfc9c3f18f432088bc9c3b18f432089f89c3700240eb4d75867e35d270cc06f038d385e1fc84da9c2b07f46004dad80ee36b2709c47308e22f2a560c3ff09b51c6e38d872494ff04a4254813c949329fc52480d1158138461f984ce8277127409d4e0f85de04743e1831e948f01945234e0d8d7e1b043268d59194e382e31986a29c131b3c2c446c78ab613ec3634d93895e0ffc2cd8d931925381e33782f91a5232043584e05994a37ca701c61d0cb9380664386949bff00ac04d43738f220dca6fec5050d4530662b58c189bf7180426a4df980ee075a6fbcd8b0efd37d60228d5e9be7125c2654df18b860f0a6f7cca5176d37b65e486b49bd70cbc6b24de98a4632fa6f3c45502ad379617a812b0efe2fc46b447358aea02040eb47338e6a))) (q (ReplayFast.packedGroup 6 0x1bcc37b87590fa2372a6e1c3cf1b853dae6358b0b04c609c4139826f15fe2b4458b8aed0212187430b801d0dcf044437382529ed30dc46ce838c9ecf118c68c4f6581960c927b1c4a119593bbe33a8eef0d2917be11180ab0bdd3d861a18a649a33126c26647bf9a321efa7afc3251ebb198c3a04f5b87e20f643f74f5991d60f6c3fa4d979b2e31a23b3c43f0ecd3d5e252869708ee0e2a7aaccff02791f363d687cc9ea72bec52b819515d936c605583711b6204f27a8cbe50fc9365e3a084311b2d198e29b84650f1a198c21d8cdc9e9f087c1924dcf977219046e74f4d843a0c8a7a4c63d08e5383e2318e0e8f470bec3d147658eca3d227a5c33f1e93117c24f841e9b9b15e4304409f83f2027a184c653061237327a3c50f06910c7610a831c9e8b19f47a1c30f0d7d38c62528e309e8318cc31284f29e7f02ac4504be797ce197279ec2f311590dee2ba837a9e77088c1924d978f1a365a76fcedf0d253ce66a98392986b119c61a4f37842e26026d4c08d1579198e3c687510cc636a41b449498b860fe470b894909a93cd665386bc9e67194c35e4f31867a18545324f2f83be2ce22a5c5050a95352610f85391a913b961b88ee49deb129477a4f2d8c3a1a52795c6510d893ca617789909e4f19f4723476f838a08223b2c7650edd3c9602080b88fe321ec02b87f09b6700cc6d94f238be61af2790c33f11893c7e2a683489cff31e473f428b8e660bec1454f1d82fa05fc027853092bf36bc4af4f1b8102076a71ac4eb1c693c662b581d8872b160458a438f871e11bc1ca4f17992e15b278acdd51b5d3bce1808ef309b13c4e0fb8e5c9e2315ac2d44f0f8082017a786c33f11f13c2e27484f10c713c2622f88f49e0f194c3614445888a1252782c4c317ea01dc24a868703b13c0e286850f08593c061e88e72813f01dc04f4eff839e0b2a77ec50d0c71323e37e8c8e9df70cbc5854ef98602184a66cc7c5192e336277bc1df15d93bd633a8e308b1f163c27949e38a12278c3034ef388923662778c411078d3b763e3865a92770bbc17589e6925724ac76e893a9ddf342c1904eed800e002405c47d385e61f4c2188be89a9304ac6a44eeb842e0c926e5c69708e2372a3e9c63d05e60c8c67b873d08f61f4a774c57d0d253b9e1768c671d9d02565f88c97028e11ec2b64093812602540094b8b89d213b42a84ad796de2ddc20e8ad695b72b6c5c5841d17193b761758edc9abf01046af4ee58826127c3a9476b8ed60da232dc65b085e198a678c49f08be14dc19f8cf10cc53b8e17582ef104938be0a98155090e38ba770c21906393b7e662841e89af0fec26b844708960f14248814e9dbb0ba417689329cdf07c47374c9f8322327a6fbc49d1bed3b6e32084729c73129471c4d35894e34d2059c45d01652d562b58b54926b0bc449a4ed983c22efa1ebc3ed07ad3a360ca8e8c9c53077c71448f78a4e23da63fc12718fd3b5e16f8b1c9dab19bc6484e85895a3a122d0c0770b413b4e03d81d29b4f048c6d34de3860e378a34dc4670d35390e0ae8e429da312bc6bc4ecf8cf60bb42b64ecd8d060b641cc4deb84ba326a596c3c117c51e166f586f08e0319bc1798ca28bdf1c040a344c989920fb43c287ad0bdd10de328864d197e329c36043bf97e212f433a8c85025610dc3ba407d892a01f41df47c986e21f223eac371094a1f5258ec62b0d45299623384ab08491e4e0d8817484a309445968793163a06545324ecb85f21ac4764c43f02890b0616084949d8f28241054ec58d061a9a37fc49907a20dc437f8df2968f167417186a2965b09445358b2d03162d1a761c1b3147d3816702814496ab07dc2d6456796aa16a42b386bc8d3712ac213421b84363b0a349c69308e21a6a761c57f0bd53b062678ca5028d3afe13382c8874300b428783a09ac7074c0ea80091ac5385603b8e149d6b105c2794c0580763012754c04500bd3a4e0158e929ac713a40ba4a3f8a1628ce0158174945b14a40bf42558c1e0952515c529052605fa374c6e90e39276e28581b9135300940ba4501835a1402369c70b0da6016249fc4ed0b5924a60f08d62923b0cfc49f47a385f2276a396c4fd0f451406294847f808a060a20dc55b03950c5626284c3147a0b7416b831505c60774137827104c609cc20d8eb51d51106e23f84451972130c2628a2d147e28ac5198501003a183c084816b0e0a1cb412982550836331c63589288837130c25f84c5135226c44d589b3123a128420d8df69d7b14bc0bf4ebb84ca0b2275cc04b02f93ade2ab858893130bcc17d89889d6b130c2628eb5134a0bcc48d4eb58986131417582ed12513ace022817c9d631c6c1154eaf808a2f26294818092a716dc4a946b797921ada2b0c5610ac638cc34c4d6f8c8a35ba756c37d080d24ae17982f105da24aa755c49d08c237da49ac2fb05ee24d2754c4c3098a266448e82f9136534ee25486751a753a9e01c8e9a9d4b0694751c0450a5e0602750c39f1c953a7e2af81ca9d3b00ec74dc51d02f53a662af8d588b27164c2794beb80762faa74ac5711d293a5e03d85ce9be7116c6f94e958a5e17423bec77d0e2d35660378d5904493a462978c0e9d1b077c745c01702d13a0e028804b078939ee2b581f7186539be27f8dbb1ca32fdc2c44d6380d6358a6ddc01b02d1358e2af82291ab3) (q (ReplayFast.packedGroup 6 0x10bc6e9501185c63c9a26bc29f09ad403e32282f10ecd014602881809ce731d43428db69b1b118c6bb8ece8f871cf43e187c1192e10bc6c64d93973a2ce40f38b62887b0ffc2cd84af0d4e1a8c6c9848f08791c7e34182db0d4d0016002871e8933165c27943d187a239cc24c877e89af135c3298e910535403611387270d923a72610cc21186d402e32486c29e073c0c216900987463692803c529181d40162ad8c36a00707742d6429788960a5c0274b0196020acc57941838b3e0ea2027cc270306013c22b4bf797ee05aa577cae315ee0624577405f801a002402f50018bb23ada088c1090221183e334855284a7183c1294fff8e2e1c840bd800303953da62538c3514ca042c19e8f69026d053e1fd814e851719141454ffd8bfe154a5a4c18b032a2d227fdca731ff30d945c9400f801e004405d4ff7827e14bc05e85cd0b96315c2748cbe92ef34f44bb4ff5894e12a450f4ec1824e3b02638cc71186925f64aa821512f93afe5e98d569bcf1294045842114fd2a4e03d81da94b32964549407d80fa379a732c2711d7d298e7328a630242055a7d9c7d10d2915ce2b981d888a71d7c64b8452995b12a43778c871aae3ecc6564ff38dda1f146ab8d291f67042c7d94ff18b8636e27f7c5b3001a06027f6c1971b752bae034809095cb01140d0806294b32b9452c81eb15552b960f881ed15412a4e59a8a9314b12b365758acd083a2b92658c67d19610a36322828c9fd715cc0ea4fbb85c62c726e4c75f17e23eea24cc4b909323722786c4b30cfa1a826c7cf0d11cd1b1618c86f889af194c362445387760ee421d8d8e829f02d426b815b0906121c1e28453029d3fa634486bc9fcf0afc2e74fe581863f541f88a149fc70bc46338ed49a670bbc08e8d329fc310146bd4fdf8ad630ca652cdaf194a3d9a4bcc7af12f13f7624e84cc9f871d7c5f88fc295b302ac5f8875f02920b9c36185b515b13c6e24d8fd2925724ec49544d782b6135a327c2d51929125e22d849684bf193c12f4d5f81ba357a2bac5751e350d6e68a835a8ac3156c2b0470189361c021dbc3db076d0dae1e7836a9fb7182c1cd86069d9704ac64b8bf10cf63b2a764c52f18b52f2e08e8bca9c03362c7ed4cb59c021cfa479cbf1192e1acc35a847b1d911f0e179873d0e8a1f0c64b8cb511e610e2549c1ef15253f6e3bf84ce9adb19bc34b435986b20f125e5c6451795144e2348cba887b144c1d241498ebe2fc405581478292051c21e8d6c82db14440b685ac9fb3088c4cf44d187e613427ebc7091b75103e1d683a906ea103a7eac3ef07da20da354c5a70d512f465e88696892f125c20f4fb985d63ee27e9c6751fa315fc34b4fcf86ea0fdc1d54fcd842e08744a64d05898234120a1c75f17e211ec23b8142868b0d142134fcb85ea204a7e4c0651f8f154c1284fc586ee075a7e1c0ab15b10c0e181889895b32b6421e83ba9f83185c296454d8a9a351a7dfc65306061b0a7ddc0ab028537c61ba83f71be133a625a8ce89f5b0b8c1064f9b86b2115a649c67d19251be637c889c9bc318546f04f7d97fe10b221bc4370d7d3dee1a2842c9c1f143c1a84c3983ce2bca5e0caed03122bc23b3cc8b1f760c7a37ccf9b18722f0409386f908ca3dec70785370ecd3dee17982ef053e265a794cbb9113130e65e088a50f361e2c3a38f3d063d2f067cd86570cfa3ca42e98537187212bc589854b98f2152c5e086a09e533e6c61c8e0f99e6229a61cce0f1efa3e6c7948b0d1f6e30e2707cfad08ca3e6c7bd8fb71c1d3eb63298f9b0cfa1afc1738d0c9eff1cec38b4f7d853e1be26a4cdd30e891d9e18f8c690ece1d026a1c63d1a851be64378f9b1efa33cc6a484650a7a049c79e8fad0df13df643788a50a7a3524232879b0f061e34330863d115935267cd86571a9233cc2a98b130a6e14f443f4d498cae352462c82ae9a933e6c7be8f7f10fa231c6a488fa9efb049c33e84650cae0abc32986bf0d7a0b9c14985bf15e23df443e84650cae14f458986f90aa206242858aec9e433c844604db58c2a36d27c6c4630e7a1d1464b8cb51f193ef618f863d19163eee39f86ef1a353ee6177898692770bcc49d47d3843e14e43e94ef79dee2bd2679c4af19e53ede16c8b0a9f6b18d461a4fb38c2a30d27d8c2e316153ebe0c78ea69f5b087c4534d078c6a341a7d5c67d1a2d3ea624286be9f4f19d42508e009f4b167c11d82109f471af46f58ca69f43143c2868424805300a408a4f9f890a3d0a7cec4a90b063e2467f86969f373e2c44e4f99846625ea7cbc5370a7a25b27cac4ed0b553b7e2bc833d1dbd3e4e3e78cb51ecd3e4630e8c768f8f117c250861d1a9e1f1c6564d3788ca34da7c7c3211a5604f2424c849067e21027c6c8f30ad937066e083a69f173dac455446f88de04f27c4c4a7011e04f27c3c9c3015620827c2c4a10c3a32b27c1c4030751365e6cb831e9f0331ac4c846cd82121b32444c08f1111383e70789869eff118c7bec89b1ef70bac52d4f79962e09cc585478784321e1a7bbc2711615380e22f8e029eeb088c190473185ae2c2a366c6cd0e613dce10b83209ee3022409e4f31853e21ba3b2c21906491a4619f87651b85047e08f809c87170e2c7988690929325242e183f9090612141e184510d793dbe62c88989edb0f3c4614dcb8afa12a404583eb027a) (ReplayFast.packedGroup 6 0x42c6384b53824e3dc209dc11d02752d160108dd084bf1a2c12f4b3d804201dc07a809a96570c9c18846d989fe05a200dc01b0db2335a00dc01b070e0324048434589620d122e3c5c7170d2c6e58d8b451656064459e4b45831a06245bf4b1b96a62d140cb8b1aa15b13a400481d8825f3b4c09750ab89fe3a2a5c5cb8b0c0d054e0948f9c825f054c09781d29d8312747604cbd9776115465e4def85fe02d46f750a9842a3442853c61d0cb540862579020a14b12bc0b084da876b1d7c64b83b4a147112467150a18c0213723b1c4551b35109e3b187d9076909fe212827f084d2a1e20e8a86a13f059c6f750778c3a18f483b879e8d6f0bec32286b700f13c06256815b17c1370e2308dc30ebe3c0284ec6491fd1426e0af8e62a1330ba47c74c678e7e337a34dc67509720dc4633427984f21a6a84bcc6b1325296e2308a5aa12b2d8c5bc81e31739060e20180990305424e34d827f14c9353634a8c871a9939e60448e78a123015c53d4f018efe3c023eac5b70fa9423e33a84a914fe355c34b801900d6423604886d50835422e257846b1a614226235874ea10f1cfc18f4f8b82ca3e2a7d3ce030c3a3e9c3db4c3998722b8a720c1591c811226245848908ad42163418cfb0d4d420e25684d4a10303e4050507f811e0224421458f8b32163a692c4af09a9036e69280da8e771cec39046e18aae1b8283ec46b0cd51f561aa833f0fa941ee5c98389155d41e62ad8ed88ec30b74585437387e61d821abc35506ae0dca83bc7cb0f1a380a719c4b906e21dd4719507584ea2ed41044759818e29021c6c7590719295e52b907380ae21ba193c32f064d326633d856d193239da217cd19085e35c2837c159161511d613b847502e914b628e852c9c8304c434182ff05aa054c16482cb1c82394a6c3d0330896335264ac2d9192924ae189892b1619152e33e854a876b0d541ec85b7076a361a12cc62504b11ace33d86b28613342409883090d1241ba399c4cd08623212146c11d0e660a32838c12718d141be6c08257059d41b61e9857d0cde35b42db843b0f8938ce3aa839098cf38cc71c46b398ce1aca835ce330d2d41a61fc84dc9fc3056c7f04f07861a3c1a3b5c45d067e0f3c1aa876a828b297c61a8a650a1200c469c83ff0a9d04ee093813b18c20512831c12700f2418c37d4bc7978e0b3a833c1ad1d5d001600281ca9b9b1a642da8dcc984719fc6118e34a0cb01cc5da45778b7a15da786c6351e1937a6324900b1bd21afa831c6ef1a6941861e08156a0bf130c75e8f1d091636da82ec243067540661498ebc9c8309a480c463982fe3af43288ce282ab05540a9845509263902277c5070c7213bc2a8505b865e02da722c15f1c8941661ff8a5e87ab129c1ea50578d4e09cc3504df38e121e92697ce631a5e297a64ec31b193a37ca82ac4851b6d414e1cc82711f6941462248d30a09f14142f885aaa09b0e7469c4075805a01d2825c5091b49412607d839d01411b862eb851d076602bc2dd873b0dc12bb6585826f20922bb23bec51b00761df212ac10904a931260398c48a093079c57a5047a08e2a2a7fec41d161d30e661c8b069603146c3be46e396021b8c13790468dc71b8c6e481dd0a22295c3c9c0250f251b8e3718b0195ea07945764af395e6079457146e384ea2c046d9826f16062b3c13b86e304de2c22711c08f01121fb2580ce2304fa2c2a57ecb0115f9388e6e481dd1c463ff4822c08920893ff62348275085606bc5fc4e239b9207747fe8e22a08f2c1c0f48af29ffb06bc32b8bf91ffa2c3c1b28b12a08b023c41f4dc988de2a3457d81e115e91b9627885b08dc71074044881a88df077405040d98156049c044821701b21b8c3728dc90dde11ba821c2f311e51d8624e8129011239e426744398fae1bec33d84391909051e3b086fb028d1d2e3a587a4a083012c05d43bb86aa0f6c1dd4d1d8c923472739c6491ce619aa12cc67f04b13d8e25a8f62a07f12cc20a84290c522d3c3508031072e377a81ec15f17c140ee25584670c6229948158cc29aa7354c34b50399f1211ec71847798a321de281bc10b0a2718c42895035801a0272819c15d1a8140c63248d9a8e03049c380502f99fe1e7a358c6ed0dde325c3c086b1085e1332816c5791ad93d8e2d3871e98cb3d546324d7588ca18746ba4db18a4a153a23ec6750826187423e87cf1ec50f56093808b07aa36c2815c5090cd540a61ce8e70a04f0ef42e650258c923ea45f0502382621a2418582ca986f1e5438c8bf309c630da3bec17b0efa14fa35ac63d0d693cae0bf8ebd1e5540862ce871e9f73128430e8c82876f389c104897a82970b7c31a8fb514be299435181130a1e0e6c1a6412b8c82047417a8465015604ac1db814a9f2b2a240628a509c573ee448c82e912352c860f48b209afb139c7ca42b39e1635f2142c2b3050a261a714c2f3024e19bc645843f18d109e613c8a64966b12bc34182d90d492ca662c8feb1b7e1af2591cb231c5638a45ab4b2396522cd40f18b22a03f33344e8501d8bf239ca80dc39f014139fe33e8e7ea03339ec3515017860202da77fc1331dfd382e2ca8e0aa02b008c0dd80e71e1d335e27f81f11b7510ee3af8c9719ae10ec3574fd189523f42640cc811c711dbe0948a7f056e020c3b742b58cea0ad2809c59d1f7535266a483209ba7)))) (q (q (ReplayFast.packedGroup 6 0x27c45c140c1848637f42b9862713b624bc0ac858b036e04140ba82a904ee001c00480c1151e1a942418b190aa127ce5bc89f195362d8a497c9db0b16041a394ce27110d197e05786df0e51189e121807b110e166e5b18f2f16f115ce03d82430bfa15cc07c80f50b160a9c5918b648b1706dc51f4573848617f403d81e3110d01ee03d857302be22922b9ccf300f62292293c25b1839132e03b8c470ae61a9a03dc2df099601ec76b8243054e149c2b88b8a8a4f405c720807b0d46162c259865e8997131c2c584b300f63b5c29386a30c2a189c2cd829d048636fc30483cd125e12740ac888709961dfc3c08bf10dde2f5447481291f12217c6d788b291d323045d588c480f7189c61f8e150c4e01ec4438243065e23a4503487990f2370c43b458b93e21a9c313858b147228f409a49f18c4e1a0c7f548899b5e01e4467464f911222ca2cdc2430c9e100c2cd8bf50c12339467441d980ee07624f6c3c31b021cd41e249439c3605d203dc2430676189c2c582a700f524be1538b2091d31a0c474407b83ae3854197800d001201ec03181028a87150c27948e984ee099467d86a48ed70b5476246278486167417086a30c4e394c81090170e3e074425988a50cbf0a7444c88a3115a090c42b811d024e0bec70283cd17823d0224fc49f1755189e313829d05c2090c32f815916560cea32fc2e10486189c32f82e706760b842ce86a3048609dc716807701f2289a313c2e10b3a1a8c1218627054e382c3128277194e2e2c763465f85c216743518615053a090c4f689f1125e09dc6388e2d00ee173c3048607079a10141fe85350a4e23a4512876b1c3a23144a18f150cbd23a624e84cb0f061e344748ddd119523a624e84cb0efe2fc447449f18b3a1a8c33386070ae227be13b8ec6925f27b4170859d0d46185414e824304ee31c471680770b9e182430383fd0a6a101449749ed85c227ae2ce86350d4523a66d78869193221b23b5c8e90ed6237a497cd47116624bc4f889f313ea127464c492f893e1dac49789eb13de1ee44f64d4793be27843b589dc990330fc7f586a697831824291860c96c329646178b22944f173c3044a25944a238c3b58a2696bf12e47724aab96ee2ab40f08b60953707845574a8f891e2c646a341e3951e078c54d81e115552a6e5af81e383de078c54d400b8022002c0514b659ea625325accbc115f52c8661781d31da6040c006800900c52a661f1833f071d1d6e071901a83bf077c3ad4a91896610b23adc75b152207c45904a919522079c54c409b8022002c04d4b3b86020cea597d0a31a812c9634186a9896a1aa2487c90f129d2ace1998b0a954721dc19f887a953f0a9c032441784ba105a389c4fb0e2515d66408d3e8307167c0c18099080631c410686eb0aea2a7a47bc3eb0afa23da339c15b0de1156633985590d2d2a7634482ce8eb7077c5978b5903ca2a8a3a4c08b0dea1d6c6c88d3486531d247b841d5865202da09ac1d70e6a075409a8494803707c400d4a9595662a7459281e915292a760f881e715392ace5598b3b03ca2d9203ec44d00f934361748d0c98bb299462e8c34a18f0cd457d4b7d86162df2862c041077a03a48614eb78baa3ada861c07b0175430627c819902d10d460038350927f139c49f50bf80d6062c0f282c28c43188420b40278b4e009a72ac0e11ca93ad67f38eb49aa712c4682471b83c6032c7d2871b045123de23c847b1aa60e42293c8f70a4e116c47e4f55825212a47aa8d28a17b0ce45854e899d122e3a72cc6850d0e329c72c50bb9ba2001c72a50b9803e303271cc55317312bc671c908e8c5b14c414d450788d2141c316866a850b0a1457850b7890a136285acbd1099542ce7d086070a0f14242838424a163114436147a7893a1e9a366c10900321b3412950af82ca2c2a856c14d061d41f642b82eb113532d665a8f3a8adf14442b74e899d122e22827c73f0641374e33d82ed063e322c6e9874497ef0d2c856834892b713fc5fb8588921f256c17d890ea0830bc44eb502b818e3012814c5d90aae0e242c44f0f83222faa753c2931d7137ee0d08c5282f314740bc4cef81ca3c3a013c0271c1d300e28285fd0a9d2dd608084d496af12042218dfa964f15942e546e1834a3aba222c4430889032606486e0953f12c41d54a978a3a3a747bf85ba951f2dd455081e916ad077e0ef81eb03de078459341df951e2a5c0ef8a9e951f078c0f68a8e975f139c27485c897571174677435f86be2e521c2c385156e2ea41c38baa870b300c5d783851579300e1c1838915750b0e2af8ea71806072a160c2c305811b8601d80690dc1080e101824a96fb04c45be4dd78692375c8154ff582c60cea7a5c61d1e952e0e7fd8b829fdb01cc07183bd2081392e2fd8e4a8f870bcc3e1429788aa0a5a6f3c3e91bcd1dae24f876a8aef1a1c2bb4155860a0552594c6531651140e0f58fec8683140c1a04fa583c6401260cc1fb1831361e0ae8d869f47192483e4f5b8aca413a761c0e320513a4e0e0806495cb00945724a2b835628aa70bc49d1fe930ce2578e16981f07fc761437b840e3a4a040c08106f513b660784ed18653d663448fa29c8f3d6c7ac428b823a0a2a638c0991f491f6e2578e468f470bcc3d146af85be0e621a0c01f06810eee35787db07752dfe04584a50dde321c69a813708f6) (q (ReplayFast.packedGroup 6 0x37ac4c5898d824e333444c498b8cde11ac64489931232053c0ad8cd1131a41b44c54deb842a22b2685cd0b1fa11bce10a82a111321bcc455866f11591bce4528bb70efe325c64888ac85b70b6c71e438d8de60dc419f838c8b4b0b8c72645938b4a164a1c9c41d072515de6f582e31e4e16747058483194e15dc7f44deb8c4a37aa6ebc2ef024e32626d3c675027a07bc34b4215842a22a226bc30d09ad34766cd8d1d17e935861fa8d6099ff194c18681230d7e124c6d38cff02ad35ae3448d6a89af048c26b8d089b7302d468ec65117b533fe075816696131d8c0b380eb0c5d2b3e5678b03083a2c2264ec0530125311e16b902297eb0c2c309462f9b360c2c22a8d848bd3008402f809c842b17a410a82a10556295c5fa86150c5e311c84484a3083210dc173886f043a0c6c39f86ef17aa23a647481291a6a227a623c46b063219246238fe10fc92fd6150846b0632192452b8c471fc22bc43f28fa317ea11ac32484192112375c1558d1d1ce6407413182650b7a3b1c7e685c694af42742de85bf14ad311e7cf8d3097eb17f42f890551af12bc61338d1c94af188c7d18deb18e925f6399889a90f3019452b4215842a0a840a0897d1c5621e24bec6491b320b9c43ccca11149085610a82a119fe38ac57842158bd233fc6238d651fe236e45fa901305ce16d41558887094625f443c8215193a0c6c39f86ef1dde37bc44f4eef9eda23024bec8c711be25f4094808f1f1d311e623862f114a3284706c2e7086d311e455845d0c920c6425188a51a3232843c0878b05ce321c3a386bf064a19b4249868504261a5c2bc8c750cd618342258c4702a133fe3248d9b1b320b9c5784c6d8c920b643158e0b1eb12bc66508920946332fc6db47b198f2122c292469399fe1a4a373c2eb0cea04a4190873d0e7e1cdc3778c87056e3f4c57845e99c1a3cbc453846b063217a40b08c6d204a2f841738485095a36dc2da8f5111560c84373889e8bd33d443d88ed1079a36e42da8d6505ce12bc33e846b0c920c843a187ad0bd11ec67a8903105421ec417383210e7e1bbc18c84a31f56226c033810b1462185477788aa946311ac26182ab049a28c457d85c7029a14246d847b19ea211ac32483190d861afc2da848509aa0f347d585350bda1ec43a38f6a9f573e8c1558273049a2de27bcc8590e6622ba7bbc7e717721f7a797ce0d1e5e22927b5c89906420ba444d4f2f88b6128c266878b0e8e3b967a883249da70aac1264e0d9c1a3b4c0ad8ee49e2b36dc7d182ab18f23c46733854e9dcb11ac75d86490832375c5878ee5083a3de2772cf7715a13b4e4528ed3114d3b5e44c8cdf11353b4e22d84a3099a1e2c3a38325043e3b16155886e9d8307a48474ebb8802420a736cb5f0df539862578db90cfa18ac7d186a1055630a2096c899025a2292373c57d0e7e1d0c64387ad1dd21b9c2f34e5398d63dba706c85718d60a8444c457799da07442bb4d6b85b23832630cf8918c22ee206dcdef07ca036a374c4af20a23d12226c12705d63e3a20dc129213104f6094813c810f3cec39f86ef190e394c39e8737095204a417486751aae29fc15a8087056d0446185909e810f1a5c043806b08361ba4088407d82621a0c25784bf0616339c03e8613089211343288e851ad5396630a82e31961394e2548b869953056c3b147ab8c82337c2f5ce610e810ee62f587a90f561d7c6438ca907711b3639c86cc9c8305040b08f6a9c7f056c675448999d60c34091865309a6315c783849320c21222685cd0b0ec9332e2bc8cca948f39b410547f18fe2291a716c0072069389e1698b0a9c4b152c71f45678c922c142b3476182be1d8270ec0a1155d1036778840c9c37123c24882c89c23321c37790389c0b120c24786a49bfb058c5854def82523e22381c0ab06aa0f6c3814de59aaa0a744c9421b8b6e086a3e6c089151910de72c843684373f443e6821a877716dc1dd4ddd8cea12a47e88cff1ee1370e0af8e3a9b23126c33a90b4966f118c59b4d479bca1342694c24b16f133ae6d3849318ad33a67b38bd397a631c2672c49d1c21326604482171f1d1cce094849d05d61f041908733027a03540638ec08e671bb43778bf10f021cca649c2e3192531c60948f70988f055c0768166983b1dfc3c087370dde1b3664386cc97eb18ac7d5458d84720b8419d44998b1a1262592c2db16492fae4c78cc913912eee5038bab9c2a166a26bc2570d12135a229c1651f6d0f761ee84529717070c1378eba970f3dc423d8fd0970705646f74b77811204da59bcb3709a11d8e3b18bba96cb1a2403e4b418afe2c523b7c6750edd01f609884c50616366c03e8612966f088c67546e78c2a14d47d146cd856a34a46ab86cd14fd042608486e6964304a433a8f9c953712bc26d474b842208247d08f1088770204160438b97fe09fa15ec5b70cde12942be837108761d543e2838a85770af415d808109290d063a58340951f389c104894c944f2534512ca73167206645cc49db955e2e740f48b62925f1a0c63e8729890e0b32313cb871682065453e40c1966e2ddc0f58aac80f7090c06082e100f638942ce8e8e82073ae4759810281830b7c06086270056382c15381748b170a9c1bd4573982e2faa051c007001a028a060c0c100f6090c39440c1854e03047058175004a2fe4443824300f6) (ReplayFast.packedGroup 6 0xc445288570542425c24e84691132133c44f903718c5021e63589f680cf31ac4fa403181b6019c2178087062210a45a780310c523b4423583211a7219ac325905304e21532190cb4f085218a41cd82710d450c4615083111a5a39841904311903642244db808b20260aac188432191f2206c768862b064227844c9812905da088c7ba86b30e7e16dc37789e91a6a0fd44db4321998e2814644822308e22092188c0a10fe1021e217808706421314150890d0c6230d40858310864310bc04380db00ce0a8419084ab1af20fe41e69089098a0f24283841b0cde191417686310dfd191666489dd0c8a277a20dc4ab1af20fe41e690890de50c8626283c90a0e0a8420d83211fb23f8c4c3441b8836233a283c4c510461ac440a44c5895619242838be1082a11ac262863105563e8c0a28525029a37a2379c8e711e2191604586311ed10c861768cad0e7e1f5c1908ed50446264a20dccad0e7e337c79d8992810f036c4e480db00ce206c21783c9010e0a8484489b70116266c53f86ef0e7e337c4c740878542036c033842f0792036c033881b11ea22d404388c4879322ac1e486450de619bc20d46ff89563174283863b1915003e0078bc2883742241508631055640ec61a80650c7609c46458a7320e6106a379c64505423d4472643c987921912366c6ef190e31cc69a442f80ce1f9418c8167055621e21a6c08b11ee372a033c0db069a019c780815b0ce63f84731842e8d630bb46569086885f053c4db89c9094e271c83689be80cf0d3406d88a3085e10a408588a500ce1bcc44d406785da127433d86b100cd10be45186f30dfe2294455889b0cde12741768c1d0d6210bc36687d68dff1bfc24e8cc91ba6233237fccc911fd1bce37982a11132332445543c985422faa1a6c34d0792056c731464f882a3e8460543c9869a036c4e5815b029e3f845f08485161609cc78a434d869a22b21c2ce110e7e1d921a6c0db069a228c33e835b896618a46a58428869b193c06d86ff0c92228c20a84690c6219ac2a28cc3090a36dc1e486bf0bee17c42fc889f069a412c578842a869b19ac2a284c5070a0d344ff8007020e05341ad46ff8c9e191c2348e17114a227c45384cf87ce133c3c086ef0eae321c4558ee90c2a15f434b8f571a360cf45eb464f9e02193a379c4c502621a0c81f44cd893a1332327c6450c8e2294289810b1136127403386ef0f02133623084cc8c8f036c4514645a06222b2310cc090b55173644382171ce5114e4438b771a563dca10fc127025224e206dc0db115108566aa8990825b1dfc5f88bb9132d036e06d812d042a0c6422988ad0b9a422c10f4453825a036c31083192116114a310c0db042a22b42e6c5cd1c5222aa2e6c86b19920a8442c44bb928a3324498441b85e2204a194c1f115150c761c0871286370bc47c78cd106410c5e79b88228623403c4ca41378c8a1d9a06dc12d042a04dc7f083111a5a0a8418e83171da20f3480982ab110e3f3445684a3067e1d243a2831b115e21c402b80da863b0c5c76883f90ff61fa43f78647025219ec5af901305561cfc443831d0fc10c5e84484a311ce23043f6812905da404c15588871f9a0ca2188c2a1025a04dc6f590891fc20aac188806509460c5c3fc88830116117419f83e500ae0dac47783f914f50c5e7f0866f062e128c6648871067e0f9410e87491a1d0c5e64487e68623239466488b2826f04b410a86f3026e22b410fc8a505422edc3c086ef0efe325c22d83110c56087a188c4a3062234fc09e90130c9d0c4645788c1192211ec8098f891115087e68b866d192232cc4574137825a1bcc10a821f114a2edc3bf8781192e1bbc20c862b202632546f182d91c162e8409b841d06922e4a09bcd1b026e3244327421f883218ac8098c9505b2188469186a3110e120c2bc890111ce351404786ff11e23c7c6c78b19154e4204581412d897604b410f83111a5a3b44378846b054222244c94311842a12ec096821f13ae19cc25183190c560a8469689930622410466987f4843f12ec096821508363b44378831902c20fec2e686f11da20c640b0810107f60a8469683171c5622b45bd8ba5043e0aac4a9441b825a12ec339821508361f92096c12d114d246618c82f113122462650c6451bd904b6650821510ae049c79e82a10259328671e82150542328271ec4bb1bc639b44c88bb70f161d1c7a78e3c9cdb085445682f1114a2edc3c587470d963b12444c2150632241c0b088c91d760fec094867b11c223ac4338e6d1111334e5c782e3110e085c412431b85e20c6a20dc2230946106c69682a10c562094457812905da3e3c298808b1f76169c4594825895e39cc17882e306421a9439e866d19a5106e69682a1117a233c174841b025214c40458fbb0b4e239a323c2f105da2092310c6830c8e09743104ca189463c9c65088af1ba622f2650cca1176e1e2c3a38cdf119d3c9e4638901198e22da64cc87300ca0fc484845319932221a028c4570a620142777c73f1e7512ee15084bb115539ce178888706423264668c73d08f6334a5bbcb77110d12ee10a84bb132633244eb44bb897637ac66882231c9b3f8c44c4e3d8556253a668ccc910253336464885b029e056c4618cd120da2302650c2f11941262e178889889770a844c540bf8c8a12ec03c811d017d262e45586f30946))) (q (q (ReplayFast.packedGroup 6 0x3c20b88a2800b22ac1e483c1087e22b4177845f024e1874211810d021e12f4251841308d20dbc453889b0dce19d41758f8508fa3d5410c87c500da2fc439b8ddb056e046c2b0800486df0bbc22f84a30c3a049c18c8e41097a003c4a484051136228423e8f5506e20dbc041889f095a0eac6e04469887e394c456445799e222ca21fc3c9078222b422b843f0fca38fc42b43ab812e0e9c76f83aa88af22b41e087e51952215a1e0c3c111550f7e1ef80d887830f0406182ef06323902227c57f0d26094a21cc3791b810f0645583c9115a215c21c83c1114e113c177861d094619d465a444f8872226a1e0c2ef0c3a128c22f800f097e10fc091865318ae0c346758f07090a122c336848f09261a142df869502ae0f043e784570dea1dc4269841f067a23a424c83a4887f0bbc44c87c7113510e662c843917ca0bbc22f861d11321096320842488730bbc30e84a308be31646cd84490e9e227c36687b71a9e2262212c7bf0cb90f2600788a2876b0b9c67e8ee284d716dc2f683b50f5101362a985551731003e007804d04d501c67a88397113501361a2889a801f09ac0388857001e18d42558dbd08ce10947da8113009a377a135c00f115a09ac1e44431884e2282217c05710e50a3617d828c885314742dd441b89ea3ada199c333218d105e83b82ee803701a400d43e781de392a1dfcd1105dd0e5e77382ee852f113c14b438b9a1a0bba1c2c01721810dde3458416869b03745a2434599f20bba192c4f90a050c26016904c859f1e6c17740318cae00c2165c0ef19e90aee1389074856b0c1c184428384de11d213ccc230d4509b617c843884bf0f3c6ba425389522d4a10ec00702f9047e5248f9501961d62043c4ab08ce08441058077023d003e731800f1155004e17882ef0c7a17342388c8a801f003c00982ef115a19bc0e5856d0fae32b444d400f801e004c04388ad08d2215a043c15b010e22b43f2866f05de18f4645889f13162dfc39f8325043a3cc2043c8ad05de19bc644863d098212ac23384bf082a322c17382530c2a04c444c82570246021a129c2ef02b61e7c3e287cb0fa2325c3c687471b12196c19285b50a6a084c303859f0fca3bac44341cb85da226a043c25f010d04661d98a96810f021c32a862c802722ac007894908ce1d3c18c8d2f0026106c44c8119113501c617982ef1f7a0c7c0389070823332b4633407182161d042188c350f1a3782007c00f023201c4177899f19f2275a08cc071001e22ac17781191fe6325c76788ac823312a41778a5f079a119c4678469199a1fa4111834d11823a1413c88c280e3229c455800f00e210bc17783190186058408c88af0c8217ac79d41198186122414f8c9880e3229c038815b0fc901c6455800f00e20464656873f19be226208cc8af18d6216a038c28309520bbc29b8465113604a433a8ff317e21cdc42b842905d60efc6428219056a0adc2b18071087e04640e58d4d0e3a1cbc129400f801e09b445342798a6e16dc68f8d9484db088c177846714be0f342558f5e802704c4344830b0025003e15d88210576207c18c800f0576058413684bf08ce12ac098864f04f219bc68582cb173a15f440c42cb85ae202213cc9bd0afa0e145ce82d7102109b617784671d0a09e4425884704da214213cc81f05de297c1e682cf064a084c165839b04f10b3e25584671eb90b2e52f82cf05960e7413c42cf859e19bc6858808859f0c5c408857f17090b2e16b821104ea09dc61a426d84da109a15dca5f0956119c25f84151d760fec08080f907160b2c2d7888703be0aec52c42cb8956119c1f3400f89560c641658161001e2d92165cf6f02b631ac42b426d8956119c1ec8662802712ac20a84bf092a02041678013059509ae52f86351e1a0e6c532404d82621a0c20a84bf0c6a0b64683839714c9004e135826d1869003e09884ab082a1a241858d05001e12fc255841502621a2424a837706f20c2c23383451ae6004c6c2804d17c633b4260c6371ec112ee13884ba868b044c1a244bb84e630d2234c4a9024e0bcc63f866f0c2a30d40858c5e885f32b4777442985d632b4827441b8246194c1868c571e0e124c596815687cf0b5c3a543c98c6a29947da81131bbe3c321adc4c10caa3e6a190cbc10c1217442b8868d059d096e185868902620b5c6238b7d039e074412d825d1cae2e2c2a3854285df00c44544137852a36c2043cbd9178e13ca018c647010e00c43188c3502262994255846b0632398c52f81611d7603e407f81011a720e2c6ef82ab04e2084452c8a2681b70b8c5c740878062021c06d864705420c640b283191d9a24ac3248c6d1e89036e043803101b60a84452832111460aac09b82ef114e0bcc093849d194619b43e1862b1dc2221c17186a906b61b2c438435b8f860bcc70086cb07ce21da177c127093a22f417787c1110a1b2c48341378852042c436835b026e21621adc91910d90c8633e835b1aca0b9c45282ab10c6049c24e87c111ea1b2c43d43119ef21f9a043c2a1010d04b62c1808f1f3a38c423c8f38810f191c01883110642021c1e4812d121a3aac45d412d8e0204b426643c990d60c8442c8cc910d9021e018864706220c8404384bb128d0c8618c864908d218c4150866b1a2a151465f8f591e8504ce0998013039e2a72043c08718d638a44fc43118c8e) (ReplayFast.packedGroup 6 0x49c08b82f300ea2cd208bc0050d060c6400984af0282003c63582d9022e10f46988e0b166a3c7c224862517263cd46c741179326316448340db85e6049c33d826d072e1bbc39c813d03c20ada033c0670fc9036600788a31132104c17982ef024e32841458bcb1a661574308828c812b128c25389b680cf004c033800f012a228a03ac6151b2d019e0098141000a0c6403382e302c22c2a033c00501b619f408b8f330b6a004c0a08319214a0f3406c8075076a019c2e9800f1146128c093888704962ca410c8ee116b63e3c3a181e91c41045e0098c6b01b2204a06dc7fb01b3036c0098141000a12bc06c867d063242940338223001e228c2518127023a33f412c82e70a6217bc7c78cf705c6022c08b8b0b14721a9c4da84d306b62ef208ec07505de019c2e98031001e228c251822301b2004c0028127095e152c08e82eb0a620b8c740411d9a66261a06dc0130282001418c80d9214a19f403382231a66003c45184a300ea049c1fa85a5110e14c41ef82e705d633f44ef40d980ea019c009800f1146128c11180d9137a022c08e40d981b6019c111800f1146128c03a8013024e04e406c85308273128c0098005095e169c6b08083023b11344d240db80ce01d44e28013024e17bc06cc2eb1349019e03a806701b2036c329881f0026050400283190272429206dc0130282001418c90a5001e206c177845f0826049c25e80db132619045dc811d0df61bf422086ef17aa056c41e8f89110e0b8c6588615093d056e1fa83551089036e0098141000a0c6485283cd001e206c257894907fe3d1431d9011110e049c06d882918c220ea06dc4a305de117c209812701b63e24047838c81b712f44138bb9023a38da06cc7fb00cf019c06d80130282001418c90a50cfa194c0ad80d9038a221c594824b02c237220e2c0050cfa004c0a08319214a194c799815b01b209641718cb10c66171420540d9879a004c00285a507ea221c06c89c082b7001409cc67d095e3c8c82b40db93ae004c0a08005063242941fc83ff137a0f54478406780ea004c0a08005095e0c64033867d01b6221c10b8d3313263d14328864d1a8a415a06dc013000a019c25784bd001e0bbc80882e31146264c658841308be128c3208bb9023a185437d86fd17aa1e342208659083d019e00980751276049c03384a30a620c640098141062624ec06d800480cf004c007806682373164411410f9b9e0bba03ac319002605040b08fb70009004e03a801310ad01f61a288c88027004c0a7810f05de229c31e8cdd0f1a10c2038c53704d501b678b873c8027004c08780708027043c177800f1146117c0028de300261fd43f3853705e23d445f44013800a0b646f1810f001e228c03e806d110e004c0508e7d155d01b6177845f0d1e07747a8898b00da14dc5f4406d932601b4470407d800a378c087800f11460bbc22f807d0026226203ecb251ea2262c30a807d1131043e00788a309460014177810f025219ec76782ed072e1f5c10986ef0e7204f415b8083038a0784443859d1f59043e0028ce10236003c45184a305de117c08787e911823c8404583e502720fe4461837106d62f3c3aa875d0ebe1d1c7b28d7e82732ea46e38aba821f001481088871c46043a08dc005192a226a03ac85705de046c00284af00ea053c456867d02b638ec59785b509b60f3409c80311c4904e600788a30946001425782ef11d623841aa833f0d2236d43e4411b80ea00142578319080a3384692844902720ac408d867d19c63d142df85bd04b2080e7a08d450d4104e603a8005080a34942248ce10236338c2df85bd12363d0459a411b80ea0014670886c80eb01d445687e50272046c0188005095e0c641018d5b02c2152c4898b1284072f9400788a3113204a425182ef08be001417484251cb214c209cc11b000a04e46ad885a82733f6400788a3000a19f425783190272185465886a105c6080c4438089154a09c41d085c682730bbc22f8425115d046e00283191136046c33e84af1ab63ccc85285bf0b7a17cc7a086a0823704a4002800f1146128c25790110a620ba444c40a9977a1c7a03ac00500ea02a44438317042e08643fe881f021b0c2c6b540a980ea00148108f5080eb001403a8c591bc621b203ec64117cd01d6002831900ea0b9c03e82d91a52221c64a8d6b20fe043a03ec005204222b403e885680eb0bbc1e4845f000a1a0c25782d900ea408464a86a5110e185408784251cf901d603a80050ff601f43ef4075800a0f2416c84a305de117c34184af097e0c6408688870a62114c0448f73024a1d043c6810f049602a45178aa11a9e01d420e8b6e821f0b6464a8e1c821b128c177845f0646043439f874108f21d5c3c6800520420b6434184af05de02a46a786151b7a32c43548579120e26f404583eb0721043619187410f1a1cfc3ab86ef000a408416c82ef08be1a0c25780a91a9e18546de8cb10d5215e448389bd011604e41f5841d071d02a645e807d10b10256177845f05e6049c31e876718d2365c645831f021e043408d86190c3e19e439e874111e602543c680a90ef21982146cca1051a1474647878d0c7a117c32e8661017e187c0c8803f0a5a1c5c0bd406d81160bc425182ef08be18f45f38be90646186439e873f192e1bbc3ab8c910d6a11ec23b8587072604e2002c8ab000a)) (q (ReplayFast.packedGroup 6 0x187446c41eb895231920e5c1eb15c50716583832915c505960c78b1e82b712ac2338e5e82af13ac372414187f62ae46e38ba6827b04f4482858311c104f62bf858111c904e66628f4a824740bc129411d823a15fc2c08a10823b285c2c18a0e82370014044808f1061045e85e8b788227049c80f899082233bec5c7410f8cde19d4506410d800a26c206dc3d3057901c629b846507e218f41dd842706aa01c43a880cb06d9036600289ac816b00144d7407d8952320a03ac005136501b60ae8b0a80cf001444e405d8c3a3d5202dc51d02f63dfc2dc40139bbe0842007c0090871001618c8005001e0594033811d05dd003e177800f000a004c09188a48027003c03380050562004c6468d09016a03ac07688a5093a0b3c3bf87810272321c453830702621ab46f182570225004e177800f131601d47c68012801f016c4568d5b001e001408688a5059e1e0464386ef093a017444d8da71155017600283bf1149003e007805b056a22b202dc10d00b601b403a405b80fa001408688a5115a229c16787830f1a1e0417790a908c6226418c800516120c2c098868914c60bbc3208d4f0cc2185443785351ad604c403382ef115639945c58e111c06017402d889f114602c465d844b0f75019e0338075059e1e2c3a38765021901b63c382ce80cf036403680670fca0b3c3c086ef093a043a036c06705de001400788910fe621940448217024e0bcc7c78f7308e201b2033c2ef001e036c24e82cf1b1a1e2c3a3806711161fa40e58f7280cf036c167878b0e8e019a06dc0050632059c00788910fe6022410b8397118e323445b8c8908e20c6a06cc0db00ea03643f282cf0f021bbc24e810d18e225f442d40d981b2046c03a82cf0f021bbc24e80db021f04347b8812710ad0436007888681b70364002831902ce003c06d849d059e1e04377810d19d61fea086c0050632059c646800f19d6225c63888ce81b70c640b38c8d120222443f98d5b19fe085c1728af681b3036403a82cf0efe2fc47bb8075093a003c44c88871bae215a06cc075059e1e2c3a38ed7000a0c640b3800f115a229c3f28887022232f458485c3042e022485d8a88801f00141778319001e059408680d901b5003e177800f01b601d4167877f093a363408b810f0273226c68480a7016a22842db83dc822f0bbc0078075093a3634002831902ce045c646889a822f0bbc00780db00ea262c59b87e481b7036c08b82ef001e048e24e8d8d1135045e06d800f000a0d1446340db800a0c6406d816505de045c08ec6f910ad045e03a82cf0f161d1c06d8117001e215c3f282f31e9a3cc208bc00f00ea0b3c3bf88571b16226206dc131001e1ab403a849d059e1e0464380db021e0c1c6468d09016a03ac07688a704ae32ac089c8ab205a0c82087c075001e262c52d40db80ea0b3c3c58747001e019e002831902ce3234009c98b063d003e009800f00ea019c002831902ca0bbc06d810d8d8a215a06dc5d31ea21274177846320fa3522033c0050632003c2e988ad00260bbc0338123061a194c62b8f0719d6124c343816702ae037c05a80eb1526172c297852305360a7c3d9826504c62a3a033c013001e019c1778005118e1eac45b40d980ea0b3c3c587470ba63b92009c0050632003c2e988ad05ae42bc3b1862f1b362fd46238db902cd003e007801301b2036c0868141000a0c6417781650df20b3c3bf8bf117720c44329867d0d7e0b9c52d410d8cfa001447d810d1e6616fc2de8f41168d04360028f8081b7001418c814102ca0bbc46789010e661be43fd40d9801e0364167877f17e222b462c8f2881b3003c0098005120215dc47d401385de001418c81411f15003e0078005063201d406c801302ca3ec2009c0db00260434464838b1325043633e82cf0f061e343c08bd50dde127417784630b3a0b8c6498d07168e228c30a84971a9e22bc459813d07122e7206cc00f01b221b42bb886681b3036445340db9ab622b206cc10d1159003e00780d900ea226c455812905de1e6c3c1878d0f02321c377877f093a118c25b81dd0cea31dc53f86970c2e0a7c437853d0cc210d431f8559063a1d4a06cc00f00fb019c03ac0051149019e177879b0f161d1c76b4031822612c47bd4013800a233c480838b1179003e018800f0062095c16b8013000a0bbc4368907121a24045858131060e342411d84a90f360b2405a80ed0f0219b466583208063004c456803110ce18bc6cd8bf5188e02d432881d10b9500c642b823b0d1200c418c81310616298c12d82ae8027001418c81670e61003e26b8856800b019c002801305de1f4c798800501b2004a002c2ef00ce174c00780310026001425788a30946049c03a8887043231ac03e88ad0cfa152c06d8cfd1e660b9c59485b51dc23e3c3a187ad0a6e2da40f485e681b7050418c88af05d614dc1878ba280fb001417784af00ce174c01882d9115a152c740407585de019c0078013000a228c22f82e3115a19f465885a50c2a043c22b8cfd05ce0bbc00981271b2d019e00780131146045c03a84a300ce221c06d889a80cf003c1778013000a019c451811700ea117c03e863d080a08ec2ce86090c1a16d429a90430f6a198208bc075114e004c6358005063212bc0a08d310892045c12c88ad095e19f467185bf0b7a080a08bc6e9117901d61778013000a) (ReplayFast.packedGroup 6 0x15fc4ac4341955e08dc4a6808f12e2280c1d4431b800a07c44a6823712da25ac1f6831a831b039c1df418b8192039c85e800512de00147cb8e3881cf032400281bf155e2e740738b3906be08ec121897b17f2023c7c1896881d700144a840e783e2253411d823902cd03265ce8b51037e2abc07383410316064c00a8b391732142c585818d018604040758b9515920e1c03480c9173e0f045b181e9211911de19c824c868329cc185835e831b42f412640e7800a06fc5578b9d01ce0d7c11d824312f62fe40478f83134d039e5a88b39031606345398b990c0617e45ca8b9f01922b24073835e85371214355427d890a367a0dfc1bf04fa0db40fa8b9d173e0a6c07080fb15922e5439a83b30bae0f1c4e0429b83ea092213ec1bf06be03cc5ce8b5116c629cc1a0823705362ce46078bf904f90a6e0f3829a86832d4400280f314e611dc59c81ff068111de0c5895088eb001450a435f8746059a1a0cc0f17f22e645c98365068229ca0b3c167161506fe0df8c0f03fe2e64002847501e6090c539835f12a111d60ff8bf91726303c5cc8dff06ca017c53941bfa17a2d4459c800512a2062c0c68a73037e2e62238c52f1d7a06040068c590b9d11a62858c1488af0db477c8c3088a741cc3f2444d8a5e15c42fd81871d7a060480c8291001a173c62c8e1b1d061742220c6bd1fd23faa21fc6131fd61b0221dcf87124d10e607c848509a910a61fd8f1083b7020421d81da884710a4211443598b23a5a218c5bf0b7a33b475a8436875f2ca41d7442981ae034455444278a46142c2a8440988122b0a212c0251d51108e52180d514f5105e20b8a43018e292a20bc0cb01a22a02205cc071f5d10260658a52809f14a4334804e87e314a4150855087d707b45cb438f808a0e3a1efc4ff1ca242aa1eec0d718190f660658c0c83e707cc12443d58d921e22165c5fb05960ad4813852b1b350d7e0c383d2803b007459c81ff07aa29cc07981b117f22e4c12485fb06bd0f561ce83aa87a70d945fc8b92873b0e747fc401d86da2d8c2ad837d03ce0f245398ea516a206347528b510a360db45b181e70ab613d46108ac9008239541de8b950bbe16243d087090db2007480a8ade879313d41be83850e1a1b3c1b285891726177c1ce8b94878307cc2b88942877f09341d1c33915650db62b882f086c70e8c7fd435d97f23fea1a0c0f304910c7e2ea85190aae3a6c58087110f1e1ddc30b858482333fec1ce831f172a0464564431f805a3122178c1f51bf106fe0df80f300c905ae00b84ff18762b2461e871d0e1205aa144c0e5161505e60638c9e807b2e745cc837d073a00f40bc81dd0a6642520bcc4f516f217841be831f16a2064428d817716c601860fc8532807b2e4c5ce8b9916f228dc51d8b9f00c22d4414481910a32155c27a85e108360d8c1ae879d0f421b3c3ca877b09ca1e64395817902f616e432186770a7e089c178803d1bb215b2030c0f5004a01140d080608513077459e9094850f09d428940e9808203a2114cb6302ef156c7048ffe80ab14bc2b885331d8e061462c85c8807f178c0678c0504523044627403b9672007c5ce8b7903da13fc29a83bb16a2062436c83410e0a1c3422e87950d9e40045cf803b041607044a6403b879a015451b8a3b00ee4314564803b17e600fc0bb851f06da1d343b98289050e2e3c7f38b88877701140d6838e80b31b4402c43b58762172a179c3a305e50d3e2978571077a3a5c09f8c590ba100ce8008faf083613f427d8b5117322e4c5d08529034600cc6268631069d0eae1b38b94872f03ec10280a0872703ac5854391876216ea18ec5f706390d6e0768b0a868b0d145ca4323805a0bca16cc0a103fe2ce40fa8b6303ba131c5398345172a0dbc85587050e320b648028ac885b339c45c9835b082105a62f2857280033a7c0008168813f061c01080f5013e2d8c16c8b9903223aa45a842d98ab603d41c784110812357c02285d30bee0ec45648b51173e3e9439d8428859f008407a809f16c62de45ce841108120ec41918ac905b23e945cc86070e3a17043648dfb059d0b662e981b9071e17dc02282d9173d0e3e01080f500c10e360718e6b08210e2e01584110ba61c6c04f8b6286df2894301841086b7180c1b28b98868b0d145c98a731b4a14241aac36717310d161b08a7281d303a403043298a0a336a191c025008239a40dc8060864303fc585431f83423a8a18ec5230372354215ec1dd070901ae0358069057a2d8a18dca0317290c662638411172a034c1c383ed10790c465ca8b9d0c1a0e0c18843178a1e3692188d04b17250c3606f8b0a861703f4585430781e22c2a179c36117250ba61c482e885df080451242eda17e2d42027c665009d07265c983611729071e5ce8b630ab6061c0ee81bf036206945cc820f16a2286c28d8c211591000e3ca87191c32071c0e48ac90006138c2af817b173e3a445a842eb9c2a0dec2cd42e997fe2e4a16ccb510aae2a5a01fc521007e05ea167cf0f16a10af673d8ac8856b0ef45ed42af819e10445ca429f86ce29ca14dc18b12990a361ec83e314310a2e3f5805710e909f67fd8b9884f70bd4088426d83ca2aba0edcc4103b509ae30e8edc84b712946b642598112023c420425784fa09ec7be422389d613c42d54219800a129c2548a10842f247449e420391aa))))) (q (q (q (ReplayFast.packedGroup 6 0x62c5129019052217e474489fa823300145b18b9d1672079c4bd820b041e13fc2ad8025023216241be8177135906be59c80050a5e3a940c08a73031628942fc8baf19b5062e4bd896d07be08ec1be8e2c82ef00145b18b9d1672079c4bd820b041e08ec7168bc902fa18141498291071e3a241628a2512c104665cf8b9d03ce1e743d087190e1230f45648c3b1732357c1c28a7281d311c477c8fbf17f5039e7488471020a0ff474a40dd87ee3a52064c435027d016e297847118b501062978fee807707740eb402580760a9c012403f97ba00b40108ffa803b0074050403b800a2d445ce8025030e00ec5cc803f16f217840208aaf03de25ec10881b5000a29cc068822f07aa1c9a020c03b17322e7401f8b790bc200145a88025030e010402d82cf0c1a2e5423a80c903f20a1c1a680c30ae62b22064cb9d16f2178427a851b16c642541f0817680b7010401d8b99173a00fc5bc85e1000a2d440128187167207b41148ac901ba059a020c03b17322e7401f8b790bc213d40028b51004a061c53981c3007201040fc82870b423a3c061837d0ae62b246c08607173e11d450b855700b60c7c6808b0080832e745bc85e1000a4254073403f804a06ec0128a73035e0104557803b173200145ce8025030e2ce40f88cd712f61c3411a8233041e1b3c00d836715922e540748b9f0baa106c045803e808300ec5cc8005173a009402080f3036200845ee8b3916c6079c4bd8235038e00745cf85d501b101065cc804103fe29cc7fd836720922e52020ca7317322d440c38b39019217542ef8b9f172a0db400e83e716c6010456440c981b2061c1208235014200745cf85570231011e5bc8005173a2d8c84a855b031500ee002831116f22e7401d8aaf03de00944bd81b7042100ee1888b79173a009402385d30bb2178c5cf8b95036e0c245c9852316f200145ce8025030e2ce40f687a512f61c1c1058725056a2b2411280c3019629cc01d82ae808f06dc5ce8b5116f206e45648005030e2ce40f6897b0416011c0e08a72808f13fc0f68005002e011c6068b9f01ae2e542fb80c8837300140c3831b167206e4539871b01962d8c11687270d923ebc0308b9e863700140f684ff044e1c9c39287090d921e3c74587a517e629cc5c98c4f06fa27fa188c1bd0049006e66b870b0db607c400b801b01aa2e52020c1e700810b2e60b8fae851330dc60d428780ee07e46ff417988122bda074c2cb1d2d035603480c501220df420840c98a460ad2031c0170da642aa021c005102d010661b8705215500fe0028836804b03245ce8b5116f201040218b990bc2018c1438025062200fc55780d502f203a456440d596f206445578b9d0bc22e5406a8c9f100e0a24564403f96f22e640c88041173a1784031828712e60b3c01f8b94862303245a8804100862e640318b79173a0a1c01281dd212a07bc0ba8dad155d0a1e5bc8191173a17840028b3903da253410882270e4e357c3648f0f1591018e5bc8191173a1784002896d14e6018c143894d008e2e7c1888aaf041a03442b88c9f15920d9c7fd8e97172a145c8138ced0ed90c460c8894d00722e742f084f50a3607e413b8b630d462e842ad8fff12ea3f04580428796f22e740ee909503de06fe5578dad1465018e5398b9d09ea2de42f08005167206fc0f68059802e0f745ca404381922d440208b79173a010c02c8a7300c6255c2f185d9172a0c745cf406380b229cc5ce8b79031a0104021894d0422018c5ca80f5061217a45c9803b86fa00ea031c18d0bc625cc01fcd5f07c200fc564405980822de40218b9d031a001402c804700c5062e0658d5880c711a45cf4059973a2de40c68043129a001459c820b21561c1438387950e4a3ebc5cf8523182a14245c98361172a0ad456480cb0449011e2ec840a8087010c2a9404196f22e742e980590cae01045cc860d0c0e146c27a81910efa14fc56487970f2a1c640238321218a0b3c5b19079155d011e3c48a7280832de45ce8005031a010c4a6804714e60c6c2fb8b95031608445578025070e00fc564804100c5062e5ca8b79173a357c564803f06fa0c42023c043031a174c2058b9f0bee2e5406b822f0e4e1c24855836116722e4c5ff82870dd5010e51e8a390312063c59c8a73004a19a433280630086011a02cc5d316f22e740c58b990c1a181c28d819100b20c841678aaf03de253410690c520562b22167c03d059d0c865bc8191173a001459c81ed129a082c8628ac90453301c787405996f2062c5cc81910c1a174c0df805908062ffc7fd40598ba6062c5cc860d16f206440df8a7300722e740028229155e034400a81ef045e016439342298c1a174c0158b79173206445ce84f50a360c845648dd1071a07740fc837d04510c860c8839d071506fe5398b9d09ea2de40028b3903da005c4a68c0d0422032c5648ec31ff5062e5bc8b9d000a062c0c681bf14e60c6c29185f7189a2e545c98383007e2b245ce8b79031a109c4a68d5f04210c6e5ce8b79031a25342e980050c122e7c8068ac901d2357c0128210837f06342e9840b173e17dc5ca80d7045e1c9c38490ab084e2ce20c6c1dd03de07b45578a3f1671062e5bc8189031e2ce4539850b03162f042a8418b86423a4a073cc070f1103260df8b9d155e03240c580e7031a0c6c59c80eb046e25345fc8b1d0682) (q (ReplayFast.packedGroup 6 0x120c24780a4803b16b42b4840c80372bcc5454003804a006c0cf80250006006c5fe801d003e14bc748805b1d7a37ec0c0806101ce00342e782fd1a123fd200fc0250006006c00e801f15920a7475c401f8036000c012801d064e2e74012800300362ff45bc8b9f0bb2001400e803303ba07e455780c704561c9c397801f01d22e3c13b829d04ea09945d0899315be2e2412a82f7120d00ce5fe8b79000a13b45fc8ac9172606fc27e85d903de031c8148c110455007e5ce8bfd16f22e7c2ec80050c0e401c0c68ae5159229cc065822b0e4e1c94364878f00660df42d08bff20f500765fe8b79000a00742978e9100b637ec030841701ce205a00ecbfd16f200145ce8b9f0bb226b45ce8bfd16f22e7c2ec80050c0e401c0c68ac912f607e455780c704561c9c39286c90f1e2b94539803306fa0ba200dc01d054e00740c38b39173a006c5bc81ed00060014012897b042200f4297801f18b601540648035008a2b2453980cb00c5007e0c38b9d16f207b427f80050ba60164306834f1592007c03b85cf0a5e011401080f5030a027462c80dc807b006c0028b9d16f22e7c2ec89ad173a006c5bc8b9f0bb200740c38b3903da00140128607035a29cc61590aa803b2ce45ce801b16f207b40018025003a2534108803d16f207b427f8041173e17644ab403d973a2de427f81ed00822e7c2ec80050079007e01f8a72803b00745ce8b3909fe2de40f68041173e155c2ec8195032e29cc5cc8a2b0a0214a419d82a5189a2e4c00f8d5d172a0e0c4ad401d96722e7427f8b7903da0104002897b003a0842020c0050a5e3a4402d8ac918a6174c5398195007f005c1ec401d973a2de40f684ff000a2e7c2ec801d12da00f63038609200e0c241dd8ac9172629cc06590b8803b2de40ca819702fd006e59c8003004a007401e852f003608c411f83af18b5006e5ce8003007a0db455781f1004a14bc0d28a73034e2e640c38005008225ec62d82330192006c564403d804a069c5cc8003173a2e7c2ab85d5007e00f411e8050807f00940d38b99173a2e7c2ea8557034a29cc0c38003000a010450a803f155e07c4737897b06fa08cc18c403f973e175400281f5007e1cd407080fb15922e541e383b3142501060028241046a00fc023897a803b00940018005003a3a94748804106da016c5398ac904762abc11c844d018a201200ed0bd0039014601f804783e22aba00ec00512a22e7c0128b9d147a28e400e85d30baa2e642948a2d0c1e0a5c04c401d804a2ce40018005173a00745128c5505e22abc0f8897b008e0c2c12640478476019200eca3d147214a43708a2d052e29cc14c805101b219a43018c4d0391000e5ce80250006174c00e804716f217845cc81a30315011e00e80030ba62e74012819d03162e642ef8b95217a0674501824c803b000c2e98b63173a009459c81e7003a2de410585e1173206ac002897b129a06545398501054a154a00ecb390006174c5ce8025008e061c0d381a5173229cc2ea85df173e2e5404f8231047a0074557801b15920ef47fb409f9672009402381a514e62d8c5ce81e7034e2e642ad800512f6083c11983c905b226aa04cc29900a1011e85e8b63173a2ce40f380030ba60014012897b041e011c5cf8ea5049a026407d8344808f079c2ea85d717322e541dd816b14e5000e0128003033e000c0c3809f173a2d8c2ad8005004a2ce40f384ff007a2de40008047173d000611387270e461c2438c8000808f06a40c38a73008e0a8c09f8ac880b3061c00281ad0bee0164539404f8e4e1c24746403d830e0694118823d047e29cc40683df06fa32ba001c09f16c600145ce802502ee04645bc9095009e08340018e9115923e94067871917321c8c113822b0336030c6fa8a72800704640128b9d16c6027c0bb8b79212a013c106803d0ab6001451b8b9f019e2e6427a8519034225cc60982270e4e1c8c39287910ef6000c3c78671178a04a4800846107a106865bc819b14e600941838424819f00940bb803d0315013e5fc894d1726068451f8a331732139c0cd8a73053a11fa01ec119212a2de40bb8b63000a2e7401281af041a013c7488ac91f4a1c6439182270456033c0658b9514e617dc01e41af96f22e742ad800517f22e4c27e81af1d222b247d2872d0e421c6455786cf0e461624115837d018602820d7cbf917262e743038a3f03431cb4557418b8a16336a0bbcb9d16c6009459c81e702322de4105894d032a065c53990671731046685e809f800a009404f8187023206740d181a116f24254539897b008e083456481771fda18345ca80d7061a20da0bbc60701b1046604f8b9d16c6156c00280251672079c4bd820f0416069c0d2823504662e645398a1507920b6204fcb63000a2e74012811902ee2de484a897b041a062c7488ac91f4a1c6439182270456032c0678a73172a0c7401ec03d013d062e08c8177000a42544bd820d16f22d8c5ce8025009e28540b380c3013208ac50787230e323e9456480e307c22e52027ca3d1472181c294850b07e2013c2a8417f97323abc5394177800a00940bb852f02fe40640c5417782322d8c06c8005173a05dc55781e912f608ec0b3418b85223a24162899882ef303c0ff860501f6091208ccb9d16c6156c00280251672079c4bd820f041604642978ea5035e06040bf8a7318b2) (ReplayFast.packedGroup 6 0xc2828037172a005c0c38b79000229cc0028b51007203745cf80d312f600f401f8b62807b00e40028003044a05b4393872309be138c38487191d1a3b6459c8207155d00de00b800106b6010a00bca73002e2e641d5801717322de45398ac9019600dc0c38001000a000c01e8b9f0bb63fec28c8a15045a143c1cd87270e461c2438c86dd0ef605dc5b1855f00de07342dc8d3d015900f601e8b7914e62b240658037030e001400180451d922f3470a83af07620682022c52f000615945bc80cb006e061c1da80a4807b005c5cc8b7914e62b240658037030e00140018b510ade15cc0b4851b0bb62e540b68b9f03ba033c6d540179592061c5bc800114e600140228b9f007a068c00b8b950bba26b200bc003009e15ac2828017073e07f42d640179672005c5bc80cb006e00145578a0700d2307c0c9872507621b5c7568090807b2de45648b9f0006141453980cb006e001451e8a3916a23a74064851d0e2a2e540b686df03ba012c2b58cb7007a16b2025c00316c6027c037839f02f501165bc8a731592032c01b818700020014001804516a2068c0258b95009e385408280599faa20d2027cb3916f2032c0028b630b36356411284e1009d012e0018b79000a012c5e68e1507622abc503819280972ce45bc8005076e166c1848225172637cc39340458a46000c2b2850516f229cc56480cb006e061c51e8a39008a00fc2798f5b189619fc25a8134808b148c001856516f200145b1804b03ba166c0228f5a809705b42718d58807f001400181dd03fa07ec0b68225155e2ce426f8fd70e4d000685e8000807b12d40194035819a03145ca8119155d0076001801d07363fea00fc0170006046455781e51b761c2c36d80d480030164539800500062de401e85d3007e00040ca819b16722e641bd85290be217f45578b9f172a007c01a8ac900c62d8c4f8855f1d622efa01ac37b0a22174c002803700d20ecc05786dd0e4608ac4f880350aa1000601f803d0ba62de402c8a73000a000c0258ac91d222e7c02d80c301a2035c5578b95073e0dec05085fd167207740fe8b9909f200045b1405b81323a44803860b01da200a025c03f007a174c5bc8a73000a000c065804b173e016c11687270e461c2436e807317323fec7ed80bb16720e1418b80e8817707ec5fc4073806e000c28285fd172a0ecc057836100d22e4c8048aae8097000c2f985f106aa2e5201fc03d0ba62de453980050006061c0b5813f173e00fc06180d101ae2abc5ca839f1d8602842fe8b9303ba07f41038b9909ee2d8c0008b38807f04fc5cf805902d6012c0c3803d0ba62de45398005000606145cc860b0a3200fc002855f125208b4557872300e6038c3bd8391017504fe0b5813f00b105ae0c3803d0ba62de402c8a73000a000c56480cb03562e640b5860b1ff60e6c11687270e12067c59c8325062e2aba0b5c1ab1732000c2f983aa807b2de402c8a7302d62e640cd82a7007a3a445cf85db10fd00f61538b7914e605ac5cc819b00b200140018ac9019600f45cf85db1ff6201c116850f0e4e1c2402d817706c60e6c0824177834a000a02dcb7900062d8c0bb892906f62aba01ecb79019600dc0cd80050a5e016c5b1806f03162de400280030a220dec5938aaf007a0ec40c6403f96c63f7c03181dd007e2ce209fc2a3027d06962b589e50b5a0af459c41a1955e07740c9c069031b197c60f40a596f200140018b6300de02bc36e8723044a27c4052859a8317166c59c8c45070905ae0b58058830b06ac02c417796f200145b1859b1d3105ae00181ab06510166539800316a201640b582430bea180411f85ff173e2e545cc819303162b2473d8b63030a05dc557418b819a200a0b5c0590ba62d44539800500062de40c7818b173205ac5cf860b1f5e102c3ca81dd0e4608b40688aaf16160d8c840416b96a229cc02c8b7903162e6428d818f0ba600e400280030be62e5406b8573159205ac0b6418b831e001400185f10bfa2e7c06e8b94830b064c001806b217e0b0c59c81dd07a505fe0018119155e01ac53980c50072000c3c487151ff61b7c1cd817b815e0ec42034059a17a01620bbc003040a0c8c6244119873e0e5a02cc2a716a229cc002800316f2063c08c8177173e147406e8b9500b22e642ed840b02f6143c7fd405996f2063c01c8005000614140bd816d0186034402c8aae82f7000c0ee875b007b00f4001417796a20a9c08c8a7316f2000c0738b990a3605ac1d5818f00720014001816d018603447508aae82db1c3c0bd416b83ba36042cd858b13e104665398b79031e00140018ac9019604645cc850501ce2e7c7d780dd0f2a2e5439182250a9e077449f839f007b27cc01e8a0682332de453980cb031e00140018f0f0f2a1c8c11282eb01d307741ae8a0681cf30a400140dd81ae0322069cb79000607746c08dab05e627c200ec01d0b5d033e1cd8ff88193177416540a5873e05b204fc00516c627c414440999d4e0cea031c1fb1fbd01862b28c4280b30e7c20840558ad607ec2888942808b144402284f280a30f5c50e83cf144501167a0827880830fb4146403f89f2005c60640338ad600cc61f403d83f615ac4a1403583f614142b585490a82333c0ba84f30c4600241bb8f1880671a0c09a4025950a2a9c20e8aac803f108c5348aa101a62dc200ec40d003a))) (q (ReplayFast.packedGroup 6 0x12e03382df05a2012c00e406b806a227a025c1dd006a297c73184670956095c8408337065601aa01fc01d009600fa034c03500d101c6170888680df36fc21f406b80d61b0421f90b30d0e16c40ef406b8be636fc0ef404b98ea09cc1318c9a8073297c451401f8cea007a01bc13d1579007e0948774803b0074154800511ba007400f8ed10de2012c07c8039000a00d469682a105c612ec189803712f601ac034808f1562085c0938f890dda2fc403c88b08097007400f803902c21bc201cc01d003e19cc002803505c612ec4bd87eb0ce6046c03480951a5a001401c88d5000a235c45f858118e2367454c40398ce602540028070803f01d40378005003a00d401c804b11b6217445888d111ae336400f404b800a11ac01a8d311a5e120c025840511b6217445888d111aa19bc093807908ba104c35b86fb017e16d45af83530786234a025c005006a217445887eb20c6234201cc005006a01cc01c814f0096235a01cc06f000a00d446d88b10fd6234446b8575117e0b5c050803880e700d410c8005003a3f8425d87eb11a2022c038c2ab11a21fac1f288d508ba0cfc032887500ae0dac46983f9148a371c53b406f85420072035cf471b662fdc54a406382c235ea01cc97b0b5e04746d4401d80c60b7c035803500c600e484d801d05a20b74484810f1146025419f812d112901ae01a801d137100e603182df003a00e4426801d0072213c3378035107e018c16882dd105a054c4074063816a007600e82df00cd007601a806300d601bc16882dd121a426c00e406f80ea01ae031806b2136228c83b88aa80d7043483b805a80d300144d34063807200d403182d105ba01a4428882f10222c844214069807201a425d881a80d341dc01c882080c7001401c8816808b19d46d18f4a8073019c0ad8067006a00e406182dd0142238c0458a8d008a019c01a803905a20b744718887021e057410f8f9c80c32b447fe8b16808b00e402280668073019c16f80631146019c061803505ba028401c890d0c3a018444b4039806a030c03382dd0142018c04588a300d200d4061806705ba02841688a8d02ba0cac01c8ab480d318744438061806a0234030406380ce0b7c01a88e7006a26dc03380630c7a00d416888e50c3a381c460406380ce00d442f803505ba057406180a10f9a221a030c583157e2af4785869e806b00d471d815f00cd00fe1398fa2806b12b401a846b1cbe019a01ac03500ce12b41fa833509b500d6033803f11da1fdc01a8e4310d2049c03083350cfa02dc5978ac10d761c0a030ce4310d20f6c48482d105ba232c44a82530dda2fc456c8daf0ca622e201ac035008b0b7c4844035921619bc25483db05a20b7444a80351582086c4814035919605746388869006a1bbc0558146807f1f94033815b00ce00fc72188a309460b7c16882dd008a1874030888701123d5442d844f11910116477886b119a221c1ed812b18e222ec376865315b100fe03388a309460b7c16882dd007e018c30e804510c223c4091888e808b128c031861d00d6391c443808900d202ac022825280d72b041ff8337110e02241ed80690156094c37686f71f86050c3e88dcc80d33d5442d4063921a2334477888710d600e409483db01120524681403f895a057456084d9089600fc19388a30c3a05740a8812500c614dc5898d83162d018e4838893011207aa01fc90d119a00fc4824061866a2b0202dc4bb1145016633d82b6809f0b74443404b91ba236c46888d301b6237446d88d111aa1f54469403f807e23ba00ec90b003a239a022c6ed0dee050c7d940438252377200bc26b002d00fe33d8070807b294457c819915c100de3d180368073233417c886a806b00d44344037926a24b201ac90b05f2232a00fc57d04b50076467889711f204e477a401789423cb200ac0570fed000e00b8003003a00041c9824c800729cc00a8b9506aa00d45cf8a73002e007400082470006081401b8aae802b29cc00b8ac9003e007400080050006005401c824f05de201200aca73002e000c08c8aaf002a2b2400f801d0002001401a8b9f0072093c40281dd03ee08041b78b6306fa30f436a8aea8073280c00b4037800614140fb820116c6336c1768b38806b039c00ec001000a007401a8fe5172900d601b8b99002e000c539801d0002001408c8aaf01160d945c9839b134d007e01a8002803b005c0008003003a39ec5b1801f033a2ce401c8042803f2d4400f8b9514e6007400b800106aa000c73d8b63000a06cc59c80590073001411980e104da25ea00fca73002e000c00e8e7b16c6061c0008005023203bc5578837106a01ac24e801f173200e45cf82c31ff60e6c08d403981de20dc1e680a7042615e42da83bd07ce092c41985a7077220e200fc005000220d424e8003042615e429a84c8803b005c539803916a2069c5cc83ab007a005c01c8b51034e2e640ce8b3909f22b24001801f16c607dc501801c807b005c01c8b51034e2e640ce8b3909f229cc564800300c200f45b1801f075500f60fb83ae803f005c0018119155e061c0008a73000a007c0f28f98807300dc5cc8a7307562b240bf8016806f06f400bc01716f200045398005006e2e640cd8950806f005c001850519b629cc5bc8b51031e00040028951002f000400b80c302cd005e00b8037172a0a7c5cc40178356) (q (ReplayFast.packedGroup 6 0xa7402540d7809a03342318fdd0efe2fc46d787810dde0df403e84190cea29fc63b806900b6185c00cc0190cea1e0464386ef0efe1cdc0948ec102120ae2026c031019a195c05d82a70099033e05d82a91249033615489a10552038414e803102220bd445c407d806201f426380bb018637f203ec7e500fa0aa4067807b11462edc3c1878d019a1db431d88a91c0622aa066c0cd11460a7406b88ac80fb033c15480dd053a228c5db87830f1a116c15388a900fa241c4c990171a9e1874482407d893a038c3208edb1c06221480b807c81c722f480b8871117614e485340e1817621a206ec0cd053a035c45140db8062149a06bc45b1bee226206ac163017d033e067889a81a702ec49340cf819a228c5db877f17e236bc06780d3060602da069c0cd11462edc3bf8bf11b5e0aa414e88bb1f2222e2067c89b019a34f445640cd8176215a065ca47042103262cd84cb140d031620a8d52817f00c4585401397fe004a00fca370702007a05dc0ab00cd02d633e8094816300c427481730b323b1a057c03105fe1a245be90230eda184c1348267039e11242188cbb085616644f140ab80620a9c05540ad860a056482e40ab898e0004585815900c9029e0c8886e80fb01f445d40a5915e232c76d8872803f12a400f405b8936016a028c3791f8901060208050814300c4683409f803a10f204cc01d0fb502560188398812300c4140408d803a32c2045c23b0305021616a892e810700745bc407580ea283203ec9091db6220a03ac9e71db6259a039c22110dd01c675c817d02423612035c031067501668378031800a00c416f889c808735dc69f4031915600c40214045825212a417b866f1a7e1f5c3778739190e34d453f80590f3e1a5c04286c6806b396c5bd4031800a00d4018889a806b0b4444e4031800a2274018804505ba00d44c0404580620aa416e849b053a25e444a4031806a22b40ee82b105ca0a7401881291a76126c42c82f71a7e1f5c3778739190e01640358d6c80630a741548e1f064e04a403788a9008a01f46b8815901621f5c0188c871dea227a037c2f71131011645480450fc901ae0f48a7e80d33afc68c4035800a2274154803480bb118c7ee877f00972fc40254045895239e47b340318c2a187401888a2806f129434d403585ba221c455803505a2017444d82d10086011403488a9053a09cc13888990c823e9c01b885680d30564434885b025219d401f8f9d10bd0116168889b00860cd44548ca51ece3e4402282e718390176168801d114a226c45486750952016c2bf88a680b72f447b3404f95da2c52025cdaf132901161218afb05ba0b44037826f1ded00de4518da1198232e201ac2dd05a2007401a803712fe224444a888b0fc6118c6f34037806a0b4400e8037119623f448487f708c2379a01bc035094e0b4400e803711fe1fe4466846307d210846f74037806e007459088c6806f3d9c7088780806b0b74168801d006a00dc4bf84a911222254446888b0fc61e6c7c8867518ee1dfc3c088a30c2a1bbc64384b114fe355c34b8083021615e41f78cbb085a3f3c2248343111e2b6421b830510a900de01a82d1003a00dc3f687f90fe61fdc3f4803f8cea04a42548f911ece31dc451877f0f02185425887370dde321c53f8d570d2e042c0f4842d056e0d0c7064037806a0b4400e803f006e232c47e8129093a01147b8403785ba0b44021849d066a00dc4668c71008b1bbc3c087a6806f12740448f67151a1e043778c7104a6216c1828155006e42ea021c01d114900fe70b88df11c6230467488e4806f170c8588df0806b0b7401a803712fe224c25482dd05a20074448889511161f8c25b83f30f36118c09486751f2231dc6c8877f0f021e0c451861b0c2e15e42bd86ef0ea212c453f8083010a14dc207833d06d210cc1ab8774806f0b4400e803711f6240c3fa88c90f3612745e9403785a2007401f80370ff100fe168801d008600fc47f40438952010c67287810dde321c5c34043803a0b4402188c6807f0dcc46640378fe61fdc01b87e8806b0b741688335006900de7c98f1a806b007401a85af014200dc4058983130a0fcc2088b10806f2d043e6883c806b25fc50f884114420dcc500401d80ce0aa403382df00ce00dc84d88a3003a390c01f803505a20b740278045110e012c44385af1206087c04a808f082601d419f83e30281011601f8067006e00d416882dd009e16bc84d88a3012a221c02d89050b06187402288c880b7057c1ca404f806a26e401f803511c2019c16e80372136228c01f8035137618742d7888d0a6e15fc5d88d83176500de00e8067006a12fc01b84af0cfa0b54170833503aa01c426c8b2f08860b1c6e4404b8b061604514403780ce056c03382dd009600d401f80a10b5e221c04780368097019c16e82d1114600d447188e511822234711805c807f012c027803f000a26bc02d8069006a0014025897b05c6086416b801d1292104c20c845f11b6234c10188bf09720dc433a801f0dda1da43e2841f0d320e2453f404b80ce0aa4045812700e6019c02588a308260b7c168806b011e129c00e894900eb232c47680751211022e01f807300ce012c451841305be0b4400e8e4300d6023c25389491272087c4a5894100eb19d42c183cf1c6501ce033804b11460b7c035801d011e2524455825f1141) (ReplayFast.packedGroup 6 0x4e006801300462d1a009c00700260aa414e81871c3e005c33d8027116e23ec47e82f70a7211946a14027817634f404e8868802f231c464849d0149004e00682e100260aa414e890b120e24043fd80171179004e1548187016e19f482d8e7f065a025403e8013004d005e32084630a721ef4268400d801a005c19c803d803a2c2a00bc2a9053a00f400b8007134624244ec88bb1a7e1f643c68d36807b0a7400b800d000e1f9444d8b2b003a0cec44c815d003a061c01e8856802f0a7400b403d85ea36bc5b686fb0dde1ce453f876f01a2031c0b88a6f19de2b1200bc8ab001a390c00e8007002e252405880bd086e0cbc54f81790fc9005e44d803d065e005c7218856807f09dc7e440178cea00740c3803f16da01044518073002d010600e8a35097e061c2338f1d1696063c54f8a6e807f0bd44c980a7010500f633a801d1cc6228c0c3801700e62bda00bc7f50fee14e400b400d87460032016c2f70221003614e80311df6001c016800d03ba02c42e98437133a274440e8991008a274a016c007003d0036003800d003e004c199402795f2016c4e7400d800e007c0098116800f0a7400382a710dd001e1548007007e003403d82370d060a9c169831504ee3d8c01384af02be391438f833b1a82136c2a985910886076c10480f50059009e01f800d054e001c13482770c4a08dc0138f6300f608dc169833b19f6386c0548041000100b601e805d149e066c5744007807e0b4c0038c7d096612bc351832f001a0a9c066802d04ca07ec042402d91460bf411b802d1d6628b40be810312c60e8403a402d846e2d62003c29d05520b4c01f802d0d4631f472e81fb19f612cc702800d00f6057c34186a9054e09741338bbd019a228c0af8237000e010675980ff01ca154c58d83590081001e0438a2d02fa001c70785c7015a0312016c08b001b00fc169800d065a08e47b1805304d218cc1628b5521090036154829d062a00fc34182a705a600342578f6318fa02541348277005a0cbc54f8f1f1ea62a8c587402da042361c80b8f630d060b4c70d82c9091a00b44878b8e805b0cec7e48ebd1d6628b475c8c271e3a0f2c2698bef175a2e040cd8a7a801b003401f8683054e02540664027865e2d647598f52801b003401f80238c6a024a006c2a9053a0c5401f8683054e31f404a8481001a11b478e400d807e003416986a3065e012c1328b58801b00fc34186af007e1a0c169800d02620b241328267053a0a9c03888a305b61a8c01380ab0027207411089cc801b0b4c01f86830d520aa414e82a702c6163400680a10026386c16281fb1f923af47598a2d1d723bc4206805d00822b9a009c4b304ce09942168f031f920874009400d91460b4c0b1803f0d061aa40068dbd19f6099c1328211019600b4567400d807e0b4c341800d0d520a7415385a300460b1415d8265015d008e01f85a302c61a0c06d82d3001a1aa414e82a703f602bc08a8963004602e403e881c815f228c0b180af1d6628b40be835100e902be0b18aee810f02bc0438b4902c9009e04380270b8d033603e895480a70b4c63e8f130d45012e04281fb16b100fe01f804b02ba0b4c17f8ab3067500fe14e88571156012c02982d3046e057c59d803e80a70a741548052818b29f453c841d149902be0438a610312299a029c053015e215a043ca6d16922cc2039c073114d014e0258e27054e0b4c19783390d123664795800d0892194432680530e9e10dc2c781730422021c72488a310de094427788ab1152187431340539c4e0cbc169804b054e0ce44378d9908921a24360865108a2115406d800d1e56031467a80650aa6014c128826502e204ca062c4d5090633ec72e826517b60f147928fc6817302e45da811e815f00fc45540ad832a066c59f404b914a02ec02580ad05520a7402580af13b2249c4848e13132902be0348856815b0a74490811313a5003600680091dfd012e025809380fa229203acacd00bb00f40cb819514a9016e29c89cc80970b4c180868900b62df406d826904ce0994025805d1b32112421580af2046073c34481311a3a031403a405d86721d8a025c2d3204607440ac80ad046e2e0c66a8cbd0b96112c09084e71976024c025405b98b20a9c02e805a814f0884409405b854e016a04ec86510ce3a1c429408b846e0b4c19d405b98f6229424e805a80eb01d41a3802d009501d604e80cb0a1e012a034c031003e0a7415382a9007e0c043448f2b1b3218ec45484631ece1e0c3c68661022e029c5a8405d847200c418086891e56366477c80db0676115422886510c9a329c0b1858f02e6084406f80f11939016e43788a911323b6c453404d921622f476d89068097082410881d10b5100fe4c688ac803f00640698019053a007c02e80190552242200fc9a300330134025801900d200c47b387810dde29fc25b877f0cea016c00f803e80d3012c067404d8176246c025c031024e0aa400c80bb093a131c25b889b0cea0a745858001146e058c07f80f1172a2abc025838706fe41aa025c8b3194a238a021c075141500fe05d891e8033131c05d80190186035200cc89b11560334231837d00fa106433a803f1fba329463b806900b61e0430b86ef003229fa01fc04b019a118c05d849d0fbe0a7442c8031008621b401f808b10a9012e44d80cd08c601347ee877f01ae)))) (q (q (ReplayFast.packedGroup 6 0x12c121846e80ff03c477e404d801e001c00e8cf3153611bc03f804d00d901fe6a08c33095e003c00e80330102036c067869d00fe1112087c00f000e00740af846f0672043c13b8a06821f057c007800708de0ce4012801d140e0436003801d0046228c6d982a700d209d402c80b98ad6144404a4023800e119c25582a700450096007801d00da0104288827718ba01b400388a31b6609d40124033895e001c00e84bf01ae1dac5ab8032813b02dc05c8c410139033e2b5808a8093001c71780cf19aa01248614109800e02d403040db800e1dac06d803881bf2824025405180a2001a053c0df20c9022e01d8006810b3d1c6d98dc7007101b64f9806c807329640454019890a1ca2007c067010a003c84483ff0032370c3a78039014e1fec3fc87f70fbe1164250861d0cde18f46a68d550a7a1f9c15187e081d7007453940d1818600141454085810a019c053c15d1581021606184ad07fe02141ba80d1000e1d3c52f844717be3bb405340d181860432053c0a71b81021600c808501a2030c05e83ff13860f6c56540d1818610ea042d0891152030c06883ff017a003c04280390c3a2b2c1ed88f102462182068cac1000e0582007c005001d021679f8856801f422445481090fca03ac44e8e4310ae252400c8f3f115625240848e43017a02241ff8a5f1146007430e8a81158e37143a784ad021211243b683ff158200740078085000e0e9402283790d7e03441988060810b165c1978436801f297c256801d001e0ea41d3848f0d7e0cc4042410d82c22b02084c4ad1ace019a06ac3f9000e057405b9069088e0352082ca7114d207b452e410395ee072c54540eb800e2272072c25101d5016e02d8af4818f130c147829519361ec407240038006031c5bc40ff854e01a206cc031212902ee01889f280270364009807d053a264c05d890705f63554709813b120a349c48140bb81b2004c05d892281f307740ec40f583ba3092078c1dd02ad014e0ee805280470774011402783ba009a003c007110d03260ee80c881df0774690403383ba00ca076c1dd088103a60ee89a880a3077402840e783ba088a072c593110d038e0ee862081c3077460040dd83ba250a005c1dd0015028e0ee80a281b7077426540d783ba320206ac1dd13d9034e0ee893e81a307746ff409b83ba026a067c1dd025d03360ee8c2e819707745fb40c783ba1e4a062c1dd056502e60ee8fea816f077439a40b583ba30fa058c1dd1c6902be0ee8f04815b07746b140ab83ba36fa054c1dd0b65029e0ee8dd0814b07745fc40a183ba05d204fc1dd049102760ee81d2813307742d7409583ba16c2045c211110d01b61048886807b07742d54013939a00f403689d51a5a052c6c38b35053a18544c9890710ce240c09382fb1e12004a036c079103e001c443899f00da24140a588a3094631c43768ecb120d01b600e806d10cd00f64e68907007a3794491403d82ba00f2043c42f0fd1021600388871e3227ca00ac0151101020e02c88a280d3001c141800704ee00c400486a3180201a41328277010901a6003827517f209dc5488031110e01a4004802b0d463c64451802506722b3a012caab15ae00940f08ad3083a2d72034c0070505016656b802503de2b745c8841d1735005e14e807900b22194034801700f20852034c07913a1005e4ec807913a601e400b806910d901e60af803c80eb15f45a6407396660fac5b94071800e37e2037c007140e221a030c00716c2221a02ec5c700ba078455f8a87156d01765b58ad5083a2d9a02dcb0d050a2bfa02bc0611145014e6be85ab0aca28c2026c601007d012e1058b23110d011e2738e66808b12147274043800e27cc443404183c60834443403f841e25744434035803a2cea016d07f1559009e52c8c511645008e5fc827e803f2e740238b388033416404f400d801a208a00bc0bb1201003600687fc8027353c6ea8d68801b0bec4094007854e00343b088a5002e001c05d82a9002600644b289771229006600b80bb0552004c003879b0efe2fc464b8873053a006448b8d3f1221006624e87b912bd004e0068017002601ec05d800700320a744658869093a34f40264019801a004c00b807b0176001c14e849d0032007c4c980231e9224ca011cd3d1179007e24e87af0099006624e80431cee18f43bf847317e224dc03c8992802f024c05a8013800e007c452400d854e0034009829d129d004e1538013001a005c00c801d005a221200cc0131c86005c00e800d04f6214a00bc007001a21ca009c00d0026005c153887c802f005c17089eb00f9004e00680070025005e0068007054e0a74154887f0fc221f44398871110202ec2318d4710a5004e1538883003221f2006c007001a0b84009803f001a004c00b804105520a740c380070046240c46588b904420bdc01a88692066183c54f8015004d00d600382a911960a746b788b880470a740038023132622bc33d806f0069008e0c380450cf60bdc01a8d6f10ce40cc3078a9f0a7a015c0114035844214e46a184591a820ce401a4045800e226a020c017001a004c154829d000e1fd43f487e70fee14e433d82f71a7e350c3ee845918de40cc03c87de802f00340098017115900fe11c859d01322d1c34089ee804f14ec53a832d14d5008e1938a74802f0aa414e8187016e18e4046832d007d) (q (ReplayFast.packedGroup 6 0x74010833900fd008e0108339065a0122010c007004a008c13a80211b6609dc00d801d0106008401640258042006c00e8025005a00e2012c01b000e00741968339006a0a9c01e803f006e112432884dd0bf62f6c1fd809e8043006c0198029004a00ac0218021004d010e0148025005600f600d8007003a0ce422b8c38804f370c01480250056006c003801d004d00860078007003a025c0108105054e154c00a80730a6e229a015c02b013900a6256801b003a00a401c804100461bac02883ac805312b400d8007003a0cb419c803509b23bcc05582a7089200fc35f80a504f900960128401095a006c003801d00520cb419c84571de630e41538065003a29cc1328afd010d00a6012801b0052001c200801d050e4252014c4e90036001c00e804b01f201dc0548ef8804b12b400d8007003a420c26d844308920ce4197876d0d7e124c022829b0a2e02bc025401b800e0074005800f095a014c04680e70036057c19c832f00860a7428785111ec2009484184490eda1afc24783a7013609840148090804b001c005839f140d006e005800f000e014c04684ad003a136477984db088611241cf803d0a22009436180ab0035009600384c3065a00940364053801612b40078007006614340218e6309b60e7c06284ad09b211241538ef31c76003c003801d19ce035c61680988087001c82d832f01ea39d201ec03d01ea1a1c35e40378eda001c05580ec806700cc021803700a6001c156809e80a7010c01b80331da500de235803700c2014c02182ab00ca199c150905f01c9018613b803680a700cc324846b000e1e140308b0500a5018663d8037003a09dc030404380f2019a01bc03308d63e8c02182ab00c612146db8c79006e10a426e403780c6121401b8d13065a3e8c255804308d600cc0468ebb0ace04045f68005114e228c468807511b5018e01b804308d62dd45f04037808611ac019808d1d7619240318fe91b6e121426a903d20760fec00288d3114e228c45f88d111b6104c094803680c700747d1804308d600cc0468ebb0ace0aac03184690095018e7d18033055611a42358033011a010c75d8567003a00e403190250872344a031cfa3003a11ac019808d00863aec2b3803900ee01e42b882ab0a46051429a8fe70b960fec6bd84d50122029c241810b078a0d4c00288a711a2228c1f180b280870aac0218fa3006611ac00e80631a2636dc63c8089182a30a423484e90072012c2e58077057e3a145da809080c7010c7d18033003a1a24343806308d6121426a8be10d0e1a24249848b00863e8c0468033003a130c35c832f011e01bc03d408f865e130c2b3850501c6300c06390ad0a490226019801d1b6e3054614846909d2037a03dc0df061e142c09b406f8986053406f85250a1628c2031d00b185211a406f40439f4600cc0de8043090a11dc5f04043985a344a019c03305420aa452b87e50c9210147f08f9f1af100ce0198e4301860aac068806501d500ce06182a908d600cc6db84851a6100ce2df85bd006617dc03140338c463e8a008c15f0001002e00883350066002c0218011066a01bc2b580070a2203fc04a406f80220ce4005806e80670ce4008c031011215ac0038011012a144400590bd020500460198031000e02242b590030a1e143405a80e11d9a002400888a3022a2b3a019c0890ad6022c01882a700f6017c04780330001023e044856b011600242ca809d0062002c08180068113001c01880890016023c30089f2811f023c00382a70a2203a4044800b0146090c08340a3800e1b8c2298a40811f001c018808e813b001c15380a0813303fc0364089800e00c400589f3000e00c404c800b01122d0a047c00b00350226034823d0dc62a32042c58b0b35002e70a8007001611bc121858b00b700c42cd400b8016001c2c580311755002e00380d301620264237803101460cb419c823d1c2a060414e800b058a39741348c7c8017001c005826100b50206237800680ff411c003407180d23062026c511005e0282024c4dd09b611247d440358d861b0422490b6805b001c03c846e803f007c0668d92804b02dc160809c801b01e40128071021e398c451804d054e003c003801d08de003419d808505ce01240168949006a01fc30e80c1015a2aaa03fc0bd08de200442482591f0e2a0a024c00d000e0134153801d095e31f403480c8805b001c23788a30ff218747dc802c801b043c7318081000e007419680490c02136c72e80e113fa17d477c800f054e01fc026802500e2228c14e800c81030074007810f1cc60a9c03f8049009a0cb401280711146020413a829d04ca33ec779800d801a2b6a040c10f001e001c237801d038901fe00380a506923d1c1a584e90102002401d4049821e013403f8e63054e003c003801d009202947a380cb010101fe00e8a9b0c021a8a024c32d001e001c237802500e2043c73188a3009a007414e80491092096455340498c3a2e34556882b011e3f2c3ff4025821e01340078007003a01e42378025065a012403f844b2142411a03fc10f00f20134007800708de00941968049003a054424384db0c02411a024c0d500910096007801d0676009417f810d021101c608780c3054e0194007800708de41cc0448a40809b043c731800f04ee195c003801d009a3c2c03f808100e20712040c007007e) (ReplayFast.packedGroup 4 0x13c1538071000e07cc014404f8002001c0278020807b0a9c003837b050e0364011c007054e027c006c00d000e0a9c01185110079013e19880ba8047001c1d180d9050e00a2007c007014a0cbc13a8045009210b4451400d800e003c006904508de008a025c08b008100f6074803c8037006c1808000806300047668092802303f40188010803300c400c40038062000a024c03100b1011e0188e1a808300c40204045806233ea021c031167100b601882cc804300c4162401d83da007200fc031212a001a000c0310086001c0009095019a0082000c043003e01140188007005a000407981b1004d0116018801f000e084c056816f047e000a00fc0310086007c00340438746001c05a8031000e02144f9403f80622eec003403d8062000201cc03116f100de01889f0806b02e40078c18802b00c45034013803602040078013006a0aa400a40358062003c32b85531d0100ce0188a72805b00c44ed402980620082013c05f01dd00860108b78804b03dc02740218042008e0188aae804307bc00ec0311739006e00382a700420cb419c8035004617ec00d80fb013d006e003802106720cb401a801b003a009c0128571208d009e00382a700420ce41968035004617ec04f4025804a001c153802300420ce4196803504860fec02380dd0036))) (q (q (ReplayFast.packedGroup 3 0x9940008045001e09d413b8f7d00ad003e0048011054e002c009800d002a0994000806b04ee003a00ac00d000e005403b803b09d200aa00bc017001100560048007002a009400f80158b1600361d1800c802701e4004400d807e00340034009817e0ce40048007002a02fc19c8009000e003470a8009000e0e8c02d400d8072007402140098552001c153803d0012009c0098032801300f400382a7014a424c451800d00d2002401180a500820134062805c801300f400382a7014a424c0068069006a027c4518007014a0024024802f13fa0284274804a801301a400385151e160284004804a807b003405f803d04ca) (ReplayFast.packedGroup 2 0x3400a8265000e029402a8019074d004600a80070052003c00d8013001a00540188009000e08f40528017075a12c403e400f801e004c000800d002a09940238021008a00c4003801d183200441d6401d80260004007800d002a099402380450012001c20183a700230a9c052400f801a001c15380a50026)) (q (ReplayFast.packedGroup 1 0x3c19680288003004c00682650002000c247849100a200b2001c013001a00540188007002214440048c19006e000a004c00908060a9c00880130002) (ReplayFast.packedGroup 0 0x5113a000400a80070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22622 : (runProg 6 (evenMask 217) (s22622,get4 s22622 0) p22622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h30 h36 h64 h76 h78 h87 h90 h92 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4065 u12 12) u23 23) u76 76) u87 87)
  have u81 := (R (R (R (R Z4066 u12 12) u23 23) u76 76) u87 87)
  have u33 := (R (R (R (R Z4067 u12 12) u23 23) u76 76) u87 87)
  have u97 := (R (R (R (R Z4068 u12 12) u23 23) u76 76) u87 87)
  have u14 := (R (R (R (R (R Z4907 u12 12) u23 23) u76 76) u78 78) u87 87)
  have good : Claims4 f s22622 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1134,Z5730,Z1134,Z1134⟩,Z2090,Z2882⟩,⟨⟨(R u65 Z239 65),(R (R Z4949 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1358 90),(R Z6892 u30 30),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u109 Z2314 109),(R u109 Z3139 109)⟩,⟨⟨Z399,(R (R Z5050 u12 12) u76 76),Z399,Z399⟩,⟨Z1602,(R (R Z7362 u16 16) u30 30),Z1602,Z1602⟩,(R u49 Z2531 49),Z3465⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5430 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1953,(R (R Z7677 u64 64) u128 128),Z1953,Z1953⟩,Z2750,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4824 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1220,Z5833,Z1220,Z1220⟩,Z2177,Z2973⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z4972 u12 12) u23 23) u76 76) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z6973 u30 30),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,(R u45 Z2335 45),(R Z3205 u128 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5230 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7411,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2591 49),Z3525⟩,⟨⟨Z1018,(R (R Z5539 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1986,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1986,Z1986⟩,Z2777,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1246,(R Z6715 u16 16),Z1246,Z1246⟩,(R u43 Z2225 43),(R u43 Z3009 43)⟩,⟨⟨(R Z352 u87 87),(R (R Z5004 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1506,(R Z7056 u16 16),Z1506,Z1506⟩,(R u109 (R u107 Z2419 107) 109),(R Z3261 u128 128)⟩,⟨⟨Z724,Z5295,Z724,Z724⟩,⟨(R Z1756 u33 33),(R (R Z7488 u64 64) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2659,Z3616⟩,⟨⟨(R u92 Z1035 92),(R (R Z5568 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z2041,Z2819,Z3866⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4930 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1306 u81 81),(R (R Z6792 u64 64) u128 128),(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u43 (R u36 Z2247 36) 43),(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z382,(R (R Z5032 u12 12) u76 76),Z382,Z382⟩,⟨Z1560,(R Z7295 u16 16),Z1560,Z1560⟩,(R u49 Z2491 49),Z3390⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5363,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u36 Z1850 36),(R Z7603 u30 30),(R u36 Z1850 36),(R u36 Z1850 36)⟩,(R u49 Z2699 49),Z3682⟩,⟨⟨Z1098,Z5657,Z1098,Z1098⟩,(R u36 Z2060 36),Z2853,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4799 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z5747,Z1142,Z1142⟩,(R Z2097 u100 100),(R Z2890 u128 128)⟩,⟨⟨(R u14 Z261 14),(R (R Z4954 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1377,(R Z6920 u16 16),Z1377,Z1377⟩,(R u109 Z2320 109),(R u109 Z3147 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5054 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1611,(R (R Z7368 u16 16) u30 30),Z1611,Z1611⟩,(R u113 Z2551 113),Z3491⟩,⟨⟨Z990,(R (R Z5522 u23 23) u87 87),Z990,Z990⟩,⟨Z1962,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1962,Z1962⟩,Z2757,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1224 u23 23),Z5869,(R Z1224 u23 23),(R Z1224 u23 23)⟩,Z2204,Z2984⟩,⟨⟨Z302,(R (R (R (R Z4976 u12 12) u23 23) u76 76) u87 87),Z302,Z302⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z7003 u30 30),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,(R u45 (R u14 Z2339 14) 45),Z3209⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5234 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1653,(R Z7425 u30 30),Z1653,Z1653⟩,(R u113 Z2605 113),Z3550⟩,⟨⟨(R u92 Z1023 92),(R (R Z5545 u23 23) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1992,(R (R Z7822 u64 64) u128 128),Z1992,Z1992⟩,Z2781,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4892,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1250 u87 87),(R Z6732 u16 16),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u107 Z2229 107),(R u107 Z3031 107)⟩,⟨⟨Z357,(R (R Z5008 u12 12) u76 76),Z357,Z357⟩,⟨Z1515,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1515,Z1515⟩,(R Z2456 u64 64),Z3322⟩,⟨⟨(R Z749 u16 16),Z5307,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1778 u97 97) u100 100),(R (R Z7511 u64 64) u128 128),(R (R Z1778 u97 97) u100 100),(R (R Z1778 u97 97) u100 100)⟩,Z2672,Z3620⟩,⟨⟨(R (R Z1064 u17 17) u23 23),(R (R Z5575 u23 23) u87 87),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,Z2047,(R Z2835 u87 87),Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4934 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z6820 u30 30),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u107 Z2271 107),(R u92 Z3098 92)⟩,⟨⟨Z386,(R (R Z5037 u12 12) u76 76),Z386,Z386⟩,⟨Z1573,(R Z7302 u16 16),Z1573,Z1573⟩,(R u113 Z2507 113),Z3415⟩,⟨⟨(R Z906 u17 17),Z5374,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u36 Z1858 36),(R (R Z7626 u64 64) u128 128),(R u36 Z1858 36),(R u36 Z1858 36)⟩,(R u113 Z2713 113),Z3707⟩,⟨⟨Z1105,Z5687,Z1105,Z1105⟩,Z2064,Z2863,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4812,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,Z5766,Z1147,Z1147⟩,(R Z2101 u100 100),(R u49 Z2911 49)⟩,⟨⟨Z270,(R (R Z4961 u12 12) u76 76),Z270,Z270⟩,⟨(R u92 Z1388 92),Z6934,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2326 109),(R Z3179 u64 64)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5196,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1620 u87 87),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2555 113),Z3500⟩,⟨⟨Z996,(R (R Z5527 u23 23) u87 87),Z996,Z996⟩,⟨Z1967,(R Z7778 u30 30),Z1967,Z1967⟩,Z2769,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1238,(R (R Z6490 u64 64) u128 128),Z1238,Z1238⟩,(R u43 Z2214 43),(R u90 Z2988 90)⟩,⟨⟨Z328,(R (R Z4992 u12 12) u76 76),Z328,Z328⟩,⟨Z1466,Z7009,Z1466,Z1466⟩,(R u109 Z2360 109),(R Z3234 u64 64)⟩,⟨⟨(R u109 Z660 109),Z5253,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1659,(R (R Z7433 u64 64) u128 128),Z1659,Z1659⟩,(R u113 Z2616 113),Z3560⟩,⟨⟨Z1027,(R (R Z5549 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1996,(R (R Z7845 u64 64) u128 128),Z1996,Z1996⟩,Z2785,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4903,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z6767 u16 16),Z1254,Z1254⟩,(R u107 Z2238 107),(R u107 Z3042 107)⟩,⟨⟨Z365,(R (R Z5013 u12 12) u76 76),Z365,Z365⟩,⟨(R u90 Z1546 90),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R (R Z2460 u16 16) u64 64),Z3353⟩,⟨⟨Z773,(R (R Z5330 u23 23) u87 87),Z773,Z773⟩,⟨(R Z1782 u97 97),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R Z2678 u100 100),Z3654⟩,⟨⟨Z1077,(R (R Z5579 u23 23) u87 87),Z1077,Z1077⟩,Z2051,(R Z2839 u87 87),Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4940 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z6852 u30 30),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u45 Z2300 45),(R u45 Z3111 45)⟩,⟨⟨Z390,(R (R Z5041 u12 12) u76 76),Z390,Z390⟩,⟨Z1579,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1579,Z1579⟩,(R u113 Z2515 113),Z3454⟩,⟨⟨(R u90 Z926 90),Z5393,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 Z1892 45),(R Z7654 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3713⟩,⟨⟨Z1114,Z5693,Z1114,Z1114⟩,(R u36 Z2068 36),Z2867,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4818 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1216,Z5818,Z1216,Z1216⟩,Z2155,Z2949⟩,⟨⟨Z289,(R (R (R (R Z4967 u12 12) u23 23) u76 76) u87 87),Z289,Z289⟩,⟨(R u92 Z1395 92),Z6959,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 Z2331 45),(R Z3183 u30 30)⟩,⟨⟨(R u43 Z525 43),(R (R Z5223 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1625,Z7399,Z1625,Z1625⟩,(R u49 Z2576 49),Z3517⟩,⟨⟨Z1005,(R (R Z5532 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1976,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1976,Z1976⟩,Z2773,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1242,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1242,Z1242⟩,(R u43 Z2221 43),Z2993⟩,⟨⟨(R Z347 u87 87),(R (R Z4999 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1491 u30 30),Z7023,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3252⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5265,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u92 Z1668 92),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u92 Z1668 92),(R u92 Z1668 92)⟩,Z2646,Z3591⟩,⟨⟨Z1031,(R (R Z5563 u23 23) u87 87),Z1031,Z1031⟩,Z2020,(R Z2809 u23 23),Z3860⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4925 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 Z1284 90),Z6779,(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2242,(R Z3073 u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R Z5018 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1552 90),(R (R Z7237 u64 64) u128 128),(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R Z2484 u128 128),Z3375⟩,⟨⟨Z811,(R (R Z5338 u23 23) u87 87),Z811,Z811⟩,⟨(R u107 Z1827 107),Z7574,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2687 49),Z3675⟩,⟨⟨(R Z1093 u81 81),(R (R Z5586 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u36 Z2055 36),Z2844,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4945 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z6868 u64 64) u128 128),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u45 Z2310 45),(R u45 Z3119 45)⟩,⟨⟨Z394,(R (R Z5046 u12 12) u76 76),Z394,Z394⟩,⟨Z1588,(R Z7338 u16 16),Z1588,Z1588⟩,(R u49 Z2526 49),Z3460⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5419 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u109 Z1925 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734,Z3735⟩,⟨⟨Z1127,Z5701,Z1127,Z1127⟩,Z2083,Z2873,(R (R Z4749 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4785 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1136,Z5734,Z1136,Z1136⟩,Z2091,Z2885⟩,⟨⟨Z247,(R (R Z4950 u12 12) u76 76),Z247,Z247⟩,⟨Z1360,Z6894,Z1360,Z1360⟩,(R u109 Z2315 109),(R u109 Z3141 109)⟩,⟨⟨Z400,(R (R Z5051 u12 12) u76 76),Z400,Z400⟩,⟨Z1605,(R (R Z7363 u16 16) u30 30),Z1605,Z1605⟩,(R u49 Z2532 49),Z3467⟩,⟨⟨(R Z986 u81 81),Z5483,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1955,(R (R Z7681 u64 64) u128 128),Z1955,Z1955⟩,Z2754,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4825 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1221,Z5843,Z1221,Z1221⟩,Z2178,(R u90 Z2976 90)⟩,⟨⟨(R Z298 u78 78),(R (R (R (R Z4973 u12 12) u23 23) u76 76) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1444 92),Z6978,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u45 (R u14 Z2336 14) 45),(R Z3206 u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5231 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7414 u30 30),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2602 113),Z3545⟩,⟨⟨Z1019,(R (R Z5540 u23 23) u87 87),Z1019,Z1019⟩,⟨Z1988,(R (R Z7811 u64 64) u128 128),Z1988,Z1988⟩,Z2778,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1247,(R Z6722 u30 30),Z1247,Z1247⟩,(R u107 Z2226 107),(R u43 Z3015 43)⟩,⟨⟨Z353,(R (R Z5005 u12 12) u76 76),Z353,Z353⟩,⟨Z1507,(R (R Z7059 u16 16) u30 30),Z1507,Z1507⟩,(R u109 (R u107 Z2420 107) 109),(R Z3262 u128 128)⟩,⟨⟨(R Z746 u16 16),Z5298,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R Z7492 u30 30),Z1774,Z1774⟩,Z2661,Z3617⟩,⟨⟨Z1038,(R (R Z5570 u23 23) u87 87),Z1038,Z1038⟩,Z2043,Z2821,Z3868⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4931 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z6794,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,(R u43 Z2248 43),(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z383,(R (R Z5033 u12 12) u76 76),Z383,Z383⟩,⟨(R u90 Z1563 90),(R (R Z7298 u16 16) u30 30),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u49 Z2495 49),Z3392⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5365,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u36 Z1851 36),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u36 Z1851 36),(R u36 Z1851 36)⟩,(R u49 Z2700 49),Z3683⟩,⟨⟨Z1099,Z5659,Z1099,Z1099⟩,(R u36 Z2061 36),Z2856,(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z5749,Z1143,Z1143⟩,(R Z2098 u100 100),(R Z2891 u128 128)⟩,⟨⟨(R u14 Z262 14),(R (R Z4955 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1383 u28 28),(R (R Z6923 u16 16) u30 30),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2323 109),(R u109 Z3150 109)⟩,⟨⟨Z459,(R (R Z5055 u12 12) u76 76),Z459,Z459⟩,⟨Z1614,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1614,Z1614⟩,(R u113 Z2552 113),Z3495⟩,⟨⟨Z992,(R (R Z5524 u23 23) u87 87),Z992,Z992⟩,⟨Z1964,(R Z7769 u30 30),Z1964,Z1964⟩,Z2762,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4851,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1225 u23 23),Z6204,(R Z1225 u23 23),(R Z1225 u23 23)⟩,Z2205,(R u90 Z2985 90)⟩,⟨⟨Z309,(R (R (R (R Z4977 u12 12) u23 23) u76 76) u87 87),Z309,Z309⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z7005 u30 30),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,(R u109 Z2356 109),(R Z3210 u128 128)⟩,⟨⟨(R u45 Z634 45),Z5247,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1654,Z7428,Z1654,Z1654⟩,(R u113 Z2612 113),Z3551⟩,⟨⟨(R u92 Z1024 92),(R (R Z5546 u23 23) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1993,(R (R Z7829 u64 64) u128 128),Z1993,Z1993⟩,Z2782,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4899,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1251 u87 87),(R Z6739 u30 30),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u107 Z2230 107),(R u107 Z3033 107)⟩,⟨⟨Z359,(R (R Z5009 u12 12) u76 76),Z359,Z359⟩,⟨Z1516,(R (R Z7162 u64 64) u128 128),Z1516,Z1516⟩,(R Z2457 u16 16),Z3325⟩,⟨⟨Z750,Z5310,Z750,Z750⟩,⟨(R (R Z1779 u97 97) u100 100),(R Z7531 u30 30),(R (R Z1779 u97 97) u100 100),(R (R Z1779 u97 97) u100 100)⟩,(R Z2675 u100 100),Z3641⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R Z5576 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2048,(R Z2836 u87 87),Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4935 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1339 90),Z6824,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u107 Z2274 107),(R Z3099 u128 128)⟩,⟨⟨Z387,(R (R Z5038 u12 12) u76 76),Z387,Z387⟩,⟨Z1575,(R Z7305 u16 16),Z1575,Z1575⟩,(R u113 Z2508 113),Z3418⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z5377,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u36 Z1859 36),(R (R Z7632 u64 64) u128 128),(R u36 Z1859 36),(R u36 Z1859 36)⟩,(R u113 Z2714 113),Z3708⟩,⟨⟨Z1107,Z5688,Z1107,Z1107⟩,Z2065,(R Z2864 u64 64),(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4814 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1201,Z5770,Z1201,Z1201⟩,(R u45 (R u43 Z2103 43) 45),Z2942⟩,⟨⟨Z276,(R (R Z4962 u12 12) u76 76),Z276,Z276⟩,⟨(R u92 Z1391 92),(R Z6937 u30 30),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2327 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u90 Z505 90),Z5204,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1621,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1621,Z1621⟩,(R u113 Z2556 113),Z3501⟩,⟨⟨Z999,(R (R Z5528 u23 23) u87 87),Z999,Z999⟩,⟨Z1968,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1968,Z1968⟩,Z2770,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1239,Z6504,Z1239,Z1239⟩,(R u43 Z2216 43),(R u90 Z2990 90)⟩,⟨⟨Z331,(R (R Z4994 u12 12) u76 76),Z331,Z331⟩,⟨Z1477,Z7012,Z1477,Z1477⟩,(R u109 Z2361 109),(R Z3235 u64 64)⟩,⟨⟨(R u109 Z663 109),Z5257,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1662 92),(R Z7456 u30 30),(R u92 Z1662 92),(R u92 Z1662 92)⟩,(R u113 Z2617 113),Z3575⟩,⟨⟨Z1028,(R (R Z5550 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2006,(R (R Z7851 u64 64) u128 128),Z2006,Z2006⟩,Z2786,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4921 u12 12) u76 76),Z139,Z139⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z6770 u16 16) u30 30),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u107 Z2239 107),(R u107 Z3044 107)⟩,⟨⟨Z366,(R (R Z5014 u12 12) u76 76),Z366,Z366⟩,⟨Z1547,(R Z7218 u30 30),Z1547,Z1547⟩,Z2479,Z3357⟩,⟨⟨Z774,(R (R Z5333 u23 23) u87 87),Z774,Z774⟩,⟨Z1784,Z7552,Z1784,Z1784⟩,(R Z2679 u100 100),Z3665⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R Z5580 u23 23) u87 87),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,Z2052,Z2840,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4941 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,(R u45 Z2301 45),(R u45 Z3113 45)⟩,⟨⟨Z391,(R (R Z5042 u12 12) u76 76),Z391,Z391⟩,⟨Z1582,(R (R Z7323 u16 16) u30 30),Z1582,Z1582⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3455⟩,⟨⟨(R u90 Z927 90),Z5408,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1913 u33 33),(R Z7655 u30 30),(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2725 113),Z3716⟩,⟨⟨Z1122,Z5695,Z1122,Z1122⟩,Z2069,Z2869,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4820 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1217,Z5819,Z1217,Z1217⟩,Z2171,Z2957⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z4968 u12 12) u23 23) u76 76) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1412,(R Z6962 u30 30),Z1412,Z1412⟩,(R u45 Z2332 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5224 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z7405,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u49 Z2579 49),Z3519⟩,⟨⟨Z1008,(R (R Z5536 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1981,(R Z7792 u30 30),Z1981,Z1981⟩,Z2774,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1243,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1243,Z1243⟩,(R u43 Z2222 43),Z2999⟩,⟨⟨(R Z349 u87 87),(R (R Z5000 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1500,(R (R Z7026 u64 64) u128 128),Z1500,Z1500⟩,(R u45 (R u43 Z2394 43) 45),Z3255⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z5267,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1675 u128 128),Z7464,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u36 Z2647 36),Z3613⟩,⟨⟨(R u92 Z1032 92),(R (R Z5564 u23 23) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z2021,(R Z2810 u23 23),Z3861⟩⟩,⟨⟨⟨Z173,(R (R Z4926 u12 12) u76 76),Z173,Z173⟩,⟨(R u90 Z1286 90),Z6781,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2243 43),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z5019 u12 12) u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1554,(R Z7257 u30 30),Z1554,Z1554⟩,(R Z2485 u128 128),Z3378⟩,⟨⟨Z812,(R (R Z5339 u23 23) u87 87),Z812,Z812⟩,⟨(R (R Z1833 u97 97) u100 100),(R (R Z7577 u64 64) u128 128),(R (R Z1833 u97 97) u100 100),(R (R Z1833 u97 97) u100 100)⟩,(R u49 Z2688 49),Z3677⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z5653,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,(R u36 Z2056 36),Z2847,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4946 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1350 90),(R (R Z6873 u64 64) u128 128),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u45 Z2311 45),(R u45 Z3121 45)⟩,⟨⟨Z395,(R (R Z5047 u12 12) u76 76),Z395,Z395⟩,⟨Z1591,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1591,Z1591⟩,(R u49 Z2527 49),Z3462⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5421 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1939 u97 97),(R (R Z7666 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2736,Z3739⟩,⟨⟨Z1128,Z5713,Z1128,Z1128⟩,Z2084,Z2876,(R (R Z4750 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4789,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1137,Z5739,Z1137,Z1137⟩,Z2095,(R Z2887 u128 128)⟩,⟨⟨(R u14 Z249 14),(R (R Z4951 u12 12) u76 76),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1371,(R Z6908 u30 30),Z1371,Z1371⟩,(R u109 Z2316 109),(R u109 Z3143 109)⟩,⟨⟨Z402,(R (R Z5052 u12 12) u76 76),Z402,Z402⟩,⟨Z1608,(R (R Z7364 u16 16) u30 30),Z1608,Z1608⟩,(R u113 Z2549 113),Z3488⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5484,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1956,(R (R Z7684 u64 64) u128 128),Z1956,Z1956⟩,Z2755,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4838,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1222 u23 23),Z5844,(R Z1222 u23 23),(R Z1222 u23 23)⟩,Z2202,(R u90 Z2979 90)⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z4974 u12 12) u23 23) u76 76) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1446 92),(R (R Z6981 u64 64) u128 128),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u45 Z2337 45),(R Z3207 u128 128)⟩,⟨⟨Z618,(R (R Z5232 u23 23) u87 87),Z618,Z618⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z7415,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2603 113),Z3546⟩,⟨⟨Z1021,(R (R Z5541 u23 23) u87 87),Z1021,Z1021⟩,⟨Z1990,(R (R Z7816 u64 64) u128 128),Z1990,Z1990⟩,Z2779,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1248 u87 87),Z6725,(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u107 Z2227 107),(R u43 Z3018 43)⟩,⟨⟨Z354,(R (R Z5006 u12 12) u76 76),Z354,Z354⟩,⟨Z1513,(R Z7137 u30 30),Z1513,Z1513⟩,(R u109 (R u107 Z2421 107) 109),Z3263⟩,⟨⟨(R Z747 u16 16),Z5305,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,Z7506,Z1775,Z1775⟩,Z2665,Z3618⟩,⟨⟨Z1042,(R (R Z5571 u23 23) u87 87),Z1042,Z1042⟩,Z2044,Z2827,Z3873⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4932 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6801,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u43 (R u36 Z2250 36) 43),(R u92 Z3087 92)⟩,⟨⟨Z384,(R (R Z5034 u12 12) u76 76),Z384,Z384⟩,⟨(R Z1569 u78 78),(R Z7300 u16 16),(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3393⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5370,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u36 Z1853 36),Z7608,(R u36 Z1853 36),(R u36 Z1853 36)⟩,(R u113 Z2708 113),Z3684⟩,⟨⟨Z1101,Z5660,Z1101,Z1101⟩,(R u36 Z2062 36),Z2859,(R (R (R (R Z4737 u12 12) u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,Z5751,Z1145,Z1145⟩,Z2099,(R Z2892 u128 128)⟩,⟨⟨Z263,(R (R Z4958 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1385 u28 28),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2324 109),(R u109 Z3151 109)⟩,⟨⟨(R u14 Z466 14),(R (R Z5056 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1617,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1617,Z1617⟩,(R u113 Z2553 113),Z3496⟩,⟨⟨Z993,(R (R Z5525 u23 23) u87 87),Z993,Z993⟩,⟨Z1965,(R Z7774 u30 30),Z1965,Z1965⟩,Z2763,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4856,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1226 u23 23),Z6320,(R Z1226 u23 23),(R Z1226 u23 23)⟩,Z2206,Z2986⟩,⟨⟨(R Z321 u23 23),(R (R (R (R Z4978 u12 12) u23 23) u76 76) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 Z1457 92),(R Z7007 u30 30),(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 Z2357 109),Z3211⟩,⟨⟨(R u109 Z657 109),Z5248,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1656 92),Z7429,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u113 Z2613 113),Z3553⟩,⟨⟨Z1025,(R (R Z5547 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1994,(R (R Z7836 u64 64) u128 128),Z1994,Z1994⟩,Z2783,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4901,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1252 u87 87),(R (R Z6763 u64 64) u128 128),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u107 Z2233 107),(R u107 Z3037 107)⟩,⟨⟨Z360,(R (R Z5010 u12 12) u76 76),Z360,Z360⟩,⟨Z1517,(R Z7173 u16 16),Z1517,Z1517⟩,(R (R Z2458 u16 16) u64 64),Z3326⟩,⟨⟨Z756,(R (R Z5313 u23 23) u87 87),Z756,Z756⟩,⟨(R (R Z1780 u97 97) u100 100),(R Z7534 u30 30),(R (R Z1780 u97 97) u100 100),(R (R Z1780 u97 97) u100 100)⟩,Z2676,Z3652⟩,⟨⟨(R (R Z1068 u17 17) u23 23),(R (R Z5577 u23 23) u87 87),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,Z2049,(R Z2837 u87 87),Z3877⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4936 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1340 90),(R (R Z6828 u64 64) u128 128),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R (R Z2294 u76 76) u100 100),Z3105⟩,⟨⟨Z388,(R (R Z5039 u12 12) u76 76),Z388,Z388⟩,⟨Z1576,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1576,Z1576⟩,(R u113 Z2511 113),Z3451⟩,⟨⟨(R u90 Z920 90),Z5378,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u36 Z1862 36),(R Z7652 u30 30),(R u36 Z1862 36),(R u36 Z1862 36)⟩,(R u113 Z2718 113),Z3710⟩,⟨⟨Z1108,Z5690,Z1108,Z1108⟩,(R u36 Z2066 36),(R Z2865 u64 64),(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4815 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1212,Z5779,Z1212,Z1212⟩,(R u109 (R u107 Z2129 107) 109),Z2946⟩,⟨⟨Z285,(R (R Z4963 u12 12) u76 76),Z285,Z285⟩,⟨(R u92 Z1392 92),Z6938,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u109 Z2328 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5205,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1622 u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2557 113),Z3505⟩,⟨⟨Z1001,(R (R Z5530 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1969,(R (R (R Z7786 u30 30) u64 64) u128 128),Z1969,Z1969⟩,Z2771,Z3774⟩⟩,⟨⟨⟨Z88,Z4863,Z88,Z88⟩,⟨Z1240,(R Z6570 u30 30),Z1240,Z1240⟩,(R u43 Z2217 43),(R u90 Z2991 90)⟩,⟨⟨Z335,(R (R Z4996 u12 12) u76 76),Z335,Z335⟩,⟨(R Z1489 u30 30),(R (R Z7015 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2363 109),(R Z3236 u64 64)⟩,⟨⟨(R u109 Z664 109),Z5258,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1663 92),(R Z7457 u30 30),(R u92 Z1663 92),(R u92 Z1663 92)⟩,Z2628,Z3578⟩,⟨⟨(R u92 Z1029 92),(R (R Z5559 u23 23) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z2017,Z2787,Z3858⟩⟩,⟨⟨⟨Z141,(R (R Z4922 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1279 u17 17) u26 26),(R Z6774 u16 16),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u107 Z2240 107),(R u107 Z3045 107)⟩,⟨⟨Z369,(R (R Z5015 u12 12) u76 76),Z369,Z369⟩,⟨Z1549,(R (R Z7226 u64 64) u128 128),Z1549,Z1549⟩,(R Z2482 u128 128),Z3372⟩,⟨⟨Z775,(R (R Z5335 u23 23) u87 87),Z775,Z775⟩,⟨(R u43 (R u36 Z1789 36) 43),(R (R Z7560 u64 64) u128 128),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,(R Z2680 u100 100),Z3671⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R (R Z5582 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,Z2053,Z2841,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4942 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z6858,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u45 Z2306 45),(R u45 Z3115 45)⟩,⟨⟨Z392,(R (R Z5043 u12 12) u76 76),Z392,Z392⟩,⟨Z1584,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1584,Z1584⟩,(R u49 Z2523 49),Z3456⟩,⟨⟨(R Z932 u81 81),Z5413,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1918 109),(R Z7656 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3719⟩,⟨⟨Z1124,Z5697,Z1124,Z1124⟩,Z2077,Z2870,(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4821 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1218,Z5828,Z1218,Z1218⟩,Z2175,Z2958⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z4969 u12 12) u23 23) u76 76) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z6963,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,(R u45 (R u14 Z2333 14) 45),Z3189⟩,⟨⟨(R u43 Z531 43),(R (R Z5225 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z7406,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2588 49),Z3521⟩,⟨⟨Z1016,(R (R Z5537 u23 23) u87 87),Z1016,Z1016⟩,⟨Z1982,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1982,Z1982⟩,Z2775,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1244,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1244,Z1244⟩,(R u43 Z2223 43),(R u43 Z3005 43)⟩,⟨⟨(R Z350 u87 87),(R (R Z5001 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1501,(R (R Z7033 u64 64) u128 128),Z1501,Z1501⟩,(R u45 (R u43 Z2395 43) 45),(R Z3258 u128 128)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5269,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1731,Z7474,Z1731,Z1731⟩,(R u36 Z2648 36),Z3614⟩,⟨⟨(R u92 Z1033 92),(R (R Z5565 u23 23) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z2032,Z2815,Z3863⟩⟩,⟨⟨⟨Z179,(R (R Z4927 u12 12) u76 76),Z179,Z179⟩,⟨(R u90 Z1287 90),(R Z6784 u30 30),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 (R u36 Z2244 36) 43),(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z380,(R (R Z5020 u12 12) u76 76),Z380,Z380⟩,⟨(R u90 Z1556 90),(R Z7261 u30 30),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R Z2486 u128 128),Z3382⟩,⟨⟨Z813,Z5352,Z813,Z813⟩,⟨(R u36 Z1840 36),(R Z7598 u30 30),(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R u49 Z2692 49),Z3679⟩,⟨⟨Z1095,Z5655,Z1095,Z1095⟩,Z2057,Z2850,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4947 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1351 90),(R (R Z6883 u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u45 Z2312 45),(R u109 Z3134 109)⟩,⟨⟨Z396,(R (R Z5048 u12 12) u76 76),Z396,Z396⟩,⟨Z1599,(R (R Z7344 u16 16) u30 30),Z1599,Z1599⟩,(R u49 Z2528 49),Z3463⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5426 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1943,(R (R Z7672 u64 64) u128 128),Z1943,Z1943⟩,Z2748,Z3756⟩,⟨⟨Z1131,Z5728,Z1131,Z1131⟩,Z2085,Z2878,(R (R Z4770 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5743,Z1140,Z1140⟩,(R Z2096 u100 100),(R Z2888 u128 128)⟩,⟨⟨(R u14 Z258 14),(R (R (R (R Z4952 u12 12) u23 23) u76 76) u87 87),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1374,(R (R Z6916 u64 64) u128 128),Z1374,Z1374⟩,(R u109 Z2317 109),(R u109 Z3145 109)⟩,⟨⟨Z405,(R (R Z5053 u12 12) u76 76),Z405,Z405⟩,⟨Z1610,(R (R Z7366 u16 16) u30 30),Z1610,Z1610⟩,(R u113 Z2550 113),Z3489⟩,⟨⟨Z989,(R (R Z5521 u23 23) u87 87),Z989,Z989⟩,⟨Z1959,(R (R Z7687 u64 64) u128 128),Z1959,Z1959⟩,Z2756,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1223 u23 23),Z5854,(R Z1223 u23 23),(R Z1223 u23 23)⟩,Z2203,Z2983⟩,⟨⟨Z300,(R (R (R (R Z4975 u12 12) u23 23) u76 76) u87 87),Z300,Z300⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z7002 u30 30),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,(R u45 (R u14 Z2338 14) 45),(R Z3208 u128 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5233 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1652 92),Z7419,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2604 113),Z3547⟩,⟨⟨Z1022,(R (R Z5543 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1991,Z7819,Z1991,Z1991⟩,Z2780,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4887,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1249 u87 87),(R (R Z6730 u64 64) u128 128),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u107 Z2228 107),(R u107 Z3028 107)⟩,⟨⟨Z356,(R (R Z5007 u12 12) u76 76),Z356,Z356⟩,⟨Z1514,(R Z7143 u30 30),Z1514,Z1514⟩,Z2435,Z3318⟩,⟨⟨(R Z748 u16 16),Z5306,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1777,Z7507,Z1777,Z1777⟩,Z2667,Z3619⟩,⟨⟨(R (R Z1063 u17 17) u23 23),(R (R Z5573 u23 23) u87 87),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,Z2046,Z2830,Z3874⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4933 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z6805 u64 64) u128 128),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u107 Z2269 107),(R u92 Z3093 92)⟩,⟨⟨Z385,(R (R Z5035 u12 12) u76 76),Z385,Z385⟩,⟨Z1572,(R Z7301 u16 16),Z1572,Z1572⟩,(R u113 Z2506 113),Z3412⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5372,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u36 Z1856 36),(R (R Z7617 u64 64) u128 128),(R u36 Z1856 36),(R u36 Z1856 36)⟩,(R u113 Z2712 113),Z3688⟩,⟨⟨Z1102,Z5662,Z1102,Z1102⟩,Z2063,(R Z2862 u64 64),(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z5764,Z1146,Z1146⟩,(R Z2100 u100 100),(R u49 Z2902 49)⟩,⟨⟨(R u14 Z267 14),(R (R Z4959 u12 12) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u92 Z1387 92),Z6933,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 Z2325 109),Z3158⟩,⟨⟨(R u14 Z477 14),(R (R Z5194 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1619 u87 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2554 113),Z3498⟩,⟨⟨Z995,(R (R Z5526 u23 23) u87 87),Z995,Z995⟩,⟨Z1966,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1966,Z1966⟩,Z2764,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1227,(R Z6458 u30 30),Z1227,Z1227⟩,(R u43 Z2213 43),(R u90 Z2987 90)⟩,⟨⟨(R Z323 u23 23),(R (R Z4991 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u92 (R Z1464 u76 76) 92),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,(R u109 Z2358 109),(R Z3232 u64 64)⟩,⟨⟨(R u109 Z659 109),Z5251,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1657 92),Z7430,(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u113 Z2614 113),Z3557⟩,⟨⟨(R u92 Z1026 92),(R (R Z5548 u23 23) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1995,(R (R Z7839 u64 64) u128 128),Z1995,Z1995⟩,Z2784,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4902,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1253,(R Z6764 u16 16),Z1253,Z1253⟩,(R u107 Z2234 107),(R u107 Z3041 107)⟩,⟨⟨Z363,(R (R Z5011 u12 12) u76 76),Z363,Z363⟩,⟨Z1518,(R (R Z7179 u16 16) u30 30),Z1518,Z1518⟩,(R (R Z2459 u16 16) u64 64),Z3328⟩,⟨⟨Z772,(R (R Z5328 u23 23) u87 87),Z772,Z772⟩,⟨(R (R Z1781 u97 97) u100 100),(R Z7535 u30 30),(R (R Z1781 u97 97) u100 100),(R (R Z1781 u97 97) u100 100)⟩,(R Z2677 u100 100),Z3653⟩,⟨⟨Z1076,(R (R Z5578 u23 23) u87 87),Z1076,Z1076⟩,(R u36 Z2050 36),(R Z2838 u87 87),Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z4938 u12 12) u23 23) u76 76) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z6848 u30 30),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u45 Z2299 45),(R u45 Z3108 45)⟩,⟨⟨Z389,(R (R Z5040 u12 12) u76 76),Z389,Z389⟩,⟨Z1578,(R (R Z7311 u16 16) u30 30),Z1578,Z1578⟩,(R u113 Z2512 113),Z3452⟩,⟨⟨(R u90 Z924 90),Z5379,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1890,(R Z7653 u30 30),Z1890,Z1890⟩,(R u113 Z2719 113),Z3712⟩,⟨⟨Z1111,Z5692,Z1111,Z1111⟩,(R u36 Z2067 36),(R Z2866 u64 64),(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4816 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1215,Z5784,Z1215,Z1215⟩,(R u109 (R u107 Z2140 107) 109),Z2947⟩,⟨⟨Z286,(R (R Z4965 u12 12) u76 76),Z286,Z286⟩,⟨(R u92 Z1394 92),Z6942,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2330 45),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z512,Z5207,Z512,Z512⟩,⟨(R Z1623 u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2558 113),Z3506⟩,⟨⟨Z1002,(R (R Z5531 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1975,(R Z7787 u30 30),Z1975,Z1975⟩,Z2772,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1241,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1241,Z1241⟩,(R u43 Z2218 43),(R u90 Z2992 90)⟩,⟨⟨Z341,(R (R Z4997 u12 12) u76 76),Z341,Z341⟩,⟨(R Z1490 u30 30),(R (R Z7021 u64 64) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3237⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5264,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1665,(R Z7459 u30 30),Z1665,Z1665⟩,(R u36 Z2645 36),Z3589⟩,⟨⟨(R u92 Z1030 92),(R (R Z5560 u23 23) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z2018,Z2795,Z3859⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R (R Z4923 u12 12) u23 23) u76 76) u87 87),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1281 90),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u107 Z2241 107),Z3052⟩,⟨⟨Z372,(R (R Z5017 u12 12) u76 76),Z372,Z372⟩,⟨(R u90 Z1550 90),(R Z7229 u30 30),(R u90 Z1550 90),(R u90 Z1550 90)⟩,Z2483,Z3373⟩,⟨⟨Z776,(R (R Z5336 u23 23) u87 87),Z776,Z776⟩,⟨(R u43 (R u36 Z1792 36) 43),(R Z7569 u30 30),(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,(R u49 Z2682 49),Z3672⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z5583 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u36 Z2054 36),Z2843,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4944 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z6863,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u45 Z2309 45),(R u45 Z3117 45)⟩,⟨⟨Z393,(R (R Z5044 u12 12) u76 76),Z393,Z393⟩,⟨Z1585,(R (R Z7334 u16 16) u30 30),Z1585,Z1585⟩,(R u49 Z2525 49),Z3458⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5416,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u109 Z1924 109),(R Z7658 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731,Z3733⟩,⟨⟨Z1125,Z5700,Z1125,Z1125⟩,Z2078,Z2872,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4822 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,Z5830,Z1219,Z1219⟩,Z2176,Z2960⟩,⟨⟨Z296,(R (R (R (R Z4971 u12 12) u23 23) u76 76) u87 87),Z296,Z296⟩,⟨(R u92 (R u90 Z1441 90) 92),Z6967,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,(R u45 Z2334 45),Z3202⟩,⟨⟨(R u107 Z551 107),(R (R Z5227 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z7410 u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2590 49),Z3524⟩,⟨⟨(R u92 Z1017 92),(R (R Z5538 u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1985,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1985,Z1985⟩,Z2776,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1245,Z6624,Z1245,Z1245⟩,(R u43 Z2224 43),(R u43 Z3007 43)⟩,⟨⟨(R Z351 u87 87),(R (R Z5002 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1503,(R (R Z7036 u64 64) u128 128),Z1503,Z1503⟩,(R u109 (R u107 Z2409 107) 109),(R Z3260 u128 128)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5271,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u36 Z1742 36),(R (R Z7482 u64 64) u128 128),(R u36 Z1742 36),(R u36 Z1742 36)⟩,Z2650,Z3615⟩,⟨⟨Z1034,(R (R Z5566 u23 23) u87 87),Z1034,Z1034⟩,Z2038,Z2818,Z3864⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4929 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1293,Z6788,Z1293,Z1293⟩,(R u43 Z2245 43),(R Z3076 u28 28)⟩,⟨⟨Z381,(R (R Z5031 u12 12) u76 76),Z381,Z381⟩,⟨(R u90 Z1558 90),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u49 Z2490 49),Z3388⟩,⟨⟨Z823,Z5362,Z823,Z823⟩,⟨(R u36 Z1849 36),(R Z7601 u30 30),(R u36 Z1849 36),(R u36 Z1849 36)⟩,(R u49 Z2694 49),Z3680⟩,⟨⟨Z1096,Z5656,Z1096,Z1096⟩,Z2059,Z2852,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4948 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1353 90),(R Z6885 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 Z2313 109),(R u109 Z3137 109)⟩,⟨⟨Z397,(R (R Z5049 u12 12) u76 76),Z397,Z397⟩,⟨Z1601,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1601,Z1601⟩,(R u49 Z2529 49),Z3464⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5429 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1947,Z7673,Z1947,Z1947⟩,Z2749,Z3758⟩,⟨⟨Z1133,Z5729,Z1133,Z1133⟩,Z2089,Z2879,Z4776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22622 ok22622)
