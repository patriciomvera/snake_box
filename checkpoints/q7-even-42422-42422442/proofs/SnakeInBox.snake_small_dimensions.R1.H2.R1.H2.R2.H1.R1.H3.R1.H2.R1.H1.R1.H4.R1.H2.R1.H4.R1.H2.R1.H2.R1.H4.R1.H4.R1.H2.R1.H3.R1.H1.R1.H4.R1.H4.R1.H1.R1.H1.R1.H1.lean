import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s32299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1044925280483246116) (lf 57349)) (node (lf 31339370061861) (lf 954875282128011340) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 7822284280641524072506) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3178821) (lf 8707691958588081111082) (lf 84122371432583)) (node (lf 4362477609) (lf 864791193677463606) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 139651667968076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 8707800028486463782924) (lf 7449960491) (lf 7449960491))) (node (node (lf 936845489248256140) (lf 3482023) (lf 7674728341350577111096) (lf 936845489248256140)) (node (lf 31339772715033) (lf 102264782405656) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 140751649669156) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 104464611000356) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 837759151492251678) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 864793387331960872) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 7231862342004387381256) (lf 1007691) (lf 1007691)) (node (lf 141303956283577) (lf 16375513148) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 3408153) (lf 8781713118765142343716) (lf 1335435)) (node (lf 3288686629) (lf 1144030866671910996) (lf 3288686629) (lf 3288686629)) (node (lf 114912455598217) (lf 136351925076026) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 6789140486433576091660) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3457357) (lf 1153049059365027882) (lf 10403029131)) (node (lf 12282388627) (lf 1116998270368809024) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297806) (lf 14966390792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 6272631653468280750094) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876947) (lf 3219847) (lf 936856480001851452) (lf 10268876947)) (node (lf 16711622809) (lf 116558433779736) (lf 16711622809) (lf 16711622809)) (node (lf 778263) (lf 1062965522348212272) (lf 778263) (lf 778263)) (node (lf 9445818464106941382832) (lf 129753513033766) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120956615032972) (lf 112163272884264) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441187618913452080) (lf 1008918473160097832) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1663131) (lf 765686707470549000) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 17181573200) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 1153018272770555942) (lf 11074084997)) (node (lf 4093943821) (lf 711652313672171544) (lf 4093943821) (lf 4093943821)) (node (lf 13893214411) (lf 9150666030031676768320) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 765688906493804556) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3359067) (lf 140749300006960) (lf 1171471)) (node (lf 16443023509) (lf 1144026465202847820) (lf 16443023509) (lf 16443023509)) (node (lf 114912858317001) (lf 14966636582) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 1062927584633257998) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563219) (lf 100066498052150) (lf 140753863868476) (lf 2080563219)) (node (lf 138001260109995) (lf 1144001175226744862) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 140753327874156) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 101166881374256) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1144050653250650152) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 828737102253850632) (lf 778271) (lf 778271)) (node (lf 9445881521099733975230) (lf 8560036937906308562980) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 1153035864956862502) (lf 9597689991)) (node (lf 11476983951) (lf 1080950781652107294) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939107644646129676) (lf 8855446071655795523656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487591464) (lf 7231952416195958210572) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671480967) (lf 3178857) (lf 9003074054247129382960) (lf 10671480967)) (node (lf 101717107957927) (lf 7379409281792660979736) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 15839518828) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 792714902304587796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 878304192119652376) (lf 1153051260938453072) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 9150485867354883948574) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368585) (lf 93467615510536) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 130853829984306) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120682653817520134) (lf 1008913531800387648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942032) (lf 1153029265873731592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564758855778496) (lf 7674638258362913259556) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 155655) (lf 3260681) (lf 140748494700580) (lf 155655)) (node (lf 57728185999397) (lf 1117004870861127756) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 105565599039546) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 101164465455116) (lf 1597603) (lf 1597603))) (node (node (lf 110510650499205) (lf 3293509) (lf 882798990016872490) (lf 110510650499205)) (node (lf 1369155863667154984) (lf 12214992950) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8707854107422429315212) (lf 136353267253326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 8781713105571002810380) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3277173) (lf 1153029269094957112) (lf 10134659219)) (node (lf 66524816023593) (lf 8855301930079440338968) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330671253) (lf 116009617293350) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 129753378816036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302683) (lf 918841536971112478) (lf 1302683) (lf 1302683)) (node (lf 140200551833759) (lf 1144016568389681192) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827037) (lf 9002749773083725561864) (lf 1827037) (lf 1827037)) (node (lf 9445854497302812360920) (lf 127556100358206) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1153055656032239652) (lf 1089541)) (node (lf 4093992997) (lf 15033720928) (lf 4093992997) (lf 4093992997)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 8560027917512914272268) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476885643) (lf 3457359) (lf 1153055656434892842) (lf 11476885643)) (node (lf 133603213631667) (lf 927851484065415240) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 1044957718224109576) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307833233612) (lf 1153011674090078222) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1253525) (lf 3408255) (lf 140750642249788) (lf 1253525)) (node (lf 34638710399027) (lf 136349643374616) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 1044957721445335096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 97867943788586) (lf 16846332147) (lf 16846332147))) (node (node (lf 14765162636) (lf 136352529055784) (lf 14765162636) (lf 14765162636)) (node (lf 141300197695665) (lf 954876376337989672) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321749) (lf 8781415865796572561416) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 17181769832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 8560118003799113007142) (lf 13221601413)) (node (lf 11068532859376584917004) (lf 900803498022076440) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 13893197963) (lf 139650862661696) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 3375457) (lf 7674728336952530599984) (lf 87420906365067)) (node (lf 134152365310100) (lf 1144027564714475598) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573321) (lf 14966718512) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 8707908115977032499214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 109964250185800) (lf 8781713133058793504830) (lf 10268893319)) (node (lf 1126004372998013082) (lf 8855256897381701435422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 630578718649188360) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498644) (lf 114361021104176) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1351843) (lf 918841538850160698) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7822257256844736544822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 8707691939896383438856) (lf 1826975) (lf 1826975)) (node (lf 141304358969585) (lf 6494019616045590200356) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 6789194546121779052586) (lf 10134610055)) (node (lf 16040419471) (lf 102264245534760) (lf 16040419471) (lf 16040419471)) (node (lf 130305886871749) (lf 9372026963314640552008) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 8781478918390379118604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 8707718984583891894322) (lf 7600770206283894702214)) (node (lf 135802102669479) (lf 819738698689347608) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609906966728) (lf 1004393987374891044) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695729) (lf 1062930883168141332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560971784) (lf 1008913529116033048) (lf 1153055660595642472) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 116558836432926) (lf 12953575611) (lf 12953575611)) (node (lf 16711950553) (lf 107761266884616) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 7822347328837284118582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 8781695088973470040072) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 9002803831672416895012) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 7674728330355460833316) (lf 1204357)) (node (lf 57727649128457) (lf 1008919579315667022) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 109963645616186) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 114358605185036) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3375433) (lf 1071950177185005610) (lf 7379382255801213173892)) (node (lf 132504104607889) (lf 954865385248292922) (lf 132504104607889) (lf 132504104607889)) (node (lf 61028197556239) (lf 136353669906516) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 90169483231246) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 1153049060304551992) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7527172385566955733016) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406036) (lf 1004407181917274154) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 93469628776486) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 10940039198) (lf 10671579283) (lf 10671579283)) (node (lf 35738356260921) (lf 1008911876090232872) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810587) (lf 747672308961034248) (lf 1810587) (lf 1810587)) (node (lf 9445854497302006923448) (lf 114362363281476) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 8707628905994274553894) (lf 4630585349)) (node (lf 7315365931) (lf 1117024662070427760) (lf 7315365931) (lf 7315365931)) (node (lf 8560226109437932765320) (lf 112163071557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1153011673955860492) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006482449645572) (lf 3391829) (lf 8707691961886615994416) (lf 1207006482449645572)) (node (lf 12416606357) (lf 1117002668415320136) (lf 12416606357) (lf 12416606357)) (node (lf 62127843434569) (lf 1004399483322499084) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 8560054940210190172174) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295441557) (lf 3539327) (lf 140751447654460) (lf 14295441557)) (node (lf 33539064487963) (lf 837756396002148382) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023641) (lf 129756532932668) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 864791194952532022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922736) (lf 1117009263874179112) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101305037) (lf 792708305234821128) (lf 15101305037) (lf 15101305037)) (node (lf 14093884494345342271550) (lf 17181818990) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 882796790993616934) (lf 7231862348606289805445)) (node (lf 16040468651) (lf 1116976280136253464) (lf 16040468651) (lf 16040468651)) (node (lf 59928820162629) (lf 112163608428616) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500754985) (lf 792710504258076684) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731956871) (lf 3490145) (lf 8560226095687728234544) (lf 9731956871)) (node (lf 31339772796967) (lf 15033565280) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 1728572) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 96766955749396) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 136352529252472) (lf 1153035866970128452) (lf 10671546503)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 6272532570977943535624) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 134152230699056) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351717) (lf 12483584058) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 936823494652952584) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904001) (lf 7674611236765148987428) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 8560081977201117233194) (lf 7305658333200028598407)) (node (lf 16040583311) (lf 113259361976360) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323589) (lf 8265069198701746569292) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664621465828) (lf 936825693676208140) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 114910844559503) (lf 3211631) (lf 936849882932019256) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 1116976278524985368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906933904) (lf 1004403882979688484) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488242360368) (lf 1153029266679037972) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307280490633) (lf 10200834072) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117047) (lf 139648580960286) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711884953) (lf 17180983304) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 134152767569976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181895) (lf 9371900852629469298742) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 6272532573176966791180) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 7010591500505180471332) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1153035864822644772) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1008922877850550356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 9371873833230728282170) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 17181016076) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609028) (lf 3490121) (lf 1153029268155433002) (lf 900803498022609028)) (node (lf 11289920815357227327522) (lf 918839886764146752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465358) (lf 9372063005305799114848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 129751902421006) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243006692703223812) (lf 3473785) (lf 882809985133166652) (lf 1243006692703223812)) (node (lf 136902151184567) (lf 109961363914776) (lf 136902151184567) (lf 136902151184567)) (node (lf 974937) (lf 140752455024682) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 11140562982) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627467) (lf 100066497314856) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568176) (lf 1144019866924613672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1728715) (lf 1153012773199069192) (lf 1728715) (lf 1728715)) (node (lf 8523833451) (lf 127557308317776) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 7231916401692590342182) (lf 4630683653)) (node (lf 7315267621) (lf 16644595832) (lf 7315267621) (lf 7315267621)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 747674507984289804) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 3424599) (lf 1044931877553012784) (lf 112709673787525)) (node (lf 16443138197) (lf 1008918476381487180) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192781) (lf 1004396184921784334) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573198) (lf 828740400788733966) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295408773) (lf 107212585435160) (lf 1071986461069115452) (lf 14295408773)) (node (lf 138001528610995) (lf 1008893184392364062) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316500) (lf 130853293113386) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 999903581552459926) (lf 918834390481076278) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 15033172008) (lf 565315) (lf 565315)) (node (lf 1810637) (lf 8707655911099364409352) (lf 1810637) (lf 1810637)) (node (lf 141304358953199) (lf 6789149506826970382372) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 140748628918310) (lf 4764803079)) (node (lf 12819243151) (lf 819742003264143390) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114947140) (lf 8265096218100487585864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 8707655913298387664908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892722831) (lf 3195235) (lf 8707908134668730171440) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 1144050654458658936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 14161674320) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 17181081620) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 878288798956634136) (lf 8707908152260916215888) (lf 1253401)) (node (lf 35738356211743) (lf 8855301933377975222302) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120901705) (lf 6493920521460625080328) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 104465550524466) (lf 16712130803) (lf 16712130803))) (node (node (lf 125355399856260) (lf 900827140743299136) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377247941) (lf 9150449851752004452406) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 1098953083654209544) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956119745) (lf 1153014974101405732) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9740205143286557491204) (lf 3473729) (lf 828755793951522858) (lf 9740205143286557491204)) (node (lf 1071961176731369614) (lf 136349106503720) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621449416) (lf 1098955282677465100) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 114910844559497) (lf 3342703) (lf 1098979471933276216) (lf 114910844559497)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 950373881590972452) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 93469494558756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667668) (lf 1144021517937393688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819325111) (lf 954863182198259752) (lf 12819325111) (lf 12819325111)) (node (lf 761883) (lf 6567779555349635563528) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 13959299132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727649128487) (lf 13423108168) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 136351656640566) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1153022670682914852) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1062939679261163556) (lf 90117)) (node (lf 26940786647049) (lf 954875284275494988) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8265006138411358617658) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3195205) (lf 8781478934883053535274) (lf 110510650499207)) (node (lf 7583703081) (lf 900819990696493110) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 8855446074954330406990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1153035863212032012) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248256136) (lf 3506545) (lf 8560172056890246201400) (lf 936845489248256136)) (node (lf 66524279136297) (lf 9371783742546483036184) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632900) (lf 140752454975524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 107763145932836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080595987) (lf 864780749256523806) (lf 2080595987) (lf 2080595987)) (node (lf 140200551866527) (lf 900822184887795752) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 8560027915313891016712) (lf 614427) (lf 614427)) (node (lf 141303956185273) (lf 2097212) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597579) (lf 3424537) (lf 9003074047650059616292) (lf 1597579)) (node (lf 4094042155) (lf 1080987068958376032) (lf 4094042155) (lf 4094042155)) (node (lf 119310502109321) (lf 9372062984415078187066) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 738667308729532428) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3359055) (lf 8781713122063677227050) (lf 11476770955)) (node (lf 12550824083) (lf 12886081600) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 1004392885984198664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302051044) (lf 738668408241160206) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1220755) (lf 3416479) (lf 1044942872669356092) (lf 1220755)) (node (lf 136902151184537) (lf 123155503644696) (lf 136902151184537) (lf 136902151184537)) (node (lf 974919) (lf 140751649767472) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 130853024677926) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14765211796) (lf 113260637044776) (lf 14765211796) (lf 14765211796)) (node (lf 106115691389105) (lf 1080976068271767592) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056347) (lf 7231889363602151653384) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 129757942218856) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 828753594928267302) (lf 13221568645)) (node (lf 7315365925) (lf 819738704729260056) (lf 7315365925) (lf 7315365925)) (node (lf 15772262603) (lf 131954281152576) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7010528436916257636364) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3391835) (lf 7674701315354766327856) (lf 43432789794827)) (node (lf 101167016476820) (lf 1008919575893114958) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573325) (lf 14161362986) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 140747018305550) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 107214598701110) (lf 8560172060188781084734) (lf 3691241495)) (node (lf 855786745484361882) (lf 6863008537417445982238) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630359) (lf 140753864745076) (lf 1630359) (lf 1630359)) (node (lf 16712114405) (lf 11811651632) (lf 16712114405) (lf 16712114405))) (node (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 17046683688) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 7010591485112017682440) (lf 1843423) (lf 1843423)) (node (lf 9445881521099197104318) (lf 8707610890496253411364) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 16040419495) (lf 10604380190) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114897932) (lf 123158724870216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 7674674273965792755724) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113810124955783) (lf 3211625) (lf 1153051258790969392) (lf 113810124955783)) (node (lf 105015777091751) (lf 8855148807692109463576) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 15973736558) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 8560081965106489327636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988180) (lf 878307490654584856) (lf 1153052360450097232) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 109961766567966) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885013) (lf 96766150443016) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 17181327410) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192639614982) (lf 1080971125838446656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564909264) (lf 8560226073697495678984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1157564758318907584) (lf 8560081973902582349860) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8560145024297365651492) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 13691543628) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9371810782835944980538) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 9395732492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3342661) (lf 936842186350624810) (lf 110511187370117)) (node (lf 12953460881) (lf 1144014370574942262) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898083468) (lf 9372062995410194464846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 9003074034455920082956) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 3309941) (lf 8707800052675719594040) (lf 12013707411)) (node (lf 66524816023577) (lf 9150449835259330035736) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 130852890460196) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 918839882200645672) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 1153011673687425032) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360888) (lf 129755123646526) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 872488965) (lf 3359007) (lf 6494019617145101828134) (lf 872488965)) (node (lf 2885984269) (lf 15033172035) (lf 2885984269) (lf 2885984269)) (node (lf 128107668906121) (lf 109964048269376) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3244369) (lf 801737494722134064) (lf 13624500363)) (node (lf 133602945163411) (lf 954873081829687368) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 140752454746120) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957302001868) (lf 8707610878401625505806) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 14295441557) (lf 3441023) (lf 1044949469739221052) (lf 14295441557)) (node (lf 34638710399019) (lf 9372062965723380514840) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 1062965522885083192) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 101166478721066) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 1597480) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1008919572671741992) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321741) (lf 9002776794681489833992) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 130857722298476) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 8707691956389057855526) (lf 11074183301)) (node (lf 11879669927) (lf 927825095786348568) (lf 11879669927) (lf 11879669927)) (node (lf 8634004080183119200394) (lf 7600977402648716738632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 8781415867995595816972) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3408225) (lf 8560172052492199690288) (lf 9731956875)) (node (lf 134152767963284) (lf 14228258900) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178595529) (lf 12348710968) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 1153051256509267982) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282175639) (lf 112163273441356) (lf 1153051259730493502) (lf 12282175639)) (node (lf 1126002723126591642) (lf 100066161770526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288981) (lf 8707493781512778776584) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 102266795671606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1153022668803866632) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 6789167521225479897124) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 792726996932493354) (lf 13355835527)) (node (lf 12819161231) (lf 105562780467240) (lf 12819161231) (lf 12819161231)) (node (lf 112713566560397) (lf 136352864600136) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1153022669072302092) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724190736521) (lf 3342697) (lf 1153051258925187122) (lf 79724190736521)) (node (lf 105015642841255) (lf 837753097467265048) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265082710607389065360) (lf 950352990869733412) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722499121) (lf 140747420958740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84122774184073) (lf 1080953530968047640) (lf 1153052362329145452) (lf 84122774184073)) (node (lf 140200686117051) (lf 123155906297886) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272217) (lf 114358336749576) (lf 15101272217) (lf 15101272217)) (node (lf 9372063017957968363702) (lf 127555697705016) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1035927981061849222) (lf 918844288233209928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 113261912113206) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1153018272636338212) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1153029267752779812) (lf 1335429)) (node (lf 57728185999369) (lf 13825065027) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 9371846811632964010042) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 3408201) (lf 140748897353770) (lf 900799099506311300)) (node (lf 131954281685136) (lf 12483428410) (lf 131954281685136) (lf 131954281685136)) (node (lf 61028197523471) (lf 139652204838996) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 101164599672846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3408249) (lf 8781713129760258621496) (lf 1220629)) (node (lf 12416639129) (lf 7822320290746845429784) (lf 12416639129) (lf 12416639129)) (node (lf 9002984002601856041108) (lf 1004417077522071594) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314353) (lf 96768163708966) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579275) (lf 10603749406) (lf 10671579275) (lf 10671579275)) (node (lf 35738356260913) (lf 1080969471201902632) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827019) (lf 8560036922513145774088) (lf 1827019) (lf 1827019)) (node (lf 9445854496202495295672) (lf 127556503011396) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 1153014974235623462) (lf 2483134469)) (node (lf 7315218445) (lf 16107462768) (lf 7315218445) (lf 7315218445)) (node (lf 8560262138234951729288) (lf 8265069192104676802624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 6272640659568023879692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731940491) (lf 3473749) (lf 855780690384879664) (lf 9731940491)) (node (lf 16443187379) (lf 13422952520) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192783) (lf 116007872462860) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 8707628892800135020558) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220741) (lf 13086556195) (lf 1062977062656868412) (lf 1220741)) (node (lf 67624059232307) (lf 864777994169024542) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777815) (lf 17181597756) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 114360618450986) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777367054) (lf 878307492667850806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119024) (lf 14227767336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843421) (lf 7231916385199915925512) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 17181868148) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3309867) (lf 936839987327369254) (lf 1105927)) (node (lf 12819243175) (lf 10201727000) (lf 12819243175) (lf 12819243175)) (node (lf 44535388872717) (lf 8265069196502723313736) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 7231916387398939181068) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3514795) (lf 8707800048277673082928) (lf 113809185431687)) (node (lf 34638441930791) (lf 1117024658647875696) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 1826876) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 9932603412) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 1335440) (lf 1153049061109858372) (lf 12282224791)) (node (lf 35738356244535) (lf 102265185058846) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 8559928836122088685576) (lf 6510288969) (lf 6510288969)) (node (lf 7986896951) (lf 17181311024) (lf 7986896951) (lf 7986896951))) (node (node (lf 2751766533) (lf 12482797626) (lf 2751766533) (lf 2751766533)) (node (lf 112713432342661) (lf 7600923349557583544374) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 1044909887320457224) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358772929) (lf 8560054952304818077732) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3350935) (lf 8707655929791062081578) (lf 1122313)) (node (lf 855780697633505422) (lf 116557896908840) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912724033677) (lf 8855365009061525962828) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 1044912086343712780) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 97316510998665) (lf 3244399) (lf 1044936275599523896) (lf 97316510998665)) (node (lf 9076626847213796245654) (lf 10200875032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609772716176) (lf 116009483075620) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312604388730732592) (lf 1153049057888632852) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119309428007049) (lf 10939990040) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 837769590141796392) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 13872496543863466164280) (lf 17181376568) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112241189) (lf 1080973874818842696) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 6789041407241773760524) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 7674674287159932289060) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 8707908128071660404772) (lf 1335431)) (node (lf 12550758539) (lf 1080980471888609364) (lf 12550758539) (lf 12550758539)) (node (lf 110514274869385) (lf 116560715481146) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3539273) (lf 8707800044979138199594) (lf 1006739467)) (node (lf 11289920813158002606098) (lf 927847086018904128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929432590) (lf 139653010145376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 130851414065166) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1243039678052057092) (lf 3506553) (lf 1044939574134423612) (lf 1243039678052057092)) (node (lf 136901614297241) (lf 112160387203096) (lf 136901614297241) (lf 136901614297241)) (node (lf 729111) (lf 116010288382000) (lf 729111) (lf 729111)) (node (lf 9445818464107210014896) (lf 104464745218086) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094669) (lf 105564055535656) (lf 10403094669) (lf 10403094669)) (node (lf 1441187619047702584) (lf 918844280247222312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 6494019600652427411464) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 129756331606096) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 7674638259462424887334) (lf 4630814725)) (node (lf 4094042125) (lf 1144050657881211000) (lf 4094042125) (lf 4094042125)) (node (lf 5302231115) (lf 9371900858127027437632) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8707610877302113878028) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758505101) (lf 3473751) (lf 1062946276330930224) (lf 13758505101)) (node (lf 12416491669) (lf 1080976070419546188) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192777) (lf 116008006680590) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541540430) (lf 8707691943194918322190) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1237015) (lf 107212988088350) (lf 1099008059235991612) (lf 1237015)) (node (lf 105015911211163) (lf 1080950779504033822) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 140753059438696) (lf 1827015) (lf 1827015)) (node (lf 1675403390463279188) (lf 134151828045866) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 999903581552459918) (lf 1008913531129298998) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 1117024657037197352) (lf 581699) (lf 581699)) (node (lf 794719) (lf 9002803816279254106120) (lf 794719) (lf 794719)) (node (lf 141304358953151) (lf 747687702123823140) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 8707718977986822127654) (lf 2617368583)) (node (lf 16040583345) (lf 837756401773658142) (lf 16040583345) (lf 16040583345)) (node (lf 100344237589254090412032012) (lf 9150539933640156676168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820872) (lf 9002803818478277361676) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10671480971) (lf 3260771) (lf 8781695110963702595632) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 17046831230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 14966980688) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 738671706776043540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 89620398538776) (lf 8781695128555888640080) (lf 13745439023113)) (node (lf 69823350956087) (lf 105563719991326) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973286937) (lf 666607515668217864) (lf 5973286937) (lf 5973286937)) (node (lf 17114800375) (lf 114361155321906) (lf 17114800375) (lf 17114800375))) (node (node (lf 10846928731713944436742) (lf 918841539252813888) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 140746615652360) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141303419248833) (lf 6789194542823244169252) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740205152082650513412) (lf 3506497) (lf 7231952432688632627242) (lf 9740205152082650513412)) (node (lf 1071961176731336846) (lf 1179688) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130306960629957) (lf 123158993305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 140746884087820) (lf 1925227) (lf 1925227))) (node (node (lf 792713258540826760) (lf 3375473) (lf 140749836877880) (lf 792713258540826760)) (node (lf 35737953558569) (lf 9371765728147973521432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 1044957720103157796) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 96768029491236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822186296669536392) (lf 89620801191966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 1116992771199516712) (lf 105015911309471) (lf 105015911309471)) (node (lf 680011) (lf 6789140484234552836104) (lf 680011) (lf 680011)) (node (lf 141303956299961) (lf 15570108476) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 9372062982216054931510) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 855774093315112996) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1071946878650122276) (lf 155653)) (node (lf 57727649128485) (lf 1008918479804039244) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 8855301948771138011194) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 93467883945996) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3227973) (lf 1153022671085568042) (lf 110511187370119)) (node (lf 7583834161) (lf 954863186225037366) (lf 7583834161) (lf 7583834161)) (node (lf 8707800064226900869260) (lf 123159127523406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603))) (node (node (lf 936845489248239752) (lf 3178869) (lf 8707746009480191049784) (lf 936845489248239752)) (node (lf 66524279136281) (lf 7527136356769936703512) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762089264516544363790356) (lf 1004399485067329574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 114360215797796) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080595979) (lf 878307491057238046) (lf 2080595979) (lf 2080595979)) (node (lf 12819292319) (lf 1116994970222805032) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 8707601867903835865096) (lf 1007643) (lf 1007643)) (node (lf 141303956054201) (lf 107764890763326) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597587) (lf 3473689) (lf 1153051257985663012) (lf 1597587)) (node (lf 3288686605) (lf 1117015865977405536) (lf 3288686605) (lf 3288686605)) (node (lf 128107668971721) (lf 139650460008506) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 7010501415318493364236) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3408207) (lf 1153051258388316202) (lf 13624254603)) (node (lf 16308986035) (lf 1144019868133081152) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 8560027918612425900046) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14295408787) (lf 3359103) (lf 1062957271447273532) (lf 14295408787)) (node (lf 1116998273120780440) (lf 9150666008041444212760) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 581655) (lf 140752455073840) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 17181229094) (lf 7852679219) (lf 7852679219))) (node (node (lf 14765211788) (lf 123158389325864) (lf 14765211788) (lf 14765211788)) (node (lf 141300197744825) (lf 1117004865827602472) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956932425629850) (lf 8560054936911655288840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 130857453863016) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 7010591501604692099110) (lf 10000375941)) (node (lf 7315169293) (lf 837753103238774808) (lf 7315169293) (lf 7315169293)) (node (lf 13758980235) (lf 9372026958916594040896) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 7674611223571009454092) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3490139) (lf 8707718983484380266544) (lf 43432789794823)) (node (lf 134152768077988) (lf 1080977169931173966) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595533) (lf 14966669354) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 8707718964792682594318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893331) (lf 105564056191040) (lf 1153029269497610302) (lf 10268893331)) (node (lf 1126004372998078634) (lf 7084369466302363254814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023575) (lf 6051162634893771505672) (lf 2023575) (lf 2023575)) (node (lf 16712114389) (lf 104465416306736) (lf 16712114389) (lf 16712114389))) (node (node (lf 352291) (lf 1144021519950659638) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 7084387493895012302902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 7674674271766769500168) (lf 1827023) (lf 1827023)) (node (lf 9445881518900173848766) (lf 8781397866791225835556) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 8781695105466144456742) (lf 11208302727)) (node (lf 12819193999) (lf 1144001176435408926) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323595) (lf 9150666034429723279432) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 8560117989505461846028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3228009) (lf 1153052358302613552) (lf 13892706439)) (node (lf 135802505339063) (lf 86871619387416) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178546321) (lf 2097235) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 8707655917696434176020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84628054252196339615170568) (lf 900827138058944536) (lf 8781713156148537688168) (lf 84628054252196339615170568)) (node (lf 69823216672799) (lf 112160789856286) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368537) (lf 101164197019656) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 12348522552) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282290311) (lf 12886237248) (lf 12282290311) (lf 12282290311)) (node (lf 8412634141899923931268) (lf 9150503894947532996662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1153035862943596552) (lf 843877) (lf 843877)) (node (lf 9482770504547611443392) (lf 8707655926492527198244) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8707718976887310499876) (lf 1106053)) (node (lf 31339370061833) (lf 13691805772) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 7822320309438543102010) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 104463000387596) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3293511) (lf 1044928579018129450) (lf 110511187435657)) (node (lf 16174817457) (lf 864793392700719162) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1153051256375050252) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3342709) (lf 1153035866164822072) (lf 12013723795)) (node (lf 66524279021593) (lf 105563317338136) (lf 66524279021593) (lf 66524279021593)) (node (lf 9003002018649834406084) (lf 1062965521677123622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347121) (lf 134151425392676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269899) (lf 1080971123556745246) (lf 1269899) (lf 1269899)) (node (lf 9371810785588751548574) (lf 927847081589604392) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810635) (lf 6272640657369000624136) (lf 1810635) (lf 1810635)) (node (lf 9445854497302812229816) (lf 130854635290686) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 765703200144965670) (lf 1409359877)) (node (lf 7315218469) (lf 15033983072) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 8781388846397831544844) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3293521) (lf 828759092486406192) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 1008916277358231624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 14966423564) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 6789167509130851991566) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 3473791) (lf 1062963868517138492) (lf 10268876933)) (node (lf 67624193466427) (lf 139648178307096) (lf 67624193466427) (lf 67624193466427)) (node (lf 1827033) (lf 140752455139384) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 11408998442) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960965571011592206) (lf 139651063988264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119024) (lf 13825065000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820749) (lf 1153014972222357512) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 134156257230956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 1153022670817132582) (lf 13221666949)) (node (lf 12819243179) (lf 954846693550620696) (lf 12819243179) (lf 12819243179)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1153014972490792972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431691) (lf 3440993) (lf 8707746005082144538672) (lf 113809185431691)) (node (lf 1499191) (lf 1144030863249358932) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 14161477688) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 90169885884436) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546515) (lf 123158389719136) (lf 1153055657777070142) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 9371765731446508404766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 6051171642093026263048) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 129754184122416) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400995) (lf 1116994973108994106) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 9371783759039157452854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 855758700152324104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358969537) (lf 765702100633337892) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 7010555475006696325162) (lf 11208417415)) (node (lf 16040583335) (lf 109960827043880) (lf 16040583335) (lf 16040583335)) (node (lf 130305886871693) (lf 9372062992111659581512) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803273) (lf 855760899175579660) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015053) (lf 3195245) (lf 855785088431390776) (lf 97316511015053)) (node (lf 7010591510958326464662) (lf 864774695634141208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855378520966094717072) (lf 950356289404665892) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 1153025968144105492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094462601) (lf 1080971123154092056) (lf 1153055660864077932) (lf 101715094462601)) (node (lf 12953575607) (lf 9150666011339979096094) (lf 12953575607) (lf 12953575607)) (node (lf 16711885001) (lf 127552476479496) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 129754720993336) (lf 2039929) (lf 2039929))) (node (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 9150539923744552026166) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 1153019372147982372) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 8560226089090658467876) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 13826023502) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527523827993837576) (lf 112162668904506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 3424585) (lf 8707718980185845383210) (lf 900803497552822404)) (node (lf 1466419) (lf 1144016569598197818) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 131956428636256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 9529950222) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074131) (lf 3424633) (lf 1153051259327840312) (lf 46730922074131)) (node (lf 16711622839) (lf 8265042148516679974936) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 1062965521945559082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 97867675353126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550660251) (lf 13087522846) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 1116998268757737512) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 6789194543922755797030) (lf 4630618117)) (node (lf 4094042149) (lf 16107724912) (lf 4094042149) (lf 4094042149)) (node (lf 8560262142083443769480) (lf 113262583201856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 6494001588452941152268) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758472331) (lf 3359063) (lf 882802288551755824) (lf 13758472331)) (node (lf 12013838485) (lf 1144024266179592264) (lf 12013838485) (lf 12013838485)) (node (lf 53331750395977) (lf 122604942229516) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 1153014972625010702) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 139651063988259) (lf 1071984262045827132) (lf 14295408773)) (node (lf 34638576115755) (lf 900806791724859422) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 17181696060) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 127554758180906) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 86441664369572064459407374) (lf 900819991971561526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441873584) (lf 1144030862041055272) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832804045) (lf 7674638242969750470664) (lf 14832804045) (lf 14832804045)) (node (lf 141304358985967) (lf 6272640672762163413028) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1044926379994873894) (lf 1006706695)) (node (lf 11879637135) (lf 1143997877900525592) (lf 11879637135) (lf 11879637135)) (node (lf 59928820162573) (lf 8855365006862502707272) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671497359) (lf 3539297) (lf 8781587024572645507120) (lf 10671497359)) (node (lf 34638307680295) (lf 16107307120) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 14966833214) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 114359142055956) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159239) (lf 1597584) (lf 8781713136357328388164) (lf 12282159239)) (node (lf 35738356244511) (lf 9371783745845017919518) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967257) (lf 8707502788712033533960) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 101167015591986) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348921001831055364) (lf 13087752250) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1062924286098374664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956250849) (lf 8707628904894762926116) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 1153018273038991402) (lf 40133852209157)) (node (lf 1071961176731369638) (lf 123154966773800) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960662733) (lf 113263388508236) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129425608) (lf 1062926485121630220) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114908697043081) (lf 3285391) (lf 1062950674377441336) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 122606552842276) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 1153051256911921172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828746454143238280) (lf 10201096216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 864791188308672552) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 6272631650169745866760) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 12751192124) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31339370061863) (lf 1117002669690388552) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 9371954895824997842998) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 639588116927201292) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 8781695104366632828964) (lf 1597575)) (node (lf 15772115115) (lf 1117009268907638868) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035271) (lf 123157785346106) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 6272631652368769122316) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3375437) (lf 1153035865225297962) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 1008911879311720512) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 136355548954736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 17181032462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039678253408260) (lf 3539321) (lf 1062953972912341052) (lf 1243039678253408260)) (node (lf 12953526425) (lf 113259898847256) (lf 12953526425) (lf 12953526425)) (node (lf 974931) (lf 122607358148656) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 114360350015526) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832279693) (lf 107215269134376) (lf 14832279693) (lf 14832279693)) (node (lf 1441187619047702576) (lf 1117002666804314152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 6567806576947399835656) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 130855843250256) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 8560081975002093977638) (lf 9463472261)) (node (lf 7315365937) (lf 17046986878) (lf 7315365937) (lf 7315365937)) (node (lf 7181279307) (lf 123158187999296) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 6494019602851450667020) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3490135) (lf 1071953475719888944) (lf 13758472325)) (node (lf 16443187365) (lf 1117004867438575692) (lf 16443187365) (lf 16443187365)) (node (lf 12396716465226540220488) (lf 14161313828) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735787) (lf 1153022669206519822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 10939924520) (lf 140753326932028) (lf 2080579607)) (node (lf 138001528610987) (lf 1116979577059868702) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 1099008065611399276) (lf 2023647) (lf 2023647)) (node (lf 1675405039932047444) (lf 17181261866) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 999903581552427150) (lf 12214255651) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 16107044904) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 1153018270757289992) (lf 778319) (lf 778319)) (node (lf 141304358887615) (lf 7010510435711887654948) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 8560226090190170095654) (lf 4764852231)) (node (lf 16040468623) (lf 864777999537930270) (lf 16040468623) (lf 16040468623)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487820840) (lf 1153018271025725452) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955787) (lf 3309923) (lf 1153049059767681072) (lf 113810124955787)) (node (lf 93696104703966975552176150) (lf 6715326495137909162008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556881) (lf 15571083368) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 1153011674492731412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 107212584583192) (lf 1153049061915164752) (lf 31337759285257)) (node (lf 69823350956063) (lf 9371810767442782191646) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901657) (lf 90169080578056) (lf 8120901657) (lf 8120901657)) (node (lf 16712130791) (lf 127555295051826) (lf 16712130791) (lf 16712130791))) (node (node (lf 10847144912192706764834) (lf 954870336271843392) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840311429) (lf 9371810780636921724982) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764496) (lf 8560145008904202862600) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1157564758855909600) (lf 792723698397610020) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 9740205152083657170950) (lf 3522881) (lf 7674674290458467172394) (lf 9740205152083657170950)) (node (lf 1071961176328683662) (lf 139647641436200) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 8707718963693170966540) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 3441009) (lf 7674701319752812838968) (lf 936828446616682632)) (node (lf 35737953558553) (lf 7084387477402337886232) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 1062965521542905892) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 101166076067876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972878684850667656) (lf 819744752982736926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200551866551) (lf 12214255656) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007699) (lf 738665109706276872) (lf 1007699) (lf 1007699)) (node (lf 136905775456441) (lf 15838576700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 139650191573046) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 666609714691473420) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 882795691481989156) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1098968476816998436) (lf 90119)) (node (lf 31338833158153) (lf 1080976073842098252) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 9150449853951027707962) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 96766418878476) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3260741) (lf 855777391849996330) (lf 84122371432581)) (node (lf 62126769446953) (lf 1080963975791640630) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132620) (lf 131955220676686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1153049057351761932) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3195253) (lf 8781532985775163473976) (lf 3422724115)) (node (lf 35737953443865) (lf 7822284261949826400280) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632852) (lf 1004403883113906214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 127554355527716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959676955) (lf 900827138461597726) (lf 3959676955) (lf 3959676955)) (node (lf 17114325175) (lf 12482723880) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 8781388844198808289288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136904835801273) (lf 114361960628286) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 1153052357497307172) (lf 7158066364012550996100)) (node (lf 7315267627) (lf 15033172003) (lf 7315267627) (lf 7315267627)) (node (lf 119311039013001) (lf 7600959383852160712768) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3440975) (lf 1153052357899960362) (lf 11476787339)) (node (lf 102816619585683) (lf 918844284810657864) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 1004399483054063624) (lf 1712209) (lf 1712209)) (node (lf 131957302051020) (lf 8707601871202370748430) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10268876933) (lf 3383707) (lf 1071964470836232252) (lf 10268876933)) (node (lf 1531963) (lf 131951596797976) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 1062965522482430002) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 96768432144426) (lf 16577896691) (lf 16577896691))) (node (node (lf 120956615032972) (lf 131954482479144) (lf 120956615032972) (lf 120956615032972)) (node (lf 141300197744817) (lf 13690830888) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810525) (lf 8707628889501600137224) (lf 1810525) (lf 1810525)) (node (lf 1144052310303654074) (lf 134155988795496) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 7674674288259443916838) (lf 11074117765)) (node (lf 7315365901) (lf 864774701003046936) (lf 7315365901) (lf 7315365901)) (node (lf 15772278987) (lf 136352327729216) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 8560054939110678544396) (lf 16040911015) (lf 16040911015))) (node (node (lf 1216014781350232070) (lf 3318163) (lf 1153025970023153712) (lf 1216014781350232070)) (node (lf 134152768077972) (lf 13825605710) (lf 134152768077972) (lf 134152768077972)) (node (lf 114912858316945) (lf 14161412144) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671562903) (lf 107215269789760) (lf 8707800055974254477374) (lf 10671562903)) (node (lf 1126004372998078618) (lf 7600878300367170224158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002143725928598) (lf 6789032397843495747592) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 107763951239216) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 900827140340645946) (lf 417827) (lf 417827)) (node (lf 55530505183301) (lf 7379535399074901999670) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 8560117987306438590472) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 1153012775078117412) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1153051258119880742) (lf 13355786375)) (node (lf 16040583339) (lf 100065222246440) (lf 16040583339) (lf 16040583339)) (node (lf 114912724082829) (lf 131954818023496) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 8707691942095406694412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892837519) (lf 3260777) (lf 1062947375842558002) (lf 13892837519)) (node (lf 101717107859607) (lf 9371657641756916432920) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353681) (lf 2097375) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 882786895388966932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988168) (lf 918841536568459288) (lf 1153051262549065832) (lf 10330573028832560988168)) (node (lf 106115691405495) (lf 113260301500446) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 9127297032) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 104465953177656) (lf 17114783927) (lf 17114783927))) (node (node (lf 15503646887) (lf 13087801408) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645)) (node (lf 1157561459784024256) (lf 8781442902787499622436) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1153025969217847332) (lf 1138821)) (node (lf 57728186064937) (lf 1144026468625399884) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 9150485882748046737466) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 107761535320076) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 3342663) (lf 1062942977796046890) (lf 684626317392527492)) (node (lf 16174686353) (lf 900822189719748666) (lf 16174686353) (lf 16174686353)) (node (lf 61028331806735) (lf 131955623329876) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1153055654421626892) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3252619) (lf 8707908139066776682552) (lf 12013756563)) (node (lf 11511308769138242404392) (lf 9371810764144247308312) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8117540287063797563540) (lf 140752454991910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057660081) (lf 17181212708) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1532059) (lf 1116999920575774750) (lf 1532059) (lf 1532059)) (node (lf 1581121) (lf 954868679756480552) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 6494001586253917896712) (lf 2056413) (lf 2056413)) (node (lf 9187586568371679461560) (lf 17181425726) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 8560054953404329705510) (lf 2483101701)) (node (lf 4093992973) (lf 1144037463741677664) (lf 4093992973) (lf 4093992973)) (node (lf 7969930299079227113608) (lf 8855355995265201438784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3375445) (lf 7674674293757002055728) (lf 1155085)) (node (lf 12416606373) (lf 1080973871396290632) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412361) (lf 1004392886252634124) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 765690006005432334) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 3506559) (lf 1071971067906097212) (lf 117108257235077)) (node (lf 33539064487979) (lf 819741997224230942) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 127557509644348) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 104465013653546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 878304194132918326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 1144027563506122792) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 6789194527430081380360) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 17181802604) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 855775192826740774) (lf 13221798021)) (node (lf 11879669903) (lf 1080947483117223960) (lf 11879669903) (lf 11879669903)) (node (lf 44535388921925) (lf 8855355999663247949896) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 6789194529629104635916) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 3473761) (lf 1153029268558086192) (lf 87420906365063)) (node (lf 34638441930803) (lf 1080987065535823968) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353743) (lf 14966784056) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 93468420816916) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159251) (lf 131954482741360) (lf 8707800059272789360708) (lf 12282159251)) (node (lf 4362575931) (lf 7084387480700872769566) (lf 4362575931) (lf 4362575931)) (node (lf 8120901717) (lf 6124958618387998687240) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 130853695766576) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 12482723875) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 7379562420672666271798) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 882780298319200264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 7010528450110397169700) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 7674638261661448142890) (lf 13356032135)) (node (lf 16040386703) (lf 112159850332200) (lf 16040386703) (lf 16040386703)) (node (lf 121510062301381) (lf 139651399532616) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 882782497342455820) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059469) (lf 3162479) (lf 882806686598266936) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 927825091356852248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966672) (lf 1004399484933111844) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 8560172037099036901396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094446217) (lf 1116999920173121560) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372703) (lf 131951999451166) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564270233) (lf 129751499767816) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 130854232637496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174565) (lf 954873085252239432) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912860231) (lf 116560447045686) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 6051171644292049518604) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 828752495416639524) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 8707800041680603316260) (lf 1138823)) (node (lf 7181131819) (lf 1008922875703066708) (lf 7181131819) (lf 7181131819)) (node (lf 99135754527527676485877768) (lf 113262180548666) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609030) (lf 3457353) (lf 1153025969620500522) (lf 900803498022609030)) (node (lf 11289668611578869858322) (lf 900825488254632000) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100948774286038799349235726) (lf 136354475212896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 114358739402766) (lf 7315742797) (lf 7315742797))) (node (node (lf 46730922074117) (lf 3449251) (lf 1153052358839484472) (lf 46730922074117)) (node (lf 106115288719513) (lf 9150485864056349065240) (lf 106115288719513) (lf 106115288719513)) (node (lf 729159) (lf 1071979318270083114) (lf 729159) (lf 729159)) (node (lf 141303419117745) (lf 101166210285606) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627475) (lf 1144021518340046878) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010417) (lf 12885426216) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826971) (lf 8781397851398063046664) (lf 1826971) (lf 1826971)) (node (lf 8523833459) (lf 17181474884) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 792724797909237798) (lf 2483200005)) (node (lf 3288637453) (lf 1144046259834699888) (lf 3288637453) (lf 3288637453)) (node (lf 8560262142083443753096) (lf 9371873836529263165504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 6789149493632830849036) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940485) (lf 3408215) (lf 936845484885508144) (lf 9731940485)) (node (lf 16443138213) (lf 927853683088670796) (lf 16443138213) (lf 16443138213)) (node (lf 62127843418185) (lf 950349690858405902) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 1153018271159943182) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1745045) (lf 89620399390744) (lf 140753058463804) (lf 1745045)) (node (lf 105015911276715) (lf 927828389891735582) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 1062972120357503038) (lf 2023635) (lf 2023635)) (node (lf 1675405039932162148) (lf 129753781469226) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 999886538786652302) (lf 900827140072210486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 1117015860944044072) (lf 1597507) (lf 1597507)) (node (lf 1810645) (lf 8560081958509419560968) (lf 1810645) (lf 1810645)) (node (lf 141304358985919) (lf 6494001601647080685604) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2617319431) (lf 3391789) (lf 1062940778772791334) (lf 2617319431)) (node (lf 16040468647) (lf 86871082598430) (lf 16040468647) (lf 16040468647)) (node (lf 59928551661581) (lf 113263120072776) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 8560081960708442816524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3162467) (lf 1153035865627951152) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 16644178040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 13959323728) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 129752305074196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6715326495144419672198) (lf 139651064135806) (lf 1153051260133146692) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 6272559592575707807752) (lf 6510288921) (lf 6510288921)) (node (lf 7986798647) (lf 11945869362) (lf 7986798647) (lf 7986798647))) (node (node (lf 15369281669) (lf 1144021520219095098) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 8855301946572114755638) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474257) (lf 1071931485487333384) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956250817) (lf 8781415881189735350308) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 8707664936990316838954) (lf 40134926082057)) (node (lf 1071953479747289230) (lf 131951059927080) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121510062301325) (lf 116561923440716) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465800) (lf 1071933684510588940) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 114910844559501) (lf 3309935) (lf 1071957873766400056) (lf 114910844559501)) (node (lf 9076653868811560468630) (lf 9150404799263056248856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 1004407181514620964) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 91270471270436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972861642219094152) (lf 13087473688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117023) (lf 927841584031383592) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007709) (lf 6493992579054663139336) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 13153894460) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 131953610063926) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 8707502790911056789516) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 8707691955289546227748) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1153049058962374692) (lf 1204363)) (node (lf 1053944578863022218) (lf 14228676692) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455614601) (lf 131953878499386) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 6493992581253686394892) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3391821) (lf 8707908131370195288106) (lf 9597722763)) (node (lf 12550856883) (lf 1080969473349779520) (lf 12550856883) (lf 12550856883)) (node (lf 8191291231262545068174) (lf 139654083887216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268876947) (lf 3187075) (lf 140750239547452) (lf 10268876947)) (node (lf 16711688377) (lf 8265096191712208519192) (lf 16711688377) (lf 16711688377)) (node (lf 679959) (lf 1044957720908464176) (lf 679959) (lf 679959)) (node (lf 9445818464107209818288) (lf 127554489745446) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10335977612) (lf 109964249595944) (lf 10335977612) (lf 10335977612)) (node (lf 1441187619047669808) (lf 13422362664) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056395) (lf 6789167505832317108232) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 134154378182736) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8707655927592038826022) (lf 10000343173)) (node (lf 7315267597) (lf 17047249022) (lf 7315267597) (lf 7315267597)) (node (lf 5302214667) (lf 9371954901322555981888) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 6789167508031340363788) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 3539287) (lf 1098975073886765104) (lf 918813498284261508)) (node (lf 16443187349) (lf 13691387980) (lf 16443187349) (lf 16443187349)) (node (lf 12396716473473078771788) (lf 14966620196) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192090831) (lf 1044913185855340558) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 13087408168) (lf 140753461166140) (lf 3691192343)) (node (lf 102816351084699) (lf 10603528222) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 140753327775852) (lf 1826967) (lf 1826967)) (node (lf 16712114419) (lf 97868346441776) (lf 16712114419) (lf 16712114419))) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 16643981352) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 801715504489578504) (lf 1040479) (lf 1040479)) (node (lf 9445881521099734106334) (lf 7674593222366639472676) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 8707800042780114944038) (lf 4765048839)) (node (lf 12819194023) (lf 1008893187614048286) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939109294114947084) (lf 9371900862525073948744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 828739301277106188) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3342691) (lf 8781713125362212110384) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 7084261376612771282968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579089) (lf 15839420524) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 1153014973027663892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428896601853558792) (lf 819744752580083736) (lf 8781713142954398154832) (lf 10330428896601853558792)) (node (lf 34638576148511) (lf 8855337962174994251806) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272277) (lf 91268592222216) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 129754318340146) (lf 16712130743) (lf 16712130743))) (node (node (lf 10847144904496058220550) (lf 1008911880586788928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942040) (lf 8707718961494147710984) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564758855909568) (lf 7010555471708161441828) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 8560118005998136262698) (lf 9740205152083657170948)) (node (lf 1450033) (lf 837769595913191478) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 136353133035596) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 8707745985290935238668) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638247921714299016) (lf 3457393) (lf 8707718987882426777656) (lf 7674638247921714299016)) (node (lf 66524816023607) (lf 9150422813661565763608) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1071972720797663268) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 11006345252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878684850651272) (lf 878301993499017246) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819325087) (lf 1144014369366392872) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 7010501413119470108680) (lf 679963) (lf 679963)) (node (lf 141303956283625) (lf 15972810812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 7600923351756606799930) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 936838887815741476) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20401351c589ee4712956c37507554aae01e80be90cf249c433522f8b6e48ba954c3751f1d49269248174a54f48f448848b5924e22d429452a58ec21d9430551c389ee470a951c58524594a8627b812b0aca144243fc5c309c2159c2ed487d90fe21f291bc81f246e058a94fc92d11532404454529d863a05d294dc4e70bc145fe2e4838322fd4a662e1929085531a34154529786ce0eaa926c189249917362a984bb0b9948ae27d85a485530de41a38349055248aa94ac6450ce54a4e8b78026a523054c1c29174a51f134c251528d825205e2945c5b109b6176a944c52502c1496e43a887b124e234c41588d124b606ba943d227027a23540d7883390fe20ca942c29f0ebe0de417852838b6213742ee4869922e21a2940c8cd24ff245c411527d8eba1d64305527b8b6649a290bc927242d49e60928026a40f481c0d7527790ea21ec49388d3105623440d785790ba1480e9018924a3fb17241bf91fca4eb1b2424e52738b8e0ddc0dc85a30f8149c62e3837722e9493e927882aa4df1e7c3ce860aa48313ec3ce872e906320c4920839ca4db171c3d083830f8d49ae27b85b50a2149a627b8510a4cf02ec2dc84c70882120a932c61f0d45498e7b383971e8949860398166a4bf054c8ba450d89ee143292ec8d311a146268c48162813304f490f4097812e003404c520f8cd2483a92dc51b0ba11b3e36786d30c15496639f87430c15495e14f8342a4ab0a7c1a352538d7a1b0c30552518ae205e2925c5bf2495493e49388c8a42f16fc90b524d8b920dbc0a981b8a49717444648927242f20ac4929216a4930204043919ea48f15c490651ab82a246aa0c9c193019206da922c5b3034521b643f886ca48745dc1cd88d12483234c43d521b8b8615a490d523f919248f64938924a4771d7c0a9829f062a0bc291cc5bf0eaa0d6c3d652378226068a91ac8c922ed48ce09481a2a4630ec43c083aaa45f04ac0d1522d8b7e1d541b287aca4570874305522983ce0bda913c5570ba148963d68925124e21d41cd4127824e047c01352238b8616cc2ef522187ea10d290fc5c106aa061c0d7521d919645da90dc5b30fb2177a458c4191162248c44952199162248c4105217835e149c3d6521587021f02909c7a10eb6171c3e6836b0f8148460a38178a41f1d6c2e386650c161e7c35e87bea41b052c0bc520b91a620c2904c8d111a6246a903c39b240b20ac901c92710e948060a5876705e147fe1ac82ff1ecd47f60a3917e8d57170c35551fb8ac216dc287483f8b6a0f3c2874803861615740b3464b80f620fc48f88028c93192c3248546a3f31e843b387c080df072c325806ea3ef246c413c8d3104d47d630f8670a3e7187c35241d5839a47ca0e0c1c103a947ce051821ea3e302a42d251ef8e12187c32286708bcb1d6c3c741dd838221bc438891f11ea20fc41c81dd03b6179400081d480d301a42a34889918e22228f6c843106947ae236847f0b49473e23585a4921b028c8e747fb87f2009a1e5c3b90a020f2a037c06f03d51e4e3fd890c8f171e2c298879291cb243c47251e98d061a8a0ccc199032e009a407c921101d1fa63f4800aa3cf065c1a347eb8fd6002a483c62b0d452166483892111c50a2642c8288a3cb476435443e9877a11f41f451e38772186c28083cc90b711ec23485a49053247c42d480182ce200441451e18b3e121a8efc73b02361fdc48551dd877a0fa28edc887121323d4484484d909a247c4404843923e20fa3f7c7ef1085237e2f587fb11bd476634286870b49216641f891f10b1218608382968fe71fcc43051d7831e0d1a8eac3bd009e18c41f251d38bfe1a8a8e8c3bd009e18c41f351cf8d12087a40ec1c303b91fde3fb881ca39b247c42651cb8d121a8a8e4c6890d49217642081e192422172004c1c703fa0b440f080090535122e29982f4890b122c2c68484a38f467c0d351c58ac2470e2db851090232044442c90f110947060e4804f0c6207628dfc6910156087a8dec047034d1aae2d7855f0bb91a9e35385ef0d5546ee493882aa36b46ec8da84b709522b128ddd1b5155e12b455451b986120bfc1858ae8a36f0c0c1868af4a36b2adc55d84b1154d46ce02b863903bd46c639586210e912d863a68777112f0e7c3ffc915122e21da33cc679166a2d8432a8b5e8ffb246448d87fd0ffe225c41384170a4a05928d7c9191202225a8d6c5c30ace138c2ee51ab819e468a5b6c2b1035119e633c8b3d0ca62cea33cc6570cb22db233bc6790bda19da8d4c1f903da360a8d3c5c30ad21f542ef51a58b86130c220849ea34706240db51918b8a4642345c68b0dad46861a5868d8f4a1e8c30544378326009a0f0c63903c110c621b852f08611a2e346868b0b49467e0c5818d004d46762b7817ca337232c331c9231161198633185e50cc1466621d845aa32f112425245218a4e14843d651958b8a0fd422084c1093d464e2e184c923230fd4251518f8f421f0a8c6c5c309aa16c42ed518b888212028c4c82b124e207a8c3c31b0ae205f21a2c7ad1062234c497417f8d2216920bac17f0a6605d21a1c3450b460d0a8c2c6350d021ada8c1c14d032206fa8c0c0bb0d4945fe0ca81b8a2fb15741828774a2f70d648b951798dc21b7489951778b76152c2d485d0a2eb06240dc5173828606ba8b8c5570b9945be05080a50b49) (ReplayFast.packedGroup 6 0x143a493c0670a8d248e1478f489243189c31487890a8210b248fc14f004d245e18092dc922b16f499d48d18ae22342487c5bb24ed24062dd925a8ffb156c3fe48f98ade4c8a47ac187260523be3e4920e91db132c6cb48eb8b8a4a3a46ec309236d236e0fb91a890c3071c43048d383fe46ca0d8c5c10361076e0e181da8bab16ec2ea429b838e0a6a14cc1c705310a760e3829c852f071c14b41df8386077a0f1c1c303c508660e2821887930ee41e443cd87720f3224bc5bd092d141e27a85068a0713d428145d38b76174a3d6c5bf0f5906d62e081b4835b17040d641b38b8206ca3d7c5bf0f5d1eae2df87aa8f6716fc3d9449b8b7a126a24ac5bd092912662de84988b0f234c2c3488f91a6223a44cc8d311311fb648787ec900f243c40348bf924222fa3f5c9210fd5220e4908882906f248441b48d9924223b2450c9011141212e480884a916f245c45b48bd922e245245dc9231175227e491889e90af248c42b4873924e22f23fcc8730ff1235e43988f8918f21cc475488b90e6222a1f9c8c707e522b646388ac902b231c40a480b918e202a438c8f510e1206e47a881a9187247c46147e9923e1fa2462c91f11dd17ae46d85ea9187235c2f548c191ba17aa45fc8d90bd5161e4628586917b23042c348bb9186161a294c8bb0a5122e645f8528916f22e4294488f917a14a2446c8b70a510fce44683f28ff3223c1f9400b8ff2002a3f8c7f100151fb63f6800aa6ab1d3496cc79b030e4b622e6c5bb0b994d4e0a181af8b8206ba9a8c5570b9f16ec2e7534f8312051c0dc47b18b7e1ec28bec74f22f945ee2e0917aa507170c94153078ae24c1a923c31b248d47ee27b91faa3c700e48f151ab8b9246aa8d1c5c92345463e2e3918ea32f17148cb43e1877a0f821f3c3bd07cd1cbe27d872e822313f408841d9839207620f5c1cb03d517862e185e08bbf170c2ef45dd8b8617722edc5c30bb5145627b85148a1f13dc287451389ee144a225c3c108950f8e1de83e287cb0ef41f2449f8b8a127a2f1c5c30bc5087e0e6821e89431714250449d8b8a1272251c5c5094512962e284a48f8f171c3e347bf8b8e1efa3e1c5c70f850ab60e782aca30f052c8c341bd8b9206f20dbc5c9036d06e62e481b88f83171c3e047c58b8e1f12992c56726494b561bd92d4a4831d84920490d839a24328dfc1cd237d46362b3918ca30717248c1534d816e02cc9a5c027024e05140bb529b8b664a6a9a4c04309054d1e021808ea68b15b4336878ea68702ec0d246c38f3e1e74361920f24b21e2a9a0c153070a06fe2e481bea523172494851758b9245d2288c5630b6e13dc09b8510a67f0fdc2a3533d8b7202ec0d0533b835a160c24b45118e8a144299cc13f22e3155c2dd8167250245c299ac557266a45da99bc441090d4cd640088d48327064c013533381aa06541bf81bb8b9206ea998d2a70ee9497e2e3838924bd4cbe01e808ea65b18843a485f90ce14cae2db80b7026a0682092c5b70346069409a8125265302cc013532783fe3eea0c9c5c903254c962e185b109aa1772945c5c325154a163128672a44f1d6c3e48822a42b0c840a5928491a31d6c190878d0f221cfc90748238b8e1e8490a40cf8b76489c46888cd11a6245c48d882325f9032606480cf004d4bf62ae830d00ee196497e45d18b761742991c4e5011a05dc2a18434a6430c0c3a78774a3ef157418680770cb2059c8fb8776a63f0c4c962531d8b8204f40d7531b895e4be298cc7ff0731480e901839e9057146c415531790ea0e7298ac877112b245c44a415fa502057a989c55b02cd4bf697e8166a56f16fc3cd92b6a6231ddc4888925924e16fc49287ac90bf243c42f530fa4121dda986c66d0e314c2e3cd85bf06c21d543d6524ba4964c2628d851906894c1e3af831b0f214c16190878aa537170c94d53038aaa1e6c1b1924aa6030c0c97fc74f0eed141627a8504a56b170495a482b8b820e7c43a8877124e245c4158915035e4bf62938776a5f70f148a952f987da105a47ec6f3122a245c47e52f785f60a1c1cf52f583920b12979c3c5082149d61629275058d4b861478100a5930d743a683090b8204f42ae92e125911fd600588c70fe94b6e1be92daa50f170494352f1827a058a8b9c5c106ca45ca95fc5c7257d4ba61098d8aa4eb012c0ec4d9787ea49d26c3c54302ed24663bb86af25d22462451cde91b0e07cc6cb4169924e228a0afc1690a36057a977d27f10ed20fe27b883ea5db2354975c87d07414ba637888ff920223fa973c6550eed4b6e14f92daa5cb07c46d752e39f1e0e4c7c152e1924e21d4488881f073e1ddc1088166a5bf132c8c852dd827e0b740ff8166a40f170490352db86264802902c355027a0e6c902921ea59f1e8496752d986c60d162df8344a44b16fc91252d784c60bb293cc133004d04e609c9278a5ab17240a98195037d47e63b385c723f14b4e22085a4a3f30df48fc87a1259a1f1a968c2cb05c20b22967c18f24a94b3636587e6a59702f40d352c9905624940d785850f590bbe14f834304960bb6176854505dd4b1e3e883ae868b0d140d752c58256052c961c56502f14b062c78591068d4afe1be91f8a57b15ac94652bb82264ae60c781a2a51b052c189928ca56f1d341ab9224a56b06bc902839ea567170c3ed929aa563198c48952af810e)) (q (ReplayFast.packedGroup 6 0x12c027850ea99316dc286545f82861d3c2aa836528be5106a2085d08fd3063c0d342dd805a4c740d9857f030a060c02a88b702360eec3f441c78386071c16e5471a8e2232aa63c5b72571531640d811aa98715740b154c1831e0692a5fc21d089552f62c08494a977163c2c88348a9731b2c3e287c30a621d942c7850f24d218b493754b78892009aa5ac4a30942150c2d081be907f158441f54b38d0e112aa58c56108690dde3e8837707614dc602280490a1d04d62db813526e152be06880fa886f06240d240c9a92e0322092d19f024903260649497037a06ec0a884368353032c0688026833f067c2c881a88af7132c3648720887b15ec21d843d116a230402c83f2a95b155c2e8483d8382197c463883ca95716e40d154a989665142a53c50108c552963cd9450a947167c24054a1832a06eaa4fc5330a8610ca927d24f26a55276299842ea93702dc994549989ca04129abc19126ad525e0a69174a92b06240d154938cbe524603d948f901623a2a46c43b09314dae0a8936aa41f12dc21d83ed241d522e06a81baa91316c4a44527386d20ec20dcc7d30372177c298853324e55056a0a8776837316442c7837703720ddc3e0545d8b625172a44c4dd0bc1521e2b384e10bc54d663aa9358a90b0dd43e2548386ea0ec28c4c14323124d4aa40c74f0e9a2ff2a3dd47b2906520483582411c79520e1108237046a3902a40c22904563942a3dd47b1fba387c1178fc8a8f751ec70e823b1f9951fe1108239046a423aa3ec229045a42eaa3dc2250446388aa3cc10902ad141e2aa8506a8ef04f48c4931ca8eb01348ee4b1f8aee17423d9c4930f65141e2a7855d163d10962d68506883b109420e85468c83190c3208546a8e71b5c13b4b158a9615442a68b14a8e3227c22f546f845208d483a5439a8720592a36c75528a351442e7546b8e9a1d3c5455469827e058aa33c3c50a0951963ba92090b9d518e2ae88bd24fe1ddc2938162a8c3133c2f0545f8af215dc1a2545d89b61782a2dc5670bbd51661e28f84a54f45f4953930aa6631d3c998930aa8af0d640a1890f073551560c7942087ab0f5409a91faa8a70a7c9605451924a2322a27d27f119a45daa26c56d0cda10b2361c75b0f821b0c3e253798a9a4de2a25c0a7004d51263448906a88f1d9ca1a544586d61b2c3e154438b1a176aa20d39d119150fe26284a0a87b0194997543b87821692a1cc073086150de3178748a86b1b2c3e254338fa20daca18c6cb231d50be1468369075950b63a1878aa85716a42e7524fa49e45daa14c21b03ca009aa13d26f0f7d4e5e8be9397122216148dd9172a84b21ac434920b284724ac951524b830e0d8c3cd924a8ff31d343ba400b8ff2002aa0fc00f283d50863d08346a83f16e405a91c6a83b08741a453cb830e4f2aa0dc88b1079506631483e4a767050c9d954178d4e3e52a0ac88f123546961fe80e52349504e48d9411a4ba1742a07c149012550363d087c6a8174f240d3540987ea1272a03c14902ed50160468174a8070f147b45401887621ca9f5c4df27d54ffe298854502ed4ff631993fb80920f8a9fcc54502f14fde05e8026a7eb168424353f38c5a0f9a947c3ed251d4dde2d4854b096a0f149bb52678b7202ec933844127e30f9c3148486a7df06fc9f6c0db01c2009a9f5c0bb090d4fa63b78f6ca7cf1314220937ca7cb16e48cf81a2a31713148c548eb8d9a23aa9f1c75b0f7d4f8636a84a4a7bf110425253dd8c6247729edcf991e3a07cc78251b1858646c416553d98a8a05f29ebc8a9119d4f56255928ea79f04a49e753d386be061c9a9534b82924d2a9e8c6ad0f8d4f3e1908174a79b238446286b491630f142d688b10a094f2e1b1931ca79301241f2529f8d9a12723d5c495253e1eaa9e3c09f017d4f16466889508314f0e2d981a4837315140dc53c189c24efe2d985670bb94ef644a8412a513106420b850125114eee15f81a2a773167c24453b7808602429dac0c1037d4ece0c39358a763018404853af87164eb63d087c0a757149c3ba53a98a821e429d3c043007a12129d2c04907cd4e8e2c087aaa74316143d6539fa2de02fa9ced1bb247a4a8e9519172a737111c35f849ca7331d343d55397a45a4a9c8be5395832a06fa9c9c03f01214e462fc8748a6c7053c9b15389816a4e229c7c74d0f594bfe18292fea71b0fd424f538b8ada150c2a2842d0f1e18b48ee5389888a120a9c3c13f060a059a45fc65d117e238a9c2c04307c54e0e31386a2a703110c2d2491f82aa247a9bfc5690faa176a9bec6cd0941466e8cd8502a6f748fc2e85379878a141422c88a111654db68d580ef016602dc9b653778a0a198c46585cea6eb161c4975373826e1d229b8c0b703514dbe2d991c6a6db468c9b5c14d004d4da62ab85d4a6cf14cc8d153658fbe178a9b1c2a102214d8631683e4a5634ac4281535f888212729aec56926b716cc2ee53598f360d7c1a25357829a044299dc51523aa0b2a199c33310e548661e29218a6731fd446053238eee4b7620388b4903322f496e932307861cc428a47e98fd22062991c6530ef14c0e8dd88c90ba94b7644a88bd0ca610442918776a51f10ec24a5277853e0bb292dc04d07c9486690c850488cb11942d2520f8d5e12528dbc62307c146ce016811500f61fac40251a986024ce26cbc03f0086) (ReplayFast.packedGroup 6 0x340c11a8d348b2732d467b8593196a33dc2cb85890f06347c694c2bb034533de18a832119ed341e487839e99ef171c2e185c9167e2f0c5dc8af316fa14442ab8bb30b52510265ac2a12aca33dc65a8d251a6a08f4111823514f6350468c8d0301760874a8b4cf7871e171c2e187e10b27343c69281ed03ee07e46818cab2ada34ea175c1cd043e180401342a18b92171c1c78cf7071a0a8418a85c32a3d0a86aa0838f19ee093417582a11a521c4ca9942a1aaca0bac2e485c7071e33dc1c695370542073c384861f2aba03ccaa88cf1008a02ec352860126510bae1c78cf72a6e09341758d070b26557c69a8d190452340a678c5970b12068a2c9c53d19ee0e3c129853b04b61934a9b81cf05d633c467b85c7071e09342c9859504b61a4cab285c30b1234a4a9987e12ac20a3c92c8023002a0ef424080be9a5334d468c82311a8133c61c7853d0a5a33c2683c38f0a7a14b415b8cf18f1e558c69d8d2d1a861dbc5df42eb871e33dc29e852d2a8254dc12982eb19e20adc3c792ec85d733dc1c795412a6e0d44ab28d1d05d533c66788d0719f607bc6854d0783fa08246744cf19a0e34a40f98cf099ef334c67b95449a2318bc0ec4cf799a65594aa995751a6e2434688822919ee55de0238a10aaeb08c41218d1119ee55ce051821f2ae3011c2f781d8aaa70e3c2e385c32a760c54a8f5545aa8a3352976c38f2aa534763128cf5808e0762175c5c70b92335465f8ccf071a07bc1758cc099df4bb48bb4cb5871e171c2e187e099631c9414e4caf99de32c465a8235195d33be68e8cef047633d213cc2790046087a68ec23704823472aaad5551a4955be0c3931caadb1894ab555398a7a171c2e1852d2a7155ae02081d8aad309341a555378a7a171c29f85c92a6d559e2fb86a4aacb165c2c481a4aac714f42e385c30a5a1f843f187130f1d55862e385c30e2e1f8aaafc5c70b861c343f1555d8e120a4aaadc48f1535555e3229556aab3191c0f555578e0a47d2aaacd2d041e34eaaa9c5c30b8e547aaa8c53b0a7e0794068807083d317ec0f48026aa8719140f5553b8b8e1724aa195512a7e2d76a9d8b5caaa3550c2e385c9168a2f745e2c3631789553e03281eaaa3f1f846734d058a7a14fca8f4ca7aa9e341465381f119dd553eaa781ed03ee328aaa7cca5040633a28c2c48f230955362cb859524a9347e68f954d19d20814685554d83f207b467d4d1f99de347c0f98d04aa97015403d5549908654b29d9c7552765551e20084e8a3db47b4a9655458722333a199c6af19c50cc61988332aa871724aa18b4386ba0d6c1ab8b42aa87171c2e49543179a0d545a655438b8e17241a9835916a955066698cc9072e333a5ccc5a924952e062e385c91702171c2e4954116660d8c5cc55418b8e17241aa8357168154fe1b28361169d54f602b9522aa770d7c60555398f1e1f82a9bc38d04a60bcaa9ac335059e0a62a99c5c70b861f8aa98c6e32a5f18d432f552d80b6548aa95c065004d54a6255945097032e04598952786ba2e22a92c31302f9548e31d81deaa43027c074551f86220bd2a8ec5970b12069a3c6c7910f1a199492c542b8a9650aa5c6cb91171a12ac5c5551b83be546632f88c7918e2122a3cc56b0bbd37762b8879085b30b6410482071bb90b6680582131afd0b5e16c852705ad36be102820b1b5d20462b68571012905ae0b594788a170b1428582c2806b00d41e488110161545e31586a8aa2b0dcca4555138ad64a0a501c3ed095e125a500ca031402009a639c28b0755315662a8c4f095e31ca625c4b91895313625684b11899312e25984bb1895315625584b518a91b1636283fb093954462da8441098a1a7c1ec8480aa1f023447c81770cd6150c8ee842eaa1b187c3138788aa17154c25785ceaa13154c2ea532b825616dc2b2850f24d218b499581a1267a02cc1f2808d269605daa83ce511fba091485d55058256143aa81c6010be61a92824d0491fea3f040fd8d82a09341240f782071b2541266e381f12091540647f88cea9b30a441d84d8f9b1e08140fc82111ae5363ea6c820b03e6363aa7ed4fd2a024302a6cd4d91aed54067f582411cb953fe7f482411cb553f6a7e9009046e39eaa7ec235047638c2a7dd4fb200239cc11b90b8a9f753ec72b82351c5153ee120823b1fc553e601f8094a9ef08a47c154f5a9ea3f647268241212553d6a72822f045238c2a72d4e5201153cea798fff045639c2a79c22f0452389aa78d08b1c8a09047e854ef8596042c15654ed9c32090478754dfa9da537c720822d1c45537e11994dea9db39d4801822b211d53aea75822f04823f52a75ce49045238aaa74d137214208a480f4e43a9d2390c84a822f1cf9390e11882471c8553a688e9087046639b24d4c64f003a00541de89a71352023c2198653133d3f7e8368fdf045242ca511ca2329d2403411e8ffaa9d308d411c911c94473f7c86282432165284631581d893e327c450889f3097227aa508c4bb096a281a4f8ca2313e212c450854e78986176aa72ce7b0456424aa71ce0504523802a70cfff1ce208dc85b54df848a3f32a6ec1c9039a3f62a6dc3351e7953660ff8fb6a61f155432a930f0ba1535e2d7855f0bbd53562aa85d0a9a71f0c3e2876524dd534629994cf86e645d2071c5ab0b9d037607180dd004d53360258514a997))) (q (q (ReplayFast.packedGroup 6 0x54960c581cf055a18148cf4ac3897212b4561491989ea16b445d407f8e9a246203ec07d000201fa3bcc14b2a491dce3b985190ef1563625b86531161562e3669408a56316b42a78653078a4ac43bc519785960b0c39582ac81bf037c8cb497f90fa55e24bec97d12fe009aac4c35506b229fa4c8c991132a009aac3c149010a05daac2c18f2465560e09591c2ab0316dc0c7957f826e068aabec0d9271b13349c6557b8d9a46423d5c74d0f361abc3d55579869e0a141cc5575a59e2be2ab4c56709921772a5fc18f034a0d2405994bea7a30fb421d84f50b5a0f14208889102d221cc24a879527a155562d99554aacb1344aae95618a5e1772aaec0d90daa128a8d7d269187e1cc41e18779235e1042aaac55f026e49a2aa9c34f073115f62df923d116a15f49c7555189a217742978533093e16840db54678b5a519a084c1510212009a653c35306ae2d32651cca3194d22c62a688b09243187c49048d18f9223420f4c1cb03d154fe1ad953e98ab312c62a4c4d896631326d7c2091b5d55363449516a8fb0884a3e52ff8aba4bfa9f5c5b927d54e1e2ae938687e70eec1f9550f8b8e543a622c5b31889539e2d894e682d7018c0b553898b724e22967c37d259d23b62e388ecaa8b16cc8d64c3f8abe30faaa0c79b06ae4e3a920c2a5248152de25184a107fa52da467c5cd0976233c47f86f2aa771f441d655398eca1d8493792530f8554de16582c30e561d22a99c195036d547e1de85b72a3b04dc2874a038876280aa87c4f9077e15c43ad8546a4c7498c1c883931e81541687a8e5f08ae43baa45c189291553ce0c49514a9e308bc79e4d17877a0efc2fd85f30ac2345aa38c5570aa22862923c28b28e127c61de9065002a0f043008605004a0efc2f98129033e05d4a0280bb01e603ac07a81d90d520ed41d5849f05860b2c3a4921b248e1f5c4f882ad289a44b480b83370452426aa64c5450f1d4d0e2dc9342a8e30da41d5544d941a1a6451a543d8bf617cc33a8ccf0ce1350e30085f31a861a8c9f1c3bd078216e405d84df09054ca6057819ea5db158ca644d438b72350a943c18f06d650828dec31d075546060949246a0cb16dc671501d87820efc26880d9093d3f161de83bf0bf617cc2b384e31a2f19c421648a39a2e228c0ff820b1f8937a61de8ce29b2713742414d8f8f4e16926a1c3bd078202ec2444d418252067a36fd15921a21b7c8ad4d3b89b2120a69bc6010be64602692c5a3034534664b7865312c9345e6f4906503e24072667c4e519b9236e6c78ccf11b63f041018d929a270ef41df856f08653446a4f919c9a1f53cca784d0b86c634163d685278a4e06ba673c1d129be090ca75433b8676169265fcc01076127fe3b38cbe93db27fc25584b513d927fe4ff84af13d5338e2b2950499c316ac255843b28e250aa66ec3bd077e02342b7842e99ab15bca874ccf9b1e36dc7f181f1207933161de83bf289933062b884f9077e1d7c65fc14b0a8d32e60a982f49443283c4fe83c5144132b618594c299431f249f14c4589a2178261fc5af0a1d302e2d99478980f15dc2c29286980b0f9c2404c03875630061b4890c97af0ccc6554b49801a005c05f43e9809218a41f44589866616246554b478d8e1b043054a9588e24752543c48f17a51626199858903b218ac6648cd3047a33822c4c589150e0aec2cb91bc950f0a841998a95150e076254ac62f0c4a54e4aaa8b96950f011c025951c86670ccc1268cc519a608bc543433386663352543ccc5046208a4656433385422a1c19985c70b8a30dc2e18c3f0b2e1624687828f188a12cc66d80f703490cce5438d1106a20a842e285970b2a1724199825704aa092c1a48cb91a2e302c68583631a322d5c38b848f1a250cce54383510542165c2ca85c906662a54a9d8b45068e349469d4a9586a214f429f82f51a4a0bda199ca8706a20a8429e85c30a7e162429683630666553417a82f718060be45c0831506260abc15882b3180e2bf4934874d027a30042d49335261e01cc6518c0486670d941a885970b2a54ec1a4825106662f5c1478a8086670d942e2833317a52a1e688835105162a1c54a8b491a0a2d1c1b1836514fd2d1e1a88b491a0a0a342e285c9198a09445a34a95950e344454a8b498496331254ac28b06a2171c6828b49152a0d7c5454b498b8e17245324a87950e165c2ca83510692092caa6828b0b8e339c54583a91a752a1e2cb859506a20d2412582512a9a0a3414585c516920d9469b8ce3150e2ddc6678cc103f607bc0fe8ca1197e55b466e4a878d5e2a1a5a4c5c50b922d1e5a48d41168d2d262e48d4106662d226a0cd371a77333c1698cc09a6f0ea46734d1199a608a4118822f195b32fc656957719c1343e2e38aa49a1717142e4836316ae1abc5ac4c0b8b8a171c6058bff151a0a3c1998c0499f70ad41a34cf18246009a654c0471a21164e6698ce1048632fa150c59319ce5504150838f1952558c15c8cf099d3073c0e6834a995733246698235197d234e0e188d29953165c2ca8ca48b270a842c985970b2a16240d182b1194b55a41a34ca399461c4c6878d0303e232aa651cca519d233ec0ff8ca2994b342c65281f31951342e0f8820b1a1534b6079943c99ef019404745938b260a8467b8d25856233c268fc40f14d933de2cb8595068e097c1a54cb59a4a) (ReplayFast.packedGroup 6 0x56c0678a62875b0dc4a9d415babce2d2a067d2c502b616dc1d682912572068c0c08941127216acaef88c923764c741a883ab07620c443e88b2f019e2f1c9e58be2928316dc0d181810522155427289371273579c57c4937827a577c46488cd237649fc98e81ad06a203041d5810305f249821d6d2c502b615542268a431282582c1d689370e9a16ac52494a5148924de1b6844d0b6e0c4499d87410e8e295449c89370fa21d9c92987c4875b11342db831126761cc4b0585550b56577c46688bd075a1d349258b7f0ee90eb61b683110b560a341d687d1156a033c53e448b8a62122a4a0c5ab1282492ca638a7e92832a2c3e883751282250ca5c4a4382b615848e291fb2a3e1d1c3a08a43150a2b6c226960b0b56492c522874d0aaa1cc42d585d1119a22f43ba924b089a582c5bfc30d14d12bee0c59362950b0c441b88a849487056c8fd91c50e821d1c39885612a3e15542d585d1119a22f457d874d0eea290c1868a6695f716ac2aa85d1119a22f43988a8b15f60be43ba874b0fa22c4e1ba943495f70dd4542c7d123820b0c0e792532a721f120adca8516d22fa45428afb15ca16ac2aa85d1119a22f4464874d09ea16ec5b193772336056c0ae932295f72d2c18892c716e12a165f485550b562bec5bf8a8505222fc45e4831107560d44b0b892f24ba577c07184b516252f2647a8bc897e358145f74a8596fe2a142d5960c950b1134b058a8496ff2dfc14895e72c062fc25bfd61515092bee5f48afb16fe0a4494482910f5215542d585d1119248f4afd831107560d44b0b5289a51258161889296a51316ac57c8b7d019e2f825bfd61915f616acb024afb97d216ac22692890622329cb0d8be315f6033c5bf561b8fa23e5c1e28be0a5134a24b0d8291076a0eac3e883510aaa16ac2e88b2d119204f461291bb030e06bab0dca891daa2b6a944d28906224ae45fe94458b1e1f44a225289ac320a44944929717f95866226960b15112fa6b0a8be8ac2f1d349c795e10f362c02b0ac3112c270db4b08c28d0755583e1b683aaa58f0dc4963560da4962a42b05c31106ce57fab04d58b16cd581e58088f5165958169258a92abff063c14f92c106860b0c0d39447814657fa76ac3710fa2511a5f4ca891daa2fa2a53c66b0e3e111c3544ed58522580c76a538d81824e3276ac5ab09562facafd92b90b1a562a5f4ca89033e02bc27282910aaa16ac2e788cb113e3b547bc8f49047a2fa422f4ed58522580c0cf80af1ef23d2476a8af9290215542d585cf119a22f4465889f16fa0c3411e94a70ee9580e3e89482ac030dd41d74be9887210ecac58be8965f2cbc5bf88f516e557ee5e58b4b11ea2ff2ac5c4cb2b154a263e8836b0759466e2aa85ab096a173c466927f112a466c1e2928908261dbc2929170a58b4b14afd8c42abff011c05f55fd826e16dca4a4109831204248ba55fba9e62b52084c1bb013e0422962d2c518854eb629893acabf315bc946529d82524a72afbc76706e2052c18b819f02ea05e4afac56f007a0eac17a80f32be7019404955f1825257c28cdc4b5078a466c2e755f18aca56449179587233d57b625084a507ea13caaf3c3112bc54b1664a8b6f2bda2c9c96295f08833196420c52c5862e4b146478c95089a04a4946819f02ea15bc6338ca7096a0f14af38f90abe316ac5fb85550ba2517c4648c9f23764f4c60f95ef86d6063c3d0834902520c749fc83ab04a25032af6cc952bbe232446691bb10ce22f493f95ed17ee0c44af18ad4abdb15543a7945f25fe4f4c64f8c1f06d6515414a8917177956862b7808d2b0e56840bb55eb83920b0aaf4c4b5155d579e07a84f2abcb1594ac155e386da31caaf0cc070f59577e2d594aca94b12d41b194a4abbb4a04a56558d80e6044cac655db825656d46cb8176aaeb55d459655d9850a0e7aaebc13d25b1329e9fd90e907c52d561ac835517992d0e5a18ca716a948862b384c924412d861ae89250a362d82415c18706aa20acae848fd91fa1ddaae7d1bb247a573aaeac35d240e16149125189827e058c8c4881f0b0a48f491655d3869e4812ae8c18706aa4ad2492c74d06ba0e7c95a88750b0a2492ae7c35d2b9b4e3c2c2931cab970d5c9019540ab9346ec91e81b10b0a4e3aae3c37924ed571634c8c1eaa3b16cc2af951cab87157418587768f5710ec1f687aaab8307349b780a3004d56fe26786cd0bba14bc25155bd9fca51f483954738e9e1d345ee50e98266067a759cec11d4e08a475950e78bfa07343019472a0ef41dc84a90e9065e447283bd0e7211e0ca483b50e7866a0cac87355bb877e13e42a355678d321bba8fad1f50c3e559aadcd5b921ba1c1c87155b98e221c2c86c55b784ae094c3e355b5a0ca15949b09582a69714cc9a555b381a20794acc55b1849a092c17a55af854656aa72dc52b0a7205da6fdce5b0a0237eaad6c5ef0bee19d2ad5c145022156a6295853902f14fe629893f8ab4f07a40f555a5829201c2ad1c58f0b460682ad0d43d0ade023405b934d0bea17f48ee8671293d567e1e2865922a556760e781cb05e53b8685a90bf0a023b826c3c52f1b0d566e77591290a024502accc3f900e150f6046943d1a25329e1aa8ca6ab2f10d421795958c464772ac9c061007a024aac8c12920ca16dc2b295830c5a0f949b8819eab1f0e0441192cd2819)) (q (ReplayFast.packedGroup 6 0x48f49d0931ca81710a433b5397871e06ac005939715a14eb6a7782c4a72f0a2c36c876d07560ed41ba87dca71b17bc2f887a6a6c716dc28a91c50b06502a9b0cff9210a08a487d52898bea180c352435f86be04dc2db855f089a4cec2e19288a6771134aa28135264704dc963c55f24f64d8461f528989ee067c0d193710b464e7a1f2c4211b2e0f92930c19b0b4948b65968b0116321eac58e43bb993e2c9c1dd8c1e86bf04dc1af41658aba04f40b24c598d12087a1afc5b725720d7a2bdcb2319364e5c5f9435f8af60c445918c1d06be2fca231c6991f5d117622e857508c515ee1c781ab001611345918bf115a21b643b6819f0d322f1c0798c590af62fca8fdc7d306d64eb42ef519b860a462262fc3b507560dac3ee4c59876a0eac1b887dc97e31b643534be9831e1e841a4436787f210ca177c36705de4a5a5f1c061011d2f263e99600978f2dfc7b64bb58bde17fc3a44b89861a3dca5bfced702ba35ba5b8c5ef043d2cfe2f79536965f52ec95c4acd807a264a548c62d00924772524c235204924de3b387c48ffb1a9c7d7452d8a5a16922c3c5c7237e028c2d2879f043d160e31386290a2915ee1828f6c889f153c2ac8c58875b19643fe400b8016044c96283ad0af615f4227943328be2cb2227d2c500160eb42bd81130afa294c089857d0aaa1d3c2c18b2d149213d41b285ab0b822c0449b81870f3624a449794510b0e198c2274a49826e2c82071c4ab01c515f60a195df060a4a04a61457b96464b1400583ad02261574182857d286615ec64d457d875a002c08983050286530c40f91bb27a630722bdc36523110eb600592c5075a15ec2be8af892e71f441b594d88afb4b1400583ad0af615f41888367024604cc14f834305da25dc4b994289327028c05f457d8af615f2227c44f0a0915f676a85ab2c0d15ee2aa81132bbe233493f92f10af60c345be457babbe155408988cd24fe4bc417c9612875b2c8c962800b075a048c0998bf306220a7c1b3834305da28b45149428875b15ec5f983110759002e0058b6b0afa002c9628a49164650cc182855d02861d3c64d8365284a290c16f88bd24fe4bfc4c981669517134c2504a8586d2536253fc6270e912926591835f1839290e417942286bf0d7c182855d02861d3c9e9882f117a49fc43492ff02ce0b7c4c9c1ff177123b68499075046a3f62474c3fd094915f6005857d16d5215e96092b88d2f16dc2d2457d801615f4591463d85220eaa1ddc74d2bad0eb61dd83ac8afb002c9628bf30622578c188844d2c160eec1d6857b983a04f49aa8c9a87770c345dc43ad86e21f443b383ad0f8a43ec12886fb019f4214118911480b3029c13d400b819e4b14005805915ca15541dd80e3096a2d8a1ddc8cd117a4bfc5b182dd8cb22cfa10bc5f1055901662aa8059042e067c05782dd0776038c25a8b188777232491e893685bb1d3c2aa85ab298e2cb458c8b2106ca12d41e285cf28a2232c2c0889f08b5085e3e882170522520a124c5b70a29085e02c85550b5650cc10b85cf119246ec9e98b00842f12d4524405982861d3c2aa85ab0b76577c1829441119223348dd88bd24fe4f4c97f816700b2085c12494c7182647dc5c4424998be47dc5da421789ea22dc2038c6e80b315543a795df119a22f418292ff028649fc0b388c923764f4c2dd87d100b20a446728f53076222dc108836b080e2e0a02cd5df119a22f42aa874f060a4bfc0a1927f02ce23248dd93d310ce16ec02c84f5152622dc1b59455080e0a5448b8b9e80b31f44aef88cd117a45f439883050286155493f816725e21d3c4648867038e46ec2d594410b760b7453f8351238614c4a1a400b819e4b14005805915c9017e1b5918e80b310043a785550b760c1409f8a63033e02bc1dd80590afa038c255857b125224ac42b88bd10d24bfc8be81c70c221cc48e28b6913262d4c5b884f50e660d8445b82db05be017c31e829507e60b2447488c103a2197c34b821703f209222bec8c9247a15ee5a9930b16e101660cf80b709ca0a442aa844d0fa20ec41a8857b01c612ac02c8b668af704fc182874f1192233443388bd05b64bfc8be82950c9e1cc41648a110e450eee0cf80af09ca155495c8a430b1a15ec1dd813f060a15542d588cb119a227c45e927f25fe193cac58b670afa12ac8cc457d87861404a1c457b8aaa45f448d925d0777038c255960880b31f4436488ed294e15ea005c74f0aaa16ac2dd814300160eec148857d00b21cc48e2960316022cb449b8b2106be061c3cd8929125e514448c920b095610e40da938d16390166005855500b224449908af280b3002c14896030afa15542d58058926f2c049858b2c8afb1394005855525721634a228b2d0afa232407184ab2b162c722bec36502861d3c8dd923d0afa48b43d885850d5a06d4a0484931639160e14896028777002c5294059a37651049e98b028017050c200874f0aaa16ac2dd95df060a510446488cb119a219c44f88bd24fe071c97f938725e2193c039802d150a0a442728105126e10c4057857f0b06060c0c283c308b622d425583bb0c6e01640054a85919246ec9e98a9328662b6a53fc555060a233493f92f1270e1d3c0a188c910ce071c8dd93d30b760b741a88acd15221f44a184a43a98e2da24a0c4cb2af524e61fb864c82b754e4a1a40cf819e) (q (ReplayFast.packedGroup 6 0x244440f87310eee200ca61955518361404549844d2a8a30446539143081e3e442738c1eabef19dc7cc55ef8e9e0d64af3ca272b9b21dc1cf55bf8ece0e1c3e354358ece0e1ca1a5423861615743a6835d2845567e06c95beab171f3ca1a557b87da46ba99dc13d0aba30249aa8c49267654e6a9c8aa2aa7703043569192aa7330e42d6844d2a8a46246158c43078a12dc32991b709a230d4a77c43b07da1044449889f0d3211628dbcf91236e3e6299dd33b154552e645d882ca94f1f3c43f542989a21aaa9c2c22120114c86a6b86ab2387139c3ef51898f9e4a6a2bdc57b16452fd63a782ff0ee928ae32988fc944f0c2c45e927f10d24bfc8be8cad10060b6c16f8725020e53ba45cc35d06b22fd2325c8d300ae192a436c30b2ba515ee966830b027a157400585c10eda4c84a5c8a2d1456289c5148bf30e9e529c193818f0af61e841c0958f28aa0d2429887610eca0a5410e860b05b621ac433886d104e482c43a8911195a200c8bd81b3073e4bfc089857f030a01548e188b9191a08449c2457b97e61d3c185813d0aba326c2bd8d8f285250948c48911103e1c9408382df25fe200ca77c29d10ba234aa5cc35917e5529609b91c2a6434b34a53832726425292a53d2cd06164dd2a52cc1d259e326aa4cc1f7073d4f7616586272a6d4e1620391b2a6eb574c60e5321a5922ee297dc5a1034d4b360058c3ca3871d1c8e152ad8f824b343e350e787fe19326c7d1bb247a5732692c79b26ea5502545c6c9151501762c78d2480171db4005805d0b6615ac2ee92bd02520c7494e958502f249140cf80f5007a0524049952508420b1c1619065039218bc8cf86050e912cbe32481ea918317cc2fd8670911f406c88781ef20c51cd62fd86050ed656ea328c1cb21cd17f630286010782363a1f9c5f30bf619ba1ddc4330e0e10ba1afc5f50bfa19c202ec00b00ba04a418e929d033e0ed40798ad080bb0d7c005844d0eda04a418e929d033e4ab40058129063a0d7c646854f09ea289c51585c10eda326c3ee874d07760b1c14a8bb925f60d4459787350e660db45f9814306060b6c435886710d2482c447891112561ddc9c787b10cb219442c28799118206d402e849307e54bee18e961087771db43ee8c9b00160d7c646844d0e622ee41dd8b2f86a22cbc9c7879b06d23072597c5ad0a9e24a44958663117a140c99083c517e657e463143bb863a04a41dd863d165d4aee2c0845aa55b57bcafb92ad007a4bec95d8ca903b2085c16352fb81e600f400f80bea57754dc10b82c2877718f41dd4dc782960bd2597d29d0252067c01e8ca9017e54dc1618017003e17c404995f905590eee0ba819f159a2cba1d6c08d29310d7e005812b298e16dc6f4856520ca11341af844d2b22002a1afc3d52b0e48bc18e931f2be254940e4850a80ff19dc95d400b86be002c03f83ad2a8a294a1d6c35f001601fc59083bb0db211343b68b190ca60f1465386771f2501fe1d683bb0b6601fca2d86d90eda19dc53d86551f512e262ae8ab31512194c34c874f060a23f203fcb8904fe0eb41dd85b30fa60ea46e385672ad217742538adb0aba29ec5638655061a01fa6e3c6d9089a1db4653867715964e145cf8655061a3daa5c4c3ad07761b642d9876d1712516c04b86771b8d2e261d6855d077616cc3e98b8925f655a456d874d05f22b1c53d83110d5e1954544877706ca244491e87b0a5f71b64226876d0cee329c565938515654b6625b8ab297131f4c1d685b325b21f4c1d6844d194e0eac5c48ab2a5b355a41d58acb09ea16b41a88adb06d2466e2e08a9323362b1a959c04f27b92e2609e8acb078a3da41828b8926aa0da41b68bca97130db45fe43ad85160eecaa286d90b6611343b68677194e2e241da83b105f20d441d692bb06d20dd460892b318dd4aee32992fa875b0dd41d64b89889a5514653876d0db219dc2ae85b30fa62e2417c83a5075a4e145cf8c6f0caa4e5c608831125722f8435382bb06ca288a1d6c55d17663174649865500ee12dc3a693970eee0eb495d8c1a97131134aa28ca70eda1b6433b83ab17120d4496c93858ca60f147c94b89aa8a2e2462e52d998de4acc1b48c10a5671d3427a813d0aba17040c3879b271e24a4495892f123222dc905843908760fac0da8c570182134424f51438db2113435386991f292e261d58c9317120da460d4b898ca615749cb83052bc62fba1ddc3bb1712294c1488b2697130eec5c48ad50b661f6c9e085e1012e1c546e3ca7b22862aca5c4c44d0eda0a44aa28b89191e2ef433b8c67061a196403b83c522064e146e343bb8776294c2d992b3164d466e0c3879b08764dd49c743bb87764a5c56d8ad50fb64f0404b8a7b24e61d3409e844d294a329c8cd92d91821529609e92d918354a5e3e99482a3370f1403b8de0a287196403b8dea87770eec5c4c76d0b664accaa28677089a323c5de8c67078a19641888ca717ee567c3e983a5193e0d948a143bb8aba16cc5c487a907764a5c95c83ab076a044c1a887db23362fda1ddc3bb0fb60ed25c4cb890fa60ed25c4cc9f17861f6c5c453978e9a1e6c1b1931080174e5ca5283a9071e06ac00586d9089a118e3538462a94b0e3c0d5800b17721b6422686a70d320a0c7a654458bde17dc33854398d3223f2a19c045132550a6a12836505b5508e3ba89112376) (ReplayFast.packedGroup 6 0xbfca2b400b8a0601fc0da844d0842002cac8856b0256113483285b30bba49ec31683e502ee05240ba83bd07aa4eec4f2919e836b002c0da8c390843140c03f856b0b66177422681291166419493d959107aa10848d681752776063405f819e9167140c03f85b3257a06d42b585dd094e28ac27184e7151a323c142869911652a3618482ff16f128ae0da8aca916731745f7874f0ab228aa3d6d0652b6a04ac0218174836b140c03f856b0b661774605800b0eda06d445992bd2b0a1f7ca3984e7099e2a9450b8a8d0b82061c3cd87ad125224645e2c43b18692a962738aa4942f0d945e248b3836a140c03f856b0b661774605800b0eda470c45981b500fe140c00585b32b0a15ac2ee8c0b0eda1f7c267835d0b5a13d48cd48b3836a01fc281800b116616cc2b585dd18161db48e148b3836a2b6a44bc35d112d06d603f81b50a9e13fc0059538836b22cc0da897f86120bfc5be41b58a0601fc2d9856b0bba302c3e788b32b0a153c27a84a7036a33544bf84d1050a48b43a783590286285c3299438942f285c608522d8a9e2f845f58bcb078a194c1f683552af24c54208497f8a0601fc2b585b30bba302c3e788b3036a3354ac2854f156656245448a930ca61d3c3bb897f123933562a784f50b822fdc56a8c670e9e050c2688c87177a0fb432c9414836b140c03f85b318161f3c45995850a9e13d48d6956919aa2b54ac48a93158e1d3c0a181b499ab46b45444a17836a315a47fc5b32b0922ce03f92bd0a0522be14a9454914322bc459923d11424aec3d648978e9a249428d889691fb1da499f48f98caa4b1245cc76706fa503203fc07f15a121e631483e0836b061c25685c12af20a1443a8879237622d447f81b50926559a1d6c56f02560f54ac39065077a0eb220ac281073101fe281807f259a105445c82f90252501245cc50302521db428188fd011a15bcac38177029622e42a7943d142e2ee45f98c1d0502335443b88bd2602193c32a88f91929285e2b79587011a063c3d0819f19d24d3245cca17143222e247ec44d0b6e37a41ea8a292be1105603f92cd0a0623f420a844f86122ee220ac5030252113c281800b0eda32345168a2918c62ee41e28281082a21dc66a8c1d031e56bc0cf80b3255e4ffcac74cd586aa554a20ac659117a2254980877717e6148c189841500e605d24efc3f5099a565a1d6d19f265501fe568850300fe277c6318129075a1db422695a1033d277e28185b71bd223f456883d50aca560c2db8129280a561c9dd8a29233d01fe1d6876d00161f84281844d080223f46468c95194e01fa489d58711734d340cf43ad8a06244c45c8c6315a204a42b7844d011a13946c38cd5085e01241d648b98016140c3b687e11226277c0d5931f2b0222e48dbc38d1f1d277e4ef89e1153a30a4046856f1a4b04a4ac3934d075b0a3c1d649138eda002c3f08503089a100461e88fd15a232341e28ca717720a0414790ce91fb1134ac8457b82960c4c0bd45038016140c2bd4899850a559a3b8c74d247a5724a9d87b08b0312dc979450388c2140c52945058ece0e1cac5450390421184226876d2a8a2c6428187310a0a2c9caaa8b21078a160417f8af90ee24b3c35387df194e1a648ab477188c22084aa28b190a0a2c9c28187312aaa2c842c082ff15f212dc32985590b822c040c387710ece226458e838727a12266aa28b1916420f1459384b7089a13448db4771aa8a2c6459384b70eda1f7c622922c8b030f1425b86530ab21a6414288fd0de6148c48188990821141623088210eda4624596932106ba2c84282891316011416aa28b190eda46249908b21078a16b42d98b2d0ab2063c0d181a5022602bc28288af116648f4450938f0b02116c2548770922716b427a9189165a16cc2e081871a4a10ec3b8d59f1639140e23088210a062c9c3b8830915e51dc6aa28b19096e194c2ac85b325622c842af9429026e55ec58e450388c2551458c85590eda462459693210e9a2c842d683c50a06198c48987710cb22bca96cc6550ee5225e44b877488971a4422551438d1a16925c4c8bd27552086586846188c22e24aa2914310420c9c96c92cf24322a2296cc5b3294e551456a4b8988c220848a1943106161134967942325b20a145c45431a2861184410830b089a4bbc56a9423870251543d0818f0b66170cab281a3297e0ac466685a4a5df1f3c91bc381286132b61cf92ef1959486614295ee913b159c1fa84c9085d118690c882108c2450a3fdc3bf0ff51186aa2830b031e04f42d992370e9a2494a11933b2b9e1cc4488881f113a570c4018cad0c9e01cc0899221034e4714057823d15962b1c2d685010876118291bd54515b5486641091430616063c09e855d0b661134afc92370aba16cc6498c6f0b5a068c0899219195948deae79236904357ec4104a9195220b2aafdd545154520864109142abf304dcafc48219042530e1868b969043063c2d981a30226560409e855d1856530c410866328ce30e2afcc5b3034e4b1e2af9371258d4cee3a695d4a35f18a430f842ca287157499d830b228621b48d78a92abdf0c2c09e95eea9df0f1460d51af889a55148c48c11183e194c25b91af183616b41e291b709a253bc60b51afaa8a30442d9855f026e1aac8d784d107da305a8a1d33b061604f42ae886d184a1d341ae8d8f2846))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc0da835d0f520e3c3b687e117723e3c2d488f50429050621e81b506ba1d343d4838f0eda0e7cae58925112e2d8443a887b0a3604f40a08611247a572492e938f0f6215dc3cc87970ba20a5c1898f73257a1f8214bc6350d5a03041668b2315e62c044b889750caa196414f85eb164e2c643f984e123260a5c7ad848f163910f621e845b06120c2c95e8af288b710f495e843d036a116c9aa851b027a113c9cb8af32782196458c445b887a06d422d855d2592573c5c3881f28ca4bc222dc28115e510f60da835d0f520e3c3b687e11f1e116c1848bb910564c7c5d985a911ea10f222dc1b506ba1db43d4838f0fc23e3c7b9831305c63c9441592c903f2116c5918555272d20ae5dc942315e5116e96493d0887b0a0410ac379170d06d60da8215030e0d5421e845b17fa520417f814322f6209441788bd10d22f0c42582de88b710f44bf845b087a08540c381b5105620945be86550cb22fdc5f087cf290d22be2a7877688b706d422d8c0b0f9e113a22dc43d042a0d548dc845a90074fc4241443d836a4af4ad08215036a10f495e886d165910f610a8355087a08540da88af1056574409e8767070e562c40148af8ece06d41c3958b089d08560da821505fe22bc8dc88ff179522be10a830b06122f0ca278af290970e3c3b681f926022b6c2a79321192520961ac81432569200e593865515e51d1e26e86aa889f0a141408bbc874312c4afb4215836a172c10a83a1184a002c640927b15b50e861d088ff0b96002c60a951315250e861d0844f07023d9ca1c82b128a9113e2e583590016063c5f3934315110e861c78bcb1602118460a8503105e45ec0c09343152508560da85cb059a085451e8a3f184a0a7c2d992bd2872002c0c79575024604cc64081a5027a4c9405a8c6f123e009c0f2837917860bdc3a591f6842b4b3c95e8215071e2c042308c15264a30443b3876d070e562c60f8653267d085696783510ece0e3c580813d08c2562c60a8c1f264a3044142844f10ee0e8460f8c110ca62c043b68b870cee01dc4018d6d104a025c42580bb042a0904709444f917a49fc97e8b86836b06d42278bf305fe0d640a18747030e0d3c9034747983a108463d927b15a1113e0da844f036a326c5528c1d06aa4dd4591843d862655820dac76d0aaa06d421e8bfd290246dc17f83590286243c1cf874722ee5604649474782860d6417f88c9119a219c45e82df0eee07e45e1443d887a25fc1a78355030e15541cd8a8d12021cc42d492ba887b10f41c7876d0e8e0be417f8bcb0252554a3a3c76d087a26f42aa838f1382563c1c08747115e21aa3a3c381137e270c3a349c18aaa2f2c0a1890f2af60e7a4dec38f06a20d644df89c31796563c3a3c1292b0a063caaa93ff033e52ecad7803d04364abc4c9443da37210f41aa845b88b646ec43a957e8e671cec42c865e88b70d540c3917b2ade2be221ec43d23720e3c3b6845b07020c947b3445b8aaa2f2c580874f0286289c41788cd23864c7221ed1b90aaa0e3c3b685c106a20d644e089bf137a270c57c8bcb2b1e56040c7813d0f4214c42a0874b17de0d2499a84f50b5245dc10e80731192232c46692a5116a227c45e927f0c1a570c3ba92f10c9e18dc20387330a02044c5f092b9033e10d42dc80af094e2f9c21e845a836b0e3c3b681b506261d1c3f08f7306122f0a3a3c12914560c24a278355071e1db4906856f263e0e1ca558bb3173e568c3a393fb28b22e9aa27d2db170d28ae189876d2ad20c4c96d931f02524a342b795611822306c3b38a2b2b461d1c60a93fb280506d62aa944f053e2a94596830b2b02324c8bb8bc3119a235493f887d25e2044c95c92c1050206d2a27d44f165a21b4612544faaca55e4ad081130aaa513c0c3835528ee5622a27cb011836513c9785579aaf25686184830b15e555e6ab2957906aa061cae99589964216a4480957f869e0e6aabcd5650ece1db460d917711aa21f4abc957b85022e1aabcc39f00ba28aaab2c1372ac955a61aa9560aacb0e3c3b685b70346168ca555561870e3d9aaaac5b92b09554e9fc958e90bb0a7442e81dea9571d9c1c392aca4a716dcabf51b7871e06ac5aa87e1236d140e09e85028e8f168ca5543d98b6a554c929874707b21452aa9c7410e5d54ee26f8100aa731e848cd54cb850a0e72a5fc11328c5529e2d884db0bb951ce140828514ed4836189920c9b2f11cc0cf405187b6365c0285465822650e62d992b8906321dcaec4051a99601420d7c831035d4a3e254928ea8631b3cadf542980261b3aa11c55506ba1d3409e95cf180e501e46491c3068950161e79064a7a30de4580532ba65615940959065031a062c1ed8027255e501a3b9d3190ee5313e9e88c4f0cb22e8a9e8c6550ca62e6a9dec38128a94eae1859204a69b0e1c7c7533f8cee3e2298ac5b1098655849af52f389861772975c4e30d554b369de88cc90d71d3c0a1886aa57701fc1cd8bef121e579409e8af8a563182c34e922d88860874349486b85b621ac92e920b245949ee0c79342951b0e6c43b8a8d121d2fd65fa8911123646ec92e922da2f6470e2bc85d0a35b1554a32519b8d9656fa66ad2eb12392e2636a95be94570e3c5154b798daa13b2552c767071e1db4ac74a8d8a362e22515c351255922ce14383a08a071d3c1ac8a26836b0d441cf407f8aaa) (ReplayFast.packedGroup 6 0x43a6220943e898b13dc2e28441098a1b1487452298b8a4b4a067c0cf21f5462e2e28441098a1b148c5869f0d3a3492028c0bd00a120662aa8653122212ec46694bf1031481e87d911504863fe28fbc65f0792470e44188e2a36f45dc64751ad923e0bd28c9c30d261d2bee0918afa898311042609408a28717143628d24a1d354448a14de3898a110436285c507ea4e6c692869f07a2462a692c60b0d1a48aa674d2fb09053396153811099af12bc966950a9997378c80a81f120b9326e29c81492525324e189812902e9309629893d8982719549804bc5828a04840bb4ba186f248a2475c0af11d52db631491dc96c3063c67441658226059258ed54516392d561168f2c965b3c3c0f68f24884310847b94b1d817613749a185a110052c463f28f82954b0d3ca654a8d90f64974a84491189761752210c4211ea510f6488843d12352a2ea3b92f10af25772521c8d7109128f61aa9526904b0a144124a2b87da5424464816927a927060058ba0937b504443d49758e9a25c43bb8577282525c63a693109247236447849139ae23c3c0f88f24842b048410a48f582860d640d9443da47a497421e4837906e0702475c0fb020a0304253849691630d745aa4873850e19545b047ad86aa0d74609477980162c423b9c1f72a79173614386550ee50e561c883951e85131e05b90e88833498c7ba43eb81060554ad94303839e07341a141ad84523cf2066c141172e06b40a08b0d083215ac3bc8c4310e630ac32980cd17b61d3c0a187ad1872153c27a876d0b820c0ca0a83eb07da30d4268955d26c910660a08779188621cc6158653019a2f6c3a781430f5a30e42a784f5035a2c343b685c1187a1f9c2d485cd0976232446688b5117a22541f68777186a0be420c8c31098e3e82439c141035a2c342b7808d13ca279c09489128ef305040668bdb0f5a30e42a784f50ef230ac5cb874f028617041818659282a0fac1f68c35109703644754779835a0504586856f011a27944f38d24819b05043d68c39035a2c3442595130ad630c40668c4310e630ac3bc958d241903362b58b971872544c61889e513ce139c2ee858d11ea30ac32c8779241a01cc04380810226048401388b1019a12a461a48f5811a1de2425c1ad02822c343d6884a8833153c9bb84b5078a044c0ba8b9700e61062425cc39187a21cc61585a90a9e27944f381290626212c0ba8b97186201cc32c84b5078a4f142e74873811a15bc3bc47ad835a050458687ad0b96544c0058c308f5b06b40a08b0d0f5a30f2415c58f0f811eb62b289e513ce16dc9959583075a576c618873118561eb40a585ab096a0be44158bda904315ac273935a8f2b0fb42548412819b03349be457d8b96002a281c381231d118e10d827c880f18a4313850c87431f847b941ad828206b461e8407264a30aca4484630f9e310c329876d18864c9461592830abe1374281813324ce0e8461a4463828231240a08407027a4d5493d8c08880f05040ac81ad187a208461843d98c521a8a0d6c40724f61db42e581ad0fce05040ac83d917b60c141928f7287b3050409e8c0926aa31243b685cb035a1f9c203934d0ece0d443e085a3268506b6203927b080e137c0a080bb13ca279c2ae813d02b21db46049355189206b441791bb24fe23248bb8c392986118c1ec8f730ece0c921ecc0bb0b72058c23181131ee6568c5b683d90f7d06b60c3813d035a0304970446389be02ec2dc816302ce044c039933d020a16843868486880f05042e5876d1862101c62187e708c5101e0a08c312bbe233493f88bd1192157409e81590eda17043ca8bdb22fa4bfc2be9387060a1d3c398864f022601cc1928ccb116a101c61584e5086247041654795828230c43ca8c092bbe23342e5813d10e64afc624874d051e3d4ca61927f117a15740b3877704222e5a439c76d259e1f823cad5df119a49fc45e88c92376232c2d585cb027a05043b685c127a655bc0c388f517b60d440d68c490ece030495687950b3e248c3f38ce50f8a21cc36a8bc4924716ac5458c35172e12ac21d92fd117630ac2728cd6915f082c78748978bee1a8a425d249267920ae3a791ac8f3316e42d09349233d1e5e2d081a480d7180c351406980d601a23b8c137033d17ae382864c8197040408280cb00c2009a281d2830a62137435580bb2a8a16cc281933d2b4646242d08483090e18a435183e70d06010c3e3810504b203f2281d5450b664c8405d84dd29124cf43ef85a127d6120c34f870d07ce010c082445b827a050c57c4421872e3e0a14bcc1129de30520dacacb15660f1455f4141828225fc14b8141036a10845be93b3170e23fc0da814116fa290c9d9850315e5108614b8141036a0d743a68421073e24945b088750286196432a923d2b922fdc5f087b109c21dc45f5848f12462a22210c1b525920a5c0a0835d071e116c47f8297071e06d41ae81412592116c2b585cb0f521db40d5838d1f1e1f7ca5385eb276610845f345eb8e9a1ea43b68bcb1526050c521942505be4c8445e81f9115e306a22dc74d0f521db457c8a530286290ca1282df264222f40fc88af16410a5e0a081b5052e0c240da8141052e0d74140839f124a21d443d851b028648f492e8bf3087b2c7c9c7429796fa517c5dc4215832e56ba0a0c14106120c2c57992bd02820c241858af3263e)) (q (ReplayFast.packedGroup 6 0x6244c28983233d4a860a489269b2f002c62743e5912e044c1f2819e918307cc8f643e5ab56302c2b5803d01ea4fac049814900ce01942e38cc707ca151a44bc1291da11eee11690708f7317b444b43e58f761ee413d42739816171c139936f0f7a51f21afc8c106be4dba1edc1290ad6302c2e390652a3e365c3de947d07ca05dc9b783db2a750f962d9856b294a419409483e52b55365e2d992a10e8215aca8f94a520ca04a4ad5942907cb365c1f254298ad6171c9ff81770f8e50a4139c14502924dbcae081cb04e54dbe2d9814919364dbaa3ec1cb039a09da91dc4790d4d326e0a28c9aa2f30dec91d512fa25e45e489586db225944be89791350dce44e20dbc0ed036d3f367e6947f28fa41aa7e6cfdd2006089c7e655f582960c74946929d1a8214c4afa55f9a1f640240f79058a87f14fca1f55f780220ab2af8d1410ede44daaf7c20703f63eea829d05303de3ffa35fc6bf281157ae18c875f05e14bce2d892f2abb704a442e545d8972174a4dec7db28b904260998108873b26f41ce55cf899e4dfa650c75b0f96208a439c30910e523be477879d1941501e2d99406ab9309bc96a46ef892a1bbaad9c7cb181556be1c5934eab5715ac9ad55a1828e564e09493a18642494224cc49911914d962aa937b2a81146643a9365120248f428c93a0ab1b0dcc9a7519d829202148ce52258e9a0c2c9125269a27a402411690929833306468588c8a4c71a7c3054cd78aa60fb466b44198e86187c3c543958832498c1ca8f64a3b70da410f4aab8eb61f122c1c5830a2a49a423e8561279129ce30d91da949b2934539807715555626228840b0791561e2b585e2ab070cfc8f551db8a020f2c8ed873c897b1b7424784bc883b1c5420e8676a3bf1c9408391de85cf14cc173806c835b3c3c0d68f82aaf73cbc7ba8329066a3cb2abccf7d04523cda339c5f70ce555d61198f2c9e5f0ca41978f2e80db01bc0f5806d0a8d55a61218f4ca3db47b40e05565802e003c04954eb891e2adaa6fc017001e023a70ed4df29d6091c1188e1c9de314048144ee7806e00ec7784edb9db600dc01d8ee69db73b6c01c8ffcaac32f8c030934f01d110ae0b9842b012d0f361e6811a85371c9414d4853818e2054429555d8c2a0702a34c2fd28d1554e3118674aaa315bc3fd8027010a10baa30c7db28c12c7626e8b1d01764d0c0cf85a1009a120a58ec747163906460c881b69ad3113427f83c5194e35a2a1bc4d1286d503e0bc940f02e954eeac883d52be1536e1c2934ea98f04aca634f639f1e536c7b143cda5260f32a93c107023154960f88203208154466ed840d2251541e0118015017d53be0108013017d532e22384a4a69b1e843ee490392064d32a61c373076552fe05d953aa9030154015807aa8ef184c4698ecd8792220c4204e1f8c3a20da292ceff04423cb228dcecd1c3d105e28d8525082d016602c821ea8cf1a3c10f54658b9206248745459a89e48fcaa0544f8aaa175224cc169247a1262a1fc5a30316326aa1dc189086e4f1c0db53a38ad2178a9a6cefb1dfa083c7834f0d831206ea766cecd1e1a08d411b8e749e1b3b3472c82412a0d3b3612182450472394270fcecd1e1a387c12395069e1b08f49a64ecd9fca38ac11d90029207240c10282011ed5240e7a582091e8115d67868ecd0a023c0a28bc75505bd125647d890302d249742e985d50aea145c24a449b871e033224cc49b0932148c9d1543781ae55442c68591093e150c0db54318c3e19d2a12c8c9247a5504466874d027e0d6c51354138f421efaa08c40d0791501e2b487cb0bbd217642e82c683630d740d8530981ca23a2981d26f286130660c3879b261217520d8d23d237606c25ffcbff06c60d5461b4bff97fe0d7460c4b43a60655ba490c18f2a4922c64588b42854f15b44904197832e0a9a9f8c54d28cd4fae0759592a7b315bcac349a9877e26a2092c13502491b0e3e486c287b30f642414b138eb61f3458953a98a5e4ea2685c187247a46ec3cd8d0aa623050c98853d5a59e2a229e8c6d526e94f1609487e8a5034e74940521786ba485a0d8c1b10366161429053778e221c14242537587025032293d1bb247a1ebc3d885850a4d4d961ae887510f6243c91e925d163e14829aac657119d4d3611f8e22a50323242e94161a50205829a4c7c9257d4cf62ab82fd28ad207e40f927f2376233499e5195a32a097426048e9888223a299fd25d24164cf6a56857926394c862ab813d06ca1d54a208c070af20d12988c755068949ae2b1926aa5c319b421851a980ee46a296cc7d7063250ba21ec55508794b4e11a90189b1f301c09e85550e9a363ca0352cd8266069a964c281073d4ad6884840d222119ae33592b4a57714cc17b52b58cce182a956d2cf152545ee1858818a1d313e4a1d4bf5845e41d2364c6c921d121ae18492d890bb50dc161482f895e2a6a153c2a72b551cce0f295c68c6f073caf5457388821282202c40505fe15540a18359121e5762202c55517ea0bfc1ac886b0e4a050c487839f0e9e170442e85d122ee17542bc857322f620bc45e8869116e1ddc16f84050c2218dc0fc873290bb0bfc1ac839f0e9e050c46488cd2376219c45e93d322f606cc16f87770306016c140863910b94a4e40d8886a4f313f427d82aca4cf0d3c54952498ac210b2915c21b24f1) (ReplayFast.packedGroup 6 0x25c03180652b26579478c81fd1761002611882271e8632a47c08d1d1ef60aec15a8f651eae0024200840d1ace03cc094809680131c943b78231044e3d0c30b80091ace03cc0e2829b0db20a4c39b8f83074e24147ba88292a690a6e330865b03fa18d478c82571efd07163928617077219fc0e288e11052230ca9a86351eea096c7bf40098ede185c018821300120f2434c873710b21982004c88712121cda002cb550d2a3be431884010e7a3cc40028f2b1c0a1cec15d8ece800b1a545aa8ef90c62100439e8f310c2e478c79d8e05008e34740ec8f350bda1dbc39d8ecf056a3ca43928737120a242c42188291112002478888e707920014018829b1ac20b34aa748e78d2a2d5477c863108021cf4798861723c63cec7028d1d1e6a1dbc7968047047a3c9c39d8ecf056a3ca439287371212239c22684510d323ccc33080f7042602fc6b0812929bd1cee68e8f3500721cea8f1c62f03b2011c70243cb80720f2a39ecb5523823be2318cb551df21a543188f351a3a3812318c6311ac22d5477c91c11e62103439e82bb1e56084c5cf473d8c6235845aa8ef923823cc420680310d2a3b3c702873ba3823cc430b8ca91e7614041e5888712121cf439d876f0e4a3cac1578f288c6318c4793823d1e5918c65aa8ef900821a54ab5862f0c623cec7988e0501e6559404b80bf02b204a42268ecf023b478c01c8501023905b6031816d011d50a612c9560a82307cc31c805b2a3549ae31c805b112d32c60838cb09c0b49ac7058e05046238529f4cef91e1208c477f53d98a023e5a9d0d57916ab090c5aa536f8c72225a9a5d34b1df20904796534b845e08ac77f532d9f464cae2068f94a55f3cd41178f7aa5273eb49f48fa2a4d749ac79b822f1ef949ae1239574a4a3149442ec85d24a208ec1128f2ca4a3382c1118e0490bb149442e8f26a3e317fc354485d9c0e08bc7a14525a33247c442e82230a490476949811ca3e346647938ef9046a3cb28ccd5771cb5365e30d8d969cb7396c8cc8f3704463df28efc5011595466611e82271e59396e7938f4d04623d0a6cbc5010072477a513c74f144d24a68d58124905b46aca4d4527a382144a28fc35d0a4d14767cd8f990db63e721a2c51f0a3a0d12264c5670992510ca044521925220b43cd8521243d361e02794cc9a2704ac2b2817a91d70fb421d88eb2331126624c942a9883051c6204a8d951a0e7a45bc13d116d332e3a2926a988303548d14c2fa2ea09648d14bc5828e468c12c934e924b04f4185892496e749fcae64b599816022c3ef4b3d85160ec20a2c571016602dc59e8081255e049c0a29250967b4d2c0be43ada6560eb4ada40b98b42164426c83d30172120a599c56d08692b4e2dc879709112a7e0e781cb05d92a66309941094bb06543d08383069127fe4ff8fbf03fe332a4ffc1d10416332a44bc1df118e19723d8c74d0f61222e2a0852f06421e4242ecf271e8608a477d48398716039c3e3859f0b4612942a181be8243051409093a08f7b4fb4132949682bf057c2e84273a37e1a248f8821e8117022cad5827301ee35021edc147234509ce0458c0b0fa61f3c149408b8116302c3e987cf0b6656cc0948273034206241ed828505022eec0a08b3a87b7172c1ed95130f7a0a0c6178b59001631023dec85d166509ce094808b18161f4c3e7856b2b6656ac13993d9029205dc07a93eb23460f6c44b89ff14ad09ce2b58c0b2b5616cc3e787d3011620e409492bd2b0a1ef407780f5016e05dc5e282eb14ba0a1413987b5111509ce0458c0b0f9e0a044d3827294bb302c3e781290f7a56cc05b95130fa6022c2e5924513062174066828318811ef660587cf0fa61ef404549ff850a05045dd4897850e2b4c0a08a6090bb2e540058b8a907302cc3ded47307b729ac1afc283153d09de156885c823329740058a98811704a40cf808b025215ac0bb8c0b0b8e04643db82770392011c41c936e84ef171c04581291cb616cc60581190f6e45bc95e95850ad605dc3de81491b0e2f143e795b32b5609dc13281a307b61684252835f112e27fc27680bd05d527fe05b82ea912f15ac0bb8149293e344c02495c086bf4cb4164821f0bfe0ab213bc5c7011604a472d85b3181604643db916f257a15ac0bb81470f7a05245e287cf2b6656ac44b89ff06be19dcaa184c904ed27fe44b80bd0986569c13bc0e904ed0d7ead592bd011615ac5e2812902ee052460581190f7a1f4c2d99585028e171c72d87b722de225c0ba82f902761f3cad9835f09da03a4a4f8d13009209ca44bc0ef016e222ead3827686bf16cc2e584c9258e1a9c445835f0cf3365c33c488b9116225c59e488b91b607ac2fc82ad1115225e5ca95d11709222e46d81eb0bda17e43ddc74905910d7e7f187bb21b1085e1aa835916e50466045856b0252361c9ff8bc5257a16ccac28c0b0f9e56ccad581a30b461f1c08c93710092011c05e80b7042e10cc5bc4217a65a18fc16482170ce1046604581290b66068c2d1818d0ad605dc0a492bd18161f3cad985c712420d7c08c8731059207249a588398be6076208cd2bd0ad604a40bb81490b66068c490817502b23cfc7688f4b1ea2358c08382bd005a046477d881b041620e4aae480d9116203403c43e58b8e27fa045c897022616cc0d1818d112e044c0cf83e501164c94aa280be9307))) (q (q (ReplayFast.packedGroup 6 0x28e42a980e3119205a450180c1119a49fc45e85bd1306468c1ed853302a6547c2a989771386478c27a8a1e930703344ca497d82a606f224bc4971296279c09d834f064e1804011821f142a12bc002897d1efa1c2c7bc497d800a3e8479e8faf0e1e11e47a98559844a3862294d0932182089c89e4497a7c62832124c137049104ee09d921f140904ee24c8a1513ce25342fd85f30cea26945128659095215641f684f9077e04ec45388a9117a225493f892d2602104497e954113760f144b48a2f0a52286209dca250cb212a421d83ed092e0304005898b23463ea47cc8717027514a62b283e4827728942ac85bd0a6604ec0a989bb0e9e14a4a8f8a189263023c21748bb8ac2547a3e6c55f2a3d1f2e7ba8f2f1eb1148e50d86bb13dd12664aa8523093228fc3e683751679148e29189e68a430ef41e085b91a7512664be87cb0a460c9c3cd849913c2258c4a385570a42261494889b30eaa0d844c289e10f52285400a801d130622ec4ed85ab2952278c35d89ed26b122ee2e484f90b7217f2419c8c901c514864be85230932258c3e5852113c1126641988bb127612643eb831f14e512664198931117624ec1b98f0d018228544a784b30d5e12649ccc511159522eea7988baa6b316aca28493190661f2c4a694f3131520ce9cc8187027a20cc9ac87cb0a4226ea419c31927321f2c29095e3129914861b181870aae4c748dd8833119224c450a94430a4217529ccc97d12ed38763ad87cd290926466738e1c92fb25f41918327004a18144c882cd055a00542f9812903b20b0a660c1eb04f925f64be8523128d26464be8943002a17cc66081d917ad25f629188d713cd22ee00a8025004600744c847cb8a46486c4f345238a4625dc3e588bb0b8633044e147cb91761f2c4be85232732022c9d98a3ea7330b342b485c302ae1d6c9d98978868b16b41a2521fa7c6253245dc8bb145933763cd8a3e8f9722ec29183272b4225a42b485c909f216cc0c492230f9617f21ccc2fb050e0e624beca151176262c29189591832263400e8023002a00942e18cc112fa0d4c1c783270c0217ec04589970dae0e343578f8c98331f5460548bb917630644ca4cc586ae510a60cccc5183228fca87813b243e46ec4649177077a419450f4c1986aa285460c84b30a43148451a4cc58a4625da45dc523198a22ec4bb4cc58b92148c19386010c0a28fc4bb87a71982270c985892f24ba33142d39464998b2854a8589fb0ba6129c259852119ba2b5245dc1472a1d148650a84af094e33144fd434586ae14841a288baa51715a43ea928a8d7713946624523942a4e6419386010c0a50a4a3c879b06ae26543d3818928ca169c2d985b70b7251c45168a1f141a45dc255843b119251b4a2881691386148c1c2849702a64ed2209c3ed095e1aec0b384130c260c1c45f5479a73228faa21c79b0d5e1ebaa14c099237623242889429145a45dc50f543b860e574aa14ca15273228fc04c883312620d543cd87af0d5e4e3e2b4938f14694fa60c3924ea7334e644ca813d243e46ec4648511143e45dca038a2ca7334e6492f89c2a7430ef41e085b909014e661a982fd280e4e64516834f24854e669cc8a1e91670c1c45953998ac6547a874c5c30b66063c874538f8faa488a6f0c3c51bc14ca614090aca44b0d3c912531b831e0e32150c2a119814c5e2b2850ea6270ef4302831d20ca576a79dc5651e754b769d093e891af0c8c4f846bb8aa64c6a044c08902091ae635c85e90d75176e2d885da90ab235c42a480d8cfa2032961c611081a0f2a93ac5b9034948fe02581d896ab04c496148918f364e3c91f94d4911b1f6c94d452989520fb427a85ad078a223445a8529113e22444548b5491bf4bd493a41c3838618ec46f52739afa07dc7dd4a27944e21da5b9cb7302cd48d6182813f0e9e0d6cae595e6a4230fb425886af297a4e628f1c13f0e9e4bfc96e9386a15f0e2ca4550478b6e04acaf2856503124eec9084f3b8262144a798c51f24693cae2b587db2445035e06b91a29e23342c98b4ecf8632578a6eed3c116b12ec62d991a685df0c441774b558f2a01cc4754937871224da597c5b128f105fe0bf834c84033c7c1048ef683eb07d4857904703da3fca0fac2011fc207d47df420183de080481d4a9982264ca2539c28d29851af60188a988d271af43494157803a00940ab95ba92170dc417a4909abde3642482c1290c6d23be3ad88ef1bb9239e03b931291873bdc1028f1e910f01341f144c58b6a1312440c28d24e521662659408886f062421b943b008a068a429c11328d11bd630f86f50d45198602a840d00f6523c33048298c26102437083c92386196a40bc6232791002604e848f10a60862002c009000a08c45aa869527d247047bb42e98a8e0ba4597480d8dba18ec24780c70d6e235c40b473d8092473c9cf473b80aa00c430b840b101a562239bc5650a1919fe9fc8ddc8c6322044148cb0838b07fc0e2429b807a03cc04f93eb04ba50a426080be838b18e420680310c2e51dc46986992a31002634a8b5527d2381402380050462089c7a18d1d19523dec7c080091da607147b282af1eae041c7b280390a02185c7c183a905360f2ca628886853710342048d671ef203cc38b8292838b3e04280876f053610042068d6701e6071214dc03914e507167c0876f0126) (ReplayFast.packedGroup 6 0x1d624b86bb0db209e4148813d00ea283c4fe89ad0b5601dc183917080eb04f42ab83b70d661ac41ae8c070baa243c99f881f1192232c466892f0362485c44f88952bc203140618493092215e40c1875105b226844cf8933087e104c03a9339078e104216cc30725910a4609e855702b200542f9801d13b2276c2d580e3119a2254147899d012a076403b92f922e2083c1048d7684f309e490a896284f3125c35d80150be60074150896512f20d74147837912ba02540ec8281151a431c861871105b1030658987d70d76030454289c6818316f41f685530a4227244eb80e3119246ec0b48a030182235c4b0813d04f20d441b6931d135e15fc3aa88b484f30a44300827886631aec24c84970bfa11641988a2b14190cc63eb82910d7627ac2d58369066225949a888c902d2523406083b288b311644f589fd13b216ac28f85d288b328ac22c852313b517f635d85fc8a0f1aec4f6813b142a1ab424c85070bfb262451589868a0f1aec28389eb0d5a27b409d84590a4614844ed4523aa12147e28f88c88a0f1aec4f68a150a0e14863eb8a848a0f144435686bb0db2141c29081691192038ca1585530a45148635686bb0db24a3c29186cb1e6227f2283c9d913ba4a3c9eb942a893327244e38553251e05a441944978eb61f24a0944599392489c507443f917e184c3078458876709ec2fd801d25b207aa1bbc65725f10cc619183b2838f1c347d0413b893204ec51c4147982626aa09dc13b09320c9c0e38331028e1f6c4de929b2a0e1f6c2f98931253617ec00e843f076a067c15d8675062207ac1bb443f8b661f6c2f080150c02008c2f9870f043e07644c84377802a007404888db127d051e1bb81470662071c24b843f064e009430282ad0276180401187d10a0e0d4410f8f628a0f4aa409d4497828e0cc40e3813b1daa10fe4bb8a3f06c6363a198ca35028e2854198843f0966513c46491bb27a6270a21fc955142a0cc42598147038e513c46491bb12ee04ecab78351062231ca1f8cd4312a90cc61988377828e002c50283739a8625321b0c3610ca619644d3436193e619544cf43318276051c24c81c705b61f4c51f874d2bae25da16dc5b3077a005400e8f9728b60fcc7d480951ae210344fd41c7827612640e3836d2be9071e19380250c0a0ab498941b9863a27c20a3c995037204ec50a8147038e0a341bb924d0312172419384f90bfa33742d385b70b72141c51f874d138628b450683612a51071e09d87db29a2488a0dcc13b064e13e40e385c30b6626540dc88a8838f26540a384990be617ec338813b05b60cc493881c7071e0ef400a801d06e6023ca4f84f1274246d41f8944d22b10fc662788f913510dcea79813a866318042f986a285b704ec9268499064e009430282ad0312172430084f90be61f742fe85b90d420b6c78683b1049e513483b42db86e604ea0e3d4d10275051eac6813b893204ec24b814712aa3f145164147892e24b409d89e7093228542aa873505b6253c0e3856f028e1754464893b23764f4c4a141c7929e15540e385d485b71cd4496855513ce125c09d8499142a1484a1e81c7289e038c2598a06838f10040e388bb143d071e1db897713860c2c2d484f511aa21f4466927f117a232443385550b7a1d3c1a992ff027e4e1ca3488b524860e7c0e382db04220fc4198843f23651cd639a8954929f12cc4a74735942a279c09d892d0a42259c066896924be2652290c0bb0a41125e50a89e7027624b44ab873512aa4f8c6678967092e497c4c14497a7c6155424b8c8101c623248dd809912d34a444cb4967a8b212ac5064497892e25e425594588e6b255c496813b0e6a24c44b4896727c628144b78a2f24be002c4c5496f8e9a575c948898a92cf04ec39a893112991cd639a813a92af04ec4ab89670e6b4f04667894c828f17240a3934f07161cd24b3ca2d126355144984957925a04ec4f38a151386255417f874f0aaa0ef400a8025077e008c00e93e309ca255c43b887b117a49743bb917701c6193c9248a0092af0d4c17f957e92a345dc5654931877a00541df801d0ace1384498492d893228e240cc35327d11eae4c583458016281209dc49914720d1451686050be60d1450a849913ce04ec3f387ab146a1d241f983bd096627ec50f86532856454c8b488cd0a023bcc09489770616518a3d5ca35093228e42db87ab09320fcc50a8de912d2259468c84af22ba13a46a184f08f5716dc1858a2d103227ea1a2c5c3064e13e42d983450f5622a60c485fc8f570d142e5813b13ce12643d5898d146228dcaa0800b125e281c90593cb12da544c4a747ab868a279c24c8a150f5627dc51d898f198a24b449788a92416483c9e58a0912de544c4a847ab8c0204ec2fd83450dae12641f98a1512ae261c4cb84b10ca61abc3d5915b1312137449d495793ce180409d85fb068a1b5c24c83f312ce033450a86531f4a1abc4ab49678b96002c4fe89eb2a8224bc90593cb12ca544c4a44345893225541a2898314711ede2d983bd078218042f986a11a6e364a1a2c5b328ca03548d18f0d0a661edc911413b93ce126450a813b12aa462427385c3064e16f427c8967087616cc2fe86ab19ba06040c48983147628741a2898e92cf0c9c2e184f90b664f8c2fe8a09019a06244c44497a7c6259a09dc9fb0276125c50a849912aa)) (q (ReplayFast.packedGroup 6 0x8d479349479df6088c77c49439dfe3cb41108f4291db23b44a193852181250ea3782231fd512761df83c1093a01d249fcfcd127e250c111823d1fa9250e7f282311f9124fe7e6947f048656f249dc93b127e393c11e8e66927f091c11d90b0927742b472f823f21e924d615191e689a70efc1e0807509a64a7a333c6c70cce1c82499c0a323b524c601d861d23d924b64968fef20f20884856492d925a41a411a8fca925b08a41118fda8ff31fe48168221206d1fe611a8229205500263408008887b10f43fc49218d9a01d45a34919965a3d4a48ac1eb00ca3092488c0051ed9117625b83c508b923e60028f3691d7519c2d242f18a7214dc17843e588760f9246bcfa31f2a10247cd48bf8bda4e4245dc2d11eb122ae0c783488da71b4c3b29374840322ac1008f16915722ac7b581ef1e0d22ae0f981fd1df922a636d8f888e4f1e7439387c691332ef43298b9e912f14cc91147eb8586465c0d1801912411f2e3e5957b0fd60cac79448858b66178243cc29f03ca0bb2438c74f2b851cbe152872e90bf17742f085690fbd0d363d0834c909f3d847c682d51e4520e618291b9060e0bec57b483382a60e149f7449987061262182c30515da46e4578430590662dd41828b9490670bf48dc8b7a900b1f1c38087c0816302c4402480f845608bc679464b83fe00ac325480d8ac60f9a338c6250ce11fc62b6842e8fd755ec7ab47d18396073413a47b78c72185444b46d78dae36423d9c07726691d4632a91368e6b004404946f58c1e19f49e6865c8daf1b5c82a43d987b21a9a36bc20b1f751afe1bf93ee8d774c943ee46b38d121aa2358cb77175e0d9459b46a1859a0c9234bcd391a7a1dbc69546938d1247ca341c30f10e2211230dc4f70a6a14ac5b68879008610d230bc84f10be32c22fec9192439174e0218b6c8b9f18540f986390cbd17360f891ec892b103424a45858572069a2bfc57f19fa08c4675457f848608a468a452d8a5614b2291c1f10a4102c640780b088b3114422c45218c7654b428fca430d6d1466a968847102a031a28ac45314dd143e28785150a3208f41138e408a3339241118e748a2b143c11f82250476423a287c50f0a2a38f41188e508a2b091c119906a8a1f3964839822f2175143627b86968a0f16e4401433d917a49fc97e42999cc6399c2288e6083c321040f0829886770cf419d44bd80b6141a22cc4590816221445584bc8a0f026c40644f99bf6394a24cc1952841125e1ae851885cf15141734495806251da01bc0371c3d124e2aa897489231e7c349435f85020d7a22cc6172b110086011802088971a0c37a4447863a241221fc4470d7d0f2e30d83ca8827407403a40ab8156112a208c3090b990fce2ab8a8a87cb16b49bc40218042507a1e3c55312210ede2ab92f087671da45d043618b5e4b1a1a2c35d142d0cc60f382f485b716e42db91dc85b301241f4847d29625062028c5b500a10a8615082d91fc207e480a42d983e607b486842a1a0ba40ec1028fbe852312ac56241b99f623a742478fa0828f3ec47d086dd1f5d03168bf854524d9030e36a883880eb0a44062807524f6255203ac0c52b0201d406182a10372031450a895505de155450f8a0d12ee270c2d484ab26a2517c4668a3f117a25cc0a38a3485430a84061834500e906e60dc82d9002a008c05f8d4085b3555406242a1818a23fc30280750eda031487487a10b86030c0d585fb05de1dac0ab8567054222346a187b707e651341b08fa28543030c03a85cb0016030c03a80c5129606ac3b690e90f4218142fd85f30b660bbc3b585c302ae0ef41e08601137a1a8c24085d905b50a4614880c3028201d2148c075018603344a342798ace488a0d9c8a7125648420d8c50d0582143a0c1c2b5056e145209dd51512a9031609d89d4818704ec4ca89d506fe522c4aa40c18626571a03ac075147204ec06080c3280e275a061c0c1018628fa060ca3900ea4e3c4aa86010f5217ec36c86d7142a1abc03a8a390ad21edc94180c0818701d46508a3880eb01d451640c1a89a3eaa03ac13b13aa255499983f1141a04ec4ea8a3907e2255403a80c5018628543ad93750d5a484c25580c113cd03160618a15132a04ec4e5921313c612ac2d585d311aa21f43ad85c707024dd441186ad145627cc2b680c5259e055a062c56d077a13e41df85fb003a0f940468bf70866269c0f583590f060bec82294991b85030e50a8995018628dc06289e30306235c4b64183818a278c25585ab0b7a155c09e9351119246ec91e8ecf17ee0d948b98755036615fc2c287b31169031625585ab06ba174c28c88c9273a2fdc150896d05b2269a061c6010bf61b5c06195030d323eaa061ca150d5e28fa060c495113101d64ca8a15027628e41f889550d7627b428383310b7a03044ea849700ea030c4ec89db13d226cc1f6855302860d943aa80e3119246ec45a857f26a5030e1f88a3912aa1aec4f6813b142a16f41db81b1141e24d44fe89c50b560fb42a9814306b2173c46488cd2376219c0b4927f122a4d4c06280c30afe060c14788b50ea609e44bc91a905fa51a40b3802d0fd61fc442087f32a460a7416b427993fa154c50785ab0b9e232c44f88c902d20ef48328a2111d601cc66b41b187e228e44aa86bb13da06c44f589b70b564a020d8c6bb13da5424464939d1385) (q (ReplayFast.packedGroup 6 0xf04367898a9c2f03cc01e95f29c1f414c8784dfba0f243d41168fee921337ec48490429bf737ec0f895ef1fdd37ee6be81ef1b8137e620683c89bd3401411690909bb33764891840f1b9d3766204840b1ba534f669e91329b8735f46ea822d1b41345668a912c9b7f36fc8008d7d04263fba6dfcdbf040e08246e94dbfa1e6082c6e04d9ba10e3fec116911c9b27163497d4d378576067a36bcd370dad35a67608df5048a3a8a6adc2451cd934f6800822d211934de69b81f303fe35f269dcea3045a3aba69bd0011ba607c482a4d2ba25a3ffc1228e709a3307c42904d15a11608b47ff4cfd881a27b24cfc99f18ed25b62af896c99ef07c46d84cf19a3a076418f942c99d72ffc5ab4cdda6d6468a66bceff1d2a3dec4f68f18837f4dac0df4cd586821cb41564ccf808233da179c91f05e526ee4dd852f29cd33168c78cb9a8ce1f0a650c10d05592aa63269426949729c452580771551326e6058279012d31c633e852098a737646ad8d971b7d290e0f28a428f0f1e1c6e9820d21e51e1e108820f1b811df632287870ef9313e11c913285d3019401e80f505d131366268d7d04224002626c2050406374a609d273040607b46c84bf59dfe173e11c8f7c8793187401d83c92386173a4c5c3bf1315107e206841e976f0cec475451f8c76147ca9e4baf839a1a34a334ba1807a03cc0b64b95848a39ea5bdc61d007607c402b840b1d9a548a441c68924c9197e02a80c6816300ec8f640018c72197c47088e31086220c0ef80010791026e20489ec805700ac04d80b129012dde3839264957707dc0ef442785b6479220fc0310c26552ca47953085d305b4049841f084e0ba2148c2911575290e57d802693e71dcc52189f296eb092c82c4b478db654ba596c9ed20b12c4e315956a806b026c01a4b0f8c4a0764025819e8c7f18fc9424aa7954e12e4af447978b1a1e5a581c16f033d00d620484530c2600d2553cabb09762a9a57ec62927911df63be806c95db0f145364ae1a252376c82c81c5226d205e311881724b6069a3bcc77915c12b9ea6f92aa95bf00f45f14ac5aa2244da546c4c719e12a2e6268c53096e31c2542c4b7157129ce0f89058948f04f4185933a947f2a3c03b8a688ef31de458b439b86b20e6a51ec32521f527064e08bb6835f061c0d749fd86aa2a4a4f4c9fd148d1eb63d689e914b60d5c53249e993fa2b7a3d6ca3f147a1eb41ae807713d128fe4fe8b0f06c62bf251dc00b173928de0c394b89463325434c8c7a945f183c9b74a2b9bf2383c2808e16944f17bc0ea4a218be2474a3d3c68f0f4d28760028faa943700147be4a19888646fc8ed899c942f08dc77f4a159cbe3fbc1159078938b3df44e28efe941f397c7f7824521e928260fb8fc6940f17c48f843318ed20cc2502cb270d322c6a501cc430d3230c2500d0051cee08ac84844078a3651ec20391c893ff0d9498849fd94d601dc54b48fb87523e0a435c2812181212685682371fdd0e6e09f830b144e0e6a35fc1950d7d1ad631d81df14861ad2401c00f10051ffe78b81f11df905a6258865302d1070e0e188488733304c3ff83988eeb0a1c3ba4803888a200a3bac30919aa21aa3a7c99509011bc63a782ff19aa1dd20b4c6af0de223ec0b4923d242127de09f8a2693e718ec35b449d893a52da4c1c7a52459252e3af89829217039c4a54839871e20e222cc03108b11cbe3b3890a86e31b848c242e78a720b9a18bc371062d132e3d1872e8043005c01040518aca014221fc4cb087d27c62008d6891df1f2447749ef8a7e326a4f6c61528211ef60e687bc886b1fec21a49eb8d1a2d1c95849e996060d545734521891e14824f1c2a326ad27864ff8d6a93bb0efc1e0898a835f0d540d7417f8d1a05fc3054969a34a06644b445538aa61742097c077060e3592028c12f00a1276e92089d98d9e4dd24bcc35b12f122ce43e88b28ebb1d7493e868d2701275e24f80748ddf1a6437749d5a3b21a8a4e5c075035127263708f4e8b7b16f4a0049c786ba3c423c6d27d0f1927161228e0a93870d5c55249bb89864d7a4dbc61f252926ce34c8c7e935f16c4261933686fb1d9c3d0837d100926b69718f5293531d9c1c48cb881870e2c06180e70a8a06f24d3ced31eee14047c049a59ef226946b3840b1eed26967bb8ed307963e024d0d26d070615149ca48298c6a20a2367c6d500ea1b3a1bbc4b106ed24de09e95d491371f9c49b40b981720662400c80111350c5e18b9200933f1a6464744efabda13ba4cec59f0b420d1a4cbc36d2bd5265634e9262931f1894317878e9317129403a49898eb61f1a4c2d17f0a8a4eba4c1c14b063656c243cc379062a2bec43c95ff2456495a4bcd23905fa480a44cc899177d25d634c8ba692e725cc4ba9001048e38a24bac243048a39ca4b9ce85203609048994747898e4bac3a3932292df02ac19d496da3aa06c21bbc55b00ee0dda4b4c5b12451259e9938d7c92cb07cc8214963896a54224b0cddb2012082c89b494b86fe252a4aec4550531252e36694b482bf155c0af47f98ff207b40f8894a92af16441a5494f929e255c11a82371cf1255ea7f90be929f401c7f4823b1c5d253602b86392925252e6d882291b3515662ac90c117ea3972330c0310cc102b62c685910159251e206864a8ab31564849823b1c99250e4a189470452) (ReplayFast.packedGroup 6 0x417429490750462438a14ec2ad058d045e23c85da822b04d41d64021842a04a42dc802127ee4f12063c37924ad00b602a8115005a13d409f81170fea204c423805510ce031c14e88b505be0fbc55d429d90c6211c3a98757053a2aec16b509389ca4b82548d2b31521424609b85b70aca419418e8d41088e4dc41de8179287e494a2e8c3070a9616a42e888d510fa2324433835b027e145c1cf81f726690fae14f8afb031e0de41f5830324ae0d1c4ce821b2afa01d4a4d80270266568a3d9c3070f65423e0c49342a0ef525c7d98f0c8ca316cc0c481a5286e035405980751aa6337427386508327131c8d5815315f6064a839c1ef20a90dbe0a9836f037941a692b829f062a4b5a831cfbf2495243e48792f68707495c131927686c31aac09b951d033e11cc1b040c58706031258ec5b3163920be13f882f0dbd41762948223047a4292829c41b0846151a7ecd26920a640941188fd8a0a708a412190a49d4f418c0f88de69cd739ac86890d90dba436a735ce6b0dce1b8486f4e6b9cd6434a36fc6df0dca1bac8b2482f8dc61bb48af44ab905e12aa750c2311d4137de6fb8def048e3a9a6fbc243048237da700ce010486090470a4e019c02091c78450458886121a5fac3a917ea40ee81d82352ad140ee77d823d1e1140b612390e2a057381c70582351c012fd65fa88faa03b45841239130836347040d84fe98cee025c1014ef984a2345e9a594e319ed1cde2da8736939703644e54acf9df231f2556c4cd1a2d2a9e3048604950b2a9c5568a85159d27662ae89d89fab195c6354de18016320254cca9f148646b222ec45d15324fc23f6c0971bc1045e08b81150fd928de26093b08b83170451b956e9f9b0b2c08582c49f8b3f144d44fc9a7d609ea7e2d5c9117137ae80f9111040e37aa0bec52f0a8605f27dfc5ab0b5231da6ccc7db29ad2a867bc86ed1ef5080e55082031aba08447834a099b323efca928a089b333efc6c581ed1b313efe6de95251fd52ce65b58c7b0016325a4e0c9c116712e8e9628ba2876f57741db4d5f83f2357a101caa1040a080c6b64f598b524c3a3a2cf591f51149e09885650e8a0b2c29382c682c3155c09e81612959181603a80d90c09149e15a85269de71cd40bd4e8f847e42da4cbc14b132d1cd600c87348c0b17cc302412d825a05d4020803f05952a5e3348632905f20bc54b4e87839e4bd213bcb5502ea3a1c00c91972ad617c413b4e8782f215bc04980110082465a735c6db21a938d60e785f50392181c3a482c499e3090471a4c559d0e39ac3b78e8e943357c487d4183a382060a47dc8fb1e8503160628ef314b911162228a18968f011c67845818a9a160237ac6350de9237618388dc95172a2c62a457baada15ea4b6c5af12d9107e108841e95bf183c5a3453f81d62b7a173c53f05cd2bf623e8afc878303d407583c1016e02cc66e475d8a6e1d723f5d2b90fd525360ff894c8deb1b6c37a4fb381ce01d49f64f638f4a50727b0d47b18b2146a7acc3a91e953cc61d583b1063e1f72797cf651eea0b4c78c4795878a1e52796c0051f153ca625a8a96892f0d7424b4ee5a6f64c2a065d1bf0f4e1692044c4e5051e02240654d058282308a323c6470e4109c612c82710e39276e2dc92ca81131394044449790ea125c8dd923d0af215dc68249d9861a4b9a3cccee5219a140487044df8eb6276439f89da835314047a341a1851e16e405d84df297e04140688799034204cc0d44f11800a3eba02fc0a300bd3be61e28c669db3419c0f88dec9dab002c5314bdd94c615f456b436386c62912540c30115012006183879580ee156c4008794924b3b649ec8fb291630a14492434591620d12594c4d1229d0bceace952b05e52b965728b288353048c0d44b0996121f5458548dd82b223741808bd896bb05746b14aa19ac63d2c1058efa8ca303dc328411982322a821a2c34516ba2f721a2c3451da93bce13494a09dab54fc5a24ecf800a2f1a766d32d1add0e6e185920507353b065b7800b18f92b9658d800b15c906be09e81ae9d5f358c7a3840d1e953a7646e83049cf316cc8ba85330bb9354e2d993670bb932fe65f84a29a9f354c6a781f31a9937460028d6e997f1284297858d0bb92946558807714a1002602a8008990729b496f8a70989732fc4764c2d9bb2312a614c5ed1851141e966850685230a4456744ab895630b2614c5f70d5108ae757822b1d45309e73c8d48895730a425a84ab184d31e605d86a698c314bc2a0950c98ab31546308c790952320a625d12b1ba210348904a8b98962a2a742c043085939e66d0822b1af939b604b932f0ada019c2164e51844a39c2674c5b919d137f61528346832305340c849d783124c6a1e0c3bf0782275a4eec24f13ba073412694d28f6f016c3db4cb399e6346c11b8cb2986737f473785011cf130a661484a918652aa69528aa8901f330c4078cb29c934004739822b211933de9a58e0a989b02d409393e4982733dc60990368f0f1e1c85c90ad042636c2493cc4d1fba36c410590b88af718940ec800d009615ecaa1428985121dca320c063124d10ae215816d0c8112f625e8eb899ef304c67b8fdc9c7b163c8f04e2f8b1e4ee270fc59127e932e624484ee91d313c447484f29317095c1298aaa8ce3191433846cfa582530202fc251049a017c65c46058c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294453c4799846241b227cca3909f208ec11e8e7f1d1614046ff44f98f32091c27c4aa7858218bcab5817495330bb424582b524192a3607a94df017d290e05a89fa821f043c19f919694733b84619823f1dd24494280913a946b06749304a2da0763df477f82391e8504563af877705e9005600a8114804300540104193802a064a416c0151059289600a8a9881bb005406e4a1f802a4c0a044c01501110bce00a82f2941b00545544a0b802a31324fdc015148527be00a8a8c93d700545d749e7802a33720dfc015037d1e3600a878c8e9f00543a7417f802a05fa4e6c01513d525a600a89688ebb00543ae40b9802a02e24cac015132921e600a887892ef005493e4833802a20ca35fc0150d7d056e00a815a91df00544774929802a4daa3dec0150f79051600a8144923f00544f7491b802a54ea468c0152aa119ae00a866a916f0054a4d48a5802a462a449c0151bc5209e00a8d248ffb00548a144c5802a1312084c01502111dde00a891e833300540cc4125802a0492064c01501911b0e00a86c28e8f00549b6468d802a4f92329c01511a118f600a9258824f00540934139802a04e2154c0150551182e00a92a48b030054937454d802a471a269c015233d111e00a868c880700548d04311802a182a013c015004d0686188876d002a4d0c0c680bb033e49ec0b2828b030a3d840d082bb0fba0ed2188cc8102ca31ec2018c7d088e53cc5b293211b1e2f9c1a883110c79111e2238b1a8807111c58d8c810db21db40b287dd002a1b642018a31141615342c0892909a516066c783511679153636c8a310e9a3efc8c98ba688071b643fe4165963a160464085bf139a1d1c58e858118ee153427a89c529e6486c223816518ea0fb45b28c7f16361d340d9c8b7036505962df89cd0e8e2c742c08c770a9a13d44e294f30b66486c2e5844716ca2b9463f813d0ca61d3444993970eee505448d8827114a305420181652571229658e858124363114a7985cb088e2b9463f8893138a2734329874718ee551465385b3111a505c27992b9114a044c1d48977174d229633b910291270c345d34581939a2714a7987472a8a2c74653888d0b961a6425b89e7078a117444988a50ca616041f6800b0d4e2ca45b348a5938a273434c89e708ba224c1e284b70e8e551458e8ca72436223422388a5165627ec64584d10d4e453a4fdc3771781229634c845d114a483c1e284b70d321d1caa28b1d194e486c44686a71652322222ec89f0cc611724f3d21b0e8e3244a7987470b96002c5b449cdaa8a2c7462894f32a8a2d8c2e5800b2a8a486c63549c5a436223464e85cb111a2c74a798ec0935703bc8d1498d930222624bbc6a70cee261c425897723820aec1418acf1ddd261e4c08c9d0cb2319a4c0c6551fa925de77182bb1095111e18e812902ea111c0798d40888f00546a09091237a111c0a2898112ee46624c0c2cb27ba2ed4499893e92ef33d42f7893318e501ae2fa806a92cb091c7fb8fc303f636124b1c24312c637240f78d9492c7081c0f8904a92b325641218d4b040e399a4accd451c3607ec710495592aa406c114909e92ab090c1188fd292932524104896492933eec0fe8fee921f43cc83990008bf717ec69548f5a2b2417c0fe910a8bf717ec12182471c4d22d66f588b50412082c6e548b5a5d23fe2425c84b2002313c85c484b909608d412190d89097406c11e8fe2862f0c5c3ee481f8486091c7104813851e24fa3fad18f0eb61f9a3e6c5710f1d1eae29b853d23d51d5e3768f068ea742a476f8501213119be3868ff88c133f5c1208e4a8c0b18048048e31048e4092300c601172a44f2300c24304823a322fdd01704823a022f9c04b008a171670089c48ac33de41238e108a532fdc34c8be689e7571460a44d396de1a645b2429185222b0c26984b31571134e5618ab6882741c4723823b21190fc60028f9a869b07340e7818f06990efe4c0814113990ef63b381cb039e0e240a982f686e71e845b0433d82ae03b407b8d52863316cc9ad80f7298106160e681c928f504ee2d99494805b493c4648185237600b447a40d78b1e528a048c015039a512a03ac2411fa500960a183590a96243a011d3ad11be57dc0ec401d8aae04f41ac82fd103e059a00ac4d30276279c00a801d07e204ec1df831900ea0ef4832951f0b6e1f3429980d7004a03344ac898722f6263200ec31900462ab403a401586320ef483283190f9a0fc409d831900461f9ca8f831900460ef400a85fb0be600742b08091150a19bc279915d22a214a46f2413b867a0c643e6813b06e6009219ec3192a3e15844fd833d12c60fc4506433d8632547c2b089fb077a41944bb83bf119a0cf44d543bf804628e218cc413063228b2191c23d1e8d0c6603a83bf0632212c4aa43198632287c01187dd12aa28d430085f30d4601d41de8d43289a28348ab84b9078a458426689fa86332a9c4aa42eb86220ab20abc189278504ee0c4813a804b008c3d58a24804725546a184d30c0217cc352802312aa350c20984d30c121814a2687e31f5d008e4aa828b003a0094011801502ae0bac4aa84d31a8618042f986a503b224fa0abc95529e601d42e2924706d20c8c18c83b10f0a1dec0ab441388262552269c4d312a9176e2d995ce8a5310344a443ef84d2143a1d6d0e321820b7e1218fea85af) (ReplayFast.packedGroup 6 0x26f458e94a70ace147c04b874e8f3b26f458e94a70ace147c04b855f0b62136c4018f61090e1d3e386870912c229ea243c487237e2642323d4a70ace157c29889bd0b624a2c26d86cb0f9e4bbca1a87bf064a167c2d1879d0a0e4eb471a80bd117e4fcc3a746458c8a191a3f7c32508c224b23d3c1ff1d3d120e8e08485090628442d092cc8ee737241188d9e8e3f37ec38f8fcb0486420238fc22904623fda350c3410f4d179e0738a7a8a3f499c55144c9818e0c92116c57f198634c41168cf2898332ec68489ed1a5d12fe218842d265e15043204461860a20e474e8460891b02f405181cd046e0c943fd8777085a23f41e889eb0e79118646e8b08887f464439a849c879729942308ad887873d247a684511e8d013e26786cd009e32fa150cd771b6635646dd8db703821024a0d83ca847304cc0918026846f2bec19240e7a0922524073896303fe084c7dc41f5853e0c92073c963209235ec0fe8d7280f70a7c4ce405780ae01ec38f8d7680f708e411e8d7c80af36e46c282351ba9013e36684cf039a029c07280d904ca0984127804f112656ac2d9805700f6132411b82a101ce07d4ad68325043e024414f818f133a0b2431087fc854316cca3040e78d9a0364127804f0b6601ec07284c9046e039c05385b3099e224c0e695ad043e063c150935f087e2292150c4cf1126172c5378a57001629e211bc5c310b221fc44e85990b3e1684382873d0a3501ee02b84cf049e013c13080d9054229ea02bc4cf0d9a093c027826101b2039405380570e3a316426088db14f5015e11b85b3009e093c06c80e5014e1b3424685cb0db21324350851f046a08e40f683c31baa44e402b877313e600bc423867b101622b410f807b097e063c200840b089a205c892451f8d421b3411b83c30d9a039406c824f009e132424685e70a3e36e438fc2431b61179e85e824321bd147e0f8802f0db254f428f88410bce20da350c6cd01ca0364127804f099208dc26795ab1126123436c871f1aee3f9c02b863b1fd61f6c3828fe50cfa1adc28f88f303f61fbc7ed86a103c51c7e36680e501b2093c02784c9046e099424686d90e3e35f480281f70a3e19f48018705201113262d984cf2b56029c4dd8f610a36063c38281a709924e4a4ddc03d146e2b3238fc23d099e0f0c38f8a231b0a1f6c1c981f714d50f0e34487050c3e26ec3544237809e093c13084cf046e0f0c50b8fbb1f6e08f47e187051109285e50b9037048640fc3829040942f08d411c90570e0a41621e1d03d1f8208d482a42378b66133c366824f1126013c073826101b2039405385cb039a193c38e8c59031e130446d92210786285c11b840914762cd2260c689099e56ac56793b70c5213043544acf831e16cc0e688a5159a4f0a1e1c64f11b6488450b8237078610244528b9a942f193c46d8d1f1ae508de11b9039206e2bf46784237846a08dc8288afd1c7125a68908235202124d649a902b0476285a49ad02b1e86090477d48938faa4a2c38f87210ceb1a2427cc61f0d511316190878c8123048c0998090887f0fecaa9404f899e093c36680a7009e316438f87d50e3a25a4130826500b217dc21f8674809f133c366824f12d2036407280a7043a131444986a9043a133c366824f12d209940e6804f0b1a4b0436282a50621013e366824f099e039406c84c5043a25a413281cd159e167c4ce82b7009e24d4048404f8096013c6c384f915953376740823d1ca92b3e267818f0ff925a63158ace912707349af85b1135e110429a83fb0c56120c4f5804f12d113160e68047288e06642d884c51126474445246818d02027410c4c8b8a624aea644c29f06260b0a643c7e11db931ce3af87cc8a33016c28c4c4fa1fa093483e4c4d9ef238441208f04988b100404a4c3388a620a25dac40d081237125d7c7c902b504e69c4813888cb11d42324b958b520eda5b4c76705ed2a767948a9c96c3182c9ba4b439e163c0c7488d5d08b23c12592c24f049a3c3249bcdad206642846fc909891df1c3438493068feb1fd4a0647558eaa24da417c55716851e6636588ee8de71bcc3cc90c5044642523ccc23d0f311bce88e9087044e42ca2eac6f32a02175236fce6b105e1ba436f4ae394220764567c6250e39293e384870d0f1526ae30984090c6a47da4a6c613081a25324c7c98f0e860b124b5c5cb0645068609d8b6102ad064e3d48323191e4c7c3d48511164a293c2e5896b03262b8c0a080cd258a06822e0d42522ed0c8e4e28c9513562b3c6218b27193e15a456a935b064628cc3a38b6e864715a49ad84d12a8a2c742d9835d098e14441f18c7d18ce321c647843b09ea16b4191818f183e1e6c2e04323878a3ddc25381a3034a044c07b832307c92b3e64a89c5159e2d9e0e781c902520c841614acf959e302a5b0c37f0211194605b86509357271464a87df15aa3274a448ec12446221429989ab02ad1d1e3a38156938b325413ac9c515a9016602c8274828b35041908144967b06748b74b2996b21f9a505c0bd14152b3e6a081290fc62d642d992452b264f3c2d1803d123d2b0e4bb878e938f0d3c4e3484b909611e4a7d4abb82760d1255cd04f1b9a446488d81c522392ade516902b1e863bec4868ab685d7063c0c582ea956f08a47934aad808a066c8f5939e9553381c11e8e1494a319dc8c691f49473)) (q (ReplayFast.packedGroup 6 0x26ac10f8699288a2e9c32a897293772cfc0ea49879e1a055c09d8045278d25961e786a70b9627142d988fb0eda53044c881a5033e063410f85ef0bfe51149b989730ede1b6c4c348fb8b6623ec3e9816505f21db44b2879d1326028c0c7819b0092087c61f8b3e935f428c89c8229204126ae7449139048240824c3d0231d16090489d4965879e1a9c96e4959821204ea4abcdf11bde08a46fa4955845238a247dc8fb129b0f3c35348fd89a6069247dc2f9075e09347ec488d92aa34f21e7c1a7111a0f3c2e58ed5157d239e0058a568b5f281c53f41b18abe16bc0d848dd8446395a22cce671cd237cc7308d4708b2398a40fc81f1cce09047fb48ad84623a32452ce3f04523882450cd1704e6171244ec24d075d226612580e68da32084484407580ea391a220c5b1135e4c5422086d107b1225e6fb8d68803f007c00880be912708c47da487b8452425a43bc877046208a480648779f9e090c84a485988fe4ae2423c03d008a05d2420d0c1205a3972410c95912c6259240bcb431e11204e96e934b156e1c340d6480b9ac208a46ae48038e2a1c1c28d47fd89a6068a3fcc35b073e21d443d923d24ba2c7c91c47ef9f063ebc1218f0e8f7b0c1c47347bb816602dc3d1c0d513cd1e760d194330349078e2d5945c8387070c0f1475d8dc226aa3aac2fd0ea9045654f81148e9f3a1c561438386f20e0a379c98711311a8647d8f648ca300c44a644a9857a2a9a1f2c4a907c917ae1bc90688a4f1cb4350411f8642149a043c0870102134c0d181a5023e22da29ec1cf0e560c4226dc53d0eb911860e589fa869318ac3128718836b06d494d8c0b14a606d4230929b0692298a230c1b5253629ec09e835d036a16cc43f929b060e0a041cf887724fe239c55942dd8e1e18120dac4db0faa06d416e8bdd08c114b6531800b15ad136e0d384db0bea07240e686030d524b7226dc5b3036a530405b80b309ce4d6c295818f034620841c787a90faa069c2e1812313de567c26d80ab12de14b414789cb0f461a841ca8103064a019464544db8b6606d40c794c10166068cacf84e726b6069c26d852d069652cc15a881289b706d4410838f0faa069c36c87a5051e031c3f795171cb50b7699980dc836b1ea426d8651036a118437985eb0e9a172c230800b034e55143ea9541125622f45728b6305ba570a379c1a70ca2139c3559545194e11843ea8c2118d632441e2834f1eed194623086510faa2b5a328c5cb1da917ae2e5800b16a506d60d393c110420374ac88ca70f520e3c95e8345071a06d47c245078b1e255a20ac34f08290b962ce89d7029605dc0bc803d01260b9495044618f52118426dc1570ca20372264c5f50392180c354893e88c3069c5b281a708c20e3c0668abe88c3069c3ea8c7e81bb03749e08ab281bb57f41a487cf0276055c02280af022616cc8d393c1034e2b2c4a981b5157e2b5c56d81090b5a4fc43a683511142129c254812301ba354a1a4c13b02ae01142d981a70692177a1e7c5b3034e1f6c44b8436869314cc9e391a2834f0d240ac81a681bb0374563434989b656ac58e8a528663044c09d43059d3a20e41988304844f330c113822304623482113cd1b044e34c2198c8dd16150aa603d84810d3e2434154829f076501ee03d91be84e351ec386899082730f3c09c883e810b02149d3802684db181c3dd422180e2009a0f3cfef21f61c4c3868dbf21e643d44a482451a5a397a0d3c4db251616c44de94a70ace2c7404b81a70abe47449c481e70a62120c05e95771a3a120406b85a10442562c73c8a2504da09c467d943884e3147c1a28ab884db136c73c94a70a62562c2af8567034e47442d884832aee12042d080d71a3a02f494589bd163a025c9c481e70db209b4125825706921c6428f834508c243b2136cae304c60d241a286f28443157c2b391d109b616c424195771a3a02f49c481c90a6614bc138822100e209b41298ae2844308e434641e7839214cc2978237064a0abc24180bd2aee347401389fb00e209c464541a7a94e157c2b385330a6226f42d8928b09b61b6411081e7031e069c0e6821b06620c940fa8379133a0bdc28380bd13f50cc636c84db251626f411081e7034e086c0e694a70a5e159c58e80970a660cc426489e9287208e4038824b04be0e52264c5330a5e50e410d81cd031e04cc091823900e2092c12f81e900ae26543d18dfc8663136c94585b1137a529c58e852f0db208840f3818f034e08740e68567012e14c42e1826904c2093c19889e900ae1a7c264846d110a17ac41344c98b625302198c1a704ca093c1ca41a78db2136c94589bd0442079ca538567163a025c2af85330a5e16c42648e35066251ec0c781a71006141c11c859f0692094c12c8070866302d494589bd0db2136c11081e70992063ca53855f0b6222140d183310e1a1c7c2308e350e6608e2198d28b137a1b6426d822103ce13240c794a70a6616c42e1893f0fde1a7c34e846d06f22a7c198882684434a6409d8d5302ae39e444280450f7a09643f741e7a94e159c2af85b109b61e7405e81e725ba07548df85ef1809079e3ce80b5137a2c74a5385670a3e025c26d8c5903ce35f46d082211b62191e386888483cf1e7405a8c59294e159c94589bd163a147c323809713d21eb43a78a7b0502249c7ee8fdf28621fe40f3838c8e9f) (ReplayFast.packedGroup 6 0x17a431d816911f208641958f2c82d309441278e9a821702941d383a9071e4b74128824f02161db42ec816903ba0bc47808f0b1d223bdc16986832a590bc61c782431f1615ec79041dd814a0e9c1d4838f1e323cbc0ee8efe82d30ea42ec80a502d20ea405282010a3a17141458429012e042c96e81cd05160ea41ea88470ae20c5c094940e8217042c2e241699212258c2ea410ba5ba0bc40b4824f04a20294145828d017a175c0858367012623a428e436788021474239940b06ce3c2474c8fab1f2a3c847d1861301610d9e1b38f0b1d223bdc783952d118e2b7a1b3c2431ef63c647bf8e950db627b2085d2dd049e0bc40b48251014a0a2c14685930216119c35e851d08e60d9c474451d9e0a3e6c1218f7888cf029496e81cd049e028c17880bd044205a414585d70b26042c2dc8251051a134c233867111d5088629c853509fa0882233c4670a3a29da35ec52f0a6601c2085c0bd0b72028c12781cd014a0a3433b944503aa4ae435e867108d61114233810b004e1feca4e95988d7b14e427e9599004d19c60c7934d0b49176677e8f6d04863d922ebc0a5051a0ea42eb85d91292243ca058e0e8bb30ea414680a50bae176477e82432216412ca0581f3111d17661d4828d014a175c2ec820128163c122ecc243041207bc447940b20bd0c5e8ce88fc85e34b7418b82f08baf24244b18efd0bab3bdc0fd8d5c87ab211c4c94317814a0a2c14683a90402171433b899307aa01148d842f182d20a341c782f117462eea178c28b07520e9c96e81690b8a093c78689c1132601240148251014a09fc178855512ea3c247908e991f563e542ea861323d90bc65d285c50d32264c5668f6d108e01145bf8af082d34b7412880a5051a0e9c1d4838f0b961f644e282f1062e05a406f89b31e123c847b68f8b0af70b4c0eec1dd061d05a62ec828d0fa6172c4e287d904fe4c949798b9f175a2efc0b48bc2862f172c4e293bf0cee44bc7cd8243131a4052178c28d0b9627143ec92dd04a2029414583a905e20c5c278d3bf0ced0c5e2fd912f13c223d45668243264a260480a42f18fb24b74052828b051a0ea42eb8201281619dca228909264a20843ce818f03a9079643b8d9a82fb3acc69d82430efd0296145828d0752092c12b825503ca0bc40be84f1062e264442380bf014a57b4277829106c734541b1823104863f421b1d09b0452405a18bc25502fa0bc40f2825704960a2c14683a706c613c41d484a9025a07642f682f103ca092c145828d062d13c60be82f103ca095412b824b05160a341d38997199e0d8e50d8a1d1e5a23e46e88e05000a3a641958009008e0fc405f80a509dd05f60f2824b25ba095c2bd8e1d074e0bc40f2825504960a2c14683a9238219c435e84a9025a07642f6817d062f0d8caa7856f241a0ad418b417d84aa095c0be8c251a224f7cadb84f101ad1af68e0844d199e286c50e8f2d11f237440028e991f2a0cac35e457b889a0bc40f2825504ae092c145828d074e0ea44cb91c10fba15ec6678a1b143a3cb447c8dd11c0a001474c8f950656347435ecfa30d02213435e457b895215c4096857b03b231cc3e685ed1229265e0f2824b25b9255e6ba82311b091dfe7508eb285e30a343ec82f1264a19dc0f285cb138a092c4c680051f450bc61d483a703ca1f4c1258e050b86092c2d992dd05162d240e5804719ea134c2f681a303d60ad417782f106df4e349cf43639c2e57cc0208990862f265c18b41e584961dfc0f28b131a2d079614687b903ca1dfc12a824b03960a2c14683a707520dbc7ba8cf71eca359c31581d9130e28840068ed302ea07ac0ae82ef143e29041b18a54845708ac4ab477faaee079412b828b051a0ea46698f651efe334477f87f1089a11fc23c847d1ef23ddc4db8f7b23de1dfc9328685155a0b2a4dbc03b04121d723f8c28d0d4d079614686a7075227bcabb87f1039611fc05e868d257200640f291968fe3092c4f79577137634b4405825705160a3450886a708f211f4507806f0fe226dc47d8a17164e29dc03b8aae942f285c1148f0b0dc23c1250bcf390dc23cca508c24b2aae23ec4f789bb1a5a0a3409b83e90d4e11e421886f2941f27bc02281cb051a290c35349ef8496345c4dec987033d26ee12583a9137a15bc4f78d170af626ea4f7c3a9137a46740e5828d14161a9a4dec24b253a2c4c70b8d1691fb16e450588fc937747045898d10930f18ac91f436f86de06f40a881ea929b082c6cf48fba55e3cd470982292aee3c1a276d07f21e608bc1148e652aee3fd206fc3cf0eda23ec4de80df07521f4c3538165103e1c7c4c985b30092011461f92b91375037e50789bd11f60f3c06f83af130e05949118279110a253429784ed13de1c7a4c3c05f0d4e1c7a06fca0f137a0f3c1d180df12aa19e407b882b8bc61784298882a8cf309e45bc888481bf26f41d183cf02ca09e44c380df04a219e206fc3cf141e0594442827909da488c29789bd0746261c2d980df017e01140d185a1094a093c33cc76d0cee172c33c94e8941f25342e249558f8a1f0c298858f0bbd207e40f8a0e80eb392403a822f12a927ee7e58e3f048241e24f9d48302c927be499826704ca532a4dec3cf137923ee1e788fb137b1a9c51649659c5607bc71d48fb879e172c4e286a70eda16cc4b288fb298226440d28251031a))) (q (q (ReplayFast.packedGroup 6 0x34743c785991986349c34b8d31065e30822ccc0470392092c05181d5049e17bcab582208b17162c2ce8d2889fb16742cd8ca48097470402544d582520c12025c04b044f16742c581a480970bcc02582270a6a14ac68e8433085a04a4546442f930e0bca113c22705e716742c581a2844f16642c5898709123474295842f09b2135c15d85990b16261c24480b5056a04a416082270d06012c26a84fd0a6a14dc29c84330f1e0bcc1788c5f2b1e1a8618283a08d070a4c003889c844f10bc26b84d91986089c14980071a6608c466f442f8a6a14ac217956d08590e3e1c7822f13f5040e353828d020518ee6198ffc8207040c31d89348ce30b040cf463b930e18ea209c413045e089485c463b8206067a304c0071f0517ce72388dd1ce517a630186a88baf340468185a48bab286462a82411ff240a43b7901e8af715ec424824104763f6a2bdce4f1cbe08d47104575a16e09047f044f1a116394485b44b19402182411782291c59112e8198eb5213a148485341c188620fa416c83f90249040e3f89577189607042258103033a066c1d283fd039a028c3ce80eb0d4e1bdc13d80650471040e0e0819d0336011425883fd039a1e74353870b0206048c4e544b1aaee312a0e0c4b10d12112cabb8a070d52189c0e084f08543340411a8d22838315ec22584b1121a063c34486a90c4e4d8c314861f0c1a1a9c6148c01039a55dc96083b10dee1c2c2ea8b49038209ec17081ea8383028c0e692c10baa02fc13088db005210c418e81c11ad629bc5268f4915da25a20e0c8db086215d40e088351076210c44489a5046a3c4c150953d1e9d15d66ae85751499175605b81030546272a2bdc44b096224343538c2918022b3407592b929b24b0437b827b0a270b84aa744f183460bac16444b1aaee250a225c6a70896001c60183fd0897112ca17890c88cf1d4c565444baaee06b2220c52b0a6e34cc6618791044608a4384957719d907762fb85ed03b90ff60039250877323ec7bd43a98e1a4b721d3ccdf197a090c668438f914a397a1b3d00d1cfa090488e4209903e25cc10482131a8a36fc1238d84865743d41198e5e862f1dcc6e042d19b2a36441188d8c859f379c6e982311b490a462078bb52201081e01c875c83bb158c3a740a59f16091c7064007874e0a341458007094e07741038251049e0b4408a80a52382121406b8cf50b7217bc24081d50b4233ec95c4115894e0a448c88a84814b077414682cf062e2fdc05283a9074e081c16885c50146073405e81150eee1cbc3ee431787520b442ec80a5051a0a2c1678a7703f60e9c79782431e020b4c77b42d1840e0a3414582cf14ee02941d4868924ca0b42103c28d05160b3c53b80a5074e0ea400281fb05a2060c68b82070536112c13e42079212202c3ff82070ba90b3e0ee800705160b3a168c183040107ee7b68f2105a207ec0f7956d1e110b3e56884b9096612ec55f8ac7232a2aca0eec007094e0294145828d07521f6413a831703ba29ec27882ce83bb0a34145800704ea129c9df81dc862f1b7434c86e7000a2afc12893250cee3e92167c2d104021a9cabb844083bb2b1c2588ab281cb190499740b187fa039424f4007800e02c40c1c62b03b502c60c18007014a0a341d48201059e0774314860d04a2093c058923b0d4e0c062dc82efa4ea53040c68c5881633e7474b8f051e3a02c47c842cf800e0a348e58007051a07720c1c007051a187c0c181db03bb345c91d812c83b708640ec4183800e0a34441412d9e663de41148f04821704a49ee4007830638140ee810b000e060c1d484a9025a076431280a5074e2a64145828d04a20b4417781db07520b3a177cf7b048e384a0c1c10b07520774254812d03b217c405283a71532060c177923283070ea4254812d03b218942f880a5074e2a641458129253a16e49fc82c7159a1f34a5d818285df066c0c7818b053907760858007014a0e9c1d481dc84ef190404741dda3820724145828d04ee011c67a8ca91a3a17bc30682d1000a09444c980a303aa16e417792b9056a08e402981dd1e2e3d9c7b48f6b1ee23d547b7863907720b54392867d038507768e081db1ef63c7c7c98fa51eba3e9c0ee83b90cfa18ec39281c283b707f478c81db1e461b6c5fb4277a382067c56985f3056a07641768625061e09dc50283010a510c3e1678f6c85e3087c2f785ff00450b4613b8f6c859f3d941238e0883f73db479081fb1add09de79081fd1f4508660258047033d060e6508276800f042c0038169858232a40cf40078752042c00380a5051a0e9c0b485f3056a0764312818283bb076c16988ba83070bb45de8bbf16fa4a4c0028251109e1b6c78f8f6b05a23d720b4d1c1058e05a47b68f8b1f2a3c847d68ed705a614045be8bb30916144a0b4cbbd000a47044ba81831766269c1238a2b19ea17bc2dc8168830716d40c140078eda042c05283a7075209fc1c7800714361a8478c8f2f04a2093c1878f7f1d2a552443740078eda001c4888f6d1e2e094412782471ede3a4c704805b1a3a3dac36d8a2e800f0a2c146800703b60b4c7968f8b04a2091c7c68e0d1a3a22a45de41db9e363c7479082cf000a091c78a8e0319ea511c15a85ef08ee05a695c81d4800f1db41c7830f10de210c8e680071e4200141238e03008e028c08a8b7c800f076c40e800700b6) (ReplayFast.packedGroup 6 0x128c599848f1495142e5688a8915b62b2c275c54b0ff1136e96e8f07049607fc77b44d58cde207a254cfbd03fe35fa241cfff0e2e40221fdc28f051a29aa1b8c37110aa1a021eac71f0e1e43c47f9822920f90d9e6f489ae862338e473b8c711ce9003e17c800e82ff0d1472141318e321e2c39f8920801f076c00740a5814a3dd2007c051001e1712011c3670046091c1218e248047356c7fd400f801e01441478023008a264c96e4023801e0a3c00f919705960b0c39595810e9250e402892dd051e53bc4908051051a092c1ea821d062225dc332864d07ee0fec275851d0f2212aa007c051001e04c467a85b9017a008c0cd87ea80470144007817f0045077617e8af282ff04c405a80bd0b7233d439f83330fd64b741d382b902460734128824d0496009c5d780cb02fe136c29a417b826233d42dc8129017a1faa098c6710b89008e00781a700a20a3c1468305026212a40d3828f051a05ec4c880230d96073412687270f861f1c3a487170c1616d48224131860a0ccc67a802309aa54dc16184f70b6a4c5c098818f0e7904c615c92792a6e465c2da93170316473a011c58f0e521d240988565107e4c5c2858021055a043477940218f420d043f08fd8801f069c028828d1d0e237c007872d004627343d0834103ba1f840108cf51fb107762d1858f1d0e112c26d866503ba38f406b93452749003e46f8e8700a2003c2418cf508820b2c7e682510496028c02282f1004e260c1528977062214d633290e68907003c2258e8700a2121470f91c10596264402686050e26120c1f385630b6a1e3c26d8486890715b49a2874f0eb20874011444b8e2a1c5c3c5444199ea4b72007c051051a0c14007810f00430c1446f89912ad60ad40ba400f9d0e069c146810f088205ec0ec800d001e00841784441849a094474387c70ec21d944e6802282f71f84302410f99ea04a41654051851e0a3438686fb08820734126824b0d12112c1828333021e14bc2a185410a6a1f140bd86a90c0601442fc88bf11be008c24185272b0505ee1468441039a092c344844b02f60c12087c28d08820734125868908960c14087817b8c4e18a43158f3b0215043e1468441039a092c344844b06660c1437d87090e1a0a3c4ee86a90c0617e432685310a8a14dc02888bf11be008c2418527067e1eaa028c131107e01442da817b03b24c5c39a82c3021e335442d44838c0617e422086890d521bec38689dd051a0734125844b06660c1438788df0046149c19f885b0e6e120a301c441039a1a243548333132a13ec30188df054a1cb42dc82728c0711040e686890d52265427d8333051e14f439487410c0655dc23f8aad0585180e1468441039a092c344844b0d520c1438784838b72120c085444b8df61c243868a4f0832111e9d489770c9a18f2220c4410e1a26f4a7a4441851e0a34abb833308820c1408584f70aca529483285b708fa1ff43544441851a0a3c38687090882111c3a98a6a888f04a433f4441851e180c3c68c29003e55dc384870d0666110409482cb0586465c313853d088e063c343850d0cfe042a220c333051e180c3c68b49185207ac00f95770e1e1bec384870d0db220e45738a4f083218f4220867b0d0a22d43fe819d232e22ac12c844b29ee3c3a3fec685003e4764556818f232d1e36abb870f0df61c24386828f0d3a1a7c23f847d0ffa20e44bb8a4f0f1a4ea4736863d0a6622d4326825504a6262c0de87dd1f1d1ff6671810b098b15c426246038e1e1c24386828f051a17d40e486030c0e18dc74386a90ffa11f409493731cda251445a899905fa256a3fec1c929e90e3e1c78a148fe30d6c1ac8a648fbb299c1ad835916811f6687690ff04863fc23e0c4ab0cf100261f880051ba223e450e80091d3119e604b89e91ad5177e125852ba03e3f1c0ff8d8a89130a6c13e42d191b61bec128888d0912082c0f982d089130cac24481ff12ae35f2244cfb5046210764b3820b03e63642195cfc3203607fc6c24233883a0cac119824720f10cae71f8231065510768408e67045e43d21bac2390d7a177a0d8c0a3049a331202bcbc90362520c1d1895506ea1c0c02b80f70cf1015e5e48d3700ad0dd65e49483074620aa02fcb490b661ff202bc1b106ea501c06f805f0a36107401e805713e6111660582791471017e1ba8bc90746255402f8251132110760d883750a3624fc4f9899283634a5c0d8841d19ea017e1ba805f25b906c68c685b106ea2f24295851b0a1e06c48e88489055e1112295c5b106ea2f241d189550bbe094429889910f824704717441d8d4613742d883751792501c2e387d90746017c2ef91fb0a5614c4299841d25ba2cbc8c68097034e0b3c15787cb0ee51f662f785b106ea47ec0ea8e5a8d4716c42f043758206069c2d885df0bc214c423c86a30c560dd43e28ef907611bce1288fd8859f1bcc16747cd9d923afc1188eb08d471a8c8f4879f0f7d1e46529830705fa299a3b9ca3f14891dbe7ed92e520691d4e5408a528e5f294c09e813f14b11b9e93389e88213294c0848a63287629ea084c1570276254c084469792b2055a2ccc34f27562b5a1d7c3af000e0eaa2c5c285138d13f6288895080c30184013442f8c82134a179c227085e0bcc16082b509fa162c2cc80048d070574590444189f613dc38684410e91162e29b852b0b16)) (q (ReplayFast.packedGroup 6 0x1c6428a809709ae2b9c4b981f31c7505b633689e9012e37b2021c1d1051e079c114816d039a0944125804302f61c644b1866d012d05ee0e687090d12111c527416d83a20f5438f89fb094e1c24308894d09d9039e072802905ba074c08784fb03a2003c3b6828f051a0c8408f817b21f608a407383d50e3e27ec38486fb07d213b4841816d0ac641ea073c00f01ca0c8401481d1051a073412684c50f32087434487d9178a0d12072c2dd00520744007828f0e1a1c4c072832101cd039638b82dd00520ccc00780e509810b761fd810f89f600a4007827f021e0b443e4851116fa2ee45d984eb17850b461688321090643ea168c2dd03a20a3c168848329ca3f6420dc76d0db21c2437d913f226e18d430a86110cba376c471802f106d0b463b686d9049e092c168870909063b0c89b87b720b10b46128824d1556092c12782dd0db20b44898913d227e3b0c638905885bb07443b686d90e1e1c0c38a82dd1fb206c4126824f04960b4489e8ec3226e416430c926a85a3090c5e1914b06b62df2087c02903a20ccc007810f0e1e1c5438b817b05a21c7c1168ce7111a15c40f9822904861454174903085a3043c0bd87170e2a1c3c01481d10666003c14781cd008615c428a809709ae2b9c30040438e2e1c543878043083505ee38b87150e1e129c01481d1001e0a3c19093050a6a106a087c02903a2003c14782d10642180c386871301cf207c38f810f049605ec56680e68c070c8487d82290486421419081cd098a1a2488a42d180520744199800f0982090c072860305a218ec38c857f04963b622bfc2430452074438f857f1b4e1df40f890308c7708a4384863b0cb51996332902f03e23692332c20b03e6363232dd0a1041636b231dc1d10496244a301c24304520a3c04b856d0cda180c37d86110c760734125868912ee19363c489390c7918ee0e894f48c232b9c23e8e6c8c071c6412890a481cb090412181d1051e1c343898515012e177c2b6860303e6412c6868e3b0ef60392301c097221e25cc69c877b1cda2e848294515848614541258ea7041607cc6ca4515848608a40e8888d0416369a260c02903a20ccc00781e70ae21c3438985150ef61c4c386802906660a3c36c80970bbe180c2008e6d05362e8426090528c071c3401481d10b89177e1258d2d19cd15c60e8828f0db234cc2b88097080219b489b85df03e62dd4a7a45df853634b45968ec28ae307444b08ddb0efa29ca27dc4db09f5145636b824b1b86082c44644fb851e0a3453587d50ad2069c01481d1001e0a3c27d8515103e1c7c2f18acd0835145638785e289f71f54014813106421f542b481d1051e13ec28a8ce704a2092c2b8809709c24c322b8c7d5083a25cc38a93a28a2b069c147828d0bc62b9c38a84e113d2370c6e9824b083913ee3ea8569051e0a34114824309f627a404b8da70bc6092c38a8d9503e6379a014c28f051a00a455144fb8faa521a098c70f274500a60988029001e0a3c0da87d5280e069c2888c192746176c06e84e11596294c564872f156a1e5456044dba80e0a3c0da8ada826300a4a03828f051a29ac0da8bc280530a3c01481310e261c2438a84db201244c48e08cf52252121428a8e7a89b700a400784a8826300a4007813109530fec241c51104fe0d3c5d98bb916fa2e1c2a592270ff22f0a098c1db07f61db436c8fef0906400480487810e021c3480390052006184431a867d0dea19744708843118a1adc2478ea304aa09647dd8ffb06b62072014c1db00523c3a021c28f012e04c440f84d715cd00a602181330252003c0ed80290a220ccc14787170e1a1c4c0e1809717c6023c2b6894100ce10b4a3a85d900ce019400d87130e2e1c04146877b0c82193427d8cff19f232dc4e6848f182e0d3c61a41c38e1a1c4c78387170e02048c09980290ae2177c31a84d51af636144ab8781056219f430781cd049e092c2548d891af212746a68d730e4a0b54247805b1426070a26ac70d0e26136a021c00f03b600a40218f0f0e1a1c4c26a824f03ff09544ab888d065607fc44944d58e261c3426a8d4d0efe3a9412587a689ab135438687130bbe0b442b8876d0db2123c26d8d851b06091c33e860f0c6a351435b88f311e2239446c865b0d361004204844d279236022efc363049627822b8c8a32042092c1188fd685a3095c37e82d08ac72a7441444a9849a092c25444d58e1e1c5438b85df1fb112a6254900a88371c5438784a711320f52021c1db00860c8416584d5083514d61ea8535103d1356190800f051e1c3426a871f0a6b05ec566441b801e076c02183211ff105b62b8866d111610b2021c00f03b600a42888333051e025c2b6866d02da106c25385352752010c21645358e1a176220dc16d03b6003c7f98717083505b60ed841b0e2e05b220dc28f012e19b400781db00521444199841b008614d220dc28f012e135c57382dc80870a3c04b866d0ada010c047819f00360fa438c82510d8215fc4bb864082db0a3c04b866d0ada144419987010f021dec16481cf0ac6106c021816d23ba023c2a3806509f649e432689cc8ac70a3c04b866d0a6b39b40cf41bd849a093c0de402986661db41478fef090633cc80483210e021c34389877b0f0a401480085350c824cbc0478e230052010c31d4535a00240142538d7d083a092c12a806f02fa) (q (ReplayFast.packedGroup 6 0x9348e082bb055e03a40958d571b4636ac6cb8d9c81d30934014828d00860c943a1866901ce1f5412c8253051e096c38c84e1012e0abc1c682bb23820c9c30680e9046205c46298dce82e31384147828d0257136c4f440e98eda04ac0b8817b196203a43f987cd1d56355442288d282f71f548b641718faa3bd2095c7d521d503a63928cb110ca1fcc3c988510e721a04280915481cf00a41468043064a1d0c17c838d064e096c12c824d000a039c96e88f91f563a647d682bb055e1a0476b86171ebd039e12d825904a60934014828f051a1c34387862b0d3e0a9c630812d1a2e2b9c25184ab1226120c7c14043864200a4074862901ce0a3c34f9065008618ac386824d051a04a40bd411da9d2107429582290cb503a6146838d049a0c8447f87e11e21039e146838d049a039c15785072789039e126808f84e253d2014c003011d003e1c6817e8007039c001824d0881000e08e8701051e00a438b95ab04da003ca7780e90c16000c2d1880481d30a3c5a494ef178a17dc3cf81eb100a15049cd952104fa028c5668079824e4ffa001c11d0e020a3c01487172b5609b400794ef010a2d245e287a90e2633d40738159051a1b640ea860b06c62234402859f0b021b14a90817d04fa01bc28f8367091e1ae447988f7100e20540748dc3081e015432f800300f103a601e80930ade10b491791dc810b0e040c78f6316c1003e014811d0e2e56ac136870101ce003c1c0834d0521003e05a80bd00522f1408e828f0e2e56ac13687130e0233d4073800f051a021400d81cf03960734303836302520b243a49405012603a4364825903ca04ac36b851503fd04ae4cd821712f503a60e681cb003603a428f817d06ce1b5c24789a2810b16e405e811d051e00a438b95ab04da1ea4389870119ea039c14686d9010a19ec221879f0922093412588050a6e161c26980530a3e3dec7bf8f191dfe07cc35a40858052047438b95ab04da039c04280191415021667a81d5045a182c05a80bd0b8e1c5c3898701004e05240b88085025615bc21a412b817a0f9c2b2812b02ed021601380850c8215941f34171804e4c241b1822d0b72171c24080d711a2168440295b704b205f41ea864102e2068a1eac28f051a0b7493383fb1536123c45142dd8dae3764536429193062d82136c11d001e0a343f0421d9e02090c8a4905b1d8a377c68c9146823b039c67a8fd904a206c4125824f049a0734014800f051e0a3436c8c0b178a056c1a2818f043a047438a82570092264c16d93e708d609b489e8d33226244fc8048ec320b234d433e848f104e148429195f90856376a136c34504da090c81390191f8e3aa42eb848f00423fb416a8bea84db45ac7659161091e2a6c3f88bea84af3f640ac9555159a07c612b826d204a37b48b58ecb20ce455c8b0840b091e07c4641426d8486404c80c8ea90e76362a12bd13d226244a4761873b1bb5081e35b89230d3504760738cf51fb20944125824f051e1b6438c81e703a62b34226811c83a707440e982431bda3b2c833916719fa455a0f3c4730092264a0e9cae12279074680f90131f8e362c0e2902482b7403c88f824322950476014906502522f140738cf51fb209440d8824d02b2003c146810f0bfe260c3a48345229a3bb408e9144821f55540ea40e78052003c147870d0e121bec387808f19ea074428181b101ce113434e847f08fa338c05e8129021e53a414786d902b6182c12987bf141a16041fb83ff0126074c0f382071db9074e898913f22523b6c12b41d18052023c0218cf5051a003c386828f03a22f14aaa81d283d3072c0f48826848353a41208ee703ce44c489f912904af25843ae4241990e081e8139013203214ac10341e7845224da0e8cbc5025207440e9c90d071a0d14807887b223d0746199818f0d521a2434286870a1a05ee1f485af1596119c0bd82292b3505ee6438ef1202505b680c915d22c644c430a82291dce4274127824b159a3b1c83089e123d9043e0e7826c81cf53bc00f8129140e0ab4164891b0b5d026e1a789d0811f350401440339cf653d4804824f049600cc30a8ec311824162021c70f0e1a561a014c00f051a0c1419280290e1a43ec146800f060a0c940478cf5008600a404d870d210a08a47fc409b99ea1c3c38686d9049e092c34486a908fa44248868ebd209a444404d8ff8811f00a438786fb0e1a010c14790fb011e093c34486a927ce443488b8ebd091e2b1a047c38f09da4704ab58431011e0a44559408f9a8e08bc6cf402980861b64014824b011e207c8e0956b01cb039c072904321e654146e0849521dd039e825910f1b92194488240e5848e351c71b8e65038a3982047ccf50bb1010e38987090dfa1c54014824f008633d49034043903e4704ab58459222a091c87d40298e3e33d4119400f851e003c1998029021e0b7407280e7008615c40b6808f0e1219b404b857e811f090c11481d1011e1bec12b888d03e640c2047c24104520a3c146817b04aa01bc04785150e1e128c59989e90cf236a4aad8d50811f0a3c04b85df00ca15b43878e85011d05ee332809702f62b9c26b86110e3105ee0e8807503e638ca0b6c1d1051e0a340e68251049e092c0b687090e1e1a244bb817b13d2025c33c8d4f1146123c54d85730d5105ee2b6864c82db092c128824104860744147828d02da) (ReplayFast.packedGroup 6 0x3f62019d009005217c4147828d0e121bec3878627226e44fc9d68033064a15c420d4021805217d4147828d06fe06549ca824f01b603841a188ab1fb208e401086290d3e4d8c775914123be44a206bc005185e0a343f080290be217d4002800f0e261d0c3868633009e1dec3c287170012172414785390a8605340a880d7271a0ab4164804d004e09dc59994a5167a221c2dc848681af00a42f685f10bea00140078713051a1f843a1870d0c66013c173814d05f21c5c3808009051e09fc485805307ba0f5c1ef850b0f81014e0ca837f1f66118c0df404fa75a0b2c7e6804d0d7e14cca6440218bea17bc2f686270c7a0082007c28d051e00a4002862b0bea075c83b824d06fe147c50d4009978a0016014828f051a0014004800f0c56014c3f080d7009d033e0948d412aaa033c95c40d79f5e3e0c7c78f11048e0d1470c80a5aaaa511a029c029001e18bc31580050bde0a34052844b05760abc0cf885700a50296146828f005217bc002800f0c56470406b80a5033e0d1415a86ce81af014c049c093257216e4067d4472975024e0c782b5033a33ec1a180d70f39014e1a281d51e59010ead191d6801f003c2e2800f00120a340218d41009f0c943504043851e00a4004800f0e1a1c2438794f50496189c20c9305054e0be404b804e801f003c38780290c521c2414780050df61a7c2f68b4903d6008c21886270e1a00240218419260a0be4027c28f051a244c7878d7105a227a2021c00f0e1e00a43148709051e001437d869f0bda2d240f5802308621c3400485f5051a1b64021824f013e047411c89c102da090425a8a6c808700a40078629051e1a7c3138249000a1bec2f68b4903d61c342fa827d014608e44928aca80472b34244400f801200a42fa85ef0bda0a3c14686d900461884316863d0fc2003c0218fd880474b7401485ef03aa092c127825100460a3c14680530092264c2dc804e80a718cc38987150cd2095c192404f805217bc0ea818f0146092c128802305f2002400285f5051e0a343ce92b92b0a08e419280530cd218cc23983d10e32025c02780510dae0fec3ee8f7480a300a433485150951013e01486690eda183436c8ef71e0e070c9b74023805217bc147828d00460b2c02292dd03aa264c2dc83332b0a013c2ec8a970609013e0c782c50a4e0e9c39e402380461c5c7ec8717005218b431085ef051e1b64021c24f049607540e98acd09ae11dcac28096806b34cc68082431a7d008e014862100121d0c007c28d0fc21bcc38c4009805217b4147828d034e00240078035004656ac5a48ae703d616cc9bf83050c8e1c7c4c98045059618842f34023806a003c011899100a20e3a011c035001e00240d3800500520a3c14686d904a2093c125804f00461c3438484190c4e175456b4023903e17ec01188970086024c0678e391c4607bc18840cf848a1154a759004812726ac82b9003091e07bc35840438722010c123955b1355010e1c88043048626ac4b2848f0d61010e70d8e2d05a62a1a01ac00f0012069c0028029051a4704315862501261c043ea8043019e093c125804f01ca039c01a82991cc637cc734848f18e900d61239105221e3aec01a910a81cf43c472f90f721ea12f482140e5851a002404987d501d1033e0748232808700a431581a70bea17b4147828d2b56007ca238047278e0c1424e8042812700a4312862f0c56003c004828d06921e2c12895ab060a033a007c009051a003c3ea95ab0649003e004828d2b56178c2b4832480130a3438b80930012302c19240098126133c38a87030e1e069c0028029051e0a3407280e7057617d42f785ed0b66075c0078b4913260022007c54d0fd2005c10f800e81cf13840d386330b6614449fd888700461fa41a240e5805217d42f785ed0c79024e38b87150e1e069c014828f051a024c317812b0496181456685e68127133c27087170e2a1c0c38781a7000a00a42f885ed051e0a3436c844b0ed604c42e185ed0086092c073881f23820bcc07280410126025c2b5864081cf079ca238632808708cc5a48009aa423302002c029051a0d44126825304b2096c1c6804301ce001400487170256112c488813198160c12095c5f50bde17b4317871f181618f4182400980520a3400486690c4a03a438f40098052183414687190faa0024074d5ab060900260d38327051e1b6438f82330256470447f800915ce43cc82190ef038a0c5a002c351049a010c073828d071a0c9c12d82590052183436c8f110e2e1c4c07491c1000a04ac00490f321ee41e487883711d7104ae8409113221e3aec1b8910a801308c483f8c4f1d5a420c83d86350cfa123c2288206800b0a341478029049a096412d804301ce3c44074862f2ac60bcc3f087130e2e094c2fa81d7071a275c002819f034a0ad4283400593ae47041c68327000a0b1c1a5812901ae2b9c0044005a3824bb41c682b50546127495c85b9169204ac04993cf1d9e1f0400281fb03ba2ba2095c56d271605e425f40e9851a0a3c014824d0086039c78887e10e260e344c8822d13ae0ccc3a182c50c660b2c19c819d0e79039e014870d0c5601449b04043851a010c19280e70faa04c41468043064a039c3ea8511034e00a43a1866904b6093438c84e101d24ff44c840e980860a3c0738029051a0c9433487d504b61c6427080970e86))))) (q (q (q (ReplayFast.packedGroup 6 0x170c09492331a821674036817705d23f22036c5b32466168c6a08c0b2b561c2c027891f0432288a028c5b3025248cc6a083212b2618dc2d18847123d008e2ba8e54800b08e44f14003800a060c0014005800a000c0288cf50bde008c051821f051e0292028cd41000b008c125824d00060014028806d05da0ad4031406d8576018e0ed8a27033d014614f9277258200a615d92b8800b008c1268251000607241468029000a17bc0288063064a1f2455540638d860c14187405180460934128800323820a3c0d881d50e2e024a01accf5008e0dba011ca1b051a0a3c28f80c7003e0012010c1891065007e1c08be8801302f405a84608007000c386802325b9000e001801f004200240a588ef0626344c189810a8013000c09480088043007c37d8021006a00a400285f10c4e140c9d64035800604a401082cb05861cac00f8627000623bc0a58b550e910086001816f0626002600f86fb00420a3c01480050be21a7c31385030011007e0118fd88013007c004402380060564010828f051a0734128824d049e092c051802300da01443898715036200140a5894b006a056c0f8862300920b6c03184d3024e009c0cb807102220aac065407199462e02031d59900e2190caa9405180da008c010824b049e094414786d900a21c640f381d280a3014401080a300f2018c001407980460084051824b049e09440e68003005200142f781d526ea1504ad2807880db0084001825104961c340d8800501822432011c02300060934125831309164a32011c00300420a3c126824b04a2008c01485ef021d018e4a5828d0fc252ac1be94668007000c3f7806d051e008403d824d121a018c0c794530f39018e010806d00f6018c12587090006113423e8f971f5235c424a8f2480c7243412681cd0e1e0a3c566932f08fe11f4031818f055101ee37d806d004209fc03d8d2d053609f41bc881280f7008403d847d0e1e1c2403680031f06202c218808480f70a3c010800300da1c24387807b1f0653bc5a48ae710160214218861b05b2012429d84d3084d0216147828d13d20d3c063877280f704b41dc8f830d3e18a4573880b0862103c4578a6c80db000c146828f1f06008401480050d96140c0d892dd0e121c3c34f862915ce202c21886e680070ea4010807b00920a3414780510e1a01b40018073039a0934127824b0146264c11085b9010a164c002873d0eee519c1a087e10ebe0bda03dc70d25ba093c125828f0e021c5c386871300da01cc36c84310a3a205c16e80e50486235a001c0210142168c03680730e261c3438b8701051e0a3436c818f0312066c96e81cd049a093c12581d50bde19ec001919b00f61eb410e8f7480f710c402480bf0d1a1ddcacc406d8e261c3438b870100420a3c14686d901ce01ec06b80e90b42063c0c484a100da147496e8d2d012e09342008cd701ca3c2c7808e91091e33aa074c0210e1a0a3414780e700f60014389871725ba0e9c2c9806d07f6092c9978ae7012e080403185b901d2414c211875f091903a6147932f00c62b9c12681cd0e2e0aa206bc24f01ad039e147802100a21c34036932f15ce025c00d85b901ce021638692dd074e0212073c7c90e1a1c5c14685a10b461204a5583d10051021612685c70e261c343808021051e068c2c387a1068e021439e82b90c6501ee002870d004201ec0c48153268206f406bc29b01ad01ee00287130e1a008414786d925ba093c125806d265e2b9c04b81550b72100466b8401004200f438692dd049e1c040e6828f0e2e10fc125824d0b2614741d380050e260a3436c834f00f6120482983d10ed21d8c4e680e51e163c04748848f17fe2d42072c2431d323c844f68fa280db35746b382431add0146147828d009e014403680338faa03740d385cb006501b60288021051e069c0278b49265e16cc146887f110a1c3c03680d713d206d4047c08f1569035e6e18957048608a46d3408f94fa01dc529406d910a1c5438781a700420a3c2d9887f29ae4fec028804f16924cbc146824b03a2014c4f481b514fa145436b40539bb6090c6f640518042013c14686cb0a0a501c3e78325060a06c438f870f0c8d013ead58717181500ce5298119036a0f2c6404021811e00cc128824f009e01443878021051e0a340dc8a9a80a31814027c70d0b8900ce2e2870d051e3e0c68b824d24ce48dc367829f000900863cb84a080130ab4164400580120a3c06e8004801f1c5c3024009800a00a42fa828f051a003c004802100661c0438687130fc2013c126824f049606f48c185330a8a05443a186330f1e0be49a3805100a6147a028c0290e261c343a18633009212a4028832b09aa091c6a2404f8e1a1c4c11689910b9200a42fa85f1051e1d0c319804f00920be43c2877b04ee01444ab84d5095100ce0198c2f000900ce004800f000a00cc29c85c9005217b4299854500da05442fa828f051a1b643028fd9265e028c1278929009201140e986690c420c9416540338a8a150c2998009001e00a4147828d0e121c3c31491af2a1a025c1928305116a372c95a8b9e8043002400780050b9200a430685f50bda0a3c14680d71a6600cc01085330a8a05340a8806d20b2039437d86270c5254340298249064a04cc9ee40e5a01218147ec932f04a2093c6ed913f1d8600bc2e64033805217bc019860503aa) (ReplayFast.packedGroup 6 0x1fba056c127000e0a2c0a58251049e46fc30291c100060304056901d1d0502b60568cb8824f02c40494117822e049c7478e70824f091c66e41179efa434c11d8e8081bb001c78840bd81620ed204ec23d05bd00ae1158c270056123c7208e39013a1462022c197022e23b405e8103008a4a6c093872101ba099c3668919135a2e32093c045032e045ca7e88ed017a1be408a819b01de2824093817f219e3fac75b904112624392022d4fd11da24340c78117017a040c56689931412012402281b10c4e4d8c1648337135a24945c741b191da1a2405e86a8832f23b434480bd09f1037606e9130822f23b434480bd09f223b4130826329fa02f439081150336065c08b419b95fa13940f34197817a53f447682630e42045413086d90d2a05fc86795b91fd643940cd8dbd0c3a00ec6d78635032d066e476826329fa32d436c8695219e56e46918feb21ca187401d82e90c6a36f41058197881a20f20bfc2352026362c80f9027083e3aa20bdc6270591045607a8acc817b02f4a7e88ed121a11fc23c846d0d3e1a74a7e88ed039a32d40cb833b022a042e36386670c8a3f22073c0e7021502f6a7e88ed121a11b423f847908fa1a7c34e817b017a2f5c0c788ed039a53f4051844d0db2209c363864502fe06c40cd91312012376c894913f16f641620d8d0cf1b7a3fac86b904116f643920cdc2351b16403c8138fc707260a220cbc2a11a6505fe0e68bb704ca08820bdd4fd11da24340e6847f08f211b434f869d17ae28243228115831e209a06ed2d321ad00ce36c81a70066045490d83cf04f23cac6cc8ca7157a2ac45658a390fd900ce02780dd0f9e00ca06ec17b280e03740d385cb0a5a2afa0bdc5b310fe013c52980dd034e172c55181b5156a2b04532813d02f605fc2ed8acb15920f144008a7c82ff172c0d380dd154606d4288817a82fb0c1451e417b95b23784532417981621f7a000c61300010106020954f0bda07620bbd2272b1d016e31c805b05aa07840ef4023a9c2008c11a823b1c4d05c649983b0824f1c2c37c870701ea045e89490c11d8644dc89f841f1bb5037e07680f30d7902d67688b5d1e81001605991ab000a20b2047c0b5011e045ca77921b088a037c68e81710576049a08bc08f016a172c0d3918d138a486c22286770ea102d605a808f80ae01cc94e8117231a023c2e581a7138a16c4911921b0bc2535c2998549088a130c52684f5299e1d342df8a5314da292c52b83ed0365045e2e585b32446486c299844514de10dc47340b5816a040c90d844501be511c78840b58b9601cc0d389c5050602d4abb81170ad2111452886550e8a22d205ad2230b96069c4e28283231a16c40398569088a19dc32a90dd22ce090c11894dd214202d405e824b049e0dd435e868c82e301cc3c3860900e105b67c08fad047a3d420adc62113d614f41a3415596ce05120a8c00314590536389860482973e0c0a590a5048e39320a5c22f1159027e494953280c300f404f80608263189c8e5412b8162040c23c86a2824f015c0b2821900be067a049c093108104760e684c882333c8411e8f128223044466341158fb609d2087c99d237d0396837822f1ca9032e20985f28163001c08a83ab07fa02c42cf91bf23ae0abc06540b1800e039466483fd198e043c0518119033a066c08a83ab008a07342d294670d1e035c15d8a2d1df6040c23e8479089a3d1c7a48239024602c408e81270e0a1a7c7a581e908120f247894127800e09d4798411d998e332436c92650f721a2c4e48f4a822b046400380e5198e332408783fd0146476c347869114690396087800707fa045408783fd0146001c0728c59043e55c451640e5800e0da407283aa8223337c11e8cd081cb044494e810f033a0ff400382bb17ea039418f810308f24a1c05d81270d7619dc7f4811d1779049e382820314f504461fe810f000e04440658a2d0206243460083ab023205bc05d94550a7e025c997932500ca3cc437b827a823b2a8411a87571e09046600383fd021e04560888a2d121a2164081411187fa043c0038111074a33d415782bb0bde215c0ea411181460eacab891da821f001c42e800701d20c0408140e981d23df47a6823b1c2903a60748247155103a67a1823f1c15032e00380cb01d251ec28d868901ce040c31393830a7a1f5c45f85b50b0903a600380cb07fa28b439580070206189c23f80e71802068c918937281970ff408780cb020616e4003890d054a0394074410f8196039c93a8102821724341a091ea81d30eac19b836d2759039e2d185970b3a164419f827281cb0ac495c81a303aa17fc17540cb97ea032a06bc7a128cd032e003893f01960cdc1d540cb800e24fc28d81d50bfe583c9d640c1894e121408a40bf8532114c4ae9104815b16342dc84ee814b46ac0c489e7032222dc05681a480af1f4c02b40a18712054c5b4409381263a3411e8e7a812708fc11d913c810b000c12889890fcd01ee3c087e680f33ddc7bf8d671ef63d0c20f8e9480e3000c149406d82260f92028c2851545013e0288c0b2b562d64027870b00e201b4094856b0b66170c0cf81a32b524fe40ba8847085d01c60e481cd127d01b603695ab00a22d642738ddd0ad6022c2d985c3025248cc1728d4080db01b4045812911fe4af455d406d80a22d646ee95ab18161bfc027856b0b66)) (q (ReplayFast.packedGroup 6 0x30320abcb19028b04bc045835901ab0a1405e408b8286318ca03808b025e06ac06a82fd028a318c0a19407025e055cae98c0e82af001c09780cd07360d3c547414598c6050ca03808b035603540978143064e501c1ac8285073e27dc63540d598c603545294127824e050e0048c6e826b0d544174127825e049ca038c6b026a126c5594135a4be2d8a093c12724be2d8c559812b800e04bc63180cd18d64b3c608809923762324288917718b9049e58c8ab3000e497c5b180cd13f2051463540d5963a1de2004c0d5025e00240da8127016231aa004c9f9025e0354633812b18c6049c635958118ba152c5598145163200245f08285018100264fc812f0256049c635800901a904ae00387a90b66217c0958c6b1566001c4fc80cd0e8e2d8a095c12f01aa063c9e18c670ad22acc18c8b1d18f20a1462886991e99035660880d50256001c0278b1918ce04bc142834f035e3d0c5b1833d01b9035609780d5069e304206ac00702561ea406a412b826a000c0954135825e06d40938c6a8257001c3d4812f025656848c08321071a0e52095c51118ba304409781b518c616a458a8b9916c63b949488be080870de41818009808604ac18a95c7001221e2097c007185504ae3af837924ae0c54021821b016e2892093c1270256318c0c4934f06a2040c9198c110b4e2242095c12b16321e6c1ab92248257040c60840b198c604ac9a4921518de2c648bc8b63173e0c1c14080b0825704ac9138c6e8257318c095812f17c22d8c9908b18825f4ccc559412b82aa2d9c3298ab502aa56842888acb22ee23248dd923d15064a8c5b141038eda040c559412782822d8a081cc6b2666001c0668b6280af001c02b4043853e0c541bc80c70e66010c10d823881bf49fc41840dd800e0a4a06ac7e31f05021e0439186819f001c3f38f828193001c06640c185fa1fe205ec1430aae0bf468340a9800e12640fa8fc4814b3d440d48ed0802f1c14383801681130b243c082c28037001c3d087e100890066385923a802f44a46ed840b2261004e0c481be801b022405e8b7d001a004c00c801715b90066009800d017a00640a0851115ed0066009800d16fa005e18381350b6e04dcac087710fd655dcab989108027001c0068089168a03342888bd8801b001c5ed800d011202f45be8013169601cc5f78af917e60c1c03b8be1000e16a41db80cd02262fe40cf856d098e02bc05d89df17ce2a445f590930a523382009cbef16fa02f4044800d1696116c57c8bf3060e4cd2006c089017a16ccaa28b1d001a004c653801700362d2c24d80188037001ca03935d01f203d41ca89d727850066003830517be2fb4a018be4802f001c5ed40138d56157c4b684e701f203d4203400d963a551405e800d06c2001c5be8bcf15ea01dc5e889f117a9003600980190b66005c0cf81a3031e003467a85f10c5e0a72006c017002600342d987ea802f004c00b85b30b86006c9e194c1044e168c05280a9071e09cc40f40a98582261c1788232803755145be808900260d8458e8281014a006cabb82b501524d740609189036a2d340a08bfa8183001caa28b1d194e16cc294885f1efa44149de834f052d02a627380f70a5242c2052c0bd16fa0c1c57c401b803603dc054935b0e3e092c06f401b85020e54496825f0edd004e05e95450026006c26384d28037551405e80130b664f0c0d180b30471004e0038b7d0036004c4d8895f136a02540974089937e001c8d5908f017a2df406080cf078253e401f8157019203541c58191014a02245928bf70fc61a9c1418840819f423c5be87bb01aa3c3407e80fb019e037435382530da10376401870f0411033e06a87bb01f6086459280a481831eec0cf40bd988205545a58007017a126c5fc40b186ba02c205ec0cd17b102c624b839e815b524456f40a9800631e2047c5f50bd101c61ae807102823262038c35506ba3414038808f02820d7456c4071800e0d741ac835100e20c0c05480cd17f6350410a83130e6622da054c07106ba0d641a88129019e32245fe4071800e0d541ae835906a22f3461180cd062601c41ca408f800e0d741ac927b019a32045fd8b2b07d604f4aef8bc118da233493f87bc80af1f847c14053a202442c22b82988053163c2d181a4800f00a402b800706d2014a014c28b0051017e545836280af00a402b816480a702c41d84045808a025a014c0b100a6001c44080290fde014c003818f015200a408186892396113493a926502e218a491d82510496017a029c0a90b66326c029810302560bba029c0290c0a023c02940a9805206b2029c0531b1502762f78672812f0eb404b85cf2011025e04e8a4880bf3e847d48f251f2e3ec478781f300761d72014c02900be060c702405f805234dc1d7824d017900d68e0818315a500a667a85ef006a511c0ea89330b7200a41d74035816200d46058035063a02b201ad199016203741d780a90162466406e83af01820ccc1798d1d008e2d1cabb81c9011e025c02f819d06d200d206ecd1d008e2d1cabb81c907460aec1578343000e023c02f8097a31a069c04b82ce8183015c1b58006815b0ebc054c369000f001c0c180ac800f02a400380b111d902a605880ad121a53f4003c0ad020616e4003890d18b202a40d24007800e06b2056c0c1015a0372060c0b105ae02b605880ad2ae6) (q (ReplayFast.packedGroup 6 0x11e0108a8900b22b440f795af14c609d456b8047152620649cc404780422a240f780592b5e09d456b80b115aa1d6c53183590f42208c00f8381050a02147a2402183de1d9c92f8a63070e0184010804715ae0d5418d8a931b8e22e4131801e80c3497c0f78a6314a601841aa92ac80c3497c02c81ef14c62b449678a932ade46ec46484fd0b310166a03805880af0fd4004404780422b5c53d81ef070e0c548c08f67060e294a010c76d00b207bc1039267008e00843b680568043011c010876d03de298c13a8a89070e081c4fe8f74808f1db402380598066254c1218ad4808f013c52980330b9600840f78323008e295c532874d13b222cc48e404783de00cc2e58323009e294c3b68a4714fa0a1c06e402182121cc43b68151035a008494c8697033a3a1a010c76d00420824001802103de29ec3b681b110d500860f7815114a629ec18681ad03120424398876d00c2000c36587d101164d04054919b01b603843cf8201046608e401095a300b2011c968408b80c2000c0a88a5314f60c343b6819d265101863b6815114f601840ef817c80c3062410b9341077a0974134826f01162bec609806128f506b60a88a5307160dfc0f78259070a0e2ca3581ef0eda054411b835114a606b42e5803306460a1c98c89d8835b0e140ce8237071643ec0d6820180064ca20a8c76d009e536cad7934f208e47f41ed8bc503de0d44565826b04e2153c56d8a93036229ec3cd90c120b207e44b841098eda05441208109009e56bc1044109848a04240a881ef04da07bc529824502a2157410086f0848309140f7810904e205443b68257033a09b43ba8a61080a0d6464a8323048243b212bc245021205440f7825704db1dd45fb4257809e09140a881ef04da095c64a8a5f06b2104212bc24502a207bc2aa807f14c2299432a839906a20d4c12b8a5a84db0d6c2088ad4848b04240f78a67048a29f41368a57080a1d5453a804f14a509b61228a7d0212299c0f7827104da013c8fe8a7514d21554998426d8212299c0f7824514fa0d6c138876d14a6067495390ed06fe29a2122c1ef02a229dc0848a67127a1db41368a57048a56bc0618a7514a629c4259917d24124da2136ca6704e21db4202835914ea013c120819d21d904260f7826d009e4a64529810914ae4eac5238a69259e29f2084c26d0b9605440f7810906a20e1c2088322821307bc13685cb02a204243ba832281bb03740bc90c0821309b402781ef02124ab2136c1510eda033a12cc30b14d24adc53e415183de00cc136827904ee000c3b6827b215a42fc86082bd056606c40a890ab2a720e1c48690b320d60cd412c427b83de0a0453d427784da000c01981ef0eda09e413d8277033d09ee001893b0af643ec37b89870362568cadf427986120c2c529814129b6295a13bc2bf0576253a138c30905fe299a136c03303de1db44bf826d228243e40d8819d04e22a2213aca63080a2b42138c03304e109b60f7897f000600cc3b6826d033a0af402281b1151209c656895af00fe298a136d0fb000642b40b481511fde1c14879820514f50966a9c8a9284af063c369801f01ba3d8c100821b2172056c85f424584821a5a121c2410d2e013c0f78a63048604245494243809e294c56b93d5064e48640f7424195ae013c52981ef0716298c4368381152508fe2b38008817f129c25b810280a702fc029417787de1c72003c00702ed05f6003817c810b001c0424051800e0142027c007009d01ee003807a846f001c1824233800e08da0fac00703e908c60038b28845b001c3fa4229800e0e82113c007068908860038b8c843b001c5014217800e226a10ac00710bd08260038b10840f001c8fc4201800e0d7a0ffc0072abd07ee0038b9083e3001c5c541ef800e2a8a0f5c007186d07a60038b5683cf001c5e941e5800e30ea0f0c007160d077e00387e683bb001c61a41d3800e310a0e8c0071879073e0038c388387001c62341bf800e30c20dec007172506e60038b96836b001c58241b3800e2c320d8c0070fc106be00387e2835b001c3f241ab800e31220d4c007169d069e0038b5a833b001c192419b800e0e320cac0071811055e0ab85910b3a165c2d18003032a11f48e0947b031e09ca0cac003238228b20c8d4f11c3105fe1128da08097001c025858910b5026e003809b13c905c62b6880c82af055c93a41658e0a065a0abd1c108fa0542025c4f7009647420a2c0070b11050e2188008825f001c3f3855901265124a7e412b832a0dec92a4127907e0022081d4090011033600381a70b62217a062c4b92ace54040f140a1958a1c2c616408b93520abc05040098286049c5b1808b18ce002455940b196ce194a004c0091822001c05880c5030e04bc1aa8c63028603346358b190a2204ac62e924f17c1031600380cd018a2d9c4fa40c5800e03340a1865318d502c60a191890065002600480b10116319a004c145000e040c045800918d203145af9407019a31920a2c10301162aba081d2ef028502c60818c6b016204ba093d0af1565022e559812701162d8a093d0af0285022e0938be1025e022c202814502ae2c5c55889f5002a316c0128b9c82af04bc04585cb02861b643ad8ab302ae49ec9ba93d10d5a0a1462b8a8b0dde31420abc08b025e2acc0ab8b67002a059440c8c5c82cb022c0978b83004a) (ReplayFast.packedGroup 6 0x1e629885410775018e0cf80630a1e261ca3d4063833e015404894af000d015607d800680774f0c01bc18f031a067c7b08219130e07645b8850e803353f44c38092801b035c0d74005805e02ec02a80050a4a07340068a2d00c600bc002852500aa07340068a2d1dfe3d0c05080f515423de402f80eb00e63ddc03e80092a8a0234041803b024a00dc0de400d81ea3de405980b7017655dc0ec91c11efa18bc7bb807d049211440048c77010608e44d34005805e00144a19577143500160178055039a00647be8a2d238255cc045800501de3d0c6b38f7b00623ddc74a80790dd2084415d86ff04ce0e0c59d81bd0cc247fc0064019839a006404581c115f9015605d8d1d128628b43828692805f03dc7bc80ed1d2a03cc6b38003005e347477f8c791efa286c128824b1efe3c6433e86dd1a3100be0798d6701da3a5402a80f71ef2022c7bd91c118f2103c96e8eff1efa0944105802f015a3dfa05ac40d2169028677f82051ef500ee04680832aee3e0c07980eb01ea01cc02f954505023de477f8943039a04941f48f7718f200de01d861d1d2a100437b870512823dfc7bd9531091e1d744718aef166e2eac5d485ad006e058203ecf791eee10247bd406395fa174c0418124802f005c0504031833e03040d185b90b6e4acc0318327016a03840638f95006205b4280807d066e0abc1ca81750186078203ec0e12566347406e40319ade4acc7ca80311efa038415e82b702ea030c7b68f5f2a4e0e5c106881b03c206d440483c500f9031e05a8169047a0384959816d01b60abc0ba80c681c33b5c11e8ed281bb036c7ca8d6f1f463d7c31892c281b708f47bb8d971ead02d69598f471da202d415782bd1e7e365c0b640b5a56605d405a8b2102d2029206ac23d1d99030e5e3823d0185031e7b28ed31ace269c34140c39eca3b4c0ae8d66818306340c7821f0bde076a054cdd7224e103489a408b886230b4004405f816602dc3d181cd0392017c4a1406189ca002202fc18924a607340e480bb016e06dc07980f701da0cf429985430376565c001825b2512128c02f4059a24e114c73b4051881a0022023d5930242052401340338a364724a3d4021826600f40cf4013835e3e0a003c00715b607bc01082f9002600cc56b805115120d6c09f804715261e6c9858979125649fc43485110a2e2b2c53d81f70aa2059a023c051151200cc0238ad680a300cc56b8315004100ce009800715b607bc0288ad100662b5402c8a89253222c4531405983de001c56d805115a200cc56a8013050a48d2028c0130aba1db401082f9000e2b6c0f785cb03620144544835b0182124c21e827f0b825094327873115964da42db8137094e1bb40cf85830e462b52028c00715b607bc009942314c606242e4876d0b9606c43a6815900420be44a9815315f629ec0288acb0b523d649b28ad5152607d496a837b0256495c4ce92c107661e941278833008a075c4134051804229ec0038adb03de004ca118a630aba1db417c813700a2124c21e86590e62471400440518b6e004c0ac8137033e2bec0108189000e2b6c4a981ef06a20d5c4be8a93018e20cc0fa826119164dc2009c02103de294c027801315ae014413a83131511004e529804f15a2008418d8013151101460f7802105f2001c56d934f06a2013c5689047159645dc46a887d073e09fc464923d0a9616a43b68493087a22443d881b10c9e1cc454986ad0dc604a46a089252aaa2b540248b6d0e3500860108a53009e0142010c007004201640bc8ad703de0c2c7b9405980660146028802115ae001c0f78229252209c2028c021000e07bc0288033000606c4210405194c6008456b800715b607bc56a887314f50086010805100b207bc56a800715b62a4c2c58a6280b3001c56d81ef00a22a4c1ab802100b22a24985892b125e49fc92e85112b422b2c529917705fa04fc2a88ad10662058a02cc1890ebe054c94c838526820bd4a3981af04aa431a028c0431512011e0108ad5000e2b6c0f785111596011c56885a90a96510453195a114a601440604047800e2b6c4a9804f14a6011c9ce81a114c5011e0f782fd000e2b6c1ad88752bb100860038adb00662b440238a8900b2294c0108acb00c2298c5cc92151525018602c95a114a501660198ad1000e2b6c0f78511159645dc46a887d00b22a4c1ab8a7b060e105202cc059008e45e45444059800e2b6c0198ad10a222b2c0238a8914c62e640218a92808f00cc568800715b607bc53d80130ba24e62009c00715b6294c01080131596152ca208ee514c647f45494021823e294a009c00715b615e42bb85a913fe2b2c8238a62800f0164568804714a6155c0308a6301862b1c003917726d2038c56584af157e04dc093400783de011c5298021000e2a24549835305fa235443e957e800f018453180c3158e01641c5818915a2011c529855700422a244a981ef14ba086c0038ad5045a12cc14286ad04d24da40628013119a2afc93f885313b5001e02c806114c6261424c829501862b1c568804714a6155c0108a8903de1b2c3e4800713422b5c3a580e1011623244668867117a49fc438891714f5022e2ab8953289e45dc07184a7095e2b2c55f8139001101860238a5300422a2402c8ad103de10141ac8ad700c22a4c91380d515a901860108a8903de294c17e95d303dd)))) (q (q (ReplayFast.packedGroup 6 0x11e0ca801d179500b60388546803b307403f801d1a8202b4059809b01a210140238c20803b30742dd80d106b202c42888b0113a6273c60d82fd0aae007405383f3005a45da058cc1d080a308203fc04b16a602c406f8c1d267a01fc57f40b181be02c41df801481bf1444058c04b01be306c17d82ff05fa30742d4854b166203841ac80e300862bac0588b8481c73074142839c81c30b340cd82271ee9037e60e804b1836152ca2b8b5281bb000c021400980ae002206dc0570945035e17e804301a20d6406b85b301b6044c0d181811049036e2d980db01be4bc206dc5490ab6036601985dc81af307402180d38aae0bf409f8285014e03441a9834f16e601cc00240d180962d4a021c04b0086074a067c057093d001e07e8006810f021c003406180c2001a041c083000d032e26e80068193134400340bb8176001a063c0ef000d030e0768006818303e400340bd81e6001a05cc0f5000d02de06c8006816b034c00340b3816e001a056c0b3000d020604080068097012c0034085849a021203cc0791ef501ae0358f78815306447c140a786b202f2049c40107c500262168008810f1334004408381060022038c3f90011017e2b68008808701c45fb8b6f0126001c0218a33193a501c64a805f0b7249ec0438c1f164e02648dd88c90a2246da02fcb6f0086024c64e9407192a01c45fb800718fa055459395df119246ec04c805f183d01c65b78043012601c4a038c9c80e32dbc1ac8c9500e22c9c22780bc80e32dbc04980911939010e4b58042802b00540034043808606bc64a81d3193a2dbc64f945f00e2508c5fb8f8f03260de45cc8c1e80872dbc64a8091164e010c5fb9321193d010e2888c8f192a0244593804303a645dc46491bb0132307a04ec14f19c9025636c81de81270324003409182aa001a047c0390799023627880e50476088c722401388620024046808f002636d2047c409081e36ca046c431001243446db840b2195022e11a8f0280f33c1c11a8f4a80eb099c8eb406b9e0a08d47a44069869e0012033c1e906ca07aa028c43100a1017e95f88b90bd6077a025d0af00be000c025405fa916062402f93c3211e06bc025824d0d4e052a025c05f003101262b78008806f063c1a5402fa9da3e0a015cc29011e1aa434484028027432420690d0801f03dc0034005800e003c0178004801f00dc015800f00261a9c23a82ee802700dc0158689001e004c932808a8057382c015934a807703c4003403780561712007c02b000a00dc007802b006e0014009814d011500de00980050e1e1c24045402b8306359c0158013161e3df401d80371cde41443259122806f00dc7bd89471e3100de73981c51c7100ce00484e3000d00ae002824b137a286a009c013000d0036051800c802700140018013009201340cf4013806600ac002803723a20f8c58e8f83002602ec4c88b1d049a00a40424037806600ac7be800504fe55147c181df002615b401b821d23ba267c518959519de18b417c804a806f136405d83d1238216e4243837309bd00ce002803301ee1dc2019c6ab006d00ae01581370065012e7c181df0bca004a019c02b011a1a9c0038ccb163a033a015c08d00f218a401591d107c211c423d8469239600246878c27081e0f6404e80748057023401584710d4d00ae0338005232a023431491e900ce0f4c31480910b960764025818d031e31640c585970b3a18a4046847b1f0600cc1e9844d080201e40028d0f184e12c403581df035e134c3fd81710eb62ccc3c1898900d20e3c12995ef0055012e314808d08f63e0c0198079000a472c02540338b36165401940918122024c033404b83fe012a049d3251909024604680671f0601e4002809107a611a423d862907b201ac8e581ff03be06bc34281710eb6012c2ce84d300d247041158d0f091e12c2048cb1d000d012e025880f10b50236001800480f311f4033c00500061a9a00bc433001100160038f83000a005c07440379f0614440ef4017802e51ec0468093152a024c00480170122032c01b8067081a01e2049c08d000e136427286a6812302340488707000e13643534091811a1c1c04e9264811b0414003407982fe3522033ce6f044a4222019c5a313a9005e03c80170066022c31491ca8067005ca248007002e3e0c0198067196632bc0d7808d0f42063c232408d80f2001c00b8f830066019c26c8927196606bc23a8caf08e2212c004803704e61ed405486e31779019e00b86a680671374353401780f2001c019808d09ca019c004804523aa005a046c0ff04d21c82019c079000e1c2c0458157006501e63449265011a00240038689012203fc0538c5901a2061433a80b904ca055c9bb86670cd601e40ad84ca8123187c38384d90d4902363448007011a2ddc07f408d811a1004344926502ae1c148ea8196811b187c344808d002e1a92046c08d000e03440488ce8811b1a245bb406788e21c1c38584d7158a002201dcd671ef610347bb40379b6202d485c403381fe05dc31486b28033067c031803f030a048c094801913962f8a00cc007006e067c00c810100661c2c0744033a4ea04040cf8129011a018c01f803b0f2e024c01980670f1606bc3ad878f0a5e15b49f084e880cf10a404e809509d247cc03384a50c7e146a049c03b025d00ce3a182c1006502360cf82bb1269) (ReplayFast.packedGroup 6 0x167c0814013806a3e3a008c02919010006013807d016602b406e807b003a000c00b800100320d3c01e925300220fa401f801b1e8e3d2c009840901050046014801d01ba00641a7803d24a600040088a2d25660f0c01940278052007406e806100fa02cc05c8069007a494c0498043008e0104013404381ba010a019c029174d009e00280d51d5d007606e8080803700a401e8027047200cc0d1801b003a55340bd4081802206e2021c04300ff00a47c18f53044608f479e954d1f5d001e0148007038501f601480dd01d22174aa6893480f700a408e4079805231ea011c029011a008caa6811680ef170c2e38036808b1b64aa3402b864e034a006c6d900190076015801c80870114021401f803e007203ac6d900f501ce36c823080e31b648f4406fa98e0072035d3d10039019e36c821c80cb25bc00e405da982007202dc6d904290156411801c80a34b3c00e404da5b60072024c7a10039011e388804280831c2c021403f8e0a010a01ec18f003900e636c8178806f1b640d7403586f20072019c2a3003900a62dc80bb298249d42cb859d005200d4450402f809a11bc28480928037141c00e401980023d0a003c1a7001606fa001c019005e006c0018007049e02a2001c00301761a9a00dc0030036010a017cf83017a386401782471f5d00be05e8b13005d006e0a382511e2100660008f52802f005c00c812c802f00647998f79002e0fc41178b131c22347400d847d038e1a9a00dcf991ad601447c840198032006c0218003002d006600c8c4c80371b6400c856128923e6a00cc017049e3a5c00b824b04a23e7466c8cdb1e3a0064344890d0006093419386a7120e49940988f8701ce3e649ed8f9f1eb61c9402d40199f36147468e8f990db6037200bcf49000300640008943145a1a2400b80bb0d51005e000806b145a005c30f862900f201f4204808a802f000400c80ad017602cc08e8943145a1a9c486868902ca1aa431386290286020c013823905460b22000c011003255dc00b80011efa3e6c7b68397003600cc0fd80bb1a3a07c41108077097201c200dd5771a3a470446b40018032000468e91c1047a01f2000c0190002006a019c5b3047e177200dcd1d047a3dea000c011003255dc32786e900ee49448e08263047a3ddc7bc8f1908a2000200bc2af003255dc00d8077002e0aec02e803300ea55ca019cf5f1efa3cdc01b832f0039005e11e801b1ef63d5c7bc860f057a0aec769810723823b4c7bb89a708a2023a008d2510022005a016c64118890046008801b9a3a006200bc011145a1a240b292648023005c5168011002e00b4461801b24a100b60fc81ed1e0d006e00b820300ca1a240e68011014201fc655893505020a0c11a826104c6075401e80b90146010c7828e91197a3c2c04f819904be009c2478f010036144c0738c2880370d1c08787a126fa019c0f381230139005e00b801b2aee18ac92882612ad6015200dc01700fe0aec928826301d201dc05c8030802f004400b801b047a04640fc8fa280372c4c00d82111abd006e78f81f71ad9005e78c81f91ef5004603f8f4b00223c4c0f98efb055e3cfc03f80111e963c4c0f98efb057a3d4415d91c11da2365c7a3401180fe0044157803f0036004403f802d00de01048e08eaf002e017c024819c805b0c9c7688f3f020e0b34430886323820af43fb8f47014a00e408d40118036072c7a1807f0406019400882e105c63cfc03980330652007410d8935007a066404e8026802301946638cc92a9e17e40168047055a00440868649102205cc0ce4047998e3324928833f068224d451691eb185100b6aa785f70bda0194aac81cb007e2d84023802d126a28b461487b90216033404481b0807f3cfc7a1801d24a20ca412f8f448037072c6638cc900fe0aec101806502de00fc00d954f033a2044324816b008e41da00dc07f0576080c032803f02de31140e58f4b1e860b841718f3f00e600cc1948263003a3d3c0168199068e4b0403580630dc2010c18a801a80ff240c03f9577003101fe03f8f4b1e82084c6b181fd1e2603a49288263017201da03fc07f047a3db41078fa280ef1b7c03b407f9eca083c7bd40778e3a010a039c7cb06860072023c25f24a100ce7c48f01040a3d12016c343049624d451684790229007600e8b87009601fc0238019033e044c016807301824d7460e803302be058418381a8806701fc00e8019005a03049ae8c1d010216a460d402d803a067c0898081170e012c03f80470066065460e830716a62e5460d401d970e01fc023801d00be01dc05881951ae20c1c3c28d64803b02cc0568081170e012c00e807f008e02c40ca814500660c1c5e589d116a6306c60e875f15f61ddc18a813d004e33343d9802c816302f4928890d2ae628b204dc5b300c50206288807e803b0654040807f17620072040c19501ae011a03fcc21032a0504068406d80ee0f1c25d8657119a225493f84170f79018e11f80d880af0c4c4824047808e2c0201dc057010e128a019c1950a2216cc2b48bb100fe177401d8c1b0066032c0368063182d01b6065804300aa48ec14284f31e99018e00784f3033e01b460a403b8b6615a42ee803b018e018a03fc5b30ad203242ee406180c2010a038c6cd0085011e0278d41015a02cc05d8071010202f408e802715f6011a038c04f1926)) (q (ReplayFast.packedGroup 5 0xd4006c2bb056a1d6c4c788de8003004401285cb00c2005c043801f017200840078e5b022228b4000800d015628d4018401f8056004c02e85b703ca1d6c00f80e8804b00440308017005600b43ad85cb004900b600981aa8057012c0d38011038615f40218018804f01a400b402580d600a200dc5fd0021004e00987a9009e006a009c0130365007605b80ce8027004c04d801c8027004400981dd0142229c44a80b10371004e009801d8f52006e01a8019814a019c7d740138f5216cc064805a80230104025801d002600440228078802304f400c8025007a00b42d981a3013a044c008801b00560d640288026805b004c03c402b861632b200dc011280e006a012c099237621d41aa80ac80330064685887501a5006600987a906ba01e42e185b300ba029404e805b0192003c0888e5b00ca3d12009c013003a0064008835d180e4cfc49787af0d5a025404680b7007601b40194019804a04d401584a7008e00e40138019011900960288027014e027c0194013804a004c045803f002a015c044401389fe00b4009801d01a20042009c02d004a00742e58011006a009c1ae8012805b009400e802d007e0134013402d8b520d540c38901015900960128353003a4f4c8dd88750159009600e803f00de022c0128032803f012400f808500a9008600780a500fe1fba003c0870205001606b8021057e018c2e5804f02760674016803700a200141a7800680c7035c021802d857a0afc04b819f001e000a010c0d7057e018c010802d00e600dc3b3819c805b0af40164063857a0afc01680d7057e0af403a855f033e02a405e8a2c8043051415e80d701aa0afc0108043005b025c05e819e804316cc03193bb0042167401640d5857a035c581807301a9035e15e8781014a1fba06ac0bd012f029404b40778eb601aa022c04f007d000603b800080530004014804480db01b4000402b80560002049c029012502fe05f8000801b003400040d393860002068c02920c50316062800080eb01d400040cd83c60002039c0730001009601280008197117400040c780522ce205dd3550001019e000802900cd02c61bb800080cb00a4032405b80b60002055c029015502b65528000815300a42d740a580522fc400040a3919e0002038c071000102869078000813f0a1c000409d850a000204ac6af0001023e34c8000811b00a463a408b805231da044c0291371020e375800080fb1b94000407b895a0002034c4b70001018625c8000808f12ec0004043812a0002020c029037d00fe0148b1a807312cc00040378072000201ac0370001009e0148be6803b00a45b2401b805231fa00cc6d51712) (q (ReplayFast.packedGroup 4 0x3ebc021805f033e029400c8faf0b8a00d4160800c800f001c0098c848023032c008400181320002012c0ad0001008e1e28010804316ac008401f869e000200ec09d0001006e1aa80008033023c008401380f60042004c0690021001e03080108007021c008800b0136012c0018b6b00c2005a001c00b0012000c00380db0b1a168406181a48007026c00186d50069002e0138010801300040088013014a027404790d300d2018404d800b192e28b402f91c11a3a0022009c9352382004c6c9801d002201a401140138002004401182bb0032020c03e801b072e014c00f84530026441a00fc0131cd1006e0088f7d0026016200cc011004601a40c2801b1ca6115400c90cc803700440118069030a11442298e590033004c05f80db089202d411c40138c5601c2000c02b00260004a0381aa800306e40e88019002201842d585bb0096020413f8001005602940338f7d017606cc0d38511019a03140c3882f039e2324356832d09ea006c2de8439000e077200cc09100550006000802b005a501c0e84001814a004400c80af00c20004a1588cb113e16ac033845f0872009400f80870039007e0088019015e0184000942b1196227c2d5806708be10ec0ee4019802200042e580612856232c331854b033e044c21287310056009402f80190b8a) (ReplayFast.packedGroup 3 0x85b3001900060048005001e067c060827f000200840018019014a00340518d6f005e4caa002c019003a02947a64001800a012c5b580070002006c8dd88750049001e02580c7000600240148077006a001a004c00b000500160028b231452000c0048015191a005c0118d41000602cc0078019003a029404990cc800b00840018553119600140098b2100320042009c5b7001b000c0048019003a02947be800d003e0172002c0132bca005400289048027008400185531196006400e80bb00222eca006cf9b001e3d32003c0a500323eba001c01d003202947a680030136001c006800f002d003600c80a50136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32299 : (runProg 6 (evenMask 217) (s32299,get4 s32299 0) p32299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h80 h84 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z7456 u94 94),(R u1 Z3 1)⟩,⟨Z1000,Z4626,Z1000,Z1000⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3632,Z7593,Z172⟩,⟨(R u22 Z1212 22),(R Z4839 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1990,(R (R Z5837 u62 62) u126 126),Z1990,Z1990⟩,⟨(R u49 Z2694 49),Z7023,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3830,Z7748,(R Z403 u80 80)⟩,⟨Z1421,(R (R Z5010 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2175,(R Z6346 u64 64),Z2175,Z2175⟩,⟨Z2875,(R (R Z7299 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z618,Z4210,Z618,Z618⟩,⟨(R u87 Z1613 87),(R Z5363 u84 84),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),Z6786,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3091,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z7483,(R u65 Z29 65)⟩,⟨(R u22 Z1096 22),Z4692,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1876,(R (R Z5750 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2550 113),Z6936,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R Z7626 u64 64),(R u65 Z225 65)⟩,⟨(R u90 Z1283 90),(R Z4865 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2046,(R (R Z5968 u16 16) u80 80),Z2046,Z2046⟩,⟨(R Z2781 u126 126),Z7069,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u90 Z488 90),Z3868,(R Z7776 u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1455 90),(R (R Z5045 u62 62) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2221 43),Z6478,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2891,(R (R Z7316 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4284 u84 84),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5392 u84 84),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R Z6809 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7511 u64 64),(R u65 Z64 65)⟩,⟨(R u22 Z1112 22),(R Z4734 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u109 Z1918 109),Z5783,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z6962 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3733,(R (R Z7659 u64 64) u94 94),Z300⟩,⟨(R u90 Z1353 90),(R Z4882 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,(R (R Z6240 u16 16) u80 80),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R Z7141 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4002 u8 8),(R (R Z7796 u64 64) u94 94),(R u43 Z525 43)⟩,⟨Z1510,(R Z5207 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2238 107),(R Z6700 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2982 90),(R (R Z7333 u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4507 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5416 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6839 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3260,Z7406,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1186 87),(R Z4780 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1968,Z5807,Z1968,Z1968⟩,⟨Z2653,Z6994,Z2653,Z2653⟩⟩,⟨⟨(R u87 Z343 87),Z3793,Z7683,(R u87 Z343 87)⟩,⟨Z1388,Z4928,Z1388,Z1388⟩,⟨Z2092,(R (R Z6280 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2846,(R Z7229 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),Z4080,(R Z7839 u64 64),(R Z587 u16 16)⟩,⟨Z1585,Z5282,Z1585,Z1585⟩,⟨(R u107 Z2270 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R (R Z7350 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z960,Z4572,Z960,Z960⟩,⟨Z1778,(R (R Z5678 u62 62) u126 126),Z1778,Z1778⟩,⟨(R Z2485 u80 80),(R Z6868 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3313 u126 126),Z7428,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R (R Z7460 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z1004,Z4640,Z1004,Z1004⟩,⟨Z1849,(R (R Z5715 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2520 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z180,Z3639,(R Z7598 u94 94),Z180⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R (R Z4847 u8 8) u62 62) u126 126),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1994,(R (R Z5850 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z7031,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7753 u64 64),(R u65 Z434 65)⟩,⟨Z1431,Z5017,Z1431,Z1431⟩,⟨Z2199,(R Z6366 u94 94),Z2199,Z2199⟩,⟨Z2879,(R (R Z7303 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4224,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1617,(R Z5372 u84 84),Z1617,Z1617⟩,⟨(R u109 Z2313 109),Z6791,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3099,(R (R Z7372 u16 16) u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z7488 u64 64),Z35⟩,⟨(R u22 Z1100 22),(R (R Z4702 u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1882,Z5756,Z1882,Z1882⟩,⟨(R u113 Z2554 113),Z6941,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3684,(R Z7632 u64 64),(R u65 Z237 65)⟩,⟨Z1293,(R Z4869 u8 8),Z1293,Z1293⟩,⟨Z2050,Z6012,Z2050,Z2050⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7081 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3882,(R (R Z7781 u64 64) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1467,(R (R Z5054 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2225 43),Z6552,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z4304 u84 84),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1669,(R Z5397 u84 84),Z1669,Z1669⟩,⟨(R u45 Z2330 45),Z6815,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7526,(R u65 Z68 65)⟩,⟨(R u22 Z1118 22),(R Z4742 u8 8),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u109 Z1931 109),(R (R Z5788 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z6967,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3758,Z7667,Z328⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4888 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2080,(R (R Z6248 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2821,Z7163,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),(R Z4016 u8 8),Z7812,(R u107 Z547 107)⟩,⟨(R Z1516 u94 94),Z5254,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2242,(R Z6722 u94 94),Z2242,Z2242⟩,⟨(R Z2993 u126 126),(R (R Z7337 u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6844,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3295,Z7411,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7568,(R u65 Z125 65)⟩,⟨(R u87 Z1190 87),(R (R Z4788 u8 8) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨Z2665,Z6998,Z2665,Z2665⟩⟩,⟨⟨Z348,Z3799,Z7708,Z348⟩,⟨Z1395,(R Z4940 u84 84),Z1395,Z1395⟩,⟨Z2096,Z6296,Z2096,Z2096⟩,⟨Z2853,(R Z7261 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z591 u16 16),Z4104,(R Z7848 u64 64),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2274 107),(R (R Z6772 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R (R Z7355 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u87 Z981 87),Z4588,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1782,Z5687,Z1782,Z1782⟩,⟨(R u49 Z2495 49),Z6875,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,Z7432,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7468,(R u65 Z21 65)⟩,⟨Z1008,Z4656,Z1008,Z1008⟩,⟨Z1858,(R (R Z5723 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u49 Z2524 49),(R (R Z6926 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3652,(R Z7602 u94 94),Z189⟩,⟨Z1247,(R Z4853 u8 8),Z1247,Z1247⟩,⟨Z2012,(R (R Z5860 u62 62) u126 126),Z2012,Z2012⟩,⟨(R u113 Z2726 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z3858,(R Z7762 u64 64),Z455⟩,⟨(R u90 Z1440 90),Z5021,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z2883,(R (R Z7307 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4246 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1626,(R Z5377 u84 84),Z1626,Z1626⟩,⟨(R u109 Z2317 109),(R Z6797 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3103,(R (R Z7377 u16 16) u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7497,(R u1 Z39 1)⟩,⟨(R u22 Z1104 22),Z4712,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1886,(R (R Z5766 u62 62) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R Z6945 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3708,Z7648,(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1336 90),(R Z4873 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2055,Z6056,Z2055,Z2055⟩,⟨Z2801,Z7102,Z2801,Z2801⟩⟩,⟨⟨(R u90 Z501 90),Z3886,(R (R Z7786 u64 64) u94 94),(R u90 Z501 90)⟩,⟨Z1472,(R Z5197 u84 84),Z1472,Z1472⟩,⟨(R u107 Z2229 107),(R Z6586 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R (R Z7325 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),Z4474,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5405 u84 84),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u109 Z2357 109),(R Z6820 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3522,(R Z7532 u94 94),Z87⟩,⟨(R u87 Z1178 87),(R Z4748 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1955,(R (R Z5794 u62 62) u126 126),Z1955,Z1955⟩,⟨Z2637,(R Z6973 u94 94),Z2637,Z2637⟩⟩,⟨⟨(R u87 Z332 87),Z3762,Z7673,(R u87 Z332 87)⟩,⟨Z1362,(R (R (R Z4896 u8 8) u62 62) u126 126),Z1362,Z1362⟩,⟨Z2084,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2084,Z2084⟩,⟨(R u87 Z2829 87),(R (R Z7176 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4040 u8 8),(R Z7822 u64 64),(R u107 Z556 107)⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R u43 Z2246 43),Z6735,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),(R (R Z7341 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z883,(R (R Z4546 u62 62) u126 126),Z883,Z883⟩,⟨Z1769,Z5664,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6850 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3299,Z7417,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z139,Z3585,Z7573,Z139⟩,⟨(R u87 Z1194 87),(R (R Z4792 u8 8) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1981,Z5818,Z1981,Z1981⟩,⟨(R Z2676 u84 84),(R Z7003 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z389,Z3820,(R Z7735 u94 94),Z389⟩,⟨Z1409,(R Z4949 u84 84),Z1409,Z1409⟩,⟨Z2100,Z6312,Z2100,Z2100⟩,⟨(R Z2865 u64 64),(R Z7277 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4113 u62 62) u126 126),Z606,Z606⟩,⟨Z1605,(R (R Z5312 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u107 Z2278 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),(R (R Z7360 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z992,Z4604,Z992,Z992⟩,⟨(R u43 Z1802 43),Z5697,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),Z6888,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z7445,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7478 u64 64),(R u65 Z25 65)⟩,⟨(R Z1068 u23 23),Z4676,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1863,Z5737,Z1863,Z1863⟩,⟨(R u49 Z2529 49),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3658,(R Z7617 u64 64),(R Z193 u84 84)⟩,⟨(R Z1276 u26 26),(R Z4860 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2020,Z5867,Z2020,Z2020⟩,⟨(R u22 Z2750 22),(R (R Z7064 u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3862,(R Z7769 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1446,(R (R Z5027 u62 62) u126 126),Z1446,Z1446⟩,⟨(R u43 Z2213 43),(R Z6448 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u109 Z664 109),(R Z4266 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1647 u64 64),(R Z5381 u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2322 109),(R Z6805 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3119 45),(R (R Z7383 u16 16) u80 80),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7505,(R u1 Z44 1)⟩,⟨(R u22 Z1108 22),(R (R Z4724 u62 62) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1890,(R (R Z5777 u62 62) u126 126),Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R Z6950 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,Z3719,(R Z7655 u94 94),Z286⟩,⟨(R u90 Z1343 90),(R Z4878 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2063,Z6120,Z2063,Z2063⟩,⟨(R Z2811 u23 23),(R Z7128 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3976 u8 8),(R Z7791 u94 94),(R u90 Z505 90)⟩,⟨Z1505,(R Z5203 u84 84),Z1505,Z1505⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2970 u26 26),(R (R Z7329 u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z773 u80 80),Z4482,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6825,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3242,Z7401,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R (R Z7538 u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R u87 Z1182 87),(R Z4772 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1964,Z5802,Z1964,Z1964⟩,⟨Z2648,Z6978,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z336 87),Z3767,Z7678,(R u87 Z336 87)⟩,⟨Z1382,(R Z4902 u8 8),Z1382,Z1382⟩,⟨Z2088,(R (R Z6270 u16 16) u80 80),Z2088,Z2088⟩,⟨Z2840,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4056,Z7833,Z565⟩,⟨Z1578,Z5273,Z1578,Z1578⟩,⟨(R u43 Z2250 43),Z6752,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),(R (R Z7345 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4556,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1774,Z5669,Z1774,Z1774⟩,⟨Z2478,(R Z6854 u94 94),Z2478,Z2478⟩,⟨Z3309,(R Z7422 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3617,(R Z7588 u94 94),(R Z163 u8 8)⟩,⟨(R u87 Z1198 87),(R (R Z4796 u8 8) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1985,Z5828,Z1985,Z1985⟩,⟨(R Z2680 u84 84),(R Z7007 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z398,Z3825,(R Z7739 u94 94),Z398⟩,⟨Z1413,(R (R Z5000 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6326,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R (R Z7294 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),Z4120,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1609 87),(R Z5357 u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2301 45),Z6782,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z996,(R (R Z4614 u62 62) u126 126),Z996,Z996⟩,⟨(R u107 Z1819 107),(R (R Z5705 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7452 u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7457 u94 94),(R u1 Z4 1)⟩,⟨Z1001,Z4628,Z1001,Z1001⟩,⟨Z1841,Z5712,Z1841,Z1841⟩,⟨(R u113 Z2517 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3633,Z7594,Z174⟩,⟨(R u22 Z1214 22),(R Z4840 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1991,Z5843,Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z7026 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3831,Z7749,(R Z404 u80 80)⟩,⟨Z1422,Z5011,Z1422,Z1422⟩,⟨Z2176,(R Z6348 u64 64),Z2176,Z2176⟩,⟨Z2876,(R (R Z7300 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z631 45),Z4214,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1614,(R Z5364 u84 84),Z1614,Z1614⟩,⟨(R u45 Z2310 45),Z6788,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3096,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7484,(R u65 Z30 65)⟩,⟨(R u22 Z1097 22),Z4696,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1878,Z5751,Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R Z6937 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,Z7627,(R u65 Z226 65)⟩,⟨(R u90 Z1286 90),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2047,Z5972,Z2047,Z2047⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7073 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3875,(R Z7777 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1458,(R (R Z5049 u62 62) u126 126),Z1458,Z1458⟩,⟨(R u43 Z2222 43),(R Z6490 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R (R Z7317 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4286 u84 84),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1656,(R Z5393 u84 84),Z1656,Z1656⟩,⟨(R u109 Z2327 109),Z6811,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R (R Z7388 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R Z7522 u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1113 22),(R Z4739 u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 Z1924 109),(R (R Z5784 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3735,Z7661,Z315⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4884 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2077,(R (R Z6242 u16 16) u80 80),Z2077,Z2077⟩,⟨Z2818,(R (R Z7144 u64 64) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z531 43),(R Z4004 u8 8),Z7798,(R u43 Z531 43)⟩,⟨(R Z1513 u94 94),Z5247,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6712 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2987 90),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4508 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6840,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3261,Z7407,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,Z7557,(R u65 Z116 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1969,(R (R Z5809 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2654,Z6995,Z2654,Z2654⟩⟩,⟨⟨Z344,Z3794,(R Z7684 u64 64),Z344⟩,⟨Z1391,Z4933,Z1391,Z1391⟩,⟨Z2093,(R (R Z6284 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2847,Z7233,Z2847,Z2847⟩⟩,⟨⟨(R Z588 u16 16),Z4084,(R Z7841 u64 64),(R Z588 u16 16)⟩,⟨Z1588,(R (R Z5283 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u107 Z2271 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z962 u23 23),Z4576,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1779,Z5679,Z1779,Z1779⟩,⟨(R Z2486 u80 80),Z6869,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3314 u126 126),Z7429,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7463,(R u1 Z18 1)⟩,⟨Z1005,(R (R Z4642 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1850,Z5716,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3641,(R Z7599 u94 94),Z182⟩,⟨(R u87 Z1235 87),(R Z4848 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1995,Z5851,Z1995,Z1995⟩,⟨(R u113 Z2718 113),Z7032,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,Z7755,(R u65 Z440 65)⟩,⟨Z1432,Z5018,Z1432,Z1432⟩,⟨Z2201,Z6384,Z2201,Z2201⟩,⟨Z2880,(R (R Z7304 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4236,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1618 87),(R Z5374 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2314 109),(R Z6792 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3100,(R (R Z7373 u16 16) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7489,(R u1 Z36 1)⟩,⟨(R u22 Z1101 22),(R (R Z4703 u62 62) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1883,(R (R Z5759 u62 62) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2555 113),Z6942,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R Z7634 u94 94),(R u65 Z239 65)⟩,⟨Z1296,(R Z4870 u8 8),Z1296,Z1296⟩,⟨Z2051,(R Z6028 u64 64),Z2051,Z2051⟩,⟨(R (R Z2786 u86 86) u126 126),Z7091,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z3883,(R Z7782 u94 94),(R u78 Z498 78)⟩,⟨Z1468,Z5055,Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z6554,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R (R Z4308 u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5398 u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u45 Z2331 45),Z6816,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R (R Z7392 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,Z7527,(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),(R Z4744 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,Z5789,Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z6968,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3759,Z7668,(R u87 Z329 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z4892 u8 8) u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2081,(R (R Z6253 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z7169 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4020 u8 8),(R Z7814 u64 64),(R u107 Z548 107)⟩,⟨(R Z1517 u94 94),(R (R Z5256 u62 62) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2243 43),Z6727,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R (R Z7338 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R Z5661 u62 62) u126 126),Z1755,Z1755⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩,⟨Z3296,Z7413,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7569 u94 94),(R u65 Z127 65)⟩,⟨(R u87 Z1191 87),(R (R Z4789 u8 8) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1976,(R (R Z5814 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2666,(R Z7000 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z380,Z3800,(R Z7729 u64 64),Z380⟩,⟨Z1397,(R Z4941 u84 84),Z1397,Z1397⟩,⟨Z2097,Z6298,Z2097,Z2097⟩,⟨Z2856,(R (R Z7264 u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z593,Z4106,(R Z7850 u64 64),Z593⟩,⟨Z1602,(R (R Z5305 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u107 Z2275 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3047,(R (R Z7357 u16 16) u80 80),Z3047,Z3047⟩⟩,⟨⟨(R Z986 u84 84),Z4592,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1784,(R (R Z5691 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z6877 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z7433 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7473 u64 64),(R u65 Z22 65)⟩,⟨Z1009,(R (R Z4667 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1859,Z5724,Z1859,Z1859⟩,⟨(R u49 Z2525 49),(R (R Z6927 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3653,(R (R Z7604 u64 64) u94 94),(R Z190 u84 84)⟩,⟨(R (R Z1253 u84 84) u86 86),(R (R (R Z4857 u8 8) u62 62) u126 126),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2015,(R (R Z5862 u62 62) u126 126),Z2015,Z2015⟩,⟨Z2731,(R (R Z7058 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z459,Z3859,Z7763,Z459⟩,⟨(R u90 Z1442 90),Z5023,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2205,Z6428,Z2205,Z2205⟩,⟨Z2884,(R (R Z7308 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4247 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1627,(R Z5378 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2319 109),Z6801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3104,(R (R Z7378 u16 16) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7500 u64 64),(R u1 Z41 1)⟩,⟨(R u22 Z1105 22),(R (R Z4714 u62 62) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1887,Z5769,Z1887,Z1887⟩,⟨Z2574,Z6946,Z2574,Z2574⟩⟩,⟨⟨(R u78 Z275 78),Z3712,(R Z7652 u94 94),(R u78 Z275 78)⟩,⟨(R u90 Z1337 90),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2057,(R Z6066 u94 94),Z2057,Z2057⟩,⟨Z2804,Z7103,Z2804,Z2804⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z3910 u84 84),(R Z7787 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1473,(R Z5198 u84 84),Z1473,Z1473⟩,⟨(R u107 Z2230 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7326 u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R Z749 u16 16),Z4476,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1676 u80 80),(R (R (R Z5406 u62 62) u84 84) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6822,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7533 u94 94),Z88⟩,⟨(R u87 Z1179 87),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1956,Z5797,Z1956,Z1956⟩,⟨Z2645,Z6975,Z2645,Z2645⟩⟩,⟨⟨Z333,Z3763,Z7674,Z333⟩,⟨Z1365,(R Z4898 u8 8),Z1365,Z1365⟩,⟨Z2085,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2085,Z2085⟩,⟨(R u87 Z2831 87),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4042 u8 8) u62 62) u126 126),(R Z7826 u64 64),(R u107 Z557 107)⟩,⟨Z1573,(R (R Z5266 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u43 Z2247 43),Z6743,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3015 43),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4547 u62 62) u126 126),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6851 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3300,Z7418,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7574,Z141⟩,⟨(R u87 Z1195 87),(R (R Z4793 u8 8) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1982,Z5819,Z1982,Z1982⟩,⟨(R Z2677 u84 84),(R Z7004 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z391,Z3821,(R Z7736 u94 94),Z391⟩,⟨Z1410,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1410,Z1410⟩,⟨Z2101,(R Z6314 u94 94),Z2101,Z2101⟩,⟨(R Z2866 u64 64),(R Z7286 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z611,(R (R Z4114 u62 62) u126 126),Z611,Z611⟩,⟨(R u87 Z1606 87),(R Z5352 u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2298 45),Z6779,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7361 u16 16) u64 64) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z993,Z4608,Z993,Z993⟩,⟨Z1807,(R (R Z5700 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2509 113),Z6891,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,Z7447,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z7479,(R u65 Z26 65)⟩,⟨(R u87 Z1082 87),Z4680,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,(R (R Z5741 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3660,Z7619,(R u1 Z195 1)⟩,⟨(R Z1278 u26 26),(R Z4861 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2021,(R (R Z5868 u62 62) u126 126),Z2021,Z2021⟩,⟨(R Z2755 u62 62),(R (R Z7065 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3863,(R Z7771 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1449,(R (R Z5034 u62 62) u126 126),Z1449,Z1449⟩,⟨(R u43 Z2214 43),(R Z6458 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2888,(R (R Z7312 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z702 78),(R Z4274 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5382 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R (R Z7384 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7506,(R u1 Z45 1)⟩,⟨(R u22 Z1109 22),Z4728,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u45 Z1892 45),Z5778,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z6955,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3721,(R Z7656 u94 94),(R u78 Z288 78)⟩,⟨(R u90 Z1347 90),(R Z4879 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2066,(R Z6134 u94 94),Z2066,Z2066⟩,⟨(R Z2812 u23 23),Z7133,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z512,(R Z3984 u8 8),(R Z7792 u94 94),Z512⟩,⟨Z1506,(R Z5204 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R Z6688 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7330 u16 16) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4496,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5412 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6827,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3244,(R Z7402 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,Z7542,(R u1 Z100 1)⟩,⟨(R u87 Z1183 87),(R Z4773 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1965,Z5804,Z1965,Z1965⟩,⟨Z2649,Z6980,Z2649,Z2649⟩⟩,⟨⟨(R u87 Z340 87),Z3771,Z7679,(R u87 Z340 87)⟩,⟨Z1383,(R (R (R Z4903 u8 8) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2089,(R (R Z6272 u16 16) u80 80),Z2089,Z2089⟩,⟨Z2841,(R Z7193 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z567,(R Z4058 u84 84),Z7834,Z567⟩,⟨Z1579,(R (R Z5275 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u43 Z2251 43),(R Z6755 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3031 107),(R (R Z7347 u16 16) u80 80),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z957 u23 23),Z4560,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1775,(R (R Z5670 u62 62) u126 126),Z1775,Z1775⟩,⟨Z2482,(R (R Z6855 u64 64) u94 94),Z2482,Z2482⟩,⟨Z3310,Z7424,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3618,Z7590,(R Z164 u8 8)⟩,⟨(R u87 Z1199 87),(R (R (R (R Z4797 u8 8) u62 62) u84 84) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1986,(R (R Z5830 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2681,(R (R Z7008 u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z400 u80 80),Z3826,(R (R Z7740 u64 64) u94 94),(R Z400 u80 80)⟩,⟨Z1418,Z5001,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6332,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R (R Z7295 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z615,(R Z4190 u84 84),Z615,Z615⟩,⟨Z1610,(R Z5360 u84 84),Z1610,Z1610⟩,⟨(R u45 Z2306 45),Z6783,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3085,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z997,(R (R Z4616 u62 62) u126 126),Z997,Z997⟩,⟨(R u107 Z1827 107),Z5706,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7453 u94 94),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7458 u94 94),(R u1 Z5 1)⟩,⟨Z1002,Z4632,Z1002,Z1002⟩,⟨Z1843,Z5713,Z1843,Z1843⟩,⟨(R u113 Z2518 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3635,(R Z7596 u64 64),Z176⟩,⟨(R u22 Z1216 22),(R Z4843 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1992,(R (R Z5845 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3842,Z7750,(R Z405 u80 80)⟩,⟨Z1423,Z5013,Z1423,Z1423⟩,⟨Z2177,Z6356,Z2177,Z2177⟩,⟨Z2877,(R (R Z7301 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u45 Z633 45),Z4216,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1615 87),(R Z5370 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2311 45),Z6789,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3097,(R (R Z7370 u16 16) u80 80),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R Z7485 u64 64),(R u65 Z32 65)⟩,⟨(R u22 Z1098 22),Z4700,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1880,(R (R Z5752 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z6938,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R Z7629 u64 64),(R u65 Z227 65)⟩,⟨(R u90 Z1287 90),(R Z4867 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨(R Z2783 u86 86),Z7077,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z492 78),Z3880,(R Z7778 u94 94),(R u78 Z492 78)⟩,⟨(R Z1464 u84 84),Z5051,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2223 43),(R Z6492 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4296 u84 84),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1658,(R Z5394 u84 84),Z1658,Z1658⟩,⟨(R u109 Z2328 109),Z6813,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),(R (R Z7389 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7523,(R u65 Z66 65)⟩,⟨(R u22 Z1114 22),(R Z4740 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1925 109),Z5785,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),Z6965,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3739,Z7663,Z318⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4885 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2078,(R (R Z6244 u16 16) u80 80),Z2078,Z2078⟩,⟨Z2819,Z7148,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z542 107),(R Z4010 u8 8),(R Z7802 u64 64),(R u107 Z542 107)⟩,⟨(R Z1514 u94 94),Z5248,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2240 107),Z6716,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2988 90),(R (R Z7335 u16 16) u80 80),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z5653,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6842,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3262,Z7408,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,Z7558,(R u65 Z117 65)⟩,⟨(R u87 Z1188 87),(R Z4783 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1972,Z5811,Z1972,Z1972⟩,⟨Z2659,Z6996,Z2659,Z2659⟩⟩,⟨⟨(R u87 Z345 87),Z3795,(R Z7686 u64 64),(R u87 Z345 87)⟩,⟨Z1393,(R (R Z4935 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2094,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2094,Z2094⟩,⟨Z2850,Z7234,Z2850,Z2850⟩⟩,⟨⟨Z589,Z4088,Z7843,Z589⟩,⟨Z1591,(R (R Z5290 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u107 Z2272 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4582 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1780,Z5684,Z1780,Z1780⟩,⟨(R u49 Z2490 49),(R Z6873 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3315,Z7430,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7464,(R u65 Z19 65)⟩,⟨Z1006,(R (R Z4644 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1853,Z5719,Z1853,Z1853⟩,⟨Z2522,(R (R Z6924 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3649,(R Z7600 u94 94),Z185⟩,⟨(R u87 Z1236 87),(R Z4849 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1996,(R (R Z5855 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7033 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R Z7758 u64 64),(R u65 Z446 65)⟩,⟨Z1433,(R (R Z5019 u62 62) u126 126),Z1433,Z1433⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨Z2881,(R (R Z7305 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4240,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1621,(R Z5375 u84 84),Z1621,Z1621⟩,⟨(R u109 Z2315 109),Z6793,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3101,(R (R Z7374 u16 16) u80 80),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R Z7492 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1102 22),(R (R Z4704 u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1884,Z5763,Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z6943,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3694,(R Z7643 u94 94),Z244⟩,⟨Z1306,(R Z4871 u8 8),Z1306,Z1306⟩,⟨Z2052,(R (R Z6040 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2787,Z7097,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),Z3884,(R Z7783 u94 94),(R u90 Z499 90)⟩,⟨Z1470,(R (R Z5056 u62 62) u126 126),Z1470,Z1470⟩,⟨(R u107 Z2227 107),(R Z6568 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4312 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1673 u94 94),(R (R (R Z5401 u62 62) u84 84) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R (R Z7393 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7530 u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z1176 87),(R Z4745 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1943,Z5791,Z1943,Z1943⟩,⟨Z2626,(R Z6970 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z330,Z3760,Z7669,Z330⟩,⟨Z1360,(R Z4893 u8 8),Z1360,Z1360⟩,⟨Z2082,(R (R Z6254 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R (R Z7173 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4032 u8 8),(R Z7817 u64 64),(R u107 Z551 107)⟩,⟨Z1518,Z5257,Z1518,Z1518⟩,⟨(R u43 Z2244 43),Z6733,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R (R Z7339 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4542,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R Z6848 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3297,(R Z7414 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7570,(R u65 Z128 65)⟩,⟨(R u87 Z1192 87),(R (R Z4790 u8 8) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1979,Z5815,Z1979,Z1979⟩,⟨Z2671,(R Z7001 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z382,Z3811,(R Z7733 u94 94),Z382⟩,⟨Z1407,(R Z4942 u84 84),Z1407,Z1407⟩,⟨Z2098,Z6302,Z2098,Z2098⟩,⟨Z2859,(R Z7271 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z599,Z4108,(R Z7851 u64 64),Z599⟩,⟨(R u87 Z1603 87),Z5307,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2276 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R (R Z7358 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z990,Z4596,Z990,Z990⟩,⟨(R u43 Z1789 43),Z5695,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z6880 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z7443 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7474,(R u65 Z23 65)⟩,⟨Z1015,(R (R Z4668 u62 62) u126 126),Z1015,Z1015⟩,⟨Z1861,(R (R Z5730 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2526 49),(R (R Z6928 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3654,Z7608,(R Z191 u84 84)⟩,⟨Z1254,(R Z4858 u8 8),Z1254,Z1254⟩,⟨Z2017,(R (R Z5864 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2734,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z463,Z3860,(R Z7765 u64 64),Z463⟩,⟨(R u90 Z1443 90),Z5024,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2206,Z6434,Z2206,Z2206⟩,⟨Z2885,(R (R Z7309 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4248 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R Z5379 u84 84),Z1630,Z1630⟩,⟨(R u109 Z2320 109),Z6802,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,(R (R Z7379 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7502,(R u1 Z42 1)⟩,⟨(R u22 Z1106 22),(R (R Z4716 u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1888,(R (R Z5772 u62 62) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z6947,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3716,(R Z7653 u94 94),(R u78 Z282 78)⟩,⟨(R u90 Z1341 90),(R Z4875 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2060,(R Z6068 u94 94),Z2060,Z2060⟩,⟨(R Z2809 u23 23),(R Z7106 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),Z3970,(R Z7788 u94 94),(R u78 Z503 78)⟩,⟨Z1477,(R Z5199 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R (R Z7327 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z750,Z4478,Z750,Z750⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5407 u84 84),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u109 Z2360 109),Z6823,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3239,Z7398,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z7534 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1180 87),(R Z4750 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1959,Z5798,Z1959,Z1959⟩,⟨Z2646,Z6976,Z2646,Z2646⟩⟩,⟨⟨(R u87 Z334 87),Z3764,Z7675,(R u87 Z334 87)⟩,⟨Z1371,(R (R (R Z4899 u8 8) u62 62) u126 126),Z1371,Z1371⟩,⟨Z2086,(R (R Z6264 u16 16) u80 80),Z2086,Z2086⟩,⟨(R u87 Z2833 87),(R (R Z7182 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4044 u8 8) u62 62) u126 126),Z7827,(R u107 Z558 107)⟩,⟨Z1575,Z5267,Z1575,Z1575⟩,⟨(R u43 Z2248 43),Z6744,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R (R Z7343 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4548 u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1772,Z5666,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6852 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3307,Z7419,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z156,Z3614,(R Z7577 u64 64),Z156⟩,⟨(R u87 Z1196 87),(R (R Z4794 u8 8) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1983,(R (R Z5821 u62 62) u126 126),Z1983,Z1983⟩,⟨(R Z2678 u84 84),(R Z7005 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z392,Z3823,(R Z7737 u94 94),Z392⟩,⟨Z1411,Z4992,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6316 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z7289 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4115 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1607 87),(R Z5353 u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2299 45),Z6780,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z994,Z4610,Z994,Z994⟩,⟨(R u107 Z1815 107),Z5701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R Z6892 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z7448,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z7480,(R u65 Z27 65)⟩,⟨(R u87 Z1083 87),Z4684,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,(R (R Z5745 u62 62) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6933,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,(R Z7622 u64 64),(R u1 Z206 1)⟩,⟨(R Z1279 u26 26),(R Z4863 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,(R (R Z5869 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2763,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3864,(R Z7772 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R (R Z5040 u62 62) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2217 43),(R Z6460 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,(R (R Z7314 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z715 78),(R Z4276 u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5387 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R (R Z7385 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7507,(R u65 Z62 65)⟩,⟨(R u22 Z1110 22),(R (R Z4730 u62 62) u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u45 Z1898 45),(R (R Z5781 u62 62) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2591 49),Z6959,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3722,(R Z7657 u94 94),(R u78 Z291 78)⟩,⟨(R u90 Z1348 90),(R Z4880 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2072 u8 8),(R (R Z6234 u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2815,(R Z7136 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z3986 u8 8) u84 84),(R (R Z7793 u64 64) u94 94),(R u43 Z519 43)⟩,⟨Z1507,(R Z5205 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2236 107),Z6694,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4505 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5413 u62 62) u84 84) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6828 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3246,Z7403,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,Z7552,(R u1 Z101 1)⟩,⟨(R u87 Z1184 87),(R Z4774 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1966,(R (R Z5805 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2650,(R Z6981 u64 64),Z2650,Z2650⟩⟩,⟨⟨Z341,Z3773,(R Z7681 u64 64),Z341⟩,⟨Z1384,Z4925,Z1384,Z1384⟩,⟨Z2090,(R (R Z6276 u16 16) u80 80),Z2090,Z2090⟩,⟨Z2843,(R Z7201 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z579,(R Z4060 u84 84),(R Z7836 u64 64),Z579⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨(R u43 Z2252 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3033 107),(R (R Z7348 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z958 u23 23),Z4568,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1776,Z5671,Z1776,Z1776⟩,⟨(R Z2483 u80 80),Z6858,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3311 u126 126),(R Z7425 u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3619,Z7591,(R Z166 u8 8)⟩,⟨(R u87 Z1200 87),(R (R Z4798 u8 8) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1988,(R (R Z5833 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u49 Z2682 49),Z7012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3828,Z7742,(R Z401 u80 80)⟩,⟨Z1419,Z5002,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6334,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,(R (R Z7297 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z616 u80 80),Z4206,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1611,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1611,Z1611⟩,⟨(R u45 Z2307 45),(R Z6784 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3087,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z998,Z4620,Z998,Z998⟩,⟨(R u107 Z1828 107),(R (R Z5707 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6908 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R Z7454 u94 94),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7459 u94 94),(R u1 Z8 1)⟩,⟨Z1003,Z4636,Z1003,Z1003⟩,⟨Z1847,Z5714,Z1847,Z1847⟩,⟨(R u113 Z2519 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3637,(R Z7597 u94 94),Z178⟩,⟨Z1219,(R Z4845 u8 8),Z1219,Z1219⟩,⟨Z1993,(R (R Z5848 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z7030 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,Z7751,(R u1 Z414 1)⟩,⟨Z1430,Z5015,Z1430,Z1430⟩,⟨Z2178,Z6364,Z2178,Z2178⟩,⟨Z2878,(R (R Z7302 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z634 45),Z4220,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1616 87),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2312 45),Z6790,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3098,(R (R Z7371 u16 16) u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R Z7487 u64 64),(R u65 Z34 65)⟩,⟨(R u22 Z1099 22),(R (R Z4701 u62 62) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1881,Z5754,Z1881,Z1881⟩,⟨(R u113 Z2553 113),Z6940,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R Z7631 u64 64),(R u65 Z232 65)⟩,⟨Z1292,(R Z4868 u8 8),Z1292,Z1292⟩,⟨Z2049,Z5984,Z2049,Z2049⟩,⟨(R (R Z2784 u86 86) u126 126),Z7078,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z3881,(R Z7779 u94 94),(R u78 Z496 78)⟩,⟨Z1466,(R (R Z5052 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6518,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4300 u84 84),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1660,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1660,Z1660⟩,⟨Z2329,Z6814,Z2329,Z2329⟩,⟨(R Z3153 u126 126),(R (R Z7390 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7525,(R u65 Z67 65)⟩,⟨(R u22 Z1115 22),(R Z4741 u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 Z1930 109),(R (R Z5786 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z6966,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3756,(R Z7666 u64 64),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4887 u8 8) u62 62) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2079,(R (R Z6246 u16 16) u80 80),Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R Z7162 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4012 u8 8),Z7804,(R u107 Z545 107)⟩,⟨(R Z1515 u94 94),Z5251,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2241 107),Z6721,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R (R Z7336 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1743,Z5654,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6843,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3263,(R Z7410 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7563 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1189 87),(R (R Z4787 u8 8) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1973,(R (R Z5812 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2660,Z6997,Z2660,Z2660⟩⟩,⟨⟨(R u87 Z346 87),Z3797,(R Z7701 u94 94),(R u87 Z346 87)⟩,⟨Z1394,Z4936,Z1394,Z1394⟩,⟨Z2095,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2095,Z2095⟩,⟨Z2852,(R Z7258 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z590 u16 16),Z4092,(R Z7845 u64 64),(R Z590 u16 16)⟩,⟨Z1599,(R (R Z5296 u62 62) u126 126),Z1599,Z1599⟩,⟨(R u107 Z2273 107),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),(R (R Z7354 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4584 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1781,(R (R Z5685 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2491 49),Z6874,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3316 u126 126),Z7431,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7467 u64 64),(R u65 Z20 65)⟩,⟨Z1007,Z4648,Z1007,Z1007⟩,⟨Z1856,Z5722,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R (R Z6925 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3651,(R Z7601 u94 94),(R Z188 u84 84)⟩,⟨(R u87 Z1237 87),(R Z4850 u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2006,(R (R Z5858 u62 62) u126 126),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z7036 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7759,(R u65 Z449 65)⟩,⟨(R Z1435 u26 26),Z5020,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2203,(R Z6400 u64 64),Z2203,Z2203⟩,⟨Z2882,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4244,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1625,(R Z5376 u84 84),Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z6794,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3102,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7496,(R u1 Z38 1)⟩,⟨(R u22 Z1103 22),Z4708,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨(R u113 Z2557 113),Z6944,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3707,Z7646,Z247⟩,⟨(R u90 Z1335 90),(R Z4872 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2054,Z6044,Z2054,Z2054⟩,⟨Z2795,(R Z7098 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z500,Z3885,(R Z7784 u94 94),Z500⟩,⟨Z1471,(R Z5196 u84 84),Z1471,Z1471⟩,⟨(R u107 Z2228 107),(R Z6582 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R Z7324 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),Z4472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5402 u84 84),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u109 Z2356 109),Z6819,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7531 u94 94),(R u65 Z71 65)⟩,⟨(R u87 Z1177 87),(R Z4747 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1944,Z5792,Z1944,Z1944⟩,⟨Z2628,Z6972,Z2628,Z2628⟩⟩,⟨⟨Z331,Z3761,(R Z7672 u64 64),Z331⟩,⟨Z1361,(R Z4894 u8 8),Z1361,Z1361⟩,⟨Z2083,(R (R Z6256 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R (R Z7175 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4036 u8 8),Z7819,(R u107 Z554 107)⟩,⟨(R u22 Z1521 22),Z5258,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2245 43),Z6734,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R (R Z7340 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4545 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,Z5663,Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R Z6849 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3298,Z7415,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,Z7572,(R u65 Z130 65)⟩,⟨(R u87 Z1193 87),(R (R Z4791 u8 8) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1980,(R (R Z5816 u62 62) u126 126),Z1980,Z1980⟩,⟨Z2675,(R Z7002 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z383,Z3818,(R Z7734 u94 94),Z383⟩,⟨Z1408,(R Z4945 u84 84),Z1408,Z1408⟩,⟨Z2099,Z6304,Z2099,Z2099⟩,⟨(R Z2864 u64 64),Z7273,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨Z1604,(R (R Z5308 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u107 Z2277 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3067,(R (R Z7359 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨Z991,Z4600,Z991,Z991⟩,⟨(R u43 Z1801 43),(R (R Z5696 u62 62) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),Z6886,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R Z7444 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z7475,(R u65 Z24 65)⟩,⟨(R u22 Z1051 22),Z4674,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1862,(R (R Z5736 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2528 49),(R (R Z6930 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3656,(R Z7611 u64 64),(R Z192 u84 84)⟩,⟨(R Z1275 u26 26),(R Z4859 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2018,(R (R Z5866 u62 62) u126 126),Z2018,Z2018⟩,⟨(R u22 Z2744 22),(R (R Z7062 u16 16) u80 80),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z474,Z3861,(R Z7767 u64 64),Z474⟩,⟨Z1445,Z5026,Z1445,Z1445⟩,⟨(R u43 Z2212 43),Z6440,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2886,(R (R Z7310 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u109 Z663 109),Z4252,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1636,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1636,Z1636⟩,⟨(R u109 Z2321 109),Z6803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7503 u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1107 22),Z4720,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1889,Z5773,Z1889,Z1889⟩,⟨(R u49 Z2578 49),Z6949,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3718,(R Z7654 u94 94),(R u78 Z284 78)⟩,⟨(R u90 Z1342 90),(R Z4876 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2061,Z6110,Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R Z7117 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z3974 u8 8),(R (R Z7790 u64 64) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1503,(R Z5201 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6616,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7328 u16 16) u80 80),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z772 u80 80),Z4480,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1678,(R Z5409 u84 84),Z1678,Z1678⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6824,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3241,Z7399,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R Z7535 u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1181 87),(R (R Z4768 u8 8) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1962,(R (R Z5800 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2647,Z6977,Z2647,Z2647⟩⟩,⟨⟨Z335,Z3765,(R Z7677 u64 64),Z335⟩,⟨Z1381,(R (R (R Z4901 u8 8) u62 62) u126 126),Z1381,Z1381⟩,⟨Z2087,(R (R Z6269 u16 16) u80 80),Z2087,Z2087⟩,⟨Z2834,(R (R Z7184 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z559,(R Z4048 u8 8),(R Z7829 u64 64),Z559⟩,⟨Z1576,Z5270,Z1576,Z1576⟩,⟨(R u43 Z2249 43),Z6751,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3019 43),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u90 Z929 90),Z4552,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1773,Z5668,Z1773,Z1773⟩,⟨Z2475,(R Z6853 u94 94),Z2475,Z2475⟩,⟨Z3308,Z7420,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z161,Z3616,Z7584,Z161⟩,⟨(R u87 Z1197 87),(R (R Z4795 u8 8) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1984,(R (R Z5826 u62 62) u126 126),Z1984,Z1984⟩,⟨(R Z2679 u84 84),(R Z7006 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z395,Z3824,(R Z7738 u94 94),Z395⟩,⟨Z1412,Z4999,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6320,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R (R Z7293 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4116 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1608,(R Z5356 u84 84),Z1608,Z1608⟩,⟨(R u45 Z2300 45),Z6781,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨(R u107 Z1818 107),(R (R Z5703 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z6897,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z7449,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R Z7482 u64 64),(R u65 Z28 65)⟩,⟨(R Z1093 u86 86),(R (R Z4688 u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1870,(R (R Z5748 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z6934,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7623,(R u65 Z221 65)⟩,⟨(R u90 Z1281 90),(R Z4864 u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2044,(R (R Z5871 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2772,Z7068,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),Z3866,(R (R Z7775 u64 64) u94 94),(R u78 Z486 78)⟩,⟨(R u90 Z1452 90),Z5042,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2218 43),Z6476,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2890,(R (R Z7315 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4280 u84 84),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5388 u62 62) u84 84) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z6808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R (R Z7386 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7508,(R u65 Z63 65)⟩,⟨(R u22 Z1111 22),(R (R Z4732 u62 62) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 Z1905 45),Z5782,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),Z6961,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3724,(R Z7658 u94 94),(R Z296 u86 86)⟩,⟨(R u90 Z1349 90),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2073 u8 8),(R (R Z6236 u16 16) u80 80),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2816,(R Z7140 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z3988 u8 8) u84 84),(R (R Z7795 u64 64) u94 94),(R u43 Z522 43)⟩,⟨Z1509,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2237 107),(R Z6698 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2976 90),(R (R Z7332 u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z776,(R (R Z4506 u62 62) u126 126),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5415 u62 62) u84 84) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6830 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3258,Z7405,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7553,(R u1 Z104 1)⟩,⟨(R u87 Z1185 87),(R Z4779 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1967,Z5806,Z1967,Z1967⟩,⟨Z2651,(R Z6992 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z342 87),Z3774,Z7682,(R u87 Z342 87)⟩,⟨Z1385,Z4927,Z1385,Z1385⟩,⟨Z2091,(R (R Z6278 u16 16) u80 80),Z2091,Z2091⟩,⟨Z2844,(R Z7226 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),Z4074,Z7837,(R Z586 u16 16)⟩,⟨Z1584,Z5281,Z1584,Z1584⟩,⟨(R u107 Z2269 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3035 107),(R (R Z7349 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z959 u23 23),Z4570,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1777,Z5677,Z1777,Z1777⟩,⟨(R Z2484 u80 80),Z6859,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3312 u126 126),Z7426,(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3620,Z7592,(R Z167 u8 8)⟩,⟨Z1201,(R Z4838 u8 8),Z1201,Z1201⟩,⟨Z1989,(R (R Z5835 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u49 Z2688 49),Z7018,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z402,Z3829,Z7744,Z402⟩,⟨Z1420,Z5009,Z1420,Z1420⟩,⟨Z2155,Z6338,Z2155,Z2155⟩,⟨Z2874,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R Z617 u80 80),Z4208,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1612 87),(R Z5362 u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),Z6785,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3089,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z999,Z4624,Z999,Z999⟩,⟨(R u107 Z1830 107),Z5710,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z6913,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z7455 u94 94),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32299 ok32299)
