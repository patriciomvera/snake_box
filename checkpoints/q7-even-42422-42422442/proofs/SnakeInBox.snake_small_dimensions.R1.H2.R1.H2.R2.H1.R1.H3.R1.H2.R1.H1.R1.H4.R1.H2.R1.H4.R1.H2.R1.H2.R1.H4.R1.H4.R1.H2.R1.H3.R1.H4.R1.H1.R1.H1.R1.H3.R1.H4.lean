import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849825) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 7527046280379342618640) (lf 30239724216359) (lf 30239724216359)) (node (lf 8120639529) (lf 1008906380142968886) (lf 8120639529) (lf 8120639529)) (node (lf 2023575) (lf 855781789896425484) (lf 2023575) (lf 2023575))) (node (node (lf 92919001325703) (lf 3326251) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884532267570048622626) (lf 7084333434206809341976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691372719) (lf 9371954912317672259668) (lf 106115691372719) (lf 106115691372719)) (node (lf 876647) (lf 9002776801278559600660) (lf 876647) (lf 876647))) (node (node (lf 3288473615) (lf 3211625) (lf 3288473615) (lf 3288473615)) (node (lf 34637770743823) (lf 8264979101420431556638) (lf 34637770743823) (lf 34637770743823)) (node (lf 8486430125394151096454) (lf 1099000916571226162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541313192) (lf 8781496945983028166692) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 972861642219094152) (lf 107214598537270) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1089973376620322978) (lf 7527109346167288709164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465225) (lf 8560136001704948105224) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 9002812845468741419056) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1335435) (lf 8120967233) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 864770301345923088) (lf 31338833174565) (lf 31338833174565)) (node (lf 94905178124557991190806554) (lf 8265096210403906191418) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 1098992666072973324) (lf 14564270233) (lf 14564270233))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 864774699392434200) (lf 26941055131661) (lf 26941055131661)) (node (lf 1581121) (lf 116011093688332) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 6272640672762163413028) (lf 1597603) (lf 1597603))) (node (node (lf 96766755192968) (lf 3375485) (lf 96766755192968) (lf 96766755192968)) (node (lf 131404458762415) (lf 9371900839435329765406) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 6272532570977943535624) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8781415882289246978086) (lf 1941613) (lf 1941613))) (node (node (lf 14832607381) (lf 109964249989192) (lf 14832607381) (lf 14832607381)) (node (lf 7852236857) (lf 8265096202707324796972) (lf 7852236857) (lf 7852236857)) (node (lf 123709085556937) (lf 846754799297871884) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 8707800048277673082928) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 11074084997) (lf 11074084997)) (node (lf 57728186064937) (lf 954842293893496848) (lf 57728186064937) (lf 57728186064937)) (node (lf 9224227824150620029082) (lf 954868682172563520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056395) (lf 7674638246268285353998) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 3408201) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 1008889887736987672) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115624304816) (lf 1004400584444756004) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241445) (lf 8781415881189735350308) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876947) (lf 900827138058944536) (lf 10268876947) (lf 10268876947)) (node (lf 26941189333009) (lf 819747499480105000) (lf 26941189333009) (lf 26941189333009)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 8781496947082539794470) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080579601) (lf 123153624596547) (lf 2080579601) (lf 2080579601)) (node (lf 34638307680295) (lf 7527136368864564609070) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 855774093314916364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077753) (lf 8560136028093227171896) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 6420223625954293252120) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638576148527) (lf 1144024264971616328) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 9003056021156922195982) (lf 778319) (lf 778319))) (node (node (lf 96217938911367) (lf 3539285) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674276) (lf 774706005379743774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117111478853765) (lf 950373881993625642) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 7674647265562168016932) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282224791) (lf 1144021518340046878) (lf 12282224791) (lf 12282224791)) (node (lf 7084346957107568115856) (lf 954855488301465640) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1062970472097464516) (lf 7674638242969750470664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449944113) (lf 8560118005998136262698) (lf 7449944113) (lf 7449944113))) (node (node (lf 1368227) (lf 9371630615761105649680) (lf 1368227) (lf 1368227)) (node (lf 9076653869361651925158) (lf 8264979114614571089974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 1044928579017981964) (lf 581655) (lf 581655)) (node (lf 8389500989) (lf 8707800054874742849596) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 548875) (lf 8523817025) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9371720687753653223440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115288719513) (lf 1144014369366933558) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 846777889042399244) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325701) (lf 3227955) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 6863008534118911098904) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117039) (lf 123153624793184) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990885) (lf 9002803822876323872788) (lf 1990885) (lf 1990885))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 61027123585063) (lf 864777997927317534) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259986953) (lf 1071979319612260414) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 9002893903664964468772) (lf 7315742795) (lf 7315742795))) (node (node (lf 972878684850651272) (lf 102265521111098) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094107699) (lf 7527136367765052981292) (lf 4094107699) (lf 4094107699)) (node (lf 5436448841) (lf 7674701293364533772296) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 8781478938181588418608) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 7600959357463881646096) (lf 26940786663433) (lf 26940786663433)) (node (lf 103916399648923) (lf 1008908579434659898) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608356753915930) (lf 1099008059235991564) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403045515) (lf 3522875) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964965) (lf 900803496679899160) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738222010417) (lf 129756532932620) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 6936723459416915230756) (lf 7852597349) (lf 7852597349))) (node (node (lf 114361021636744) (lf 3539325) (lf 114361021636744) (lf 114361021636744)) (node (lf 131403384971431) (lf 86869741076510) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 7010402333927667777544) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 8707655927592038826022) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14765490330) (lf 112163273277516) (lf 14765490330) (lf 14765490330)) (node (lf 4093943829) (lf 1008900882853265452) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229322191048) (lf 792714901499052044) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986896951) (lf 6936804531906789441586) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 9371954874934276915216) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 6936804512115580141582) (lf 1810525) (lf 1810525))) (node (node (lf 43433863553039) (lf 3391821) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577771) (lf 1143997876692549656) (lf 130304007577771) (lf 130304007577771)) (node (lf 581699) (lf 1062972118612672548) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 6936768495413189017636) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408773) (lf 83570937323544) (lf 14295408773) (lf 14295408773)) (node (lf 3288702993) (lf 9371783751342576058408) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 6936723444023752441864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773255855) (lf 6789194546121779052586) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6509813777) (lf 10939760760) (lf 6509813777) (lf 6509813777)) (node (lf 105015777091763) (lf 918829989817319470) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 1071946878649925644) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 8707718987882426777656) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852209157) (lf 3227941) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289417) (lf 7527028270378879615000) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216705583) (lf 954875279510765644) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 6567779561946705330196) (lf 1827023) (lf 1827023))) (node (node (lf 7600842263877932630150) (lf 3539287) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994347) (lf 6862972508620426952734) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172896167502018) (lf 1098994318964588586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 9002812838871671652388) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677893641) (lf 918828892922937388) (lf 1677893641) (lf 1677893641)) (node (lf 864788446912512144) (lf 92367299215400) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912858300559) (lf 7010564463514253410312) (lf 114912858300559) (lf 114912858300559)) (node (lf 893033) (lf 8560136020396645777450) (lf 893033) (lf 893033))) (node (node (lf 3020234789) (lf 711647914015047696) (lf 3020234789) (lf 3020234789)) (node (lf 1515577) (lf 864791192066850870) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 801737494051029004) (lf 1827033) (lf 1827033)) (node (lf 8523735103) (lf 9003056046445689634876) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1204357) (lf 1024121) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 8264961079325340647440) (lf 127005875298439) (lf 127005875298439)) (node (lf 105565532897432) (lf 900822188109135930) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120901705) (lf 855787287454646284) (lf 8120901705) (lf 8120901705))) (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 6862972516324592599178) (lf 8264961083723387158552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015911243935) (lf 950352988990685192) (lf 105015911243935) (lf 105015911243935)) (node (lf 1990887) (lf 8707664924895688933396) (lf 1990887) (lf 1990887))) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 97318524510375) (lf 918821193455861790) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 1099008066416705644) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 8707908128071660404772) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 4094058533) (lf 7822320301741961707564) (lf 4094058533) (lf 4094058533)) (node (lf 5436416017) (lf 8707800026287440527368) (lf 5436416017) (lf 5436416017)) (node (lf 8389599349) (lf 8560136023695180660784) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 900799098633388048) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911276715) (lf 1144016568390221882) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 6936714440123032567822) (lf 2056413) (lf 2056413))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350181) (lf 7822347312344609701912) (lf 33538393350181) (lf 33538393350181)) (node (lf 532537) (lf 1004407180038225934) (lf 532537) (lf 532537)) (node (lf 7315693637) (lf 9002758795676143108132) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 734173610343907344) (lf 10403094675) (lf 10403094675)) (node (lf 105015105872015) (lf 774711502937882664) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1067481769849749676) (lf 6936804525309719674918) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 4228112399) (lf 113262784905294) (lf 4228112399) (lf 4228112399)) (node (lf 11363716799950966112292) (lf 1144008871808827436) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1008921229187940496) (lf 1062930883167813644) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 9002857882564526833714) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 6198817661073102192664) (lf 97318121824393) (lf 97318121824393)) (node (lf 8389107757) (lf 7600977402648716738632) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 7231970431693979353102) (lf 8389369941) (lf 8389369941))) (node (node (lf 87420906365067) (lf 3440975) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511141) (lf 7379454321087469649950) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613893) (lf 1004399485067329574) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455))) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 3691241495) (lf 3691241495)) (node (lf 97318524526737) (lf 7822320299542938452008) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886871749) (lf 6789167505832317108232) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696787118) (lf 8560081977201117233194) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6510092313) (lf 6198790635077291409424) (lf 6510092313) (lf 6510092313)) (node (lf 105015777091751) (lf 954858786567913518) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 846767993437601804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 8707908139066776682552) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 756688308603781144) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823216672799) (lf 1144026463994871884) (lf 69823216672799) (lf 69823216672799)) (node (lf 794705) (lf 8707601874500905631764) (lf 794705) (lf 794705))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 6863008537417445982238) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 1004407182319927344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 8560118002699601379364) (lf 7047028777) (lf 7047028777))) (node (node (lf 84628054252196339615170568) (lf 878307492130979886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3691405331) (lf 7527055302971760164908) (lf 3691405331) (lf 3691405331)) (node (lf 131405532684431) (lf 6936804508817045258248) (lf 131405532684431) (lf 131405532684431)) (node (lf 860241) (lf 8707746001783609655338) (lf 860241) (lf 860241))) (node (node (lf 125905692598437) (lf 6715371526736136437776) (lf 125905692598437) (lf 125905692598437)) (node (lf 8120639543) (lf 918834387595395126) (lf 8120639543) (lf 8120639543)) (node (lf 1728711) (lf 882802288551657484) (lf 1728711) (lf 1728711)) (node (lf 140204310388927) (lf 9003074061943710777406) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204359) (lf 1024065) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 8264979093723850162192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638710399019) (lf 918836586887086138) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 1062952873400696844) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913991695749628042) (lf 8264979098121896673304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551833775) (lf 122606552645644) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925315) (lf 9002839851673342902292) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015049) (lf 3506553) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015240155303) (lf 927828392979054622) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485861384) (lf 792708304429219848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 6494019617145101828134) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550660251) (lf 107215269593152) (lf 12550660251) (lf 12550660251)) (node (lf 7852154917) (lf 918828890037256236) (lf 7852154917) (lf 7852154917)) (node (lf 114912858316945) (lf 9003074032256896827400) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 8707718983484380266544) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 918813497142902800) (lf 31338833158153) (lf 31338833158153)) (node (lf 102816351084699) (lf 918839885153534016) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 6936723447322287325198) (lf 1826971) (lf 1826971))) (node (node (lf 9887652990688889487364) (lf 3227973) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 954846691940007960) (lf 59927477755949) (lf 59927477755949)) (node (lf 106115557171377) (lf 950352990869733412) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 6936741473815424745508) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 107212048400400) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 783718702461075496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 6493992579054663139336) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7010609516003201613862) (lf 1957999) (lf 1957999))) (node (node (lf 999886538786652302) (lf 123156242038880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1499191) (lf 9371765740242601426990) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 792723697592205324) (lf 1990867) (lf 1990867)) (node (lf 1144050111280365750) (lf 9002947954557074407474) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 7379409281792660979736) (lf 101716705222821) (lf 101716705222821)) (node (lf 12685107373) (lf 954873080219074632) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 8781496933888400261134) (lf 1843421) (lf 1843421))) (node (node (lf 96217938927759) (lf 3391829) (lf 96217938927759) (lf 96217938927759)) (node (lf 846773498580123812) (lf 9371702681051725103134) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 97926681115943859833552900) (lf 950360687853895722) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 6789203550022498926628) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282175639) (lf 89620801847326) (lf 12282175639) (lf 12282175639)) (node (lf 106114751766697) (lf 918826691014000680) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132676) (lf 8707628889501600137224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 7010564482205951082538) (lf 909421) (lf 909421))) (node (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 100617327796375) (lf 9371954891426951331886) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 828755793682972684) (lf 778329) (lf 778329)) (node (lf 16846250171) (lf 8707718990081450033212) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869320014209030) (lf 3162411) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438747504683) (lf 8264916047727113371672) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691405495) (lf 1144027563506466894) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958095056) (lf 6494019607249497178132) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361898509) (lf 3228003) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060943) (lf 819742001653530654) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893181639) (lf 950360688390766642) (lf 13893181639) (lf 13893181639)) (node (lf 128108541542600) (lf 7010609514903689986084) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 119307280490633) (lf 1008913531129298998) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816619585683) (lf 9371729710346070769708) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 8707691939896383438856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 6789203556619568693296) (lf 1990771) (lf 1990771))) (node (node (lf 8412490009117514285188) (lf 8264898028930557345808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362543145) (lf 8265096208204882935862) (lf 4362543145) (lf 4362543145)) (node (lf 2023647) (lf 1071953475719790604) (lf 2023647) (lf 2023647)) (node (lf 1148553160883421374) (lf 9003074065242245660740) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 90119) (lf 8523849793) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 7600833256674315042832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8120639513) (lf 1008906380411404342) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002143725928598) (lf 1044932977064558604) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110511187370119) (lf 3522863) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 8264925054926368129048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691372703) (lf 116556555026516) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 6567833605142233874452) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3309929) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585067) (lf 837756400163045406) (lf 61027123585067) (lf 61027123585067)) (node (lf 1646665) (lf 1062972119954849848) (lf 1646665) (lf 1646665)) (node (lf 128108407095464) (lf 9002857874867945439268) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 972878684850667668) (lf 878307492936286266) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1089971177395601554) (lf 8264979109117012951084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523123217) (lf 8707709954294892953608) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 7231952435987167510576) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597579) (lf 794689) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 864770301614358544) (lf 22542605918217) (lf 22542605918217)) (node (lf 105016045559987) (lf 954865383637680186) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627771322520) (lf 1062977062656868364) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 2885787659) (lf 3391803) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 864774699660869656) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356260913) (lf 116011227922444) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 6494001601647080685604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114358941237384) (lf 3416479) (lf 114358941237384) (lf 114358941237384)) (node (lf 131403519221903) (lf 1008893186003435550) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 6493893499862860808200) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501005) (lf 6789194543922755797030) (lf 8389501005) (lf 8389501005))) (node (node (lf 12617728148) (lf 109964250021960) (lf 12617728148) (lf 12617728148)) (node (lf 3825508373) (lf 954857687056285740) (lf 3825508373) (lf 3825508373)) (node (lf 114912724066449) (lf 936826793187459084) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443539668) (lf 8707908134668730171440) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 954842294161932304) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224227824150619963546) (lf 954868682440998976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1663131) (lf 8707655914397899292686) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3424585) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 9371954879332323426328) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115624272048) (lf 950360687451242532) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443613413) (lf 9002776810074652622884) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295408787) (lf 927848735823216664) (lf 14295408787) (lf 14295408787)) (node (lf 3288719377) (lf 9371765736944066543656) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 8707601867903835865096) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 8560226090190170095654) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4362330137) (lf 123158389555296) (lf 4362330137) (lf 4362330137)) (node (lf 93694038668630720082395158) (lf 8265006131814288850990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 936838887815544844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121032761) (lf 8707709980683172020280) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13356032135) (lf 3211553) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 6715371531134182948888) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638576148511) (lf 8265069198701746569292) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 6125057704176870785044) (lf 1040479) (lf 1040479))) (node (node (lf 113811198828687) (lf 3359063) (lf 113811198828687) (lf 113811198828687)) (node (lf 1062952877965025444) (lf 774706005648179230) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8560090981101837107236) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 12282159239) (lf 12282159239)) (node (lf 864788446912544936) (lf 1008898683561574440) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1062970472298815684) (lf 8560081958509419560968) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 909393) (lf 8707691958588081111082) (lf 909393) (lf 909393))) (node (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 9076653869361651925142) (lf 837769594302578742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 1062942977795899404) (lf 974871) (lf 974871)) (node (lf 68727329366077) (lf 8781587031169715273788) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8264925050528321617936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101717107875993) (lf 1144014369366966326) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901717) (lf 1044936275599491084) (lf 8120901717) (lf 8120901717))) (node (node (lf 92919001391241) (lf 3277107) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815948431499) (lf 7084369463003828371480) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200686117023) (lf 1144037459111116896) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 6789203541226405904404) (lf 1876163) (lf 1876163))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 61026049777679) (lf 864777998195752990) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 1062972121565462608) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 8560226089090658467876) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 107214866939962) (lf 3959676955) (lf 3959676955)) (node (lf 3825623077) (lf 864785694508711980) (lf 3825623077) (lf 3825623077)) (node (lf 6510223437) (lf 7674728314962298044424) (lf 6510223437) (lf 6510223437)) (node (lf 8121131123) (lf 9002839867066505691184) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 7822320286348798918672) (lf 57727649128487) (lf 57727649128487)) (node (lf 138001394393267) (lf 9371954898024021098554) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827037) (lf 6272631653468280750094) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 3178813) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 918817894920978456) (lf 33538124898317) (lf 33538124898317)) (node (lf 4362575929) (lf 129757338238988) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 7674593222366639472676) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 105015105904783) (lf 1144001175227400222) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107668971721) (lf 7674485120582419595272) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824868412175078228012) (lf 9002803832771928522790) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 120958896783508) (lf 113257751363619) (lf 120958896783508) (lf 120958896783508)) (node (lf 7852236837) (lf 9371954890327439704108) (lf 7852236837) (lf 7852236837)) (node (lf 941365585509941392) (lf 801722100888010764) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 8560118010396182773810) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 79173159682064) (lf 92919941079177) (lf 92919941079177)) (node (lf 4094124077) (lf 105561438748736) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 8707691943194918322190) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603750411) (lf 3457357) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460059301) (lf 6420223629252828135454) (lf 103915460059301) (lf 103915460059301)) (node (lf 1614019) (lf 1098994318561935396) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 7010555471708161441828) (lf 16443547813) (lf 16443547813))) (node (node (lf 954846693886673028) (lf 107212585238552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362477609) (lf 8265006128515753967656) (lf 4362477609) (lf 4362477609)) (node (lf 100344827885064449117683724) (lf 7674593206973476683784) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983758) (lf 6936768498711723900970) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6510092319) (lf 13087244408) (lf 6510092319) (lf 6510092319)) (node (lf 101717107957927) (lf 927837188803641390) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 1098968476816801804) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523849851) (lf 8560172056890246201400) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 7822176175558769311768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216705567) (lf 1008918475039309900) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 6789140490831622602772) (lf 2089183) (lf 2089183))) (node (node (lf 7600842271574581174410) (lf 3359067) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 7822338331541218279556) (lf 1004400585250062384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 6936804524210208047140) (lf 1908841) (lf 1908841))) (node (node (lf 3825410069) (lf 918841537910636588) (lf 3825410069) (lf 3825410069)) (node (lf 864788446778294416) (lf 1144006672785539112) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967751) (lf 7674647250169005228040) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726385) (lf 8707709972986590625834) (lf 7315726385) (lf 7315726385))) (node (node (lf 3020201989) (lf 711647914283483152) (lf 3020201989) (lf 3020201989)) (node (lf 4362543159) (lf 864791192335286326) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 828759092217905164) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 8781713131959281877052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 8389599329) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 819734305072136208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717040758936) (lf 900822188377571386) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973286937) (lf 882808885621522444) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913991695816810658) (lf 819738703118647320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551866543) (lf 950373879711924232) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892547) (lf 9002812830075578630164) (lf 1892547) (lf 1892547))) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 105015240155307) (lf 918821193724297246) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877828) (lf 639585914816921608) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 9003056033251550101540) (lf 15906726091) (lf 15906726091))) (node (node (lf 1532059) (lf 1008911880586788928) (lf 1532059) (lf 1532059)) (node (lf 4094058517) (lf 900814491527741484) (lf 4094058517) (lf 4094058517)) (node (lf 6510223377) (lf 8781587002582412951560) (lf 6510223377) (lf 6510223377)) (node (lf 8121131093) (lf 8707709976285125509168) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 7600977371862391160848) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911276699) (lf 7822320312737077985344) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 7674584203072756809742) (lf 1810587) (lf 1810587))) (node (node (lf 909820593553129611) (lf 3547567) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 26941055082509) (lf 927825094175735832) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691421881) (lf 1071979316391034894) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693605) (lf 6494019616045590200356) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 12013707411) (lf 12013707411)) (node (lf 131404458746023) (lf 774711503206318120) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 8707529810309797806088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833036972) (lf 7010591501604692099110) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 86441664369572064459407374) (lf 116559172272212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11363716799950966112276) (lf 6863008546213539004462) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 696403) (lf 1098959680723648524) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 8707718984583891894322) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289447) (lf 6346391613663047041048) (lf 128104984289447) (lf 128104984289447)) (node (lf 11658900736126696767532) (lf 8265060189303468556360) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389369933) (lf 7674692289463813898254) (lf 8389369933) (lf 8389369933))) (node (node (lf 96216999387275) (lf 3457359) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577765) (lf 8264898036627138740254) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734412161093) (lf 1004407181648838694) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707655926492527198244) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893331) (lf 878304192522305566) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783081) (lf 900812292504485928) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323589) (lf 6936741458422261956616) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712428351662) (lf 8707655929791062081578) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6510092305) (lf 6420151563962208682000) (lf 6510092305) (lf 6510092305)) (node (lf 105015642841255) (lf 954858786836348974) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 1062940778772611084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 9003056044246666379320) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 9371702677753190219800) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216607263) (lf 954876378753957966) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764496) (lf 9002749779680795328532) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302198343) (lf 1062965522348212272) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 8707691955289546227748) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84122774184073) (lf 918841538044854318) (lf 84122774184073) (lf 84122774184073)) (node (lf 7717969971) (lf 8264925065921484406828) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092566125297862) (lf 7010591485112017682440) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 860209) (lf 9002947950159027896362) (lf 860209) (lf 860209))) (node (node (lf 125905424130181) (lf 6862945479326081286160) (lf 125905424130181) (lf 125905424130181)) (node (lf 31339772715033) (lf 918834387863830582) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 936845484885409804) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 8707800059272789360708) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335431) (lf 8389402689) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 837748703581650960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33539064487979) (lf 9371864826031473524794) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 1071960072789655564) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 837753101628162072) (lf 1417261) (lf 1417261)) (node (lf 140200551833759) (lf 116009885581324) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3539321) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524477583) (lf 8265096195010743402526) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 828737101985054728) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 6936741474914936373286) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627475) (lf 105564056027200) (lf 12550627475) (lf 12550627475)) (node (lf 7852154901) (lf 918828890305691692) (lf 7852154901) (lf 7852154901)) (node (lf 123709085573321) (lf 738668406630367244) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443654372) (lf 9002866888664269963312) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 8265069165716397735952) (lf 57728185999397) (lf 57728185999397)) (node (lf 138001260109995) (lf 918839885421969472) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 8781397854696597929998) (lf 1728715) (lf 1728715))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416781) (lf 954846692208443416) (lf 59926672416781) (lf 59926672416781)) (node (lf 869299194305118384) (lf 950356289404665892) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 7010528450110397169700) (lf 15906709733) (lf 15906709733))) (node (node (lf 5704425491) (lf 1144021517400522768) (lf 5704425491) (lf 5704425491)) (node (lf 1450033) (lf 9371729708147047514152) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 6567779555349635563528) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 7674692302657953431590) (lf 8523735119) (lf 8523735119))) (node (node (lf 999903581552459926) (lf 123158389522528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638441930803) (lf 8264979110216524578862) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 801730896981164044) (lf 1728659) (lf 1728659)) (node (lf 8121147497) (lf 8707908135768241799218) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 13355786375) (lf 13355786375)) (node (lf 97318121808009) (lf 8264852997332330070040) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559213) (lf 954873080487510088) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 8707800029585975410702) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124972175) (lf 3424597) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 6420241643651337650206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747322053) (lf 950362886877184042) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 6936777502612443775012) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546515) (lf 107212987891742) (lf 10671546515) (lf 10671546515)) (node (lf 97318390276241) (lf 918826691282436136) (lf 97318390276241) (lf 97318390276241)) (node (lf 990906280989769924) (lf 6789194527430081380360) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449976881) (lf 8707664936990316838954) (lf 7449976881) (lf 7449976881))) (node (node (lf 352291) (lf 8264825971336519286800) (lf 352291) (lf 352291)) (node (lf 135801968418983) (lf 95665834098734) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 846770192460890124) (lf 680007) (lf 680007)) (node (lf 1144052310303654074) (lf 8781505966376422457404) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 79791760605869320014209028) (lf 3195179) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 25841543503883) (lf 774702706844860440) (lf 25841543503883) (lf 25841543503883)) (node (lf 106115691405487) (lf 1144027563506499662) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062288) (lf 6567806583544469602324) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1140973577) (lf 3309923) (lf 1140973577) (lf 1140973577)) (node (lf 34637770743847) (lf 819742001921966110) (lf 34637770743847) (lf 34637770743847)) (node (lf 13490512007) (lf 1062972119552196658) (lf 13490512007) (lf 13490512007)) (node (lf 128108541542568) (lf 7674692301558441803812) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 119309428007061) (lf 100066497855542) (lf 119309428007061) (lf 119309428007061)) (node (lf 133603213631667) (lf 8264961094718503436332) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 8781478916191355863048) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 6936777509209513541680) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026913085091496068) (lf 756683910288834576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362543129) (lf 954863184614424630) (lf 4362543129) (lf 4362543129)) (node (lf 1826967) (lf 1098975073886666764) (lf 1826967) (lf 1826967)) (node (lf 9408965512754617893054) (lf 9003074085033454960744) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155655) (lf 1040505) (lf 155655) (lf 155655)) (node (lf 88859811120685952419553314) (lf 774698308798349328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524279021593) (lf 9371954895824997842998) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 1062947375842476044) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432581) (lf 3211569) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 783709906099617816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117047) (lf 1144030862041350228) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 6789194534027151147028) (lf 1892581) (lf 1892581))) (node (node (lf 1140957193) (lf 3178861) (lf 1140957193) (lf 1140957193)) (node (lf 61026049810447) (lf 837756400431480862) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 1098994319904112696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8707718976887310499876) (lf 1925227) (lf 1925227))) (node (node (lf 7969822186296669536392) (lf 1008908582051905594) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1089973376418857106) (lf 837764096744439852) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223439) (lf 8781496930589865377800) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8560118009296671146032) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9371810759746200797200) (lf 57727112241189) (lf 57727112241189)) (node (lf 105016045559979) (lf 954865383906115642) (lf 105016045559979) (lf 105016045559979)) (node (lf 778333) (lf 1099005860212703244) (lf 778333) (lf 778333))) (node (node (lf 2885804043) (lf 3440955) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 7822320290746845429784) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362592317) (lf 122608297689100) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 6567788577942053109796) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256136) (lf 3441021) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015105904807) (lf 1008893186271871006) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455598217) (lf 6789041405042750504968) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389500973) (lf 6936768496512700645414) (lf 8389500973) (lf 8389500973))) (node (node (lf 14765211796) (lf 927853686511222860) (lf 14765211796) (lf 14765211796)) (node (lf 7852204069) (lf 954857687324721196) (lf 7852204069) (lf 7852204069)) (node (lf 123709085556881) (lf 738671705165299724) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 8781713125362212110384) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 1008885489422041104) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224218816401005428890) (lf 1008911877701107776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056347) (lf 8781451897892126474254) (lf 2056347) (lf 2056347))) (node (node (lf 25840603766799) (lf 3457353) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292645) (lf 83571206193176) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115490054320) (lf 1004407181514620964) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676933) (lf 6567833613938326896676) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268876933) (lf 83570937061400) (lf 10268876933) (lf 10268876933)) (node (lf 3288703017) (lf 8264979106917989695528) (lf 3288703017) (lf 3288703017)) (node (lf 59928820162573) (lf 6494001586253917896712) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452495) (lf 9003056034351061729318) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6509813785) (lf 1144037461594194016) (lf 6509813785) (lf 6509813785)) (node (lf 93696104730989123407855638) (lf 864786794020339758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1044925280483049484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8120901689) (lf 8781496956978144444472) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 6862945483724127797272) (lf 101716705222793) (lf 101716705222793)) (node (lf 69823216705591) (lf 927853681746493516) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 6272631656766815633428) (lf 778271) (lf 778271))) (node (node (lf 6420178585566483398790) (lf 3473751) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 9371720695450234617886) (lf 1433647) (lf 1433647)) (node (lf 117111747289221) (lf 1062965521945559082) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 8707664933691781955620) (lf 16040911015) (lf 16040911015))) (node (node (lf 6715326495144419672198) (lf 107213658980392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 797232803100295312) (lf 1008898683830009896) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465414) (lf 8707655911099364409352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909361) (lf 9002839863767970807850) (lf 909361) (lf 909361))) (node (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 9076653869361651826838) (lf 837769594571014198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1071950177184858124) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 114852565098911132447113276) (lf 8707908141265799938108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1106053) (lf 1040449) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 783705508053106704) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288604825) (lf 864793391090106426) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385241) (lf 1062950674377408524) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187435657) (lf 3375413) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 7527091320773662916632) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911309471) (lf 1144037459111149664) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 6936777493816350752788) (lf 1876131) (lf 1876131))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 61027123585039) (lf 900806794946347038) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535120437257) (lf 1099008059235991635) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 8707800041680603316260) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302683) (lf 102265521143866) (lf 1302683) (lf 1302683)) (node (lf 3825623061) (lf 864785694777147436) (lf 3825623061) (lf 3825623061)) (node (lf 5436448785) (lf 8560172030501967134728) (lf 5436448785) (lf 5436448785)) (node (lf 7852679253) (lf 7231970450385677025328) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 8265042144118633463824) (lf 31338833174537) (lf 31338833174537)) (node (lf 103916399583387) (lf 102262903865402) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 6493992582353198022670) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 3162431) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 918817895189413912) (lf 59927477723179) (lf 59927477723179)) (node (lf 4362543153) (lf 950352989393338382) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458746027) (lf 1144001175227432990) (lf 131404458746027) (lf 131404458746027)) (node (lf 119311039013001) (lf 6272559592575707807752) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233612) (lf 8560090982201348735014) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14765490324) (lf 113257751363651) (lf 14765490324) (lf 14765490324)) (node (lf 7852236821) (lf 94566322470956) (lf 7852236821) (lf 7852236821)) (node (lf 1008921229322190992) (lf 828743699054886924) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 8707691962986127622194) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 1143993478646005776) (lf 128104447402149) (lf 128104447402149)) (node (lf 8389107771) (lf 1144019866925072448) (lf 8389107771) (lf 8389107771)) (node (lf 8389402717) (lf 8781478919489890746382) (lf 8389402717) (lf 8389402717))) (node (node (lf 43433863667727) (lf 3359055) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 6715371534432717832222) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630403) (lf 1099000915631702052) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 7231916400593078714404) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080579607) (lf 89620399226904) (lf 2080579607) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 864783495485456424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712696983726) (lf 7010555475006696325162) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4362280977) (lf 139651063988344) (lf 4362280977) (lf 4362280977)) (node (lf 101717107957911) (lf 927837189072076846) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 765703198936973324) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 8707746009480191049784) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123428) (lf 8264898033328603856920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 34638307647519) (lf 112158508515404) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 6936714443421567451156) (lf 1826975) (lf 1826975))) (node (node (lf 7600842271574581174406) (lf 3440987) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060971) (lf 783713204634501150) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412634141899923931268) (lf 1004403883784994864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 7010591500505180471332) (lf 8121032777) (lf 8121032777))) (node (node (lf 31337759285257) (lf 107213927415852) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466419) (lf 1144006672785571880) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 8707664918298619166728) (lf 131405666967695) (lf 131405666967695)) (node (lf 893009) (lf 8781496949281563050026) (lf 893009) (lf 893009))) (node (node (lf 88255274378863047984037892) (lf 9371657637358869921808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825655849) (lf 900819989354315830) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 846773490995822604) (lf 2023641) (lf 2023641)) (node (lf 140204578889967) (lf 9003074060844199149628) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1597573) (lf 8389599297) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 819734305340571664) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105565532782744) (lf 8265060181606887161914) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901657) (lf 936852081955274764) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 819738703387082776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551866527) (lf 1004417075240370184) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 6936804515414115024916) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398537) (lf 3449251) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510351) (lf 9371864810638310735902) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135164195684672269221896) (lf 666607512983797768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 8781713118765142343716) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579283) (lf 1008913531800387648) (lf 10671579283) (lf 10671579283)) (node (lf 7852236851) (lf 900814491796176940) (lf 7852236851) (lf 7852236851)) (node (lf 114912858317001) (lf 9002947931467330224136) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566549) (lf 8781496952580097933360) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 8265060158517142978576) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911211163) (lf 900825486644019264) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827019) (lf 8707601871202370748430) (lf 1827019) (lf 1827019))) (node (node (lf 42332338626571) (lf 3178821) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416805) (lf 927825094444171288) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115691421873) (lf 950352989795991572) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564549) (lf 6567806592340562624548) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 131403384938639) (lf 7527055300772736909352) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 6125057697579801018376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1067481769849749676) (lf 8560118003799113007142) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014032031887) (lf 116561319755860) (lf 105014032031887) (lf 105014032031887)) (node (lf 11363716797751540088852) (lf 7084369475098456277038) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1745107) (lf 747687700647411724) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 9002866889763781591090) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 6715326495137909162008) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115557187757) (lf 918844283468480584) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101305045) (lf 8560136005003482988558) (lf 15101305045) (lf 15101305045))) (node (node (lf 87420906365063) (lf 3539279) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 756691606870229022) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681079912863791333380) (lf 950356289807319082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 8781442902787499622436) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 97318524493969) (lf 900812292772921384) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306960662733) (lf 7010528434717234380808) (lf 130306960662733) (lf 130306960662733)) (node (lf 9372022478413690945710) (lf 9002803834970951778346) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1297089473536049168) (lf 6715299469142098378768) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 105015642841239) (lf 1008901982096457774) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 792726996127137804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816699) (lf 8781713129760258621496) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 6420241640352802766872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96111964126363120197550110) (lf 954876379022393422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1013431976714764496) (lf 8560036929110215540756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1140973581) (lf 3162467) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994319) (lf 7822239229252087496734) (lf 34637904994319) (lf 34637904994319)) (node (lf 6912811079) (lf 1062972119417978928) (lf 6912811079) (lf 6912811079)) (node (lf 108807751456828358694338600) (lf 8781478931584518651940) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 101715094462601) (lf 837769597188259894) (lf 101715094462601) (lf 101715094462601)) (node (lf 7718002739) (lf 783720901215895596) (lf 7718002739) (lf 7718002739)) (node (lf 8191291231262545068174) (lf 7674674271766769500168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 8707908131370195288106) (lf 7047094321) (lf 7047094321))) (node (node (lf 774711505958748292) (lf 7084306408210998558736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 66524279136297) (lf 9371864823832450269238) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 1044931877552914444) (lf 1728663) (lf 1728663)) (node (lf 1148555360443547838) (lf 8707908145663846449220) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 991329) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 837748703850086416) (lf 1384489) (lf 1384489)) (node (lf 34638576115755) (lf 927843785873408058) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 1062953972912341004) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379454317793767399556) (lf 3506487) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 837753101896597528) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551768223) (lf 116010288283660) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990851) (lf 9002866873271107174420) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559503) (lf 3187075) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403519221927) (lf 954849990474891294) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 846751500762972168) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 8560054953404329705510) (lf 16846250155) (lf 16846250155))) (node (node (lf 12550627467) (lf 107215269625920) (lf 12550627467) (lf 12550627467)) (node (lf 4094107685) (lf 927836089292013612) (lf 4094107685) (lf 4094107685)) (node (lf 114912858284177) (lf 765690004797243404) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443654356) (lf 8560172052492199690288) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 927820696129224720) (lf 57727112224777) (lf 57727112224777)) (node (lf 7010609527555859234970) (lf 927847084408291392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056403) (lf 6936741461720796839950) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 9371900836136794882072) (lf 33538124849165) (lf 33538124849165)) (node (lf 869299194305118384) (lf 1004399484933111844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 8560054952304818077732) (lf 16443580645) (lf 16443580645))) (node (node (lf 5704458261) (lf 734173610880778264) (lf 5704458261) (lf 5704458261)) (node (lf 35737416622125) (lf 6863008542915004121128) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 6936714436824497684488) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 8560136018197622521894) (lf 8523735087) (lf 8523735087))) (node (node (lf 999903581552459918) (lf 123153624596515) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339772796967) (lf 837765196524503086) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 828752495148040204) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 9003074055346641010738) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 711652312061558808) (lf 128104984289445) (lf 128104984289445)) (node (lf 105565801365676) (lf 109959485259848) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810645) (lf 9002947934765865107470) (lf 1810645) (lf 1810645))) (node (node (lf 113811198713999) (lf 3473749) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062946280693907620) (lf 6715389548831227346974) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 125907840344261) (lf 950363986388828202) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 7010564478907416199204) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159251) (lf 89620801880094) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 927833890268758056) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 6936768480020026228744) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909417) (lf 9002812842170206535722) (lf 909417) (lf 909417))) (node (node (lf 417827) (lf 684626316250775568) (lf 417827) (lf 417827)) (node (lf 105015642742935) (lf 1144009971320422446) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 855777391849848844) (lf 974931) (lf 974931)) (node (lf 8389566573) (lf 8707746011679214305340) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 84122371432583) (lf 3244331) (lf 84122371432583) (lf 84122371432583)) (node (lf 58827026571307) (lf 774702707113295896) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691405471) (lf 1008922872817385556) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 6789167512429386874900) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (node (lf 25841409253391) (lf 9371765731446508404766) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165191) (lf 1098994319501459506) (lf 13893165191) (lf 13893165191)) (node (lf 1049465172316979368) (lf 8560136017098110894116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119309428007049) (lf 107214598504502) (lf 119309428007049) (lf 119309428007049)) (node (lf 133603213598867) (lf 819749698234925100) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 9002839845076273135624) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395719213236274) (lf 7231925414389403238448) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1026915284114751620) (lf 756683910557270032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8120705081) (lf 954863184882860086) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 828760191729549324) (lf 2023623) (lf 2023623)) (node (lf 8523849849) (lf 9003083092232709718120) (lf 8523849849) (lf 8523849849)))))) (node (node (node (node (node (lf 548871) (lf 8523817057) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 774698309066784784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115288719529) (lf 100063880609846) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288981) (lf 1098976173398310924) (lf 6510288981) (lf 6510288981))) (node (node (lf 92918464454789) (lf 3195187) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532267569981440010) (lf 783709906368053272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115691307167) (lf 1144030862041382996) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925349) (lf 8707655917696434176020) (lf 1925349) (lf 1925349))) (node (node (lf 26939175837705) (lf 3244397) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637770711055) (lf 9371783745845017919518) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 1062972120357503038) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9002866882067200196644) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667656) (lf 1008913531397734458) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8929061901273685835922) (lf 837764097012875308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 9002857859474782650376) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 8707691961886615994416) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 7527172381168909221904) (lf 31339370061863) (lf 31339370061863)) (node (lf 103916399648939) (lf 1008908579166224442) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 1071986461069115404) (lf 761931) (lf 761931))) (node (node (lf 5033287691) (lf 3506491) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 900803496411463704) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362592313) (lf 122609505796108) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 6789149506826970382372) (lf 7315726437) (lf 7315726437))) (node (node (lf 114361021636750) (lf 3506557) (lf 114361021636750) (lf 114361021636750)) (node (lf 96218744414351) (lf 9371954882630858309662) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 6936615357632695353352) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315497005) (lf 8560081975002093977638) (lf 7315497005) (lf 7315497005))) (node (node (lf 120958896783508) (lf 112163273244748) (lf 120958896783508) (lf 120958896783508)) (node (lf 7852204053) (lf 1008900882584829996) (lf 7852204053) (lf 7852204053)) (node (lf 123709085524113) (lf 765693303332175884) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 9003074054247129382960) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1008885489690476560) (lf 97318121824421) (lf 97318121824421)) (node (lf 9224227823600260169882) (lf 1008911877969543232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 9002812826777043746830) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43432789811215) (lf 3375437) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511147) (lf 1143997876692516888) (lf 103915728511147) (lf 103915728511147)) (node (lf 565315) (lf 1062965521542905892) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 6789194542823244169252) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295441557) (lf 89620399194136) (lf 14295441557) (lf 14295441557)) (node (lf 4362477613) (lf 837761897989619752) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 6789149491433807593480) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 6567833617236861780010) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362330129) (lf 1144037463741677664) (lf 4362330129) (lf 4362330129)) (node (lf 93696104730989123407757334) (lf 864786794288775214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 1062939679260966924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 113643491687329514818043960) (lf 9002857885863061717048) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 7084306412609045069848) (lf 128105521225897) (lf 128105521225897)) (node (lf 34638576082975) (lf 954875279242330188) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 6493992585651732906004) (lf 1843423) (lf 1843423))) (node (node (lf 7600770206283894702214) (lf 3490135) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349415) (lf 6715398556030482104350) (lf 26941189349415) (lf 26941189349415)) (node (lf 125907840311429) (lf 1071972721200316458) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 8781451909986754379812) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 918828887084204067) (lf 1253401) (lf 1253401)) (node (lf 864788446912544912) (lf 9371954888128416448552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929432590) (lf 8781442887394336833544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 7010609518202224869418) (lf 7449747505) (lf 7449747505))) (node (node (lf 1351717) (lf 8264852992934283558928) (lf 1351717) (lf 1351717)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 1098971775351734284) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 8781695117560772362300) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 8523620417) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 783705508321542160) (lf 127005875314855) (lf 127005875314855)) (node (lf 105565532897448) (lf 864793391358541882) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967257) (lf 1098979471933243404) (lf 8120967257) (lf 8120967257))) (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082649227) (lf 7822239225953552613400) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866551) (lf 139646433460344) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 7010564470111323176980) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398541) (lf 3252619) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122169870) (lf 900806795214782494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 1099008059235991647) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 9002947946860493013028) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 107214866972730) (lf 1269907) (lf 1269907)) (node (lf 7852204083) (lf 7527172396562072010796) (lf 7852204083) (lf 7852204083)) (node (lf 6510223433) (lf 8560226073697495678984) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 7674692308155511570480) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 900799098364952592) (lf 57728185999399) (lf 57728185999399)) (node (lf 138001394393259) (lf 1144016568390189114) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 6567779558648170446862) (lf 1810635) (lf 1810635))) (node (node (lf 11476885643) (lf 3211583) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 9371864807339775852568) (lf 59926403964941) (lf 59926403964941)) (node (lf 4362543153) (lf 1004399483456716814) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 8707610890496253411364) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 878285499884830736) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 7084324435803647606824) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035209) (lf 6936642379230459625480) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 9002812839971183280166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1302559) (lf 113262784872526) (lf 1302559) (lf 1302559)) (node (lf 7852040213) (lf 1144008871808794668) (lf 7852040213) (lf 7852040213)) (node (lf 1008921229322158224) (lf 1044916484389896204) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783987) (lf 9002839868166017318962) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3391763) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222823) (lf 1143993478646038544) (lf 101716705222823) (lf 101716705222823)) (node (lf 8389140541) (lf 1144019866925105216) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 7010609502809062080526) (lf 6241820749) (lf 6241820749))) (node (node (lf 81604190059559036492267526) (lf 3408207) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884139) (lf 6862945487022662680606) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663171) (lf 950352991003951142) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 7674638258362913259556) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691192343) (lf 107212585271320) (lf 3691192343) (lf 3691192343)) (node (lf 106114751783085) (lf 864783495753891880) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323595) (lf 6494019600652427411464) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 7231916403891613597738) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6509764625) (lf 139651063988348) (lf 6509764625) (lf 6509764625)) (node (lf 135802102669491) (lf 8265096203806836424750) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 792724797103849484) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 9002893914660080746552) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 756688308335345688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672815) (lf 1144026463994839116) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 8560027921910960783380) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 9371729702649489375262) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412670170696942895236) (lf 950362887279837232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032745) (lf 7674674287159932289060) (lf 8121032745) (lf 8121032745))) (node (node (lf 3825410057) (lf 107213927448620) (lf 3825410057) (lf 3825410057)) (node (lf 3959873587) (lf 7084333445201925619756) (lf 3959873587) (lf 3959873587)) (node (lf 131405532717199) (lf 9002812823478508863496) (lf 131405532717199) (lf 131405532717199)) (node (lf 892977) (lf 8707718980185845383210) (lf 892977) (lf 892977))) (node (node (lf 95119098552453) (lf 6420223621556246741008) (lf 95119098552453) (lf 95119098552453)) (node (lf 3825655833) (lf 8265060179407863906358) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 855780690384781324) (lf 1777815) (lf 1777815)) (node (lf 140204578824383) (lf 9003056047545201262654) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 1024097) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 7822257235954015617040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531963) (lf 918836586618650682) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1044938474622779404) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 7822257240352062128152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015642808479) (lf 116009482878988) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990891) (lf 8707691946493453205524) (lf 1990891) (lf 1990891))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221931) (lf 927828392710619166) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877768) (lf 765686706262343688) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 9003074047650059616292) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671579275) (lf 105564055994432) (lf 10671579275) (lf 10671579275)) (node (lf 3422855189) (lf 8265060173910305767468) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573325) (lf 9003056017858387312648) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852564565) (lf 9002857881465015205936) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 918813496874467344) (lf 57727649128485) (lf 57727649128485)) (node (lf 138001528610987) (lf 900825486912454720) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 9002749776382260445198) (lf 2056415) (lf 2056415))) (node (node (lf 42334217707533) (lf 3195205) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350157) (lf 8265096191712208519192) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691389105) (lf 1098959680724262932) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 6789167521225479897124) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 107212048367632) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715618958) (lf 8264925063722461151272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 8707691956389057855526) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 105014031999119) (lf 116561319788628) (lf 105014031999119) (lf 105014031999119)) (node (lf 11363716799950965997588) (lf 819750797746552878) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728707) (lf 765702099425329164) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 8707800049377184710706) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 7084261376612771282968) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953559227) (lf 927851482454802504) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 8707709957593427836942) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812884133) (lf 756691607138664478) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115941660810297348) (lf 950357389318963242) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 9002803831672416895012) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893319) (lf 1008913529518686238) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783057) (lf 7822338313941447966760) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629957) (lf 7674611221371986198536) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 6789203553321033809962) (lf 7449976937) (lf 7449976937))) (node (node (lf 303139) (lf 6862873421732043227152) (lf 303139) (lf 303139)) (node (lf 135802505322675) (lf 1008901982364893230) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 801734195516096524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 9003074058645175894072) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 7379472332187444281368) (lf 1400875) (lf 1400875)) (node (lf 96114251527134608856891438) (lf 113258020143182) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 123709958095064) (lf 9002758786880050085908) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854093) (lf 3195235) (lf 26939175854093) (lf 26939175854093)) (node (lf 61027123601455) (lf 8264961087021922041886) (lf 61027123601455) (lf 61027123601455)) (node (lf 4899528711) (lf 1071979318672736304) (lf 4899528711) (lf 4899528711)) (node (lf 128108474212521) (lf 9002839860469435924516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094446217) (lf 1008906383028650038) (lf 101715094446217) (lf 101715094446217)) (node (lf 92487031319406406267060242) (lf 783720901484331052) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297806) (lf 8560117987306438590472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 663601) (lf 9003074050948594499626) (lf 663601) (lf 663601))) (node (node (lf 1026915284316102818) (lf 7379454313390888255504) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 66524279136281) (lf 927841587118587958) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827015) (lf 1062946276330831884) (lf 1827015) (lf 1827015)) (node (lf 1148555359906676926) (lf 9003056050843736145988) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204363) (lf 991297) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 8265006115321614434320) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124558541550665754) (lf 927843786141843514) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 1062963868517138444) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 8265006119719660945432) (lf 33538393350187) (lf 33538393350187)) (node (lf 7084410014100092207262) (lf 122607358050316) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1990819) (lf 9003074038853966594068) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155279) (lf 954849990743326750) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614601) (lf 936823494652559368) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 8707628905994274553894) (lf 15772246187) (lf 15772246187))) (node (node (lf 12684845205) (lf 1144021520621748288) (lf 12684845205) (lf 12684845205)) (node (lf 4094107669) (lf 927836089560449068) (lf 4094107669) (lf 4094107669)) (node (lf 123709085573265) (lf 792711602964119564) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 8707746005082144538672) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061833) (lf 927820696397660176) (lf 31339370061833) (lf 31339370061833)) (node (lf 9224227824150620029098) (lf 927847084676726848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728667) (lf 6936768483318561112078) (lf 1728667) (lf 1728667))) (node (node (lf 9887797121270128132100) (lf 3375433) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59927477723173) (lf 1008889887468552216) (lf 59927477723173) (lf 59927477723173)) (node (lf 106115624304824) (lf 950357388916310052) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 8707628904894762926116) (lf 15638241477) (lf 15638241477))) (node (node (lf 5704425477) (lf 878304192119652376) (lf 5704425477) (lf 5704425477)) (node (lf 26941189365777) (lf 8264961092519480180776) (lf 26941189365777) (lf 26941189365777)) (node (lf 8634004080183119200394) (lf 7674584199774221926408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 8707709970787567370278) (lf 7449731119) (lf 7449731119))) (node (node (lf 999903581552427150) (lf 123156242071648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638441930791) (lf 9371783754641110941742) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 846766893925957644) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 7674692312553558081592) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 711652312329994264) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564735) (lf 1144024264971583560) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 8781695092272004923406) (lf 1810637) (lf 1810637))) (node (node (lf 96217938911371) (lf 3490133) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877965025450) (lf 8264916051025648255006) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 125908377215173) (lf 950367284923760682) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 7231925407792333471780) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546503) (lf 107212987924510) (lf 10671546503) (lf 10671546503)) (node (lf 106114751733905) (lf 954855488033030184) (lf 106114751733905) (lf 106114751733905)) (node (lf 1062970472298815690) (lf 7010555456314998652936) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449944145) (lf 6936804527508742930474) (lf 7449944145) (lf 7449944145))) (node (node (lf 1351843) (lf 684626316519211024) (lf 1351843) (lf 1351843)) (node (lf 7010591510958326464662) (lf 1144009971320455214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 882798990016725004) (lf 974919) (lf 974919)) (node (lf 8389566525) (lf 8560226102284798001212) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 92918464454791) (lf 3309867) (lf 92918464454791) (lf 92918464454791)) (node (lf 90067113590792198824411146) (lf 9371720692151699734552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117051) (lf 1008922873085821012) (lf 140200686117051) (lf 140200686117051)) (node (lf 876645) (lf 8707628896098669903892) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 3178857) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049810471) (lf 7822257243650597011486) (lf 61026049810471) (lf 61026049810471)) (node (lf 15503777927) (lf 1098976173398679602) (lf 15503777927) (lf 15503777927)) (node (lf 1049465172316979368) (lf 8707709969688055742500) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 828746454143238280) (lf 100066497888310) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 837769598262853778) (lf 819749698503360556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465229) (lf 7674692286165279014920) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 8707664940288851722288) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 9371702673355143708688) (lf 1368103) (lf 1368103)) (node (lf 3825541145) (lf 9371900852629469298742) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 846774590507466764) (lf 1630359) (lf 1630359)) (node (lf 1040509) (lf 9003083094431732973676) (lf 1040509) (lf 1040509)))))))
set_option maxRecDepth 524288 in
private def p26727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42246ca83a71aea09846c782770a6a092481b8d4b043a358481e86d703be07f4008802b00920e0c68f8d8b0d2e411c2a085470e6a3642844c1df0d961e0c0fe80110705421e29a8d6103e2421c6ba82611b1e3ff416b905d9afe0eb4842456384ee087429a8d610ac6421c82e8d74a10f07c41d390859b2a41fe3c1879a8ac741dc6ba839f074e35fc2b18d94a0ef09dc82fc21d0a6a358482ec24904c2352c81b8d8f0dae0814438882b10f6413e68f904581460a8413f4563843a14d46b081df0d961e0c0fe8011002a00ac02490611a3e362c21180a305423624174827f10f221ec413882b10e2158c6a5824d1b1e41143b5854120ed158e10286d10db241143518d930a8e1c3c6c8453583be14d482e8d750ac634c41c6904f073e0e9c82f8d6b1aae35fc6ca821d048e09743c181db0d96352c6c781fd0dae004483083831a3e105c21183b91b1240fc102907f210721c4840c91f10f5417e29a90591b16077c0fb905f03e941fe05182870e0a1c2c3978d90a07f0bec81f8d569117077c00781fc905f20bc445503f85ca0c24183903ea0fb077c0fe507b8996012436684eca0f3132c02486cd09dd41de3998d90a0eb077c36081f6a0cb247443c45638a6a077c02285631b221b1c0fe45639a3e14d40ef8563209e355a826c0170529158e1578721008a14d482e8d7503be07f436086cd0d96363c6c58d950a8e1f045cc855d8ac618bc2ae453583be0b4c16882c51b2235fc68f8d5720ca41346c584cb0d9a07ec12c825d1aea41d4698907720f213bc27d8534a0f3173c1d08d948a6b132c29a84f0a0ef04cc1c48d6a8a6b00a432f853d0abd13ee00c84fb0296188429a50759aea0e7c6bf507391e22122838c61920df19742ea506d850a41ae8358878a0d3211c48788b8a09b347c01b82d31b22151c35884c705a235fc1628d5720ca028c38581db0536077c83481fb0d121b2c6ca87e30e5624144838827105a21e445c828509b2105c20d85bf1ad6413469850699a3e00dc1698d910a8e0b441628d5701460a6c0ef824704ba352c6c786d720d241ae4139044a0d3364468f86b1098e028c38581db1afe21e447a82850d06105c20d87791ad60e140999067826e068a832c0a30e16076c14d81df002200ac02480451b1634c426386b10a8e02fc4218847104e20b443c88b9050a136420b841b0b7e35ac831cd9520c31e0c1c2505d84b2077c82c8d8b20ba07dc82fc0451a62347c0158011001e131c0ef86870d121a9436086c70d96363c6c88d950a8e16fc26c88b51172209c416886f11ea211c82f8d5701460abc05f505f852a0b9418b83150622364c6958d4b0e0e1b4c02981d90d06082c3bd83b9070635aa82ec25920b7077c0fa505983be012436681f892d3243c434496792d20e341cb8d751a7e413c0fe81f71ac2098412489671b1d415e38f80b1052d414e0998783084e0e12827d04f1a62414c6ba825903ee07d434386cb001e365414b839b075a35ac82ac4271afd414e1cf838d074e35fc6b58d95084e41463658783070a00440fe504f808a07d40fe82590d121b2c6ba8d9507420e3c6bf8d6b084e41360998384a09712e422e504192d240f40fe4967a082352c11586d705ca259c4b480110056347c39b90471aae0cbc824c7611b25411e0519045104e21bc43c820504fe0ee41b7841706fe35aa822c843017d410e43e870d105a23e434150419a9625a419d8b71206e0bc4179903f9a56364c055871b052940f63638ffd8ed63642500c37f0702004434481fc8e6f347c19d8d2b024a03dc50046758caa185c33a47338e661a1c39b485b8e021b6c80b86f91b2a1aec3df8d911aea1dbc1338d6081db24ac42d40eb81d6005c0764d5f8f061e7a628cd3f1afe0ea46984a29945216442c48d5e945331446af857f145131462c6858718a134866908ffca07707940c7819307093ffe52087951495348669087591ff53ff66908ffc9abf28cc2c08a269aab013c36b82069a532cc43788b929a431da43ae8ffe923309cc13586c10df1245e2f485e7032223160588646906f20dc4628d5505d634a2462c2f505d2348241bcd5f1a460c046a7483581561c5414c47038e062b443778b0c8bc3245c48c8835106e231442b85170bc205c281cc90b118940de6a58d6105ce355a81ac6670c3a169c33a40d581aa149a381c6f10dda2b52380c7030d0a1c026a0c22b043e3502819c14b0349149e0c681b88a37149c28d8602994b1c6c3a74ca39946329430150318e3a0a523ecc7d90fae1a8a817c197005140b636b8208a057132c2e786c909e140a60ef86cd03f91c6638c87170c8d409e0c78191005140963108186a047248c46c501f8c3a199c2cd901f0c5e19ca810c66909f214ec2ca8574a03f13e4333859b0ae940763ea87f6a037199c2d086570ce51d4e3ea878707091d4638d8298887f1d4c347875083130a4414a81930e3a1c7c323417f831217bc0bf442d885a02bc14b443d887e191421e5019866a086a80bc6bd0df140560cc81baa0270dbc1e246258c4a404c59181c71489404e0e581d313d118965848c45039228822ecc5b30bb218942e25011831a06ea807d00f07f60fbc5f4500f95420fac549500d9a6205ac6ba500b9b2636443ad8d60a0131a6c3439007808a07f2802c1db06061064140500382660e0a800c1d703d9) (q (ReplayFast.packedGroup 6 0x364429a876f1ac11dee29a8d61059a0b2c6c88d7f09fe35ac82a908c89ff14d46b084ff026634c41cf908c89ff0ddc00284170a6a35840ef9061211d12a648e886e86ef14d46b081df03b2076c0ee8d4b1aae35ac1bb82491aea1dec0f882cb1afe0e7c1d084a91a62365409990610f060a2c1468289086210ec21c84fe8ef707646a58377049235d40ee8d6b03b6355c0ef908b1a62011409981fd0d121b2c1c28d95084e0e846bf437783b6355c0ef83770d8e0b340fb437783de1c141bb8d94800b14d46b081df000a1dec14d909b03ed1dee00281df0ef61b1c0fb81fb05ae01146bf8d31075a0e4c6ca8827a0fe35aa3bdc0050e6e362c0ef8d9103de36540fa870506ee355c2b181fb0056347c051854720d9158e6c885350ac6358239bc1df00921b340fd46af8d5e131c01b854709b21e5439547059b2214d46b081df03ee158e360905c83eb07bc6ca8d910a6a35840ef87050e0e1c2c6c98d5706ee41640fa8d8b001e0a5468f855d065e151c39b43779b2214d46b081df059635fc68f83a1072a0eb46ba8d6b1a62011409981fb0d121b043669003070a363c6c5855d07960f2414485471a960ddc6c441ef8a6a1b2c0f7437784560bbc59a41ef9b2235843b5900b1b1e001e36d86fa800b158c6b59095000e35d41c4838f20aa25c46bf8d951aae07c416b90971b2221ec43e882b105a21c4444821d0a6a35843b58d8f049a1e6c6a58779077a0ddc0028202800f14d46b082611b1e21d400382cd1ff9001e3bd82611b1e09246a586d7212a158c6b5821d1aae303c84b837310f620ac4388207000e07bc6c886a7105d07be1248d4b04c2363c36b821d212a21d46ab909710f620ac4388207000e000c000887d105a23e443c88271086158c6b58c0f06e607bc0f8877b0a6a358416b8d7f1a3e0e4c1ca8d311b2a221c6c5902b12cf150405f488790861aac3418705110e042c05e48878a821cb243ac77b04c2363c1248d4b0dae42542b18d6b043a14d46b081df10ea003c008802b009207cc0228d1f1b1634c426386ab07260e6c6bf8d95110e355c83b9045208e0dcc43e85410a8e20b46c888f90d061c1439a48878256362c35584c70dae23f438a82970e6a10942a08d89078208144378871104e20ac45a888709b20ddc2de87790f3d23f66c58d1f1b2215742a3896690eb1dec13088331b1d21ce41688729067077c0fe86cd1b161b1c6c885351ac2347c2ae8547208120be6af870b11021a0c41988fc8ef714d46b0877b210e355a3bdc29b04c2363c1248d4b0dae42542b18d6b043a14d46b081df213a40f46c9882f03fa1a1c35286c70d9a1b2c14b8d911b16365415c8707098e1dec6bf8683084a23dc6c4882b078221c4102482fa13a0a6c1308d8f0492352c36b90950ac635ac10e85351ac2077c0f980451a3e34c415d82b7073604ac6c88d7f1b2a1c5414b84251b120f043cd82050ef221d44178376a07b427414d82491a9642542b18d6b043a077c38d8295065e0cb46958d8900a60f041018871105620a481e81fd005601240228d1f1b1634c405084c70256002a81ec2611b1e14d481e8d60a13b0a6c29a8d6103be003c0fe909b9a3e1b1c15d8d9092e3077c1c6838f1a6225c46ca50958ac635ac29a8d6103be425481b8249049a35d46c78389071a0e3c6bf8d311b2a011436581fd21330b5c7fe509585ca14d46b081df20aa35d412482611a960bcc1788d931a561c6c0558295059a363c7fe8d60a0ab077c1c4838d071e35fc6988d95059625c602286cb03f9158e29a8d6103be158c698804512e207f436086c71ffa363a80bd0551aad357e385828092e314d46b089711aea09843b98d8e92e342542b18d3103be25c480187831b2a0e8480b4971a12a07c41bd897105ae35fc1d0879b1b291c4638887130c8d25c64b88d570a6a424c84b887b105621c443c8827116a0ee484a85631a62357c80bc4591afd357e6c881f1043a14d46b083a11b2a1dac8058d8f0db609346a590171abe080c10285030b7a173c00080070cfa135c6c550978a6a413c6b050939aae424c6b0509592e2355c14d85631a6204cc29a8d6103be41841bf8d950772303c6ba83a11afe0b5c68f8d9101461c2c142887b105621c48489093a06e0ba41e98d88a12304cc0ef83850f0e1a741bf8045043a14d46b09091049a4172848c3b9192632546a582030096014c0148d2b015a02a482fc1a10c8d303e82f8d5692e3158c69881330a6a35840ef82cb059a35fc6c8897120c20dfc6ca83a10fc635d420383c91b12128c6074971859a36441658d7f03e214d46b08431087610e4144828b051a25c43c1908f9b2a0e84846cd7504c241763b58d8e92e314d46b08d7f1b12128c6c881df200613fc6ca83a10fc635d412484071a960bbc5e344ff83be400c6c48133008a324c64a84ff0422133c32385cd0f4108463518029042225c24b9cd1f1b22132c6c5855d0a8e25ca4b8c6a300521edc0b183e489ff077c8018133008a14d46b08c93192a092420383cd079e102c6a5814b05de172c4b886030d4613fc01445638ac6355c84582cb03e24172845c1df21161a1c34486cb1b2a0eb46bf8427070a007c14b508b83be07f4007801121160e1434b8296a11704e421384391afe0eb46ca8d5f0cba06aa2b1c5351ac2158c843c2a11a3d158e2b183b9210e) (ReplayFast.packedGroup 6 0x40dc1948d9320161d846c785638d76095c2b150378796079481b90410426086c12b86e52092363a828c1e5000a34fc0eb829d05da1c34140887d121e21a40f68039200634c2820c3cb207b079400c8382a06f105c1e581e50d221e0c10d8d9500ba34ac3698d57084e401a369c0051a7e1adc0eb82eb053a029413f887d121e21a43f340098e1a1b4c00450058e1a40126b5c4a3079624160f280051a7e0e041bf8783026636541d78d30894735840f28d4b09460b94178903705e60bbc6958d931b1202ac38d84310531128e6b080051a7e075c251891d10ca241482387e78cfa07b2368c13303ca001469f81d720060e141dc8417084e080c6ab8871210209fa33fc0051a7e19f601a8d1e8947352c6b0867f115a21e443781e5000a34fc0eb83b90cfa0f2410186d10d021b646c4800300a6364c69589050506355c38d832f01560a6420b84271afe128c23b87e70e9924160028d3f0566347a33fcd4b1ac207940028d3f0cfe0dfc1c187831b2a35ac0028d3f082e075c4138d57084e0eac6bf482790f221bc140827f0d02000c103467f90f235840f280051a7e04cc69888270cfe001469f89051ad70ac414e9016920b105c0028d3f03ae0a044824827800a34fc099887910de352c6b081d70d02081c0018827082e20ac482cd57084e3142415c1d7053a09fa413c0051a7e04cc69881e50cff0e043c183af1b2919f60028d3f03ae0ee41e58d4b043e081213bc0a3000a34fc01a8d8903ae219413b828304fe19fc3858417083210748008d911afe35ac10e82d503ca358411b8233043e363c6ba8d4b0dc20f2c10c801906fd09de81e8d4b10f620ac4388905116a219413b80051a7e00d46c48c93192a19f46c882dd05c21c2c3599001043a08841128d751b1e12e43d88d9507320ebc3578d6b1a62362c0bdc6bf081e10541e683cf02f61ede28d86030dbe1bfa3d8cd4b000a34fc43280350d6640041128d8f044235d410e86bd081e10540ac86dd1ad60f9c1cb87b70f6234c482a879f0b9e362a36ec6bd20fd19f60028d3f03ae41046ca86c30dba400433e82050782209a36ec6c3000a34fc6498c95043a087c11082251ac235d46c782d51afe314437d870107221a4434a86df0dba35ac801879f079a18643015041800a34fc35b83ab200235fc10f82d51ac140f643280051a7e00d40f0903d1b1e1b848208d6b208e400410e90511b1641546c8905d1b2a0e941d583af1aea35fc69883cb02660dfc22a840ea0bb1aec83f5055898e001469f8865006a400410e8905116a1c2c2a386af09aa365428186bd0df9414635f86e103c2001469f8c93192a41446ca83a5075e35d469883cb0432400c03087850a361bf2828c6bf20fd411e0028d3f0d4a1adc8425041a07a363c37088b5000a34fc1c58397073235d46988d9504ae1af437f85032082362c822c5cf0f4541060028d3f006a131c35c84d70b7a1e8a81ec1e110ca210c05180051a7e00d43569001043a08dc11d8d611aea401c16a84b91b221d5c6c986e5063a0da410a80f1079602f46b585410a8e362c0028d3f072e0e646988d952013011c815500783c2001469f8d7f18a20e441d58d6b1b2a0f2c7fec7832005002614180090d05303e387872e833706740cd8028966b21c4415887b1669211648f8844966b0a0c500c0a31a3d25c6495891091fb12143a648f98d2e1d32412c825001523de193805d052a1a3c10d48299052002a444c7831b29221e363872e90eb128420846b5898e1ad42df84d890b3077c80345578aae1544323483990722162419c6410abd07ee0ef86c103f520b6363870583be07ea2b1c6e10df5017e02f86028a6b132c27844ff80ba085a20dc0ab0ea10dde1098215002e1a3c14c41fd8dc2363a0fbc193034507d636581ef83be07da002c1df06ee001420b81fd09fe158c0fd801103ea36540f79061059a0b5c6b58d57083635fa0fac1fd03be158c0fd80451a62347c015801109fe0a6c39b8d8b06ee001420b853507360eb46b58d7f06fe0b2c16b90931aae36440fa80a30a8e41ac14145638d8e158a27fc1fd03be07dc363870483fb0ddc002841703be13fc0fe8d7512e235ac1ba8d95074e221a1bac1df20a107f627f8377000a105c0ef83750d9607f4008804520c234c46b583931afe20b46ab841d1b1212cc22e482d83be0ddc00284170d9607f400890611ad601146988d1f0092003c29a8d61052e1c546c882bb11f90dd61308d8f09fe0ddc00281df1b2a0dd46b5882d1afe21d41d68d57106634c21bac2611b1e1aa41248d4b0dae13fc10e8377000a14d40ef837506de0e6c698804503fa1b1c3668d911b16131c4198d57206e1c2c102868310e2247c47b4833a01201141bb8005082e077c14b909d106520b627f8377000a105c416877a910f34c4022813303fa1a241c2482d89fe0ddc0028417080e11723bdc1df140113fe1bb80050a6a35840ef877b1aae20b46b584ff1aea09846c78875213235fa43ac417083236241e4838106fe1e0c0998d95075a34c227fc82d1ad60ddc002841703be13fc6c882d71afe0e7c1d08d311b2a20be099906089ff20b46b5877b1aae0a6c1bb8005082e14d40ef870b09fe35fc68f80a3105e36541d38d3102660dfc849828310f620ac4389090905f20b46b581f120fd20b61bb877b000a355c20d8d7f05ae))) (q (ReplayFast.packedGroup 6 0x355c1528c951926002420a86af0006012c6c5820b1aae00e41e58d4b079236246bf83b9000a34fc0eb827f123a219433f86dd1b1e099c0bd420b8d8a10e421d87150aae1cd2025c0030d5e35fc01c83cb1a960f246c4841506f60ee40028d3f03ae134435c803d0096355c152820b10ca247413fc86f10f20a02105cd7f000a34fc0eb81ed0dba0eac10e8d8f1b2a1aec36f405f800a34fc15281d7200a09fc6c980a5064634aa025c1e500720f2c6a583c90d5e10541dc8009081e362481f8d7f00962dbc2278b768097001469f803d0d72075c18b83151b2634ac36c8053041621bc48e886503da0874091836a80071abc6bf80390796352c1e48d89082a0de41e783cd077200240f280051a7e075c6c886b3057e19f44328869123a243c4378879120e211c1408d1f1aae000c81f804b1b1615742a38b7117120c5c2278d930e0e1caa025d03f000a34fc68f80351afe364415f83b90996011c02f804b02960a3c055840b02460d8202fcd7f000a1bfc69f4003800a34fc0f2841500720f341e483790796352c3578d910cfa219448e886f1a3e00d40eb83b91afe0afc43c8d890502355c43588f111761acc1e78c93192a0a2c34083071a56000c2de87b11b16132c02385c900be00a2001c0051a7e075c01c83b90d5e35fc15f867d10ca247443c83cb1a960f246c4886f0502355c20a82890516079400483791a3e21a44878847000615042a38d8b0996011c27884eb00521afc27d4003800a34fc01a81d7017e030400180f11092082410e836890931b5c6c7882b84ce0da2340c0051a7e075c01c83b90d5e35fc6c882bf0cfa219448e88790796352c1e48d8910de0a046ab841505120a2c0f283cd06f2347c01a886b11e222ec434890f108e241c35983cf12e621240258d8b0aba151c5e080bf089e000c39586810415012e0028d3f03ae011c014804b1056082c35f86d71b1d21260028d3f006a36443598d7f0b7a1ec46c586ff8b9e1bfa33ec0051a7e19f43578d7f000a34fc15f86b3007210541bd81d7192632540f686dd075608746c78d950d7a05ec36fc79f0df61c042e586df0a611ec6263854709b11abe01c83cb1a960f246c48415079e0f3420b800903ca411c2138d5705f610644448d911a3e001469f81d71b12352c17d8d5f110222c4484887f11e2212443e890f117221a443c891d0e1612e46498c95006a028c13b81ed0f6208946ca8d8f075e1abc6988d8b120a132c023851b0d7e03c427685410179222625c80051a7e075c16a8d1f006a40dc13f887f11e22124805890488331054207d0411a3d00e620a80051a7e10646c88039057e0aa480b4039883236440028d3f0072412c6ca86b7082a105c00481d71a3e00d44448d7f084e12e46ab870b0146103c14248898072222220cc4152092064c20c504b83ca1e0c1c150498072210e0f287870705106601c8415001207940028d3f1926325420c85410aae362c68f86b9007a40dc4219041800a34fc15382bd202d210e20b81e5000a34fc0eb80bf108e210c487891d10d221e40f6821d11120e0c6bf8691084e108c6ab8d8904fe0b9417d82151a9540de04f80a30142355c69582c90e2a40b618a8294883300e4004841905aa35fc444c1e5000a34fc1d588890705402e07880b8a00f1aec3964d6ba016347a36ec0051a7e1ab40eb86dc920b001469f81d706d60d9c10e826705ca363c13f86ad10fa25a40f647e783ca1a241c146dd83da401c3f34419807207941c186890d2e1cd201cc415000a34fc01c84191afe109c6ab82a71a3d00e6002813318a2001469f81331a6200e420a837d0032105c00481e503ae411c21384230972355c6c486dd075e36543db8d911abe103e43e890f10d207b410e840e8fcf08946a547b78d861e6a36ec2e505f6352c127821288371c2c051827720ca0a0a20ac009000a34fc20a84b91afe106c6c786dd0dff0eac6ca441b8012105425c81e5000a106c1bf813318a1106e0028d3f0d5a002420a84b91afe12dc6c486ff03ca075c1dc83cb1a961b5c11287e710ca247443788790836082414080531aae02ac695441b800a34fc0eb886f10f2081414082e50612355c3a88d92882b1bfc0f280051a7e075c48283b907920f2c6c48d4b0cfe10546c786ad0dae08940f68865123a21bc104820500a60b9417d83091a56355c20d8d92882b24141e783cd001207946498c9504ce35ac6ca878320c21af4099879f082a197430d87b70ba535ae00481e5000a34fc1d78d3102660e1434486911ad5402e05180b89ad7099c37d482b800a34fc0eb8c93192a13c427785410a36363c112902d000602fc68f46ff80120a6c20c904b1afd10660028d3f057a347a140c2fb08320a0413f86810006082a369c4b7063e0da2251c4c70b7e135a004cd61000a34fc004821f1a9608741e581e5046e363c370821900c2018c00c8c93192a0e0c34487850c06104c31086fe801335840f280051a7e075c25183cb1ad6105c81b82e52016355c14e86d32082086412b90471b1e41243bc87e710ca247443c88f5105600240528d93066a34aa3f3c0051a7e075c3f35049800a34fc14e82e503ca075c80190511a62364c01c833503da34ac43280a5123a21e413f5041800a34fc34886e50dc2364c6c786ad20a11b4e20b805d208234ac3c186d31b29402e6b084a31ad6) (q (ReplayFast.packedGroup 6 0x69a227c145028200a221dc36f076510e628c843391b210ae49188c08837245446d4419891a058480a441591b2248c429440f8db61fca1edc8f310c10f660ac87b507c50f5e0aa901487ab199c33a43d3832e06ea0f6c03d03d90f3e30c865d0ba50f3603a886f123a20ea1bfc6e90dce180a1adc71b0e990c4e3ea87b50fe90ba634b869b026e0e12144c8f310ad0a06364904483ff1aec37d403985361cba01ac6c30e5d0026348879a800b1a5c3cd40038072000c6ba80051a7e00240ff8d5680130f3c0048d89006a35841748417085610a401a8d61000a34fc14e80031aea08cc0eb83a3074a34c46ca867f050207b4432891d10f2413a142c6c30e690a060028d3f192632541404009800635d40028d3f0846002201ac0031aea001469f8035073a00e42118d7e841702bc323420586261c5414940358072103c01c80031aea001469f8035073a115c6bf4035840a362401a80031aea129c59784011715081601c84171b1200d40018d7503ca001469f81d71926325410e82051aae082c6a5903f104e247443283a3074a0e746988d951afe19fc215842903da0a0635c86b31b16364402385572055082e10e80031aea07940028d3f04a6082c10683a3074a0f34698420b800a34fc6c786ad040a355c01a81d70cfe07b4434890f108e0d9c0788d6a840b00e40018d75000a34fc0ffc427001107f6372871b209a086a05fc6970e5d00e60018d75000a02fc69f4035800635d40028d3f03ae0a6c1e782c705aa355c6c88d1f0d661c2c01a80a30072363c11d81ed10ca247443c8285082e02fe1d183a51a6208146ca403986b60f3c1638d571a3e028c0028d3f006a0b546c8870b0d6600e414d80031aea075c6498c9503fa108c25a81ff1a9608840f6886510d224744878879108e0a0c17282890416362c2a380be8417259c14041ff83ca0f4c3708253063208520fec3cf058e355c0018d7503ca362410581ff1a960c040fe435b879e0b1c6ab8039000635d40f285ed0c021e140c28133070a400c21183db0416352a144c15507aa127a140c6bf0996146c27484ed0c36011c0c2420583ca20ba0fec31f1a55012e3868305014a0a0a01cc3cf009600e46ab8a010501012e0258d4b0512017418d81fd000635d40028d3f040a002218fc31b0dc2094c27f41fd800635d40f280051a7e087411d81fd042d081601c8d571a3e028c0028d3f006a0b546c8870b0d66012c6a582890636017414d80031aea07940eb81ed10ca247443c8285082e0c7c6c483031b261b9410d84ff07b20d6c1028c95003e04dc0dd80e4863f0b546c8804b1a960a2418d805d03ca0f4c109821b04a61b946c787571b250a260258d4b0072355c0f28d2b05120b9418083051b12364c1e986e50436006418f8d7f08460dfa18fc0031aea00141ce8d3e851300e46ab80a5000635d40028d3f00120a060258d4b0072355c14d80031aea001469f81d705aa07fc6c88d1f06320f4c25a86b30e1600d4141887d121e21a40f683f907da2ed2025c0391aae0a6c0018d75000a34fc110820b009634ac05282fd00a60e8c1d2839d1a6236546bf87830da1082e0028d3f1b120bec00481ff8536001469f81d705aa364420d8d1e8097000c6ba80051a7e012c01c8d5703ca082c1e7842303fe06d4144900d026608161d2906283ff000c6ba80051a7e088414d831f04160a0401c8d57040a364c1e782d51b221acc0eb8d1f006a07b4434890f108e028c211849f07aa0f5c80580031aea001469f81ff19263254075857106d2180c13883a3074a34c46ca87830d7a172c3cf43cf800635d400280091a7d08160018d75000a34fc110829b03ae1c3417f86d9166a0812140c31f04160ee414080031aea012c01c8d5707de0a221e6cffd1b290dee099837983ca0dfa144cd7509620c7c0028d3f044207fc6498c951502299c17f835b04e2364c4ec86db0e9a1d3c3f887ef0ade15c4323828914ae06dc3018379153e205c55143798c3a216c55042898392196454f4281886606d424f420b800635d40028d3f096a0022025c0031aea001469f804b1b220b54004404b800a00e439082e11a7e1a5c0018d7503ca11641c281330095017e32a85d480970e8c6984039800635d40028d3f058e00261ce8d7e80073254004841500720f341e483cb06f236246a586af0006102480a804b00be0d3c1ae820b05f60c1c6ab8d2b08720a2c072800d04fd082e004800300be0d741a7804b0832325401c83c9082a0f3480a840909421abc6bf83cb1a9636241bc83b9082e082c6ab843905920a2c6c887e108a622ac13f891d001a22b40728475036234aa13fc14b04ef19740d4420b9b12001469f81d704fe247413b8d1e80bf106464a8039079210541e680090006405420484a10d5e35fc1e58d4b1b120ee420b81e5207e082c6ab828100be21ec48f88af08ea11dc0d887e91a560c8c6c9428194ea2b6c0e28b730cb219e2105c1e500720f2c6a583c91b1240fc20c8c95082a0f340049015079e10ec3fa8281036234ac18a817b16f21c6c105428195b62b9418b820b8fd2364a0bdc0ab2059012e357804a80071abc001804b800a3142001c6af1afe00e41e58d4b079236241dc8009000a34fc0eb800300960a6c1648d571a3e0bec13f891d04ed012e00186af1afe10540028d3f192632540258d8b0416) (ReplayFast.packedGroup 6 0x1e54562503780da073c62e8677191140c664187ff190940b63c9879117f940ae3c98791157540a63c98791100a321a80ec889096617bc0dd48c389a6230a80dc6450349406654d844d158e2a4c232836f202f3ed42598fb089c3191431881a4879f13840a483ce812b003c04a50158c122b6a809c0ab005123be05588eea02315b42d748878e2a221a42fc85f0acd40362678646a01720045d745058a0a1f1a802c4890e921fe26bac81d1ae9400e1a9820d04d93ff638786a29b2b12243fa4d938faa11026c8c3350e9d362e24285c90fe936264088ba89aeb205c5d6486d916221b26b5c61f1abd35863d383f10f8d357e32c8888953f170454f854c92531f3445e48a9883e22a44944d578a7a15826aac7810f35352e3ea87fa8ae713e42b94d4182ae060269fc32f194934c62f68601030134ae27586ce9a3f13cc2b240e189de1b142af40df81be038401448b380ba22ca540c65f15013256045817e88ef055423b80d5089d324e04581868a6b1b3429a4c518c02061a5e0c5fd0af12ed624d81ba8873134c32784390b852e360a783ef02e12e2e32c861711112e2632c81a896f318040dd47098e122472491c651027a248a5b8c6410ac12dbe3da849b0ff52cd624a8b338faa1fd242fc6dd10bd145e2f290390a2d2cc601f8094886710cc2e04825904a219238cc7190ade14fa597c04309d52b9632c903490b7197c42d4adb89a6170c2a48a9f9196237244fc64f09a6227c2e14a81831a0692215c5130856152253ac15b005113b636484ec8f47196433c479d8f461a243ce4a57831a24ae32e81a492471e542e2491f8e321d3a48ec00b11d524563da87f4921b1afc276490b809240a22b2c5390ac923ee02384ec91ef08341ef48f58a9e191a479c73b0ac923c62bf87230a92159443f88c687a705841e945e18c2617820c4c1e3031122ae1d688aa83db1ae40f6437783c60dda477c1e311ed08160f1820483fb078c0fe48ed84523502474c2311aa9080e0ec82029167078480c420783b2081a141c1db05050a1e0ed828689ab131c26a44d7898e135a26cc4c709b1171e2d985c68b8b16cc2e245c18b6617020d9c66503651fae33187ea8acf19842b345658cc21592454c8b311512256459889491cb23cc474484f91e6213a414c91f105122de48f88b690cf247c43348cb9216232a448c91511211df6491877c825b248c096488f9246223a45ec92b11c9228649588a0916322c445e484d91e2213241fc8f1107d1a0e48e8682904b2474412477d921a1df2341c8f50d0523ae47d86828c5323b431448e991de18a2472c8eb0c51179647285e491cf23a42f2484f91ce1792096c84f0259280636b820983b20822218c43105261a5c1488973803e0e1226dc6190cb6136a4b8c18d12cf05540dd440f8cd6103a1e7c5b5079d1ad601d86b48097076c025417b83c605ea27fc1e109fd035633680d48a4f19b4293483583c620d2487c1e520c124260f19030920f19ac80e475383ca1d4a3a8c1e30ea113a626584e889df132c277442d83c610b20fcc1df03f108660f082188437078410d429183c60a4233cc6670cf119ce3338672842f078410b421583c20852109c1e10425175e2da85d68ba716d42e9453f899e14fa275c4cb09d513b626584ec8aeb19a42ba467b8cce19ea280c4cd0a010a660f182988527078c149429783c60a5a14ac1e3052915de33485768ae719a42b945798cd215e23fdc66b0ff51fce33587f28fef19ac3fb438583ca0e121c3c1e5070d0e0e0f28382870307941c0490583ca400a0dfc66d037d06e633681b8837719b40dd47f58cd61fd23fcc66b0ff10c7e0f0831e91c7078c82b48df8c3a406a46dcb8b10222e3246cc6590cef199c30e867691a704e40d248cd8cda4042464c65f0349230e29c8548917700640a541bd8cda06f2457c66b115d22e634886fa915f058424d9010881f1ecc20748ad8c02060a455c3a7075e3baa23bc66d08ed228e4408926885710ac46446fd8d821bf244fc4330a25156632b85970ab1226e28f809a912f245446145c38b66170a444c6670ced220e27985169063134c289400b801623c441843138cd60c4a42ad03910a9220647988de90ff24ac466487d80d601bc53b44db8b6a136a308c6f30c2201bc27985830a2d0f5e24a866b07ad21ee336901490f322cc44143c784020f1a1f0c53b0c8d0f7e1ef860107c1123e31886330881106633684188627123c189486f8ada03aa434c0c30241218604690248fe3199c3f8485ba04e069242bc08500fa00a2429c5b520e1212620f8899105f248c45148279256225a3f8c61f0ced114e32e84528fc31d0c38347b192e2225a395c92b11c61792383c7af0f661a8a37fcb3110222cca373c66b0ba2122c30087f48dbf16d483746dd9216234a368c7a707e2404a357c66d092a4052340c18d093d19f606f8028890719b433e43d38cda120c24f83d3032a00a233fc5f90c0219f623e901480bf16d402f4675922a226a2eac66b09161fd432281ba8ba319ac24590108b931f4c3e886a28ae30c147ca451b8cd61f5424a87fa89b7136c2e845198cbe166429d855a89f71aec397409d8b6a174204dc09b001a0272278c6bb0df913463a187470d45127e336848302c206ea246c18d035103560af80d488ef065c06881b888eb22cc44f4453828e)))) (q (q (ReplayFast.packedGroup 6 0xfa424684490dce22243e487d309920a5c37b89270c9a19446108bf91742239c55b89ad179d249e3c887e5124e249444088910b8a0ecc40988e798420dbc5fc46f78dce19042e885ef11121e44245818d037a1804573840706f61c842b0881311ce26ac1b78fb51c0e3ba437b846105822dca4d5cc150e522e0a473cb7b0e522fba2eec4750f3a10342f290710272101c1f489ab0bba2f8c5498bfb0f9a18343288795089a248c470841b112a24941db87e511861b9c318848d08b6239c5be48c395262be40e281c11802284c32c86790b4a1c8c5f845dd935641c4206813907d217746118a9b0ca21e5430685c511ba23844658895160e2c0c0e281c11226286c32c86790cee16942cf857b1822305c60e872311852c1e09c89ab20e217746118651081a2a6c30687950b8a106c49288e1112a11d43ce85e507d2122c0c685d1037a18040ad814b008a2b9c5c28451076e239c2468ae98c621fd2473c4b90dce1f243e987e5052e0aa415a8f548bbb0dbc4d587cd0f3a101c838837b081a04e41f488e7213a11345748ab9163a062c23181c5083e31f445288a70cea0f142ee8659163a199433c90970b4a167c8468c6718e614e44724ae9889a0fa4328879520823ec444984b311023ed42e284630c1a2972473c475081a41c4245818d0ba206f4300815b029601144738ae786b2116c16c82e3035220d4318832f0ff5239e4d58139081a0fa45738a7b11ce2e8a573c9ab089a103423a85d102b6052c0228047007e0054009848b0f3a1794203907106f604e41f48ab7052226b45e88a8511cf18343ca88e695b7411c8204ab786a61bdc6ff8f7b05663b6a37bc18d091606f406c80e306a6174430085ef0342222437387f90c821d1c19a85c904de1aec37b8561145216bc7dc87dd1f6d26ae23a840d0bca101c838837b185a301c562836f135632240e28b29091606340de86e70c621f4c246845b175a0a5c4d68bdb01b2073c52549ad88c209e47ac49ab881a2b14641860d08ea04e432c88890cf219dc2f685ef18ba17543d2d0610af616942cf8c6d18ee198e27984f488eb41c409c840d080e0fa433187a5185a323c6418c07158a0dbc23285b30c1a1eac0a783c5113a0a240b889ad206e292c4d58679206a167c62e847518ed26b63318407081a41c43d28c8f0cb226ae4058c888f4b0dec09c83e920321e948184913a082309a3d2c795207d198e4088913081a1964444861d0c0a101c838813920521e741bd83e90f4a198c4028c871592302c630814f06de33fc21046638f4a2f946188a9d182630940a7866308411e963d387a5181524b62f788889227101c838840d02720fa4283892d0ffa204c4898c04925b20744028c8c8a0f141c61888071851012e0258507160a2a7448dc1c51851141e3fe88131855012e02585070ffa204c6024507952a141c601404b8992244c48d804b18fd246e4038ac9038a2cb2025c7930b661e9c5608c8d164a053c232804a922713243fe881319022b0c3c888e7a082411c49148bb9eaa1ef47a847978f2e239c45d8f4b057a3752473c29d05660ac46ed48bb854a0a9c6f647978f2e3b246dc82ab1d651e5e3cb8db7056e3ae2428c29d056a0ac47b547eb854a0aa47c9479785420a7c6df4165853a0acc6f3412f825e05923c6c00d11751df602286d58d9641f2356c6ad0daa11cc2348af08dab2b9c2358bb28d5b183c232847115d1183e236846108de2c1a2f2c00f003e052a2ecca9b0a1307145814507838a141a282c79317f113263078ab6884316cc28288d711c2408c3958839122605c428487c68097062c3e786630da20dbc44c889d104e19d43be888f105e0f6c4278911125a10ec1da8421036613243e387eb0096075c35686d52085141e57b880715f913de279889e89eb193c29c889f0ed22b6a034c5b30cc611d458b8c1d135a26ac0c5836f0f9e0f1444c889d0cea4284417812d05120f6c427892d0f2e1e342108b8d036613d427b87eb0e1a0294034891c88eb198c2bd84f311ce179441c84750dba2e341e2806d06de286c2d2873b0aca305a282c5b30bb2171c283817110a220e4395891b0a09141e283850f213d42862d98899113a408c14485d90b8e05c4283884ea13f1cac48887c6a13b05440a78a5c956f182c30a8ab6a137193c2e2451d8a561474301443b889610ea84cc6cb0f3d425e55c904f148142560e08b10a1272b840e28a7aa1172a4457b81c1142142168459084a123323c2388b288b87134c2e1508f83822ca2846c6510ca6319a57acab918fa071458e4a8f951e071457a508ba11629740e48abea117073c843c1c1164542164ee89e9038a2912840c785120941c6838840d08ae064c20384c106b20d4c0d481930c62123c221890502661a5c0a5907f801e0a52838c40d08fa11fc831865920e220443ff8ac7165607146455071a0e2415a83bcb29038a3222838c80515922cb40e28c8ca0df11443c8860b0ca21714470841b112a24941db82b50fc941b630689230e5241ae20d89250fc9418e0c98457035141865628b2920bb07045255057991241565629051838a2ca2827c1c11639413632f81a8a0930d64171428d851a1a8a80cc79d15721e5480c50479102224a822c805159140fe306892311c2225481f90410ffe30ba820c44d087540fe3ff8c08a033406456250399572) (q (ReplayFast.packedGroup 6 0x2de41e143c59022293a1e1c48b0fe90a2633084f30a2d04fe2d2867880d3101c206812d051201a41e183c50c161e9c23a865908760fa43c9836f0b8e04f40a7879d196e04fc210888d1126209c44086d11246118c33b8b0e8b8f1e4c1e2860b08ea19643ce88890bda193432785dd09a6170446b841b104e228449285c714be177e0a88ba08b8f0dbc21d844d0f9a1ff42ef87e508b61ca45298a7f0316118c2e3464d8cb219e430585b308ea193440887a714be2ab4332815108c6165c3688ab5113a13cc427464d8cee204455445dd86de1e4c32c843b0c9e19dc55485dd089a1ca42ef845b14ed17761b78aa914b211343e6818b08c622a43f243c588ea196421d83c5102213de5828a9d038228721e2c659087640d433c857b0b4a167c30588111832304c54e8c1f0dda04f427b43c3851201a409686590876101c1e183c5102230921e2c65908ea10ec0d686590cce12cc22d8679111216942cf85e7078a0e041bc86970f0e007c0c7853f0c8d0f16399836f10222c7c5d28c6908c61c9c7d943c380d20a2409684750cb210ec20383c515fe0dbc44485ed0bba2c843ce8b1f0f2211342ef84b30785177e0d38fb1031e0de22eec12d08ea0f1403487fd163d0f1632c840d0cee0f1455281c114550f1632c812d087610341e28a17152d0f1632c88890c0a0a240a880690f4e10341f4836f08c60f1441389110bba0704376902b1ac11776144806908c605443d383e906de0f1441389110cb2222430286ed1ac21e4452145c7889212cc20f87c90fe901a60968475081a01a484b806907d21034096865908ea0a2421d8c230b8e321420388890bda19dc62c86790af62c74231836f213a0d7c2d2859f18ce31cc27985dd0966116c3fa8c830e661f4439183811f65177621d8c230316069c260864509121fcc5e88739019a0ec22e3cb1d08c6062c1b7909d0f9e1eac1e28899105e107c22481ac80d31034203812d00d20a221d8c85f036501a623a865908760fa4053813d0c1a19e433b80690f2a1e9462e40698cb222242f686770cf20fa421d847500d20ec41e1d01b0fe90ec625981ac80d3029c306813d213a40fc8308c5d191e42442cf87ab00d104fe74983b306f211240c781a6814f16cc84e8949128a2a6c52e8ac506de062c23186650ca21e543e6844d083e229445388a1112219d41ed88e5124241041d883c3078a06cc3f2813f02761ea43d680a700a61acc3844289825a196421d840d080e0a245f18a9317f604f42e384b317f61e746038795089a3a6a2e3c40705122fec2068a930c1a04b423a8af90cb210ec5f185c708ce2edc1a984c1180e230c22486510f2a1f3483589228b8f101c1448bfb081a2a4c09e812d0f3a301c3ca8e9c8513101c0968475051219640d68659111217b42598bfd0ffa2ffc28286450fe9141632c81a488eb19640c6901d034d0a260968659051210ee0c98457034d0ed632784d3153d0a263c9860b0cb204b4206840707d21e74144866510222a5409e814d0382285481a8bed08421bb42ef86790af6169444f8bf285131e4c1f48afb15e229543e6844d027a3a6c25c845b15ba3a22096c6630c9a1774203812d05122bec4098af68513101c20690710bba1934096828909921e7409c83e9076a300c5f08a910a0a19443e6844d1246238420d908b112a24941af83b70fca079c390843b16f6116c171443ba0de0b046fd43b59026071454a4289951e2fe2096c40d0bba132432684750f3a101c838837b02720fa45c380cb025a204c0e28aba825b31fc61088e70f22113457440cb881a0fa410e881100a316cc0a886650f4e2f3c4de8ac1138230a43c9836f0316118c3688fb511322274244888f204604b414483db109e2f5c21d83b50b8e2e340d980cb03da00cc0288824979f192c0a887930b8a235c41381c5153a2e8623186d0970f13245c38ba09767073c4f54ba1963e204c58d4b87960e2dce40e8b24960f19443c785c510262384580889520812b768378adc95d3118c80b4a178382285a331c5dd1022198a573c44d06de3ec425c8f808cc7103432c88890c0a19dc32685dd0f3a1e34203907106f604e41f4866316622b9c5748a9d152a40ac4ef836f08c63ed46b784b702223e02574cae903822852574cae90382290a574c7a7029a19943c98421038228c2573cafb160a2c3c52f89eb163e0dbc03687931add198e20686591112181433c857b0cee19342ee840720e204e41f4835f0b4a167c583866315ce2c4c5878b1f15d22c62331cabb15522ab43318ab4960f2ff45f68bf317ee2ba637684f695cf053433281390f4e2b9c6098c250f261082573c7a7029a04e40c5836f08c60f1444e828907b605c40d9806710d12ade077859f01c926ae1488297065e1f4c3fd464d881a41c423a848b031a06f42e8860102b6052c0228ae70bde17743ce85e5080e0dec09c83e90c9a1b9c31887d3091a222414b8449097213244d58ae9156e1e4c3258c0318520dbc7038ee905663e02574cba50c962ea24d5c9ab16fe2e945c3836f0f26171482383b2935726ac55bc81d18fd26ae3c985c511c222541db816512d337ec1538f54924f0dbc4d6464d88ea122c2e8860115d2193237bc969108d1936206907108ea122c0c681bd0ba218040ad814b008a2b9c023803f002a004c2f785dd0f3a1794203837b0272) (ReplayFast.packedGroup 6 0x13c10340ef85ca0c341848caf01de334254fc2e505f20bcc65880ef19a52a5e3728216951f208440a8c8c9507014c185820694ff118c5df46d98b9e0ed2103c6d9040d1ab6335866d0d5929b6055875093a327445698a51039e278a4e8ca6d038a07244e84a6d94da07044fc4a798dca13fa077c6690cda02ac02e80ee873f0e7c1d18f0294ef02ac1938294806f00dc26a8a75a0d202ea0bdc715059205ea52cc70f0dca15b46c84a55865e0a52420c8b11081175624385d494a7187c0c143dd8c021fcc3fa86e506660f7410d4a498d3219f46ca874a836f06dc2614a2b87460e347624a17942e0e8c1c68ee4942f3bcc1cb8fac93831c3c39643b58a521afc02184ee826318241da40a9826202a401449bd828e24aa4d9cded1d920b047c949ab85c60a4a4a4c7150d8e0b343984945862e0a52492c1470ba5244e76e81b11c5d217e42f82370456090c69a485f90be08f41128d4490bf217c69c49119c0624146d748f38dfe1bbc6944099807e0262473c01f070523962ba874e914323944508ddb055236fa450c2af1141239670c8eff054e3daa461c8c305560af475f48c39bc60a946e348b39e7a3ab41528f1c915308941158ec8912322445f148a78f863822452c329042922861608eb8913f012c209489986de0fbc54d489585763dba449c3291101224640e8be0876f238444a83b6911f372c78b82bb1dad223618b88818e360a4a044c089010200a242fc2311d45213e12d905a80a3014457c4827984e0dbc6004825904a209c15482a71c09209e77282af1b7520967ad8eb50582375a3f0c7e1104a3ba41d38e68904b0e941d18e928fc33ebc74583af1db11f5e3eb8dbb053a37a23ebc2a705423b123e7cdd71e8e0acc75a47c98d8e07ba3d6c6e511651ea63fb87f90f6617223c2c68d0d3e1e6a359c68b0d3a1e6a33ec6930d321d3a325c6870e9d181e32e809c8877197421d4509832606a20afc3810f0e1e143fa41498196295c466818d037a05240af867c89931e6c36485d28787122c26041ad8cba05240d643b38cba12321b6cd4f02d239e20fbd02704ed069e06581bf037a057c81740d78e0e1fe2069c0d301ae00a203fc08700fe00a20d1c1a30c6606b20cac5a30251056e2e481358fea1f843fb412d8d120e02068c5ef0bfe14ca034c80710262cb2025c04b103a01a2053c81314bd01a60538407081a04b46418bfb157226cc4da804b00d206340d38c2306de073c52080d5026a122c06581bd06f203640688bd1005211840438e8f02d235a209ac801190901a6053840d00d22bd2065c19502b606ea053c12d104a012c3258607025a103420380cb0f2a1e74053813d1246238420d8895124a04d4284818d039e286c1af8e89034606341f484490966116c1db81bb037a2e1414e88010c02034474089ab185d04d61f4844d0f9a410474d83b70fca12e422d8e89056a2df2053c79507d22a4c0538135091620045634135831a2a6c549836f037606f4440815b08c20de45428ae710be036453d834913b9032e025812d081a101c5628c07027a41440c68c2d06de213c25981bb037a056c1bc8e8f039e118452580d917b501461b78b02809701a4096840d080e0fa40258c01157e31f44128c890c1a04f43ca8923208e244a025c069025a012c0288c7f031a1ff464083c303490146034840700962fe40968b1b104a30842e38c7e809704d43598069025a1034203821d00a207dc02584571851012e096879d0f261acc09e81f708920874203840d00d204d402884c907d2248c470889507660db422b8b0117c2032c02541f78d6604b410e8407081a01a409a8051102207dc61440518f3a04f43c984c907d2105c02587a91d3611345928c0300a2419c1bc47a9882e1e4c1f484b909663a2474e87a908c62c1c59247a99806116c3e687a8826b1acc09e879300d204b420383e9026a1e7460181a717c211343e68e9b0972116c74487a9a0de2dea0d3c18d0f9d04d609a86b3027a1e4c034812d080e1e743d4835904b212dc25c8e731d36069c1c881990f5a3a4c0de83830d2e1f5c0bd84428f531e4c1f48e890f52115c614850708b61b9c5c187c920dd1ea60d3847d0981069e0c681a70c621b9c28341358d6604f43c98069025a101c20b836f0f3a3a4c1c08379026a1a4434b8019003e06540dd84b3096e121c74d8e8904360a642268e771d020b9c5eb46b38f26103403484071522209c54c87a90d66276c4478a5b111a224446680d902b62a0c1bc84610f3a3ed2447ca9915222b042e3c18b089a1f342e346b3881a01a43c988271532101c548888f1122296c2318849018a040454183530d6612243ce8f9a9123063444681bc911f1e742038793104e10340348a911532030c4248a5b025a2234466815b06f21ea4440846115060d4c42f8f81069229e2446c48b0d6522064668fb502b60de2424c4631091217e22d884f831a068a424c1510bbe062c44e83db0365209e096882583261f3e22b81a28f5b056c24147ab85660b0474347a995220dbc54c47a5952a0dbc54e4709907e240a33fc7d50cfe1fd2368c56d0b591ace4028ac28ceb201452446638c821fda326c15f14e917762c4853909e623ca2eac0d9037904fe32b813e8b8f0dbc23188490bbd145e2cf867888eb0f0c44485ed0bde17521e2c80507890f0e31986310916))) (q (q (ReplayFast.packedGroup 6 0x405e3938349016e37da7fbc1c1140d3fbe30a814d02e1398605882989857238c3234be19fde06c473046278e2a0a5a2a6c1df03c60b622a5c45b0e6511c62a586270a9911ae238846b08c63012238cc2b08e22f82699cd331add342623f8d091111243632281a88a47148c48646cd8d9a21627dcc65920c53ede35d8f5903fd29ce4ff81c114e53e762b486468e271b14389872c9f370d642624f598d1e1cb27a7c04502953c762f685ef07c53a763c087da800b1a1c0024e8f8cb2116c2844e8b80aa024a6ccce9f02d2366273bc485122934ce0b5816f1a65397e1ef83e502ba0e1272ec3451f45380e1c58e909bff1ed43fc4daf8bd2191a6cac78319fd364e36186c50bad364634486970e5935be74b81691af124a633289289ad31c5414946298d8e41f220dc41b0c513316145844284ef064c13b4bd98d961c125ddcbd908d611cc5dd4bd99856119c5ec48538cba214c6624d638cba191a36fc1c1148d132626486de9ac302ac19b4d4f88fe13026a6c47f120d351622d81a297db2fb40368a149a7304f43c9909a9a6b07244ef4d2988fe12fa640cc811ee9344623f8b328187030c2bc4d098bda2cca683c65d196d33fe365879a8aef15dc2bc84f90b6133de33587d5118a110a678c34f0979334e0a381a299a304e40d14cc5a0f6175a43dc61b10f532de0c98459035127de37686ef13ed0d2e006800f01c90d1e1a583470dfd32ce76987eb1ea532c63c88793188532be5858aa30382288a651c191035132067b187c11eed30c614b868720f9308626685b70c052bfe0ff86bb15fd307e18e83190ff513b6492861b09da21ea60ecc1d056a0a747bb4c1d9f4e0aa47aa43b7876e426a60acdfb0b7e36a251dca3b05760a847b84a3b9f3e0abc7a748ad8bce17d40c148958bda22b22bfcdb11b4a0ad46d444338542225203dc58d0b1615fc51d40798866144a000c079000201ea494c18b1251304e0ab8083030121ee0a386de8923124443d492d837a06fc319892c98171ed43d7838297ff297c0e389de8ce7167c33985eb0bde15d432181b88b87193c2e1489987e22262056c62f015910e63048438873f0e9c1cf467f892a19fa3f5c29d0fd52ff632c851694ab1b2452a420585aa08125dac6db03fd229637288a487bb01841ee49458e362512427c041109d248e0b08bb483db183449141d783ae07b20fec32903f929fe0f290528907055424147198c2e29fa056c0ad0e3123c629c865311e12fe60cc81b8977f132c34e868b0cba2efa5fbcbf71036204c4cc4bf7933a20844e545d5831a17525f3cbe717ee0e841d58ef297ef3f0c7f683a51dfd2fbe22b84c49773116c5dc496f92d625bc39389a897cf3f5c78b839d1fd92926349868b0df526de3c98791136d28a667d8cc9073234424d2c19f11411a8e34c868b0e5e268a350c68b0d321a7435086931ad61a8a4b5c7230e4a25aa4d1c65f1491259622b819308fe364a499c69d0d161e82492c65d124923b634e868b0f36196447689330cee2fba499c965126523b64b288ed126724e40e08d6b129d23b632c88ed0cee24ca476c65911da132c2678561134d24ce32c8965134623b426584cf0f22158401181af003a039c2d58a29134a24cc0638e5c934723b42ac89a3135220445fb49a38d161a4c5f386f9099619545f789cb134626dc37684d30f263fda2acc4cb099e15625fbc4cb099e15644d34bef899619544768723102226844da84d30f2a3fe25f3c61d0b3619ea4b2c8ed12c9195630b865501392f8e265869d0d16185c32a8bbe92cb132c349868b171604fc57286f912ca272c4db89a913461bb42698ff50ede1c9c7ce835d12dd25964b28bcf9022269a4b2c72312ca2f3c40889a0979f134c40889b492cb132c7fa877310223e7c4d0835f0de225925e6c65711112efe3cd809c92831f6c32348ed8d161a64397872d0996133c349845b0cbe06a42ad8645170e169446f859711da22242f6894091db2efc3f888ec977f070449c8811126d2e1e34c868b0d3a1a8434986a29493132c267856092871f8474c838b1ce524be12d81f891db1a4c34c874b004606bc00e80e70d161be44a8892f11da250c39d80c71cbd250652487f291db252c376894090bf217c5c388ed1d5a08d46a640d181a240925dcc35d09892e860f388a1057e230a21ac4350c8d27363da8ba0924b186c492480f9772208440789cc97732664403899e976f37ac70682a31bb12e1e42f8d631da2088c79346a3970e205c3518b851395174e32e85d2974305643014b8f88460e125c6d07d06b21c125c3c6a313762e1640e8811138529fe32a85d294ab173c27748e981561c6c52a46ad8a52156a307c66b0cda1ab453f88e90c1e119c5f34ae995d2202c4028bd495fb1b8412386c103f2003410b48e98cd619b453f860f0d5a2bf20ecc1d911d12bee66285f78bee17e42fd85e915f6328a5bccced0576340a102c42504092c86370821496371b04131804103f12c1e03a883f10d52bfe347873095f70b046834af58a8e2e3a578c73b17992bbe372821495d32f7440e8bd895cf01741094a7f8cd619b43568aef14fe2ee256ec059042d2a7e02c82128def1b8410b42f785ee20043fe8b6285ef2da44038b6485eb03cc026807281df0bd437b82f701dd1bde54f8cf085eb32cc68482f519ed0c3637b80b8840f) (ReplayFast.packedGroup 6 0x3fa618990e311021fca3f5cfe910a21fac7a54fe99d923bfc1518eb89eb31f0c3df8fe8847308e41168ea89cc33cec1108efa915739844558f58a20f0eac76c4fa9872a43aa76dcfa9071e0e9476d4fa99dd60e647d4510584ba41d2881cbd517af20445eb4cc58052066c6624753890a1ed41ec87530fe9437e33584850f6a180c31e87f4a17b00bc354850f0b7e135c85e86f484cb05dc13248c5832610bc4624b6b84b22daa745c2d1109d099601f826502323a2a5fcc15517f1432632c848c9f6311f425f4a438bda2222520ca411022290a054d0df015206ea749c1611199020e0ab808320493a363ea845c9cd30a5423d829698931afc2774bc38c3e19ea398c29b0e61147628e8700951f4324547881d100a31225b5c2d103dd2d8e5fb8b53932a270c40a89ba875b0eb440b8bd5102a2f0a1d6cbdb17ae20845e34097802e003c04b43a982ee068a1c8c3ad07522d4c1d583911d250eb65b183ad1e060e6c76d43ad87260eb47744b639cd239b41ca8e7296a70ea474683991d350ea61d783a9072e3ec2591cb23164a1ff45934ac395862b043fe8abe8ceb19d44038813149d230e00b800f0125228645088c305860ab46db452b8a561c0256ad10314de2d4c4fd81cd169a070456a90f516c611d45b587ff16d12d7622d848c96a743d45b1910314de2b945a98613220a2d645fe8b8b16ba2d7c279813d03ed441687a813f16c5440e6b59101a1ea2d8a0d9d0230365036e2cf80da8877051c21d50ff8966104287ec3c906f143ee00c801f01d14326864880d1046322a547c809151d43268648c44969743d45a5881f16c543e64088c02a1c311ec87050f7828a351287ac81d102e2da2879cb2b10022ca2420c98712f226ec4e185c712ad135622a84c480031aac2878001108213520d6c0230042005c0d6418382aa1742054c1870306015401f80a8a1e301040fd48d381560a420d9c8d30b8505460c5815108c606ca877c6ab03b2135445b8870a1a34344171903105b14346022882d0e0a0b7c34380ab06560a62158c2b121a135861498d61052d43b638e8296a1d743ac7748fb1073a3eba875d0eb1e060e2c7e350eb87120e4477b50bf82fe061c0a285f50bf6055c85f50e98cda063480650e7828a068a80ccec71de208ac7534e6b9cd60e6c77b49b3831a06f2158d0e713660ac480c49b3a1ce37dc15e89b2a1cf0afc16082b51bd9434687390d11b720b0c4d950d185724342873ced31b8e0adc77f50e589420ff480750e38e3a0a4a870c34f08aa12ea339c5b50b721e821e3c7a707ea0f1a2ffc3130f6a0a6438e87f281b7036c339862f0c6615d42ff81b8a1bf05540df48298faa1fca05ac4c710e221dc45b8829107e135405a8074a1bb0044007842705960a5c34b83848d4f00b4353854721b7143c26a50d9859a18a2730ce951d320eac7354b7790222dda38fc71f0529227e0b183e2861f03141874713913e1042056c643015915462a887128b8718242e14c138c42304a27ac71f1cc11086309842083ef160427a41ad835a07da6c5c7b51b15429e853855a97832f043fc420d841a397a86bc79518452f2e06380c517954356372835aa1a71b943a750d1857636fa867c027002a052a860c6c110b1173e2e790c08847108c1f250cd8b7616e41c150cb902e312a864cc4d1002312a863c8171495431640588171591430e40b880b191d04962cc8124a18300d42b04a8b88060fc454543e78bde0f9a806c5b7201931d63c98c74a17f409c323455d8ac2157429d85ae87c319a41f050bd916e24022b9c53b0b2a15ca187c467061d3d0e3da84850ff10c3e19f8279061d3c2e3778b409b1f363c78582231e8542ee1aa90b981a6048285bc643034931462f68c5094cf100c2008a66a16b2314057829494ab011c52a50b3808a416a114c229040d42c60f281e3087942be0228bd8a15b1afc37d50ab89e615f428a43c782a211b41e3409d8d8a1b0c04e485582e2215444143b18b0213cc06683b0a15322f435d90a4a14f1b1439750a58d1e1cba850c1932141428e38a842ca143115c826509f8c8606a21d8c4670e7e0ec284ec7370ac1426e3908bb7055e0aec7a44287860a0a1a070c0e10ab50f562d283d4a12f14ec2cc855e8a6f134c29b8d1f8afa347a848c20d0f6a12641f2508b811a06526a0c78d166113964de861b028e24940c8818f09ca00a442b8d40a0f735ac20845a78b4e0f52838c4e30ca941be0c9904c8bb7099c38044ed8ad6180a021c92509da051c021817e8a6f176c305864f0b81030e07681510316118c49481b30a6e030a274c6c509d121ce3c8879318fd211e439884690631624418453f8e3e14fa289c8970a2541a632c8cb680bf185c02f5067908a20f2462c8c5031122f635d86f8879b076402783cc8dbb1d4473081910c8d176e36e88dc8acb14e443f88bd0bb61592831d03b0349002634280089eb33f1c1d48ef686ff0dfc10c4c218d0a3d623dcc6930d3a1ee461049418d3a1a6426789408d2b1a3434a86faa0c30b24399505380963e6a29ac0490a6941462758047034509d627584e920f6010c35f8274a08f3f2c5978d76a0871a1c34786faa0830114382503f8a5e1c02818c32b106940be0228628a0531aec13a501d8d0e1a243ed501b82660e1280cc2b31c3113f627e860280c3084c10a806106fd)) (q (ReplayFast.packedGroup 6 0x376228bc40b034904b60968704892306348264439942e3a5a20ac4151d2a05bc697441582d605a46b843f786a6130a1eec2211f0909d6023852282e3055424840c386460c844d94091818602440b88811176105c640280c381222ebc3ff8bac812302445c188da812302446ba817101862eb413a8a05027e2b945c5873317322134501872309a63f342058b2f087235bc53d42759aea11d40618ae103823622061cd7508ea183406183f71756070420a40c39aea05c409f8ae51716030c4268a0309a609d420a861f0fe218c428b8701081e0d7c0458c9307ba246228bc1711aea04fc5728b8b08721fc4318861f01223f2c479835f0116324c1ee82728873102c597817e84eb35d4572884d1716280c09f80c309a602440b882750dfe1c044798071208d09d66ba8ae5109a2e2c501813f0186134c399809102e20d7c13a8f830ede3f321fbc811140d02466ba847501222b841fb861f14f610e40e08bfd140910e60488d7507ee187c53d847515c229f40b8843916fa0fcc37f835f10f910e62f785ed1cee12146ff83e50fa60c7486943f79abe35d2048cd751abe10e40488d7502e217b42f7861f082a0fdc20288370dfe39dc242909107ca1f4c107874e887302446ba84750c1a1efc3e18b8b14fa05c43a48439106e1ed473b84850c62145c444867906ca17bc2b683e504a61e745f044399aea0fdc6b58414818720445cd40919aea11d430687c50f7e1f0c5c58a030b6629f40b88d4d1e8620dc1fb83f5082a1bfc3f88bc306be18c432486570af61fcc30085fd112a3144048813900ce21342d585c50872235c5cd80c3170136362f687f294fb29f46ba81710986121441b83ef1b1335ac53d4a7d902235d40b884c3090a20dc1fb8d6b14f935ee32b87f09a4b2ff43a740798c12134c2be84f300f12ea618a88d2974b055c0c34ba386de3eba05cc0a101712e7e1c283e28a2723443de8512973b00cc86d4adb8f2a04f40f683ef15b52e566bd8d51060a34925c9cf35046e3c8a5bfc2391a912dee2d1855e96eb3c9471f82fd1e952b8e32281ba95bf0ccc577489d807e052a205c04709d50526243814887b722741ed815082e335d40b8840b141335ac2094a03974620445d2484d972620445ca483796fa20445bf46f389a636320b8cb8311b610246ba817116ea120441b86f3175a1ffc5d787b508ea39dc6ff900515c218c439c8b9d109a21f60e08a04909b40d45c5813f17262e8c8928b988de72044379880517611bce5c188db1aea05c45ba8409106e20443da8475200a2e7c3798ade82e32e0c46d840902e220de53d8415902229f20b8cb8311b605c420a884d02e210541728d751706236c204840b0d02183450487b5090a39dc7f487f90c6220dc0e08a02906f0b941b286ff171619e444486770f3a15b4295809b0dde20dc5f0887d196118364088ae2882b35d420a881117fa2e7a20acbfd173905c66ba8b8311b6102c37f83e916f62e2c57286810de62eb45d18b9315c204f40f6860d00e2053420a81708de735d4572813f1716102c37f8811174a2e545cd813d00e21bcc2be843896f72e0c46d884d0d02204456fca0703822b8a504ca090ffa3fda504c1c11411213650281c10d022b82205c84d15be101c46d840b1d262ea2205cadf080e102c46d8b7b102a070c53e4adf95be2eae6b58d7497532b8440a8ae29707206440f8bac96f720645d64adf9aea2e2c389484d909a1034203912315be2dec5c18bab0ffa2ea25c1c813100e2ec25bdcba720162eb256fc47f09162b7c8498ba695bf36245bd8adf1706171c5d44d8990262b8c0e28a7c9aeb35d46c48ba6909b449c83d88db0816213440a880914fa236c0e18bb109362b8a426c8db14f621345d788031759213624d884ca24f236c893881b102a2e9a893cba910422eb2892c13d16dd448e5c5804a909b070c57040cf819e213443b50ef9bfe1ed418e8e5e952f0c7454b44a38a1e00cc39390ee807700ec2515121809e1b5c118820880af015c0ba80928a530ed4134852910f6026a497c041125d418e80d90628e131bd4384807690db001439a41d790da075a88ec4e10fe92cc659881a496df44742e14923924619145b7511f88121ed41f2458386be022c090456789e6160c2b3511d91ae21fc68f4bc18e92198e3318bc0a237195c2cb855a996f0d5c2614b5d8e921fda5a4cb8b0e26130a5a1c65f16b911de32f818d08ee069259ec56d087d2cee32f8cb6959f197c84f8560959727fc3ff89fc93df302c688447393de2cdc0e481cf159625c4530446f967611a4239846f159e1a0459e4b3b967627fc5b38b490392118456c8681168544660f281e107bd436e35590da8173041405c4eab9ed23cf417e8e549b1f446475582311b1d44660f3823d1b1d40965268801148902460489024a1972074865511791c61c54105829689b716b426d85aea22b0e2c7de50d7a1ae30b2889c5b90709444643d851ea17305140d2434990ae42e21a3c34711b60d141a489f4a21f1e5463349b7936e348a886d10d16521e5458e510d8f221e4c58f510b81f603d468c49cd8cd62732884c6f1145d42962a380369fff0abc7594f9d8d0a4292658cfff0f26290228fccb118961e54620405b8a3e016c2804d23936a1e544e54bd39a4604146cf4b778f221e4c5e941b5836a3e725bacb7716e9) (ReplayFast.packedGroup 6 0x67467b45158c9e405226cc3fd14cd00f601e84d8885305b403b43dd80b22a5a19ac33514f104de2148137121d0f5e77887bd1ded0f4e2d58bcd0b5d0bde17b8b66850b08ac6e283d31e2108ce77982bb1b79089e7d683c11f91074611981d12032089c1178ed084670a145c9823304763c9a142cea71d46090475641d1843e08941ee41498cda191c2fa81ba81c72a0452b845b0292038c10e81170a2a1f8414281d1096a069c148831513650a1638a828483a3130c306848711a622041eb81d08a2b12cc34089710e2511f67338da51ce20f4e15d8090834f078c00780230156069a0a4c1e302920a4414b84870d2e032c1c24149802e003c00f802307a60de208bc1ef20b61a1c007829681c7116c23e8515022e234c0f180e3004e05240258315098518063c8910e870f36b46d9838f1b5506de7bf8ed3072e3a1a08bc45b0a2a11f44698315022e130c3408a08822f116c28a80ab052e1c5434b868708fa234c07190ed062a036447488e30dfe032c3368681031a23341c385f50c0207bc32387fb0cbe16b40db867f022e04346dc8da9072e37a233fc5cf02163b3c1608fa08b9f37cc6e182b51c3d14564d9847d88b612d430684871ad20a4c469829111021a1c00783d720fa07421ebc09107ae0ad41608dcf1bf20c2c6cf43d787ae3ca47d2830b1c850f5e1598dd305e6389a0e8c1d108fa0f5c048447d9d463b541858e2c87af0aec6da82f31b9107467698eaf05e238d20dbc9ff13f220044fe4199865e29b20b8c6891171030e32d85ce804f0664013817117ee030c4ce899517061f543fe899e81872fdc0b880c3102a270a061c02702e22e0c3ea86ae804f030c0db8199004e261c4c18d6b03a106de06181991306072c01341998a2a23b4013c1710186009c0cc8983102a263a0ccc47d01861a8401389870cb2063433685b7036d009e350847d02e2009c4e181990ffa19fc4e34199804e1a845a9402787ae11f45f18199002a009c32c90328d5f205440489ce87af11f433681550eaa0f5c3dc861f0d5d1ee61eb847d0eaa120c3508171132a20244e343d788fa0f5c3aac6a1018635ac4c346a18d4211f2357c4190f71146e357851a8d4305c406188210d42260c4078753966a1abe30086ae8d4305c440980c3131e05c440388130cfe273a23ec47d0a2b2e140b8447d92be05c423e881512a911f6061895302e21964684880512c107460e1893e83671bc4441417182e2030c4c586990d16268c59d872e82e31a844d780c3131605c40d989bb1296030c4c581c503a2256c4cc847d0d0223342f78bbf0d3a1a2c3cc89b512fa252c3898d23219e04f41f78e988367252c4d38539032619648348ae513962f8c4b689a1211a26d439484f30afa184c26981b3202a230428a41718186262c0b88fb90ea505c60b8894b126e07344cc475382e2252c49b81cf137505c649b817112b61d4c0e489ba8ea724dc0b8895b038e23b44cc41718186262c011801d17f205c407440c3970e1d54061875301861d5432c84170d321a743ed90e90e811d4e23a874191da256a33ec48b12cd174639c8f428187030c3aa88ed170912ee2048752836f11d44a040c38eaa105c2db80c30cce19640db8475132106de408895e8187030c40e895681871d54011801d0d021a8449981b709162efc4d980c30096174425d835f1269174634e868b0f32105c0138387002a116c83e90cf0fc1030e3aa81b70ba2180424586810ff219f4061841309851a4e4028a02836f1a4c0db868b0cda24cc34c874b082e1a740c685b712822efc3cc865f175d06de4998bbf0eaa1a0433689330f721a64349874b082e009c34e8387031a00542db868b003a012c3cf89410cbe1cb43a085d506be2ee410d81b720fa26dc13581270a5e1be23a0c04b0d021d04011801d1366130c49ac35301d11d063a0880712751d064bc89c70e8224d249dc93b039e2542499c7550d02105c00a869900461a4c345801d0bde174429388cd0e96121c10d80e912660d7c5cd86230096023c1358bb920f92e6e2f785d1031a19b42db8b9a9267063433685b712662e6e32e8940926724cc0c68b9b175f1a2c34986fb0d321cb44dbc9b71a4127363cf83908c4318844e64991831a25023aac755103e20644e547558eaa26624a1c78f13211d56408899c8e331c643be86548763062c1d8474181e226bc34c80230d260074306848701921d043aa80e904362eba3f0c9430fc20e3c1cc8e6a973719b42db8b9a975f391472683bd1c752eb62448cf09743122425e48a1974222825becb7d1d963aec1508dc0975743ac49491071db524a687583a11db5235e0cf905e8b83194c2d984d30c1224a446388d70a921f742e04b9b8cbe25025c1c6670cb2064c80649b180e2365a4a1c7e112860e341cb8ef6935f26c440889ae9703098c8784637890a12fa301c63d0c6e180a5becb7d05660a9c7a64b7d9bde0a746ee4a7d8e2a29da503cdbd1bb20aa47064a03903a2d9a48cc2d103e923ce70787c31c4923c618d84fe90fb3d8c20e8fac858f0b1c1888362909b1c4427d403b8d52143c01d451582d2145241bc4f309a623c23e2c2cb084e30c2324c25f17b11466399870f0e5e1a1436285190e9d1836243848b0c1a2f74243848b0c1a20445ef460d890e1ffc4028bda8bfb35742e2c1011a4d148e6f58dbd053a))))) (q (q (q (ReplayFast.packedGroup 6 0x143c37a88ff120612a441f820907de01da049c031216632e2039c031197218fc316807319b2024c67186c116d606aa049ccb5006232e40398cd904b2416466f85bf009a17d42f381810be2179c02686eb0a66324466f850f0b6a05a45524073809a324465a802f006232e42da85f50bce0fa40b6818500e60874123825d199e338c02786d70d521f0485e8cdf20f2140c3844073809a32440b68031197218f431d85b50be217cc82c8cdf0b7e29ac1168245199e338c57e831f063a307c6738579157a1cec558404d806232e442780311972096c03990af19d2013466c82d10742336a039c031197218fc3168073196a013466c80311972010412d85b5125e2c6c82c86cb19c6337c67485bf0f822d7c1178ccf115a024a026c0311972213c0188cb9009a18fc316807385a206aa026c0410b6a16ec0bb814a80630e7466c8031075625e2018c16719c232440398cad01fe013401881e70a0602f458386a4817b02f40b380fd19aa0e7466c82670a61079e07e8cd5073a33642ed80bc80e7059c67080bd01fa33546488031063e333c111804f0d4a21ac41f81e701e201cc03a81690a06143465a8cdf008e13aa0f3cc91017a03f466a831f199e088c0f380310d4a219425487e9073a20ac66c41e782ce338407e8cd5073a336405e826719220c8431e85f3096e0d743fa81131595059e07e8cd5073a336405e826713163244018863f0c7a17cc0b3811d063e1b4c6678cdd04461a9443284a90fd20da425c87f5088611bc239416781fa33544c58c9106420e7466c863f0c7a17cc2fa8cad02ce12dc1ae81b919ba1fd407d81b113da202c4f34167992202f407e8cd5073a336413381e706d2059c44e41e7992232b405e80fd19aa0e7466c8267064203c41a88c9b0142079c1118ccf16420f2c66b83990d6d079e648803106420a6c18686a482cf324407e8cd5073a336405e8267094a0da205ecce3017a16dc64840bd992200c411e86a510d620fc83980fd19aa262c190829b073a33640b38ce10eba339c05e8075009a013c6568ccf049e1b9447840bd8a06326c0f38541017a0284656811d2021079e648850f19be140c2da840b12f1059e2888075009a013c6568ccf049e0cd43af8ce681fb03f467081670ece339a0b3c0fd19c2059c3ba8ce282cf324407e8ce1022a00c411a86a510d620fc2da86db02ce260c0f08013199e013c03a85030a1a312466f4167867613c207ecc91006208d43528867110a21ac41f886509520cec0f3850309d2338c1148cad009a03f4039816704ae333a0b3c16706420a6c1ce8cd905e2080c1a683b910e908a664881e70452140c01882350d4a21ac839898b06420a6c2b685af0b5203c42a080c1193508a6648833b03ce13a467185030452339a0f3cc91006208d4352886b107e0cec190839d19b2079c46d8cad19360b740838075009e333c3ad856319c51d6e66a832103ce0b7452c876119cd13a619081e709d20b72278c32103ce0b7212bc39d19b2095c3804229806208d4352886509520e7466c8229199e095c37084f10eb63392114c2f3045113a62da85030a1e337c2a984e88d931b243cf489d806218fc2fa86a510ca21ac254883f0fd232b40dc804d01f6278c4ab89f48d4b0c8414d86a520011fa617283230636339c1038cce8b6f041464d44a5864218f42f9823d0446338c667831f183e0c7418c8cad19ce33743f4875919ca0b5466d8c9b094a03cc5124531992217c42f3823d0446338c66787010dc242b429840938b6e16ec0f08059005218fc31d8093023202ca1d5c5b50b760d8e0bb889c86430eac4c58a8f073a336431e85f30fea1fcc4c383210756263c1b1826719c61da428c8ce4931f18f42f987f30fea0c841b3498b8c5a179c44443ab9316261c1ce8cd909720eac66d498b99d216d43ce498799aa02441598c9a930716e42db86bb1ff91bfe16c86fe92fb1c3c3a749798c7e18b40d248db809a03f403a46b792da33a21cec5b9073a0e8c1d2838b19b632d46748cd70d6e406c66e88b919ca326c160845908ae129c46d496d8d7a19ca4b0c63f0c5a06a235bc5b90b762e3a275c63b0b6a18b407084ea8d4b1a9435b867319d1257e02983070405256e2f38dae92af070c0394955927625446d84953853e38624a8c29b054621646d3494b929625446ea82ad1bd9254616182af1e95252e6fb8f5305563e4a4a0d09b176e0a847b1493fa1363e1a49dc93b05660aec1508ebe927724d46e3829d1bc524d615182b51b6d24ce15982bb198d23b61d2911491731b0c33948ab8d0a1a1c3a648878b6a358a406c80d1032323a407c80f0b1a162c516480f944e164c629439f9156203c1cf8e6d074a3a6a441cc3709a6310a42ac8551db643aa42acfa91755203e455839f073a0e8473942838e1a0bfc1039083050510d621b843487bb09441ee4807982a37c2291c523100e3b1c1508eb6900f0acc1538f4889af143c26b4001806600020fbc4f303ed0bd601682f485970b2c08b40798c9e01e2400c159223d1fee3da8fe88d73115c7d8403d8d7200f23e2c2cd110d1ee686e87c48eab1c3c27d471f85aa1cca056c63b0159192602086488dbb0b3c851453f816214fa357c0b10e3d15662ac802689ff0c9c27f868f14ed084688c82108d43184c42a467f8e361b722b2c6610ac907de30481f68cdb) (q (ReplayFast.packedGroup 6 0x14561c7850c8a2339e415d8da68a1b3d546f382bb1eed13c627882a1055e3a1a278cda9054636c2275c8590d12406a274c29305221a1c44544df8c5212ee4a0893e888b3ecc7e4838f1fe10cf619e844505823ffa222cdb905523752211cdcb05423b0a1f2c3e50846326221cce03087110a615a8e0507163832211c423056a33ec1c58d02884733b41c58cea87cb2de41f2841f99920aec65e43e587160b0467d43d987b20f9474283971ef10f961d1838b1d050f667638a2b1ccd0bde17b8dee879b0e3c65f43cb85763bca1dec6870d1225cc14b43958082416a1c9c38106f21a5c00f829686a314e428a42f79c3a0ad46e041f19b1a01820cbc3df0dca11120b0c7b502c20f944918335037d03a602a80eb01d2065c4b388c282cf0f340b3847f06b22b5440283ca82cf12ec1e6835d06b2059c1a884851595059e1ac835d079a12ec1a7839303e20e540e48b37018a059c24282f682cf0d641ae84230316117c214816702a221744178b6507b21f3420f439586b20d7425d834f07260f340f8835909762b4c40b8ad683e30e546b58a5111b22b54381870115a2026c20181f0872b07046b58a6514c2031456a8849100a0e5424283bc89a32e2c6b5814a89770f3425d84b5219112ee1e6848b06b212ae3498ad4894b1a4447c4473887a210c221446f8c8618cc84e4445842a085c3da889e8847108c4f9442993e2072459f442383922d121eccb45089a2d921e6c39308b612fa0b1c16312290f2e4088b6c879339dc1d5c63112190e4e1ae8359075610241c9868113a10e4e1ac835d07561024340866f15aa0f24408839287932b5440283bd94e62b621cec39d22010eae1ac841315aa0e866b5839da1ea20445b2439593e2298c0e08acc872729c44fe8b65038211d456b40d78d0a1a3c06b4389810a05fa1a8c9f313fa27c44fd85c713c50226206808902fd0d363ea8446867b24ec7698f53054e37da190c425063f10b4615430d861a0c7c75d82af1b810c7e16082a91bb90c3670e8f05054e3dba16dca07055e0b0475b42d7852619b414a424f849e0b5c7c0838b1dad0b5e1d2838f1d89095e6f4838f1bf5093e7c58ec707323de202fc65511f6017a126c32f00aa15b408d80ab01d1092e01683cc84871b0412e86fa8483090440f8811178d09065e2881917b5056e013874f02b61d2a11ec6c705ae216211ac2db0fd60242114c65520e2137c2d5420d90222ae2104c7d10fa6134406b41638fa21f543da8e5f1e861b9410b801902c62e7a101c811210907ee1cf901b10a901de03b8d48826712140998f4283e301b46bb41e7880e400a0d5c4070419061620390908267102440084bb07b2130c09983dd02fd060616c816d8f2e02420b3cb3f06de2d1203bc0771e7903fe3c8879517f503f617e83051e8102f6792830b1f29024e853873280ef08f475440738b76444a026c32b11a500c62928b2e805f0f441988ae6800300c465c8001170200c465c8001008200bc66a863b0b7216d42dd862d19c6013466f8c9b00e633a403b83ab04be32d441685bf19ca15842a38b5704560e6c6678cd707960e0a03bc077006232e40398ce919c633643e0802f19aa090464d804d19be18ec31686c719ca158415d854716b207c45cc4077806232e44b0800100e633a466c80410e0a092c03b838f19ad01ce2dc85b5213101362da8031197241e400085250a6a258431d862d0abe0b5c4854001806232e44b0800119b232440178cd5009a1b044b6826100e633a483a8737208200ac64d829b05ae337c65a810719ca151c35a88b110960302026c031197225840178cd519c601346718031197232442f885e71216337c299850f017a22e48178ce9012632d205eccdf193600bc66a863b0c5a33942b082bb15e9024e64880311972000466c890b19be143c0178cd5048616d42df803b16a22e4445a804b049212a46198ccf067a0762000cc9b0126338c0188cb912c200bc66a80011216013616b876b19c900060178cd51922041c0498ce3006232e41f4804d196a05b411f8cdf0002151c67283a7117233a2049cc91006232e41f4804d196a05b42f385f5030a00bc66a823f0126093464d8961006232e431d862d20ea1cdc16b8cdf0ac233942a38a6881270fa44b08077071a335a03bc5b90b7617cc2fa838508460e0a039c26103f501362da85bb0bea179c0228187029500be0188cb90b7216ec01782d119b601cc12c8cd9009a0e141c48cd6809b01346488031197201cc1238ccf009e0974671802f043a326c01682d319ca0b4431f863d0b7216d42dd8445020a0e0c1dc8a0110e221dc45b883f0d4e01d466f850320f101ce0188cb9005e0b4431f863d0b7216ec0398077070a0e0c1e4844280ef00c465c802f05a2336c66b803119720e4c1ca8cb5215e33a2039c031197200bc1698ce505a2336c64d804d192233640398ce90fc601dc08289fd06ba12ac5a74077806232e466c804d192208b41228ccf19c61b8436086fa80e700c465c802f05a218fc31690af035500be0188cb900e607d40268c91006232e4039877d196a00bc10e824704b209746678cd919c6013c36b807719be143c214883b095208241dc83bd2112335a03bc031121632e2039c04d006232e4674807301260874123825904ba333c66c8ce30d521f043668ce30dae32440278cdf0066) (ReplayFast.packedGroup 6 0xc2c718449d9ba20b0475442e19c360c2c6d0426385c220b207ec0fd1e823c6c1828e3881fb098c07e82ff1cb1098e7b6830b1c7908d63ba8766817302e445582351f26098c4c8896c84c73e4c11a826312a625b211ac263046a25e411a82631f2620bc1ad86db12d9098e7c98595151e1da43b68f911f1e2d8c36d82e30d82098c37c8d5d093a1d0c09a449d85be12746528ded1c7e167407985f08e870cb416f459b9bda03d471f459583be078c11a42418482087c1158efc84833aa411b8f3c817322ac12080b8865f28844088a2284830cbc2ca87490e8e1d0c17182df03be0cb4120459585c60b7c4c389950db61b0465285950df102e645582e30e9622ac17182df01721c6c0ef876f0eee261c7f086db0d821be42cd890c895f0c4c0cc40b99156263c16f82e3017226ac2578261130d26ae262825f0242268e26084bd88fe066205cc8ab131e0b7c38d82e303be02e419687490e8e09060ad86c1130d02e610e88ab131e0b7c38d82e30ede1ddc4c38e191fc2098c13082410da216c46c184bd1cae140c23f80b913430a6c14948239046432a257c76f1f8612bc8658c45133f2044623482f846a1c6c6a7882e848317c42d683430e9209024c7c8ab065f0b7c19782e28e9726444c3432f930e1c6c36d86c106b61be43a5832d065e407c4c749958ede1ddc7f049918d82001a4c7c4c1151d261e3b787731fc919fe21a867e9247384c07b8e508c9b19342934693802e0a522f8c9230d2507f63fd81fc85d70bac71e82e71c710bc607b82f11ba10bae17585f0820f04540838e149307221c3ce4979865a130221bc781086e1c724b6c7691f21259e6af86170f39255e46c8700915722ac7c987591f29254e13084c4809301242b0494b971641e456749418be618f43f9493f941a283c4098a0a80eb00b403a493b893237fa179c2f31e820bc472c463ba082068a16fc2df0c76024233ac675204a292a49ac6591ad6068c0d48b8b125b063c0a549299ad6236404d49239246292c4108a469247205440d8a448d27288c5108813143d171608885c485db1a4c17682eb1cb1245619284c085f3095426242f385e60be471c42e385620b8c04848ab8ede1d947f543698e1e0b2418b8d69216a1f54455872e81d3047c191856d0d862cf41b4848b01d1211e01680f31506211c05d452f8536416a131c52f04c502660bb8098921b056c196874e91ff0ccc0ad48db8d6242922a1c52f0a8522c62c988b0817300b405c906711b523ee14d890a91f31b1c169892e91db028407c8036918b07e437ec0450345098e36d82630df922c62c588b08a1718bc84f40378a1600da2a1c11f0b6100de2a186ab006d22e614d87329163163c51348ada166068a24ec56d1a7d036606c849d12590dae14d836a9143162451a458d8b1a287a44fc48909811f8e58887e316390a6638a84f504160a62174c2e90c8d210e613884317a91f6e0e08b128e471c8c3ba8c6a8e471c943918b96817f1a2405f471d8e3a1f6a44eceeb054e3d7a445ce091dd60b047e143cb85660f2a442c39520b601140bf48758e4a1c9c556486d8f2a21ae8158ac490cf0e2c6f448659b8e0e64702485d9e02386c1538f6c8df7100c1f78c088a6f157c091853d10ad0a363ec828c8a2714dc2898d1e89431b1c4e0428d851a110a24dc4a10df5058624d816090a30aec49a44d78d56135a425c11d0da11c661f48928815b18d405646c38646047443740b5805a02d2142c21f050915e618990ee88b3116446241b58cd206d2266c6c310d9019e0338d8e892f35ac5a4415992161c62064cbcb15da032458b40df82b2125c06f4209899a133c2bc4135841204d2421c279174d20ee7e28f5f060a3922417c9ab046920b64508090844f089c79b482b8e221cba39dc73b16dd034e01380d290033f7c77d82251e75168632b82e10ac2157c2d090788fd71e5464447e98e4e1c9463647e389a62c32167c2cf1ad11f5e2f685ef0fad192e36d864b000d15c671f85711e9502f605e8e3e8faf2b8c3fa45819e7a1da479f41b38b0206ca3e7c63114851e7e2448b5c8eeb1c9c048476b8aee16b20dfc489196d037e06580df037d15e62bc80268ecf31a44088c668ec31c943938b5a8c27184c3b08efd058637123b0c2bf0582385a309ce231e220af47f241b38c2601c40d9473d8e7a31ec39f8bde8e7b1cf4578475b8e4e39720ebc1d700791bfe3cb86fe8e6f07940ef83908e130abc6bc47059d0a3e2c1cd8f788df713641fd83f914dd0b6e16d8f63140e0a9c77946eb8dd61b3415a88ec8dd70e2c1c7888e8da70ebc7c046cd9b763b1415d8ee48d6f103464a46b58fae1f3a354c5230d4a093a353cae7153e0482352c38b071e108a349cf6d05f238f2336c62f0c6602ca235c7eb08d619b414f82b91d7d19b676982ad1d6511ae3f58851057e32ca232c46b15ee2c042328b268cab097c26245af8b5e2eec5758469164d18ee4a5863b0caa0a844a946558c763dac15b8de28c770ae415d82a31bb517c61788f1a8bb73acc20e8ec48b730a441498017003e1a3c34b8217070a0f7a2dbcf791db20ad47d645af97762c022b1d05b21660e2229ac53502d205ac6a845359a5a05bc73e433d92760cf20dcc29111a602bc0dc453385763d1a298c5311cfa3d941cd8f568a6314c4740838d1eb914c61d3838f1cf5))) (q (q (ReplayFast.packedGroup 6 0x131412f8128817b02f407b80f8820718ec12040bd82063682003c057000e1c544ca82530b22353414182cd017a20d42448bad0ff21fdc2f687b30c62081c0258bbf013a0992103c39d03fe090205ec00700ae2654129859103c6082405e82070d760f243d442839ac2122414942658e2a078c38387a9105240c207cce3f01f23e3a129c99500ae001c38a82c90b22353414b80af209a4182081cded02063852112c253044a0c2204ac0170129043e0088378821315a429f40f7821e03dc729410788f2120414940fd81fa04247c781071afd0426084810f1ab90896085825281fb37b40838d1c800f089407e80070b2219541a5400781fa001c103c2071f2a1d747c842078eca1dcc7f3400781fa089400382070b22254c02b81ff0e0230842d182fe840f0eac00380f101fa015c11286c703be3c947a58f9504ca35746f680a3081e08741418207053621dc41f80750a0642a2207ca490f5216441e4c489133d0eae07e8225151e0eac4a984aa8757015c11286c7043a18ea003c225000e098407e837f898a1642003c057044a1b1c0ef8a49132a1ea42c88fb70912001c4cf434b844a015c19cc6c70c750c260888d1c81fb015c11282d301fa16441af87c881fb089402b82d301fa0c242c88353132a096425f848b069618a207ec3090b220d4c07e430980ae089416986c711890bfe17f87630eee3e5217fc7651fc508960c0822511ca0894184859106b2024442e899f0be21d7417f89b481fb03f44cf42ff820a16741348f3d05fe3da20a5c013004a052a184c22506a61642112c225073908be77e8e17054e3da2112c1810b220dfc03b822f096e0c2411283ab0fed089625b8ae9044a0ce21bfc59100ae1aec34a870103fe2924347899509f63edc3d4840f101e18c4320903f0d5909967928f4b05fe3e52120c2411e4a22a47c8422584ca068a0bec2251c7105d602c8175081205f41bf435b8efe33fa176c2ed0ae10c6624284c0861712bc3d64307914e385a17ec6d906b50bce34286870d26085a175cec903ae3e3207dc0fb0bf9094e1298d5c81f7171407d8e3e85c30bf46ed425d85d62dd205ec2f30179094e0828dec80eb013c03a4243905e368407d8d1c800f1b040038701061203f42b9848b01d5088e4c38dd0844307bc82d868720fd07f63188832833318c45b840b98cbe425a02bc0b90b22015c0cc82470486265438b831d07922bba0ccc0570b2202e413183110332094c1ac871703fa43520ccc0570172098c2c8899506221b6437040578b2202e402b835f06ba22b405c859100ae0d7404883570331015e2c880b900ae0d641a9822104ba263c38b8995133e088c2c08881128a2594688801f1815088e368849110dd08862c880b906b202441a9819984c60c644ca899f05c22204474830a80af164405c899500ae06641b2899f058a08844c8898f0b021b445a1886e84430d941628717061203f4360848b06962e320ccc0570b22165405c4057932a26d42c880b904c622941b2899f02ce1d0c0cc8221045e01dc4c781a30a5200fc0bb85b100ae226c29690df082508863a182630e02001c32584f90d7e08840d18307159e088c2a182650ae90c1e317850909e9088e4b6884b105e36846e883071c210886110903f04451d0e3a18716914b0c5c4dd87168db31b9445286d9042d058e24281628dc319ac4a083ab03e1090e37082428edb0f747a18a9e8db3005c18987508b2b0d3c45645298cbe2cec290cca30ea106668248317096e208c23f852904461c0432584f50332150c2908574861711fc18585948a530d7425b88230446068c56786d90a510b866a6849d009a0b822c0c76d0b0126564ca90c319161ffc6444995900a20744088c8c8e2f1c5c7f287591fcd1d0e3a1903f132926ee3a1903f132a0e72472c35f0b211db675587691ed60bf472b47178eba1da47f541f19e8607c2031c6e5066a2bbc10b84850f6a018c3fa86410e2e2392110c9bb0eda3bfc79f82211f8526ee7308fbe93572cdc40b8b3892db25b43b689aa936f3d7c7e182a91dd525b64b68d7e936b26bc40e8811148d26be8638a44933f267c5ea881717b5267e40e8bd6901f12dc4074823896e08bc0b3480f8446059a2c8c8230b22311440c8c888b23207c4cf42398b22203a111c22316fe3cc2111c9af044608e477549af9a7a08846b84995932a1d644d5ceff1e7e088c6c149959e823c041118d84931f263c7f087691fbd263e3b687711fc91d0e3a18fe30eb23f823a1c7630eda3faa2cecd530e863612117c59d045e3f041108efc92db3bec1118f3a86030c044b6430b860e0c2a112ce55044a38c24c3cdbf044a385a180c3011c720bec71e4301860e0c0478d49799a7a360c1548d5292db393c79c82fd1ecd243675c8ea905fa38c2117c22f0b390ffe26c849b07fe2a82455cfe71ed20c1472a422f845e0894775482f81ea041469345f19c36374417f8dda80ef17c403b482d910e1e822cace571b420b04718430b9df23f641608e1085c30b842ca82c11fd60c2c72b474b8fe620a4871449d920e438c3fb4319893a3cfa06bc93b0632035c10c45f18be208941188d3c8e870bfc6a445f19dfa36041118f3c861317c41848f4105f63db22f8cf671fb60bfc79c4061928219ac6ff87f90bda01822cecf3d1d5208ec798430986120c0c78d45959e02) (ReplayFast.packedGroup 6 0x20445818b1d15c21f3432881ed05c31c9483542c988ea18145c5908f0382443458c8b1f161e100c09e806d059103fe07f827f85ae2b143ff8ac681ff070407f826d84da0b84594426d9022201459640ff8222195c33c859717161e746af85ef08ae1a040c6827f0376149c87f84b50c1a121c1a1843f21f60de413682eb0ffe1bec07f42eba06e1cf46b3426d9022100c136411182220cbc08882899032207c525411182220a2414ccaa110222a8a144c111103e2064562424d849a2b1c40a8ac8849b20244018ac4829f126409a4111829e073412688110221053e175806d1abe185c30287a30b2e15ec0e68299115e1d4c0a7881118822fa456d8c0c829f312c61f8c4317d61bb42d9814f0f4e0a2214cc29910221ffc62642eb839a237c173cc35102230da14cc299189d0b863ff8b2a85af204482242cd9022201463d42c98dda1a842f085e30f8d0a664028c4a810f194404342838b3e3fca13fc65911be006a138c81f158903fe3ce8f8b1ef2435c1b780fe84db3e2c7c48b770e7e31d212fc2c11d95025664e82a71975007626f85228037063400d801d1661006e0c68b31012a003400d80550c99094e7d382b31c510906201824084a31c9c3ad8ff509a62d52112c22513b109360e08b0a84830fc454a423b9516403a112c403144104966208c35178a30f40928c388447147c3ce8d7d020a383a088c1c116110406080910b17a5040608881010216344a10dc327156d081e6798933195107c604b810b0222346a0ebc31104e1071e4fe81c115ad05f643e8fc882b71e3c3b341258e7e20da081c493069903ee30a8d38815b06343ea84950a36052405689b281ef1e7450a8cb11746287206bc79d20561e947d740979ab604146f540878ca61d9a030c06300c101be0378d1a80ef070c594406f8e123542031c1cd17fd01864f581c313bd01665108b0903822a8202bc057039a071c52e405793ba070c4f4402f805e01ac0378aa6805f28bc03889dc800f16440038059005e0c6c02b833515ce3d0c4ca4057800e0164017831b00ba015c1ac89951f3a086c7a184850f6a1c3c52c874f0ade1fd43188092805f001c02c80610b22131401784c080c3018c0308059000e015c0c088350b2226541858d4c80c7001c124837e80c3164400380590662130202cc00700ae018c04380fb00b201dc12883dd11f22a7c37b809706c20b245a583ad151e03dc455806104760f4441d409781f6001c043807704a21db44ca407781f6021c031800700ee2b7454f86e50dd2035c1d68a8f05da25042ff88c30c42025a06bc00701f6021c03b8add0dca2a7c0318f4315d212ac33a83410b35021e2c88007010e0c7410481e106a603ec02c80d7132903ee03182431369021e141859080ef164400382f900c603ec4da406380c601dc0038057010e26542c889410cd60d741ab8f4303e2085431886450d0a20aa07bcf011c620c1475c40878b22018c03b8007010e26547a186a6810f001c48a807700ae0ce40c04063800e015c03b80870b221b94387831d0e9a25f41ae80630b321cca043c00700ee03e402b870f03021b1c07b8103024a021c54741258dca1d3c56e8124820703e4250818081f31b9419482fc81ef001c03b80570e1e13043728adf066623f203bc8e500ed03a671e82a71c6102f601984d680ef001c03b837e810f1b940f0874911fd01de12a8120800f164405e808701f2001c02b80f706ca0b24169839d176a267c4da822300ee208c07440f780ae021c1ac8733000e03e4387872f0d0a25f429d899501221b1c4cf80bd136a03dc07ec65f012503de335856d0aaa094c1b4888d0be6344205ec0f900ae001c043835d0a31021e0038057010e02f45da817c817b021c4ca800701ee26d405e80fd1346060207ec65501f903de07b8181098212f4093408781f2265402b8007010e040c0eb84c10a9e1554170848b10de056c12086ff135609744da834319dd075e081808700ae001c4ca85ad0e8a081c00384a100ad040e0438057000e265407c82e10e1e087408185410aa615542a784c5009616f42da822504de0604126899f136a097416b829b05d6248c17881d71c61097633587ef0cfd089612f82251369056e3e2825d133d040e0438057000e03e417085b10da213140258619020609bc2928d910f6e181a081c25f0599021e02b8007132a03e4170870f010e16642aa874f0dc63444081815b0482148437f415b8206001c02b870f01f2021c2cc874f0d0a18ea081c995000e015c38780f9010e16643a786e31a221a44342855505c219ac262840700960e042da84c10fde0a64206848b0f36267c081815b1f2e3dec7c887bd104d056e3b98f3d05ce3da2081c817103a4152043c057000e03e4387815b00ae001c4ca80f905c21d14043820700ae001c4ca80f905c2021c2b686c71292097408189aa810f1284137826d0116021c260818108fe1d4400f80af21fa09fc6c887b707210b8638786db117a1d3c2b69021200d0b364a4825d01f624fa0adcc210e9d03e64ca805705060d3c003875506460d5c1a984890e921d1c0ad839d01f226d2141c89f1329056e38781df0d8e056a132c9db10162782129c253121a0a9c07a8e3c84a737446508da106d20b820bec17d0eee1dc47c8417d9f1e1dcc7ef40e9860203a4086880081f305f407a822281ef)) (q (ReplayFast.packedGroup 6 0x1b45c5879d1abe17b422b86590cce016403b8057010e1ca4056881100622ff48028a0d00c2286a018c8110f4611d45c588d91ad616ac018820d14ba2a6c5538111156500c64088d0d1a1e2e2c04387a308ea23640188ff90fc6035c61187cd00f1035e2698c5701ae3042030c06101b100c620580311b31035e29c81ed0f9a062c20d40ad88ea2e2c6b58cb1221a204486b87cd0f2a2ae403ccb8b11b231645fe8c7303161e8c2bd8d5f0bde17b40a683b117a212241ab87f9092e1ce40c2856516be22fc0d9405780ee016400d845b018e1ccc0368b8b0f3a115c46c8d6b00f203dc0568ab515522aec02b8ac4815b01b400d845708b62e2c3ce80c70e66016403b807901ee23640568c5d190606ec63b40ad80da006c22b845b17161e74063873300b201dc03c80f7015a035a07bcd5f0bda19643338bfd200a28740308a0f0e4e036613c8f7681af1e7446c8c5b0eea100c3768fd71ff6448c38040ad818e006c46c87a30b5601b45c5805900ee115c22d873300f21e746af86050cb2199c2248727015a018409e8403076e3f5c25c8c1c815b1c9c6af85ef0bda1e8c5c588d90cb212241ab87f5092e3e9c32281850ee6145c295825080f32e2c6b58cb110d62e2c3938bfd08ea44343d1857b11b2053403c8c5d190607c463b407988ea2e2c8868bfd1abe17bc3d188d90f7a31d43c98c5b184a0ec45bb848906ae125c0c2852b0eb62d8203bc0590036031c22b8d6b089201e403b8b8b0c02021c3b38811182e1fa43e682ea80f301b400d8b8b018e1d9c3d1857b1abe17bc23a845711b235ac6368b13155a315460c8a39080604f43c98665029a1bb45fe842118ca1e9c1d886a117e62f24038818516b5016600d845b018e1ccc0368b8b08ea35ac02c80b700f21ca405681c1041a204412040c18f2a40ac55c40ad8f3a4434714407980b202dc00d806d018e23643d1857b171611d46b5815100f202b40e08875155204c455d40ad838240aa03cd10d163e2c3c393813080b3006c03680c708ea35ac1268059038201de4088aaa80c3179c0c490e3122d01660638d6b003601b423a824d10222c4202bc6ed00f100ce3a4893a803735ac0638b8b00362b945fe80570066310461c8aa1187a06ec61a40338066015c6b5881900ed015e5c5801b17fa2b946b580c7103e204461d8c371546310c0dd8c3e80672e2c00d8bfd15ca196403680c7031a03640d281390066015c09280c71716006c5728bfd00da03640c68659034a04e4019881900af317463b8c6d19062f6c39f8b6e80672e2c00d806d0ea6117414d87a31abe17bc293811b1ad622bc2088ae5018e19640c68517035e03c43ce866f103e147c11d8fcf1c1e35f401981d510c6211406088111105006e6b5801b00c2016400d80611ad6015a030c01b1ad601844088cae80c335ac40a8060803719646b5806d115e236400d8411015a403c06b82231441035e6b5881905da292a056c659018e01b405688af0f4623642d58d5f0fae179c2f78527036a1f441c08d6b0822006c06b823b0446204407b40d787fa20546b580d7039a03da03bc07704e10bb60e68ac485c3134c30484f30a25065e0cb8f4285af220424e42c98a7213cc2be872b118e1522126c7db155903b63ff8c5e80db1124063806d049a35ac07688d908b62e2c04882c918de29345638c8518be2ff409e81f718f10b266b582d717fa0b843ff82c885d71f9445181ec85932b141648c8285c31ffc63642d7946e27745258cb11482193c3e5906c859304f463b873b18b9093603680c71ad623645c583c517fa0b5c166880501f6204463081bb18e107c609e8350837704f40fb41118a7215f42e040ed901a044204bc169215501b65c58d6b037601b407680c708ae116c0f88091016e090455c8097209d090605b87290cb219e42bd88d90482025c0e08b0d221a04c204bcd5f0bde236432c80f10d02006c4668713096a183419f8096848321b40988aa6812f025c0b78d1883e32aac3b38c1715b62fc43409094837701b407681519ad6031c6368ac51906196446c845b027a19e462e80910b8615ec26980b711ba232c3f4847080db35ac402806d01f72044643406d902203b40a888051592196446c8d5f080604f407d8c610bde238403681bb10723fbc59641bb81e21a0400d88cd0e26090425a81f082a3031c0a881bb03822aba0ddc151018e1ff40e08aac82a3031c3b380ed100a2c546388aaf0d02115c5fa8adb183503b66b58151022203b40a8c1cd0499031e32b87f1018d044662687ff189503b64088805189d031e09f865711be044433c857b0b2e031c07680ff93ba20444ef40ed971632c45208d5f0bde116c22b844901da03fc3288811143628140f687cd05c103fe52589eb1462287451f8665029a1bb4201813d100a0ec43508421149e283c03887a713fa061450a40ed971629046af85ef08ae1a040c684750376149c87f848721f60de407683c514362b6c50940ed9496100c07b40c78cae044433c85970af6357c2f78b8b08b6115c46f844901fe11d416482eb10222ae45538ab314ba2a6c53d86510f2a031c3e687250fca2484076887f02a2159c2e88a9285d711d45548a5f156a2b140488a9d018e212454a8f430e72159c46888d5112e21e4308830f14e2061454342c988ea2e2c6af845b08ae112416481c1221a) (ReplayFast.packedGroup 6 0x24017826d036635ac035c1c104fd00be242811a8013265422d807f0c6e000e22d80030cb2123403f8003005e116c00488d91716021c82989290e0201ac40884050dde2fb46bb406b8612284a004c02f08b6000c32c8ca300fe0024603898112fe2a5487b861f00d6113c0a3879d205a020c0408b4103aa1c042008fd280d7294c0ab80c0805f000c32c845b091a01fc001866708b601ac6b587a31abe23645c584c5010e12fc82989290bce17b42f7834f0a3a117c04d83f3005e292c1e28a31141e0444038409b84fe297c4ef8ac5150e04440628a9c80d701fc001866708b6026c00487a31abe23645c5808720a624a42f385ed0bde14741f9802f80d635dc0e087028013000c004802e818f33442e140c18a0a04b4813402f88b635ac5c588d9010e414c49490510e02204401781ac8013000c0048d6b04fd002622d904d0c8a190c31f8b3b0cb201fc5c582310236086c3d18d5f0b2e17b43f98151018e0b4c4be80090335026e001809b018203fc0d9807f08b608c408d88d9010e117c11c8071102228ba060cd6b0005026e747800280e308741f980710402026c6b98d4706ee2b7c5738b94810f01fc0b384c480072654001845b00fe04341a78167097e11fc2458087018209c40c28304810f116c03f84bf0916000c125404385e24432001c45b00fe3e6c4ca810d02ce0d3c001845b00fe021c021879d030605c412080c104e2061463e8c89104e066c3ca810f1f5d0616881825f1022031459241718306116c00182f9035e0bf2043c10d0006116c03f904d0346021c0a3879d0335043622d80a780fe1312033c8730fd631f2021c87b0086114c3c286b3014d000e22d807f1f36088c4ca816700fe43842418193167643dc22d866b12ca1f5423f81e5219a0854221823b058a05044828c0b0d121a4434e81711a960614106808302f216c400188b10482071c08681131a35000e0338002848310041f68c00833721541bd839e830b06143ec819b005211041be828c810302045d2420d88861104858828d194a0df4106815709f908e64088a0c836b06d412f423180fe2eb20e3c9e7038e29120d9c3c503662932111c07f09a9086e00d84c4838f284450583f5040211b479941b38ffe292a0d6caab15722a9c37886f2818b0f1c06283da8183097452240a7828e0f3c180407f814e116c03f80c102ce0f0c4ca40c1843a063434084130cfa2652053cd6b08b601fc34083b30e2501fe03f8409080e06b40d980a716522b145b481c720b9029e0d6807f080e2b540d981ad00fe101c204845b0446071c5c588d912521e7401780c1014e08c465881c12219030654d80c10461071e22d865919460d746a28b8b15ca15340d490cf0f1a1c048138099008a048409482d90436217a0d9c1ad00fe102482b81ad08b6088c0d7c007102e113461341ad80fe116c0d6835d035e0c644ca41af835a35141ae845b00fe101c204822317162b943c68099035d06b603f840708b606b432c881104722e2c444867911b224a429581c70f3a06cc03581c1221a1c0c6cb41b38f3a32c451881b3136108e632c8407081229c452f86ef04fe2e2c4448679090a3d0c3ce902b0a5613043618be0846311346c341ad80fe1024408814382860904126414393be08e4560407f88b6088c176830b00fe2e2c0d6814305fe41da0d6c5d9184d050e56282ff1535029e50d81c1160501fe18582ed08b6088c187835d1a8a06b45c5854d0286104c11880a700fe20445b9407f9022246c0e28849108201fa053c2e1014e204c54e894f109201fe03f8868861f0c2c5c5831b061e2044592430f86360c3c11181c104b90c6e187881304810c3e176822305c20c3c05342e185c22a62187c8131a690c2e17687128613070457c4305948a421c55f42ed88b6334c17643019826409a178c1c919610bb66b5840d08b6088c17882ed06ba35140bb81af835e1302178c45b044609c41788c8905ff113400342f1881a0fa4439800704be11343d38b65164a31fc37785df0c161ec43e3427184e230a2176c45b05da0be44d78007089a0bc217ecb290392292a17cc9b510260bc60e481ec85db088c0dd42eb83922c12170cac114b62a442e38abe825b1e1439b410f821e04b2145c507184d08a61148c0084e32044613425f8462300212eca19148e279c2e38a1084a3431456142239d1e088a0cec707166506160ce801f0309088e11183131329085610a82130d2240f2126c6df1649092e40e9084848307145d942398392297a111c223082608e44ca423b88aa068a11cc45512ca27bc0a081a2846306d487c4229980a1ff460142239a0e012a106d0b1198907c604d824280d301a487941ed903a2ca20eacf0b180d06ee40e8817185906d640b881d180d06ce4fb9108835f434409041ab8bda1ebc264418b901620746044189901620746174185851611ca0bac57d05c1018e078806282ab10340ba4151865a09720a7c21d07fd04f6304883081b30aec06c4131a1ca08ea092c0f10471046e00d84be8223006c69440f78036068a071c33b0dd5031e06385a081b3254442840d7890206aa056c4990af102a6118824a810f0b4c237407982ca108a03bc22909b501b60aa80a880c30aec12f4033829e00cc0134059988a073c550405781ba2f02018c8ef01c5006e00d845b0122006c22d80c70e66)))) (q (q (ReplayFast.packedGroup 6 0xc0b2805300d3001414b405780d207148624053829612e400180910306006c0558121024e015c02981e90739014e0018183029612e42a5809100a61b3202bc08f00ad014e2a580ab00f612e40938121013e0b9400d805300af16a402b899480a703c4281852500a501ee25c818480b700540a584b9030605942a5801300060244318864521c643b43c082e5002e027c05581a70e3a069409a90090d0a1af40a888930e921fb402d810d03d2217c36681770132230c28180f100a636e41428db480a712e40298ed311b63b3202dc00321da18c432281a5097202442a580ab002e1e04871801b081a035c025826f025e172c301850100b6023c03d81110b9e03d44da4151802a004c09a86850972006c19b8f430432095408081211369052e0c181650a96000c04881510336052c00180910a9605440cd888d03d2060c00d87f702b60d4c255415b8006238c0c181510122152c0cd8ba9111a056c0b28291052602bc34386971059056e2fd85f907c619a42a5801b000602442fb860f06ae1dac03d8d0b0582329a0a8c003035e22345d4818302ca238c2a5809102961fdc0a8835f06ae0a4414985b903221a1c34b87a102b6221a0a5c003111a2ea400d878102961c720d7c1830985066e0cd81af0582219c6f541af9efe0e2c7c3419b856610a20c1c4b50966059400188e30a9602440c1819b035e0f944c141af833e0f6415982b5142e15fa0cdc1650306000c25a84b30a9602441f286cd0336068423e83d9071a08ca0cdc0030122152c25a81ad000a0c820c1c00321c6122421b41658a96000c0488165096612d40a441658006238c2a5809102ca060c366888f073611f40d0819f033606b43238a29197a0aec64c41ad997624cc64b419b8a96000c04890e321da0b9404f80ab034e06140298ed31d9638b43ee81b1019f1c9c58940538006024415d810b1e0a38d40d883450eca3c544498eaf0782014c067895e830b371c3b78db88307000c048854b02ca05c60b882b305823e9c1cc8f7e82e3059c4328399056a37a20b3ce29056a37ea0b2c01b000612e45d4888d029626520adc60f15f5054600d85770ed619d403d811101ea370a0a5c00301223d0c24e8663037e0d4c0da839d0b5a01ec1f681e91ddd052612780e30b6e0f2c70783991b7904b67708f0f071e3bba092c6a90d69044600180910a96115c72d8da305760b047208e33021f13a41a9811680f701ec08785850b0e28d2087c07b1466164c631410d80360e7207fcf190576373203cca3b1bbd017e03c89691dad0096471804d21da052200ec2dd0121004e0098025132e0094009801d1026266a012c01d103620844e4401d821a00744df88151371007600e801b1ad6043400981df03ca1e1407f8855082235ac02f81c30049017e6b5868d115e24f40e689310b4e0f5402f410d802604344c9401d803a04366b5801b171603fe34f868d0f42052c39b4025928e20544a64021803606a200ec0131326271440189be8027000c048869f03c6077c0f0868d03ca0084012801316fa1ad408683c107321e6c0b28f2a8027009401080ff0966077c07f80030122078c00981e508ae1ad400e836f07e22622086c1e303be07840f28b7d0d6a0f047518ea1054236d2012c0ff004a12cc010800301221a7c0f181df00261a340f2879b049e1ad4352801c804b03fc00d802512ee25fc409897a804b008407f801b0006024434f81e303be1a340f29119080e10243cd84570d021ad4012810f137d00960128813128e07144ac402583c6077c4c28963137207a43c8810d1e0d00863c2801503be03fc25c81e50d36009425a801300421a3434f8211000602440f184570e5e209418682db07760e3c1c58975021b107476140ff8d3e077c01280130d1a079407f8b8b09a2273207fc0030122078c0f280ff087a001c228844b131903fe07f810d0006024434f81df0d1a079425b800710aa114422587a1137e263421d86b9021f25340e2895c821b1a7c0ef868d03ca03fc25b885517161e8207fc00301221a6c0f181df0d1a1cbc23540db802a078c809408b8f920b7a041c2bd1d79009e13990c104d5008e00a86b7011605040a290ba802b2e1c5c580151032005440f89ca802b008c4ce80030d46008c0138939002a267400180910d3a1a2c3cc86990e6a26a405b896f1c51009e5c38bfd004d00565c3802717fa008c49c899d000602444e58b870036005434c868b0e5e15644b789a9016e020c80b81f90f7e09647064023804603fc408800301221c9434c868b0e5e2e1c013810d01b61d02086cb870ab204340018091003624dc05b87df1c3103fe01189431331008e0118bcf01fe2e1a011c541170e006c34e868b0f32005434c872d0046043c001809112d63fb47148083056e07e41a98fa680471504087868b0d321cb45c3801b0d3a1e640118003012225ac14a8fed1eee0aac714410f90222662086c15b134d020e04886990046098c1588083052903fe01384cb099e446a06ecec51dae0e6c73340d38cb2006c28440c580362e22060c65900361232053c31506c9027629a8d33055a105204dc0ab0d5e242432340878cb60272041c317062a0822001c45b0005020606e80d28007000c1ae80a680ff049445888a1145901c657480090b5e119c0c4402f83163002004c0691645000e03f80030d02) (q (ReplayFast.packedGroup 6 0xe941cc8f568033005400d84570046000c32f8091019e07a407a89950cd602fc7ce8013070201cc81d838520361a047a18d8b0e22213400c801f02ba364c362839d03ce14643a780e52042045c0998622822f006c4ca8e770c823d0c01190df0ad6156a086c4570006024406781e900362654167848907ee0e72067c0f50036265400180bf019e045c22b82cf09120434261411788ae03d4067801b132a000c05f87b7012203bc08b816704f2267c0be8125021b0d4c056810d07da06d20bec01b132a000c05f815f015a130a0b3cec3071e0e9c75a901b1cc9045e00d80ef132a000c0488485091206d41c0899f06de09e475a40f5802a006c4ca8003017e1edc7ce8091002618a43e286c7047a00443978d8b0b920e0c38787f70a62353424480ef04f2267a067c0cf0006024476385230e2a13ec3b98ef0819f000c05f8091019e12d477a80f51d6e115c776801b132a03bc13c841d133e3b64056815e81eb000c22b888c819f0b5408080cf1d6e1c5427d80f48203006c2c840cf896a3bb418180cf06a60b547ce81ff01eb1d7477840cf8036267a04cc09108ba1e5a03ccec1057a3792034cf0d057a387a011c01b00fe008c03484070306130a034c45700fe01a40808003005e242c2a580912166045c03c402380fe01a40808003005e242c2a580910132008c859807990a601e411a40238202000c04880230966006c3918069005e242c025840d0c0e21d42f781c5119a059a04cc0230966000c048810108ae006c391802f022e009420680988047000c048810108ae023c07a836f005e1dec00d872300fe01a42a58013098605f408b84e90912121c06781c5039221d4011867482fb000c048810f897605ac15182af04ad01e6087850d00f216fc288410f85460abc403407f805e01fc22b8003021d01fe22b807f0972000c01791050202006c0488723011e07140b386810ef603d41b783ef0ed23eaa0b3c10100060244067c725019d01fe0808003012201a425c802f220a3a2c25a890b00361c8c43a8885124a25c4068835f008616c403f8f73055e3882034c015020200bc0098003012207d43be86d5001e0044044806910e903660b3816b071a036473c416b8a66375a0b3c4f105460abc1c68de880d3152c017810108ae000c0fa877d0daa01040b386cb012205ac278806901b20db20b5c0030daa01043be809100d205a60b4816b06da0aec68b416b85460abc68c41678006024425c835309d214d4157816700de05a46d6416782d605bc68a410188ae0054017800302ce1df436a800f03ea004c00880890082152c00d809106ea06146998101096a091c1a9835f07be13a40cd817d1ada0414702417d87be05f45448899044d05f61b7817d151a0e3405b8db08337274c4ea892713ad040669980030122130c0b284e9009a1224080812104c9061600183750daa01040fa890b0036024425c84b304c2101c1248069030a056a034c0030daa003c034418582a202a470e8dd3083a0f0444840a994760a847cc8f291aca3e8c17d8105015105467a98f711ede3c7c6ac8f7502a2378a054c50f0151059e2a5802f02ce115c0c2819b0972006c0018091034e1dec07781b510a60dbc0258f7f068a0e720d3c01b132a1ed488e419b8036000c261812f1d161dec0bf8d3304a2138473b418588ae059c001802f0a96006c259812f0ef6060e242899482cf115c017854b02cd05860b084ba82cf000c27590b32182006c0778167030612d41238353088a0f7c4cf84610369060e0778995000602442618489090a13a40da836f02b5059e00d84b9080e06d41b78f7f0ee63eea0b2c4bb02b60e340a5412f825e05947d6839b1fad059609783a7071a3ef20b0c15b071e3e9c71482a11eed056e7bf8e0505423d6a0a8c10b0a1e0bbc054414b89e239fa097ce9f1d220e3c74b40319e0a0bdc1598f98804b115c001818d13661a040d38025034200c2017c457005d03d6393872517e5035e3d5857e8197059c160825280e318ac31c81a480a7235c20f8c98805f000c009802f00a60e4c1de805b00661fea017c0530a96006c0018091067a12d425c82db025e01c410e840107da00bc02d81610266058c1ab9084805f006c0af802e80e3000c048854b067a12d4186801b073a0d4c06b837902be032c03840d780360e741a980f50a96006c0018091132a267c340813304f2035c75f412f8006024419e84b905b6006c1d283a3029604bc09b892b0f39052e00a801306f6406c34486911b162652097ce81054e36ca093ce651ce20abc6d241119e2e0abc6e54053800602442a58053067a209425c82db07160e3c1c684b5061a0eec07a841d1cca3b0c3ce854b1d7e006c0da81470d02035a07ac01b01df06ec13840d780060244391809990ea071439281ec811f1c9c3928c1880f701ec1cb83a3142e0aa47ab407b88720aa473e838b1cf5016e00d899480a7016c0a584b903060594001805305ae000c14986970d0e0a44057888111a6238c00d8ae901de20b2029c14b0972152c02d805300f6061400d808f021626d2047c0030a9612e400d8ed30e4619c476785ad0f3e265203dc14b0972000c048854b00b6238c03d8207011e0acc0db8cf511ad023e001809100f6081c4718cab1c0a0e5c46b8db080f7000c471809105820ad464e8de9193e0e5c46b8da880a7) (ReplayFast.packedGroup 6 0xabc6f44061890a018425f40218c8a18c4010408b8536022a053c29b181d026614d809881370a6c05340918536026a001c003012108c614d8f9c844f0a6c24e422385361d2a083c29b020d088614d88ac817f0a6c05f42158536210a0acc29b02b1084614d83bc841f0a6c860420d853613a2104c29b216906e614d81b8840f0a6c44941fd85360e4a0fdc29b063d07e614d832083eb0a6c27d41ef85362ea2049c29b0125079e14d834683cb0a6c31341e1853621320eac29b2165074614d8a7c839b0a6c26641c9853624ba0e3c29b220906fe14d81f483770a6c73441b785363a320d7c29b21d9069e14d90e2833b0a6c35740c38536030a0cdc29b0da900d614d8034832f0a6c6b44195853622320c4c29b1289060e14d877c82ff0a6c2184177853621620b6c29b11c5055e14d908882a30a6c3bd4147853624220a2c2d1012104fe14d842c827b0a6c0f74135853607e208ec29b06c9046614d829081fb0a6c1b340fb85360a5a07cc29b052902e614d845c80c30c4c24287b50fea1f44318802320c6191431e8f430cd6006472f81bf032e02e4107891e80630bdc030803081eb0964130804b0536056400380f901f6068c14d877d205e011432e80f5186202bc0d440f581ea22ec3de82ad1f4d03ee14d8159000e0adc15c81a30efa40bc71487bd1c4503e62258451185903d607c80f51f4503e614f82b91ee903d61568f5081db0a840a840e581ca3ad4761838f1d6d0386153810c8117088404540df8006024406b847c802b00540ce406d802a01b206dc0150f51031e00a80de8113005404440b3802a04d204bc0151b15020600a885680fb0054227405d802a409a017c003121608f43e48019017e03d40254029805204fc0178c6f102231c2017c13f00521ffc4028c6c805300a400d802f00fa230402e86ed027a13cc5fe82cc80bb006c014800301221c9c017807d1182134c2c48b8b15ca04fc828802700ba2b1c0408c790b3e1ccc7f9408189a618242c4800301221c9c04b835080bb006c03e88cf0bba134c2c4800301221c9c5c5801b15ca04fc828805d0e660a0c63b407da046031a02ecb8b00362b9409f90510006024439984511fb900be5c5802f190a2e2c3ff8c82805f2e2c40280fa80532b940148811100a3182014cae501da3172013c029081a009a014c029005e2b52014c02f0741009e00a80030166036c0a08147028a004c0138029204e4134399805d06ae0d7c442826305261a1c34b87a103f501760018081012100a601384c501b6051c3ce8017004e02cc001835706be0a444428263017e07ea013c02f0036009c1af839c804f0054014807d002e036c0098145028202cc001809106920484148805d004e42cc00c833c8053008c00a802901b6004c227853d01b606840a281470166000c048801916f6158483c84ef14aa0cf41de81488053005406d8013089e06840cf8145028e0504001835700fe0064014853d16f6256c070811f217d036e00a838902fe01f40d180230026216a059c457087642845f7879d00060d7c4428733005e02443b08be681030ac416f888501b6160a017cd6b005e0204003800301222654099844b01de34444b290811a61021e00188ac805f02041d4802e80d3000c427402f805e023408f8081000602445e18087109e08743808613000e1dc40344087843a0234380802f023e2f0c04084bf06ae000c47c8085010e3e7456e80fd0006024438a870f132a267c242847f036a03bc100827911661d7479040878102142a042c0030e6501a603482bf0586370a040c02f0972008c25a801b0102021c08f8119016602140a0889481670054009865f0a6d021e0408003005e12e401184b500360d5c628817f010e054c0ab816d0053005400986410c8a07f40cc811d008e00a4059842f21c5021e0178357003612d401184b9010205fc6288861030e179c2f4861b010e18c43228199212e011c2778685123e1fe44ca4087803605b2042c1fd02d90206017804d89720062017c04d0036265400a80f9005e000c10e87c90812013401184b3010a004c33580810fee1fd438785ed0be61c1c0438015000602fc3db80230036024422b865f08ee445c5be805f221a06d423180ee8103004c10e86310c8a232485c81770282217c09080810d4d03e6017804d00361024001809103060cf44ca81b503d203e4318842f0fa2418c077836f0d9903e60018091005e01340c1801b132a0cf401184b3010a08743fb80f90e36217c21681771191060e017804d0006006c01184b3043a41648598395033234c40b6c7f51329021610e908b0e01013610e8003009a1c040468085032a2bfa042c21d009a000c83a8182809b08740018189009a00bc10e80030752217c27f8120809b0874001808b02d900be26280150986004c10e80030ac600bc04890a109ca197c00c833d11c601342b08b7b024202141da84ef03a20c9417940cb8196223a0c5c18b04510626873905a830b000c0c1c2b1012105f615f82c31b79059e26c849b1699057608b8cc31a0a0e6467c4117822e0f34665411787160e9467e40678036019a086c10d1c1e0e646fe410d87160e9470340f58cb61edc2eb40cf83120a2a039c07305d1006600180bf0122006c3db80f5019e07a4086845701de0064092839d06a6267c13c80e581ca3d941c58f5c81cb))) (q (q (ReplayFast.packedGroup 6 0xafc7b1402f854a0ab4779402b8e1a0294143400b8056002c1f488fb030636543ce802f007e02340218164805f23ec0c1879d0ba617a432e86cb1aaa00146ca86730056002c1f48f1d03f205940e6802f0172064c495402f87d200bc0b2402b8056066c00787b900160fa447d81bf0f3a001407d80f9084a23dc046803f924a04c2015c7210016060c3658d9501b1002e0158cff0f06002a015c049017206fc040824900fa066c00788fb03061ee4212807f01221042005c1bf0102098402a806d007e08cc00582af0ed23d42005c05511f600fc51d84c703ba06fc0408261049208740cd80410056060c0a58f531aca3ca47d1812b0146143c02786d70d56016400580b506e6076413e88ea80db028415d806c81431dbc3b98e22812317b41f34049837e020402481831256012a040c08100aa12ec046c19b001e115c126408180aa12ec36581df04aa02e42128005002901fe2e9879c80fb01244de879c80ab1b2c02a865f000a1cc202ac25d0093012405f8cfe8093066c008800f037e060c0ef8055011201540cd86330c86012409b8645008223ec0df801b03061b2c22b818d000a0d6c09f84bb0492101c13084b30fea01f4232807f007e08cc51d808101523d4a040c2af01fe151c1b683c1151901fe03f8955010205a4862408182b6374c1e0818a80ff0aec076407d8316033c1b7823308663802036c2a10ee63dd202cc1bf043a066c02088fb007e35947cf8f291f46013c50086ab0a1e02d202ac1930171010e0028034807f066c0208d19030636a4015800f037e23ec6f884c71bee1ac467f86970ef21e0c6f481dd071a04ac6f58261049237d46e7803f009e1b5c17280f91baa1c2c13d891c807f192447d8d19094637c201bc103007e0e3c08683e901ca049401b8110807f010c02a8091026200fc0ae810d0e320fa43f08117024a1b3438a80b9084a10bc47b81a1041101561f4803f049e043403f87e1095a010c0ae81170e32004c05c80e1024a06840a0810b084a11644b8828f010201f44f280551225010e0ae803f0e320fa400c8148807f01fc0868ee90e320fa43f08013007e12d40218ee907d21c643df801b006e3b943ee8ac519120fbc0e28c070d022ca2021c02702f201b443d8042807f0fa4086807f007e047c0968ee90e32006c02c8091011a02841fc8401188a163c61a40a18f7e2b52048c14f02cd01661f4803f02ba1f8408b871906aa00dc412819d052100fe03f815d021a3ba438c801b014200fc04880590449024600d83fb0176074c55f403f821a3ba40ae807f01420fa43f0803f0e32006c00981730122189407183eb04be074c0638419042a06e475a40e3821a444477440a18f823b8c134836a812312c451084010f8227d41348ee280ff04341f4807f025a024405040bb844a0ff44ee40a19a763ba438c801b02261efc3388a448123024403f81470245024603f812907d2043403f812d1a76093c08a823f02ba1f8408b8719033e06840a480e1024a05bc25680a11c5e02440e8832b1d4a09ac1ef8edd077e27c2050c02d0036028417a883d108a02ec2a0854b04e501fe086815d07d21f8408b871901c601fc09286cd024204242a78019052101fe0ae80e3021a34ec03f871907d205bc71780e101e6028401680fd006e3b94412817b05ea20f44228727017505ee10e822d058e3a9207ec01b096a009c4d9891314be205c52d407f9a761c641f4816f1c5e0384079801b00fe03f425a89b31226279c40b89ea81fb0fa407080a1006e03f41b58ee5104a0c4418b821d02f63a944238ee680ff34ec1f480e101e6028401687191dc6091417a883d108a02ec2a081b700fe03f40eb836a821306dc38c83e9049e1b3438a854b0e6240a40f340e387d2051c127815d036e02ac3f081170e32038c36e81e5085e0a0c08488d6828f05740db80ab0e320fa43f08117062a06740a388d6836f06dc1f48037104906de1f4812482f71f842a085470a8a3b7c13a812c821b04340aec2710e3104361c583a507d2038414982c11f0200dc7de410382060e941c58d00820733341c78cc081c30434146403790aa09c40ae87e1052a067c0d080e1006e0e3c6608dbb036e19040f088b90462154477183e105063b7c09688ed0ebe38bc773832312f900de070885504e21f8414a8dcb017205740cf81a1199a06dc320817b084a03940518103199a06dc320885504e21f846e581a1033e057438f85570506078407e8f09025a00dc789410390aa09c414a80b902ba1f840cf81a101c233340db864102f6109400d8103151d05ee7748ccd088e3c1c0bd84590776129c71b81bd062206c41ef8af281c321543f08271052a06840cf80b902ba0e941c580e11a023d740bd820508b2391c0de8fb5062206c425383df1e5e0efc5794295803221520dbc85504e2006c0ae87e111ae06dc5474291852202e2149c2b302190a4621788d6851b36ec1c78dca806f03c401b40dd81ba0a2e1458e8307323a22145c3970da50a1633484ec8507155447a42738b161632138c01b00061642021c04300cd07f621381fc84df3ac4731839b1d4909967b08fd1055e382a12fca1303a6300212ec1830349095600d8a8e84a723ec2b0424d800a03ea125c16d0ac1090638d80f8847b1b1c053423b83aa069211cd0b70ac108d62868fa7055e37ea119cf4702b6) (ReplayFast.packedGroup 6 0x6c32c850909ed00b66af85ef0bda1e8c32c802d0006005422584510036199c28e8967010e1424616402b805a2e2c00d804b00561e7442a402b80362e2c02584bf12c2000c26283530cce196404188d9004200b401580790d22129437c8038805b000c015801b00590056015800300360054016c177034500565c5879d17160084014801b002a021432b88df1af619e42cb802d072217943c68d41091a039c12181b2805b006c0018015010a02fc32b8078802b00b45c580030036098c00a804b06a621540bf84be802b006c0018263005a2e2c0108029005e005456a81e91b7e3bfc7818cb112520382017c0210052000c00d88df1af6026c0f881b2805b00ac0018b8b00361314025813d09820b8c0c080850e2a35ec02a8712805700ac07b8045011100ae01580851af6195c0108029003609fc0d981c1091a09b2015c02d1716196400d89610f3a00ac367402d9716196433b801b20a2139c016402b971619dc3f880210006006c3338701009612fc262804304d200bc015816f04fd0256320819909c2030c36440438d0e010c05780b10006020c21a864709124072040c277009501e681d81a880eb000c22b81a10495014e029812e809f0374027826f045601d2027c28b046e087c03c400d801a0582024c0490a620abc097400d821e0034027838f057608d203cce751e5a0e6c7a2405380a60a8c29840759e2639bc1cd8ee28023109c0b6801080e7197c11c406f8d1e1a444b980fa80d30ebc06b405d825e012415d805380a61c12024c049070d014e02983a7071a3e02029ce89071e3a0a027c4bb02c2095c151851502d501260248e07071a383a024c3a7073637f201fc1ad00a500ee3ce85cd0b6a0a04002801b07d200d40808003004612e402481990ac2007431a899514fe25940fd40018002025414e82a1192d00e603c875d010100b600d8934805725e406982bf054a3562008c07303f50036132876909760b6c7b18e0d03b60aac0518fc31d1602340378fcd0a1e00b426386ab001a3f5c48c8183043a091c74b8f37009e004443880b5116e04ec05e4011809e1b5c0ed912103b20ee413e81571f5a0dc41b9891c801b0aac7e1808d1f9a1aac3c4803903aa04f42978e97025e1a14344800d002200ec1c2807f116a105c1dc84a920ca448479b821711e20c74725802b1fa900e628784c703b608741238f370dae00e437a87930f1602f445a84a90d0609f40ec40398a1e240448188b7107e2e7405b8074804300fc00180210152012c0ea80f68043008400d82e3004200fc001801b096e03945c5804b04c6019418b85ed0f6619ec652859f0239008604280030cae00fc00d88890bce17b401c86c700ba00843fa405d800619ac25b84890106060201fc0c900ba1a1401f821b06ae1a1c0108d250fe500fe08d805d00361a1c053803f04c6086c2428489007e006c02e8687014e34440018069023a006c36086cb0142096c0f98151011202742988a8504f22a6a044c4d1031e0312034c06909121a34343868508ea000c30f87f1178618c43f9874f0d860474142866d03e6054c2688088814f344400180651742268201fcd110006006c01f819700ca2e8201fc05d0d761b1c04284750006006c3d184bf0b2e122401f405d8026006c262805d11be029c00180390036252a053c0650006031c01cc039014e1f4c3f9405d80ba021400d826300cb344400181950ff21224111405d80ba00843f9405d800607246af84750036196433c80c501b21bf4361805d048e0192064c5ed1abd02ee228800680d317d42f380bb00d2061c31f862d034a16d42dd8f4e80d301a44c585908177258412c81450c5a18fc11d408d91f6051201fc08101d60234064803f060e1f0c44e408d81d602343e1803f019a0aac05d408d811a0aac07140bb857a38aa043c08701760af41eb87bf0f863c4a03cc85d00f20aac1528dc880cf1c4c340806681d328741758c2880cf443403381c5205640e2046c08d1c11038616082c3020a34f206cc6fd026901962f585ef00c9034e69b82ad1a85032607480cc802b036406980030036021413180a5171603240258613002a00a408e87690eba0c5c07040159716012c25b81e30006006c0728195062e062438d8d09002a0c4c247811d001e007c572904b1a5503963fc87cf0fed03261338956814b02944454081845e020415580c881c73adc6ec82bd1ebd034e06980d98006006c45c82e281a7034c1a980031172006c32c80d90a12098c0d483170322038407d87270e4a410c5ad86ef0c25036632c80d306a6000c45c801b0a12098c0d4819101f61a1c34b90430f36184c3e0875701b103867138feb057a3c5206ccf171c520af47f640d381a6000c06c8119015e031206cc0031172031a066cd9d1b360a946d040c9854a3712041c19d086a020a063c01b04c502ee05d8e250f7e382a05dc7bd11e5028604380a105860aac640404188561eec02040a982b2000a052c17d1c1a0af477940a1814237641568e0c8143028415687c31c4502863e18de0811b37641528dbc810f3d647e087bd1f8d020e0ce81a704160462040c0831bc101fe297813d00221f9a03ec1770d122412036c259010d016607a800280ab041c001401d867a007201ac03504e1010e0dd800280831984164403f819228f44f480cd141900be4db802f1d6e)) (q (ReplayFast.packedGroup 6 0x1c00181c100561e8a000c029000e35ac00586170002003c0108015003e070400240018052002400080070022009c30b8d6b1022000c00d814d02ea1d64009401190220072006c029001e0026408800c800b00040028009027207da005cd5f000d000600080170052000400c800b0002070c00880011ad6008a005c00103960062000c8190002002a00bc001002d008e0008aac80330004589401198d600060038d6b0182000400888191022009400140018046197c00c80070cb235ac5c5800100090046031801103820032011c023000d0006023800080131964004402d9ad6001a011c5a5004500ae2cf8022802718240094009801240d40114029831a031400340198032156a011c2890045009e30e8008804b0704007400380060a62011c003065d00860018c3c803f000c620401d800630fa00dc0031885005e0018c3a802b000c550401180062a8a007c003161100360018b0a8017000c4088c388013002c40c80088017002440f8c5c8013000c17340078b22000e004800b06be007400a800900160d7c00390a1010a003c00680110956009c12884790d72000c00d805707e608a2007c00900160d7c00a8007004e003c1898412801f00544ca400b802a008c00b40098012000c00a8007001611ec1478017031235344ca400b802a001c0048003132a11fc5998907062625943d788e70481002600480211ad6030400f40098016021400480068017002c00740238022265200ec01d0005007e0d9806b04d90046010847f000d002e00a8007001625944ca400b8016001c008800d000611e403e800480030004014401d8002088200dc00101490066000850a801f0004131400d800212fa005c00b0002001c2608001000611ec040808a800f00040068003000e11442258c28801b003400080bb000500360068019153a009c0748019001a2a740c6867d019d00360e280010006003400786fd0a5e016425f848b1329003e001800f1609003600d80190019003e225800e801b00040018b050d022f9400681cf143a175406a8185177a0d7c0478b47042607a41008eae80370004042801909222c1200cc0010006112c003401780021302009c57d0a7213cc2d9864f09a60102008c00100d9003e0008006801b0004248400b80021312004c00120dd00160d1800180b60004080800311f6008c0028f431cee08f40cc40058202115c0018001000a004c00d8151036a03bc1b7800b096626b44cf80b30d8e0024002815b0ede08ca005c0090002000c00580050032014c107800c8013040402d84b9000205140028019001e0d7c0308008801f040425c8019004600040a281c7011a3a2c00d865f0022003c068855c8023040425c805b0032008c000808d03321b9a007c01b0049002648c81d500fe0122000c05b04e2040400480050972007400484b30002021432f800f03564472007c009096602fc3db82310002115c00d804b073a07fc88e8009096612e433585f30f6a057c389804f02aa34c2000c1a1033e19ac00480050036040422b84b9096600740008b7d0e2207d40778035017e017c80d86b5083a0e6475e87730bb500261388005001200b404c80050012006400e4009820212d402d800f0012004400282db104a00dc1c6838b0776005c0934011800a0c32004c4570012016c25a815f1cee058c3c380ac801312d4007801b06a60d7c22b80110012007c0af88af004b080c0a1401f88ae00440118005003619d45748251019e09e40e7801f150216bc0a187251edd007e22b8005003611244d2837b061a127c2d74009896a0d4c22b801106be003c002801b00120c3416d8825006e0e2c1dd80170cea2ba412880cf08d2073c13c8c8d0e4a3afa00bc02300360a040da81991ced0046002801b133e03bc4ca8133036a057c4934009801e001403d812705b60e34412400584e20014004800f809a0402004c02d00b6001405c84b503de06540b6801300ca089c3fb80db0cc617b41ab8631035e008c6ab855f09ba0f4a002c10100b6001422b81e500121b74042865f034a0b3c01d84b3002602cc10886c5001e12cc22b84091bfe179410380910c0d003e0028457059e0024259801b01de004c05986bb0d0a1b74042865f034a079400790d9003e005c0da836f0022012c1b1821910be0e72008c005010a197c38a845702da0b3c00484b30126004c05986c50d76084434486dd034a00ec09c81e5001e436404f85410b7a181c2f6900500ee03c400881eb004a3df46f48a750079009615987731221004676287731dc5002600c800588ae001400484b3002212040fe814900ba23ec03a8022802305fc1068148800b115c0b6879d000a16d432e813f01f6007c48780110056221c3e880950045004600583e5007601c2004c45700220684004802f0045002600884c3004a115c0b6801b0062032c01c81710d9a00fc0d781a70156010c0d88009006601443c881ed164900ce009840900ce00cc01184e300e9010e7168d9b057638d201cc45702da004c00d81fd203601bc1088407012e1e1c25581e9007d00462618457002223ec165807310a6012a008c07109c2032c06f8069073606b436681fd0022102432e8066805f05b4129402d88ae0402015c0fb1d3a05b41054029834624b40d440159ad600ac00180150896114400d8961005a104c34080210052) (ReplayFast.packedGroup 1 0x148007001235ac0008005000500260048001903e0002001c003158900260018b28800b070c000400390320006016800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26727 : (runProg 6 (evenMask 217) (s26727,get4 s26727 0) p26727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h70 h78 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3267 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z4805,Z941,Z941⟩,⟨(R u26 Z1428 26),(R Z5699 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2240 107),(R Z6984 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z175,Z3525,Z175,Z175⟩,⟨Z1064,Z4969,Z1064,Z1064⟩,⟨Z1603,Z5856,Z1603,Z1603⟩,⟨(R u49 Z2495 49),Z7225,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3794,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1162,Z5263,Z1162,Z1162⟩,⟨Z1833,Z6528,Z1833,Z1833⟩,⟨(R (R Z2679 u120 120) u124 124),Z7458,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4508 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1302 u90 90),Z5456,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u56 Z2055 56),Z6851,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2924 113),Z7641,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3283 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R Z4865 u124 124),Z991,Z991⟩,⟨Z1492,Z5738,Z1492,Z1492⟩,⟨(R u107 Z2277 107),(R Z7025 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,(R Z5018 u124 124),Z1098,Z1098⟩,⟨Z1625,(R Z6066 u70 70),Z1625,Z1625⟩,⟨(R u113 Z2520 113),Z7398,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3873,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1183,Z5302,Z1183,Z1183⟩,⟨Z1873,Z6735,Z1873,Z1873⟩,⟨Z2734,Z7498,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z716 78),(R Z4612 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1320 26),Z5494,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2086,(R Z6892 u70 70),Z2086,Z2086⟩,⟨(R (R Z2997 u90 90) u126 126),Z7674,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1007,(R Z4891 u124 124),Z1007,Z1007⟩,⟨Z1515,(R Z5776 u124 124),Z1515,Z1515⟩,⟨(R u109 Z2325 109),Z7112,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3653,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1114,(R Z5049 u126 126),Z1114,Z1114⟩,⟨(R (R Z1675 u80 80) u128 128),Z6308,(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨(R u113 Z2552 113),Z7420,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4088,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1207,(R Z5361 u126 126),Z1207,Z1207⟩,⟨Z1943,Z6788,Z1943,Z1943⟩,⟨Z2807,Z7536,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z782 16),(R Z4703 u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1371,Z5543,Z1371,Z1371⟩,⟨Z2176,(R Z6938 u70 70),Z2176,Z2176⟩,⟨Z3067,Z7736,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,Z4938,Z1030,Z1030⟩,⟨Z1583,(R Z5816 u126 126),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7165,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z343,Z3715,Z343,Z343⟩,⟨(R Z1146 u70 70),(R Z5219 u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1772,Z6426,Z1772,Z1772⟩,⟨(R u113 Z2605 113),Z7438,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4252,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1248,(R Z5406 u126 126),Z1248,Z1248⟩,⟨(R Z1994 u70 70),Z6823,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2847 56),Z7592,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4750,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R Z6966 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3173 64),Z7783,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3271 64),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z960,Z4812,Z960,Z960⟩,⟨Z1445,(R Z5706 u124 124),Z1445,Z1445⟩,⟨(R u43 Z2244 43),(R Z6992 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z181,Z3557,Z181,Z181⟩,⟨Z1070,Z4991,Z1070,Z1070⟩,⟨Z1607,(R (R Z5866 u124 124) u126 126),Z1607,Z1607⟩,⟨(R u113 Z2508 113),Z7236,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨Z1166,(R Z5274 u124 124),Z1166,Z1166⟩,⟨Z1847,Z6620,Z1847,Z1847⟩,⟨(R u49 Z2687 49),Z7472,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4542 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1308 26),Z5465,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2061 56),Z6857,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,Z7649,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,Z4869,Z995,Z995⟩,⟨Z1498,(R Z5745 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2312 45),(R Z7032 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3596,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1102,(R Z5027 u126 126),Z1102,Z1102⟩,⟨Z1636,(R Z6086 u70 70),Z1636,Z1636⟩,⟨(R u49 Z2524 49),Z7402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3879,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1187,(R (R Z5310 u124 124) u126 126),Z1187,Z1187⟩,⟨Z1879,Z6740,Z1879,Z1879⟩,⟨Z2754,Z7508,Z2754,Z2754⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4644 u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1324 26),(R Z5501 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2096 u120 120),(R Z6905 u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3015 43),Z7688,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,Z4897,Z1017,Z1017⟩,⟨Z1519,Z5782,Z1519,Z1519⟩,⟨Z2329,Z7128,Z2329,Z2329⟩⟩,⟨⟨Z310,Z3672,Z310,Z310⟩,⟨Z1125,(R Z5056 u126 126),Z1125,Z1125⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6336,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),Z7425,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4111 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u56 Z1217 56),Z5372,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1964,Z6797,Z1964,Z1964⟩,⟨Z2833,Z7568,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4722 u124 124) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1387,(R Z5564 u126 126),Z1387,Z1387⟩,⟨Z2196,(R Z6943 u70 70),Z2196,Z2196⟩,⟨Z3105,Z7744,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z156,Z3491,Z156,Z156⟩,⟨Z1034,Z4944,Z1034,Z1034⟩,⟨Z1587,(R Z5826 u126 126),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7191,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z349,Z3724,Z349,Z349⟩,⟨Z1150,Z5224,Z1150,Z1150⟩,⟨Z1778,Z6442,Z1778,Z1778⟩,⟨(R u113 Z2617 113),Z7442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4338,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1252 u120 120),(R (R Z5415 u124 124) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2026,Z6831,Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7600,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4781 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1413,(R Z5669 u124 124),Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R Z6971 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3220 64),Z7789,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u56 Z3275 56) 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4844,Z982,Z982⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5722 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R Z7001 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z1089,Z4997,Z1089,Z1089⟩,⟨Z1612,Z5978,Z1612,Z1612⟩,⟨(R u113 Z2512 113),Z7244,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3858,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1175,(R Z5289 u124 124),Z1175,Z1175⟩,⟨Z1856,Z6696,Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z7479,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4568,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1312 26),Z5475,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u56 Z2068 56),Z6870,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u26 Z2959 26),Z7655,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z4874 u126 126),Z999,Z999⟩,⟨Z1503,(R Z5752 u126 126),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z7073,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1106,Z5036,Z1106,Z1106⟩,⟨(R u64 (R u16 Z1644 16) 64),Z6140,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u49 Z2528 49),Z7409,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1191,(R Z5324 u124 124),Z1191,Z1191⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,⟨(R Z2783 u120 120),Z7522,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4668 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1329 26),(R Z5508 u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2101 u120 120),(R Z6913 u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3041 107),Z7703,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,Z4921,Z1021,Z1021⟩,⟨(R u26 Z1537 26),Z5789,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2335 45),Z7138,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z328,Z3683,Z328,Z328⟩,⟨Z1132,Z5199,Z1132,Z1132⟩,⟨Z1731,Z6356,Z1731,Z1731⟩,⟨Z2575,Z7429,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z531 43),Z4120,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1230,Z5384,Z1230,Z1230⟩,⟨Z1975,Z6808,Z1975,Z1975⟩,⟨(R Z2837 u120 120),Z7573,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z796 16),Z4735,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1391,(R Z5574 u124 124),Z1391,Z1391⟩,⟨Z2202,(R Z6950 u70 70),Z2202,Z2202⟩,⟨(R u109 Z3143 109),Z7759,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z1039,(R Z4950 u126 126),Z1039,Z1039⟩,⟨Z1591,(R Z5837 u126 126),Z1591,Z1591⟩,⟨(R u64 (R u16 Z2455 16) 64),Z7198,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1154,Z5247,Z1154,Z1154⟩,⟨Z1782,Z6464,Z1782,Z1782⟩,⟨(R u56 Z2647 56),Z7448,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z589,Z4384,Z589,Z589⟩,⟨(R u26 Z1257 26),Z5423,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2041,Z6839,Z2041,Z2041⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7614,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z922,Z4787,Z922,Z922⟩,⟨(R u26 Z1417 26),(R Z5684 u124 124),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2232 107),(R Z6975 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,Z7813,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z3279 56) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4854,Z986,Z986⟩,⟨Z1468,(R Z5730 u126 126),Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R Z7005 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z191,Z3574,Z191,Z191⟩,⟨Z1094,Z5007,Z1094,Z1094⟩,⟨Z1616,(R Z6044 u70 70),Z1616,Z1616⟩,⟨(R u113 Z2516 113),Z7255,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z385,Z3863,Z385,Z385⟩,⟨Z1179,(R Z5296 u126 126),Z1179,Z1179⟩,⟨Z1863,(R Z6719 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4580 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1316 26),(R Z5485 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2079,Z6879,Z2079,Z2079⟩,⟨(R (R Z2993 u124 124) u126 126),Z7663,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,(R Z4881 u126 126),Z1003,Z1003⟩,⟨Z1509,(R Z5765 u124 124),Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z7086,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3635,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1110,(R Z5044 u124 124),Z1110,Z1110⟩,⟨Z1662,Z6298,Z1662,Z1662⟩,⟨(R u49 Z2532 49),Z7414,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,(R Z4044 u126 126),Z459,Z459⟩,⟨Z1200,(R Z5338 u126 126),Z1200,Z1200⟩,⟨(R u45 Z1892 45),Z6781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z7531,Z2787,Z2787⟩⟩,⟨⟨(R Z772 u80 80),(R Z4698 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1360,Z5531,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6934 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3047 u124 124),Z7721,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,Z4928,Z1026,Z1026⟩,⟨(R u78 Z1553 78),(R Z5804 u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7142,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨(R Z1142 u70 70),Z5207,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1756,Z6410,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4242 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1238,(R Z5394 u124 124),Z1238,Z1238⟩,⟨Z1990,Z6814,Z1990,Z1990⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7580,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1400,Z5580,Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R Z6961 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3151 109),Z7772,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z166,Z3517,Z166,Z166⟩,⟨Z1044,Z4961,Z1044,Z1044⟩,⟨Z1599,(R Z5851 u124 124),Z1599,Z1599⟩,⟨(R (R Z2485 u80 80) u128 128),Z7215,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z357,Z3769,Z357,Z357⟩,⟨Z1158,(R Z5255 u124 124),Z1158,Z1158⟩,⟨(R u107 Z1815 107),Z6494,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7453,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z606,Z4496,Z606,Z606⟩,⟨Z1292,Z5430,Z1292,Z1292⟩,⟨Z2048,Z6844,Z2048,Z2048⟩,⟨Z2893,Z7633,Z2893,Z2893⟩⟩,⟨⟨Z932,Z4794,Z932,Z932⟩,⟨(R u26 Z1424 26),Z5693,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2236 107),(R Z6979 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3262 u128 128),Z7828,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3268 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z957,Z4806,Z957,Z957⟩,⟨(R u26 Z1429 26),(R Z5700 u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2241 107),(R Z6987 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z176,Z3543,Z176,Z176⟩,⟨Z1065,Z4974,Z1065,Z1065⟩,⟨Z1604,(R (R Z5860 u124 124) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2505 49),Z7227,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3799,Z363,Z363⟩,⟨Z1163,(R Z5265 u124 124),Z1163,Z1163⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,⟨(R (R Z2680 u120 120) u124 124),Z7459,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4516,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1304 u90 90),Z5459,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2056,Z6852,Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z7645,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u56 Z3284 56) 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R Z4866 u126 126),Z992,Z992⟩,⟨Z1493,(R Z5740 u124 124),Z1493,Z1493⟩,⟨(R Z2294 u124 124),(R Z7027 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,(R Z5019 u126 126),Z1099,Z1099⟩,⟨Z1627,(R Z6070 u70 70),Z1627,Z1627⟩,⟨(R u113 Z2521 113),Z7399,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3875,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1184,(R Z5304 u124 124),Z1184,Z1184⟩,⟨Z1875,Z6736,Z1875,Z1875⟩,⟨(R u56 Z2748 56),Z7502,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4616 u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1321 26),(R Z5496 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2088,(R Z6895 u70 70),Z2088,Z2088⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7678,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,(R Z4892 u126 126),Z1008,Z1008⟩,⟨Z1516,(R Z5777 u126 126),Z1516,Z1516⟩,⟨(R u109 Z2326 109),Z7114,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3654,Z300,Z300⟩,⟨Z1115,Z5050,Z1115,Z1115⟩,⟨(R (R Z1676 u80 80) u128 128),Z6310,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),Z7421,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4096,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u56 Z1211 56),Z5362,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,Z6789,Z1956,Z1956⟩,⟨Z2828,Z7552,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z783 16),(R Z4704 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1381,Z5546,Z1381,Z1381⟩,⟨Z2177,(R Z6940 u70 70),Z2177,Z2177⟩,⟨(R u64 Z3070 64),Z7737,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4940,Z1031,Z1031⟩,⟨Z1584,Z5818,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7188,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z346,Z3716,Z346,Z346⟩,⟨(R Z1147 u70 70),(R Z5220 u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z7439,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4294,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1249 u120 120),(R Z5409 u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1995 u70 70),Z6824,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7593,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1409,(R Z5660 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R Z6967 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3176,Z7784,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3272 56) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z4821,Z962,Z962⟩,⟨Z1447,(R Z5707 u126 126),Z1447,Z1447⟩,⟨(R u43 Z2245 43),(R Z6996 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z184,Z3559,Z184,Z184⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨Z1608,(R Z5867 u124 124),Z1608,Z1608⟩,⟨(R u113 Z2509 113),Z7238,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3830,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1167,(R Z5275 u126 126),Z1167,Z1167⟩,⟨Z1849,Z6660,Z1849,Z1849⟩,⟨(R u49 Z2688 49),Z7474,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4544 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1309 26),(R Z5470 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u56 Z2063 56),Z6863,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2950 26),Z7650,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z996,Z4870,Z996,Z996⟩,⟨Z1499,Z5746,Z1499,Z1499⟩,⟨(R u109 Z2313 109),Z7069,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3598,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1103,(R Z5033 u124 124),Z1103,Z1103⟩,⟨(R u16 Z1637 16),(R Z6088 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),Z7405,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1188,(R Z5311 u124 124),Z1188,Z1188⟩,⟨Z1880,Z6742,Z1880,Z1880⟩,⟨Z2759,Z7510,Z2759,Z2759⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4661 u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1325 26),Z5502,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2098 u120 120),(R Z6906 u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3018 43),Z7692,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨Z1018,(R (R Z4901 u124 124) u126 126),Z1018,Z1018⟩,⟨(R u26 Z1524 26),(R (R Z5786 u124 124) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2330 45),Z7133,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z314,Z3675,Z314,Z314⟩,⟨Z1126,Z5194,Z1126,Z1126⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6342,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z7426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4112 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u56 Z1219 56),Z5377,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1966,Z6800,Z1966,Z1966⟩,⟨(R Z2834 u120 120),Z7569,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4724 u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1388,(R Z5569 u124 124),Z1388,Z1388⟩,⟨Z2197,(R Z6944 u70 70),Z2197,Z2197⟩,⟨(R u45 Z3108 45),Z7749,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z1036,Z4946,Z1036,Z1036⟩,⟨Z1588,(R Z5830 u126 126),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7192,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z350,Z3733,Z350,Z350⟩,⟨Z1151,Z5230,Z1151,Z1151⟩,⟨Z1779,Z6452,Z1779,Z1779⟩,⟨Z2628,Z7444,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z577 16),Z4340,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1253 u120 120),(R Z5416 u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2028,Z6833,Z2028,Z2028⟩,⟨(R u56 Z2853 56),Z7601,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u26 Z900 26),(R Z4782 u126 126),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u26 Z1414 26),(R Z5670 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2228 107),(R Z6972 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,Z7791,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3276 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R Z4846 u124 124),Z983,Z983⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5723 u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z7002 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z188,Z3569,Z188,Z188⟩,⟨Z1090,(R Z4999 u124 124),Z1090,Z1090⟩,⟨Z1613,Z6006,Z1613,Z1613⟩,⟨(R u113 Z2513 113),Z7246,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3859,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1176,(R Z5290 u126 126),Z1176,Z1176⟩,⟨Z1858,(R Z6713 u70 70),Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z7481,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4570,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1313 26),(R Z5478 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u56 Z2069 56),Z6871,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u26 Z2962 26),Z7656,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,Z4876,Z1000,Z1000⟩,⟨Z1504,Z5755,Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z7076,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3620,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1107,(R Z5039 u124 124),Z1107,Z1107⟩,⟨Z1652,Z6160,Z1652,Z1652⟩,⟨(R u49 Z2529 49),Z7411,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1192,(R Z5325 u126 126),Z1192,Z1192⟩,⟨Z1887,Z6760,Z1887,Z1887⟩,⟨(R (R Z2784 u120 120) u126 126),Z7523,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z750,(R Z4682 u124 124),Z750,Z750⟩,⟨(R u26 Z1330 26),Z5521,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6915 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z7708,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1022,Z4922,Z1022,Z1022⟩,⟨(R Z1543 u14 14),Z5791,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2337 45),Z7139,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z329,Z3684,Z329,Z329⟩,⟨Z1134,Z5203,Z1134,Z1134⟩,⟨Z1742,Z6372,Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z7430,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4212,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1232,(R Z5387 u124 124),Z1232,Z1232⟩,⟨Z1981,Z6809,Z1981,Z1981⟩,⟨(R Z2838 u120 120),Z7574,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z797 16),Z4737,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1397,(R Z5575 u126 126),Z1397,Z1397⟩,⟨Z2203,(R Z6955 u70 70),Z2203,Z2203⟩,⟨(R u109 Z3145 109),Z7761,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z1040,Z4951,Z1040,Z1040⟩,⟨Z1592,(R Z5840 u124 124),Z1592,Z1592⟩,⟨(R Z2482 u128 128),Z7200,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1155,Z5248,Z1155,Z1155⟩,⟨(R u43 Z1789 43),Z6478,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z7449,Z2648,Z2648⟩⟩,⟨⟨Z593,Z4392,Z593,Z593⟩,⟨(R u26 Z1258 26),Z5426,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2043,Z6840,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7621,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z925,Z4788,Z925,Z925⟩,⟨Z1421,(R Z5685 u126 126),Z1421,Z1421⟩,⟨(R u107 Z2233 107),(R Z6976 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),Z7819,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3280 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z4856 u124 124),Z988,Z988⟩,⟨Z1471,Z5731,Z1471,Z1471⟩,⟨(R u107 Z2272 107),(R Z7006 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z192,Z3575,Z192,Z192⟩,⟨Z1095,(R Z5009 u124 124),Z1095,Z1095⟩,⟨Z1617,(R Z6050 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2517 113),Z7263,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨Z1180,Z5298,Z1180,Z1180⟩,⟨Z1866,(R Z6721 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2720 113),Z7492,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4582 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1317 26),(R Z5486 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2080,(R Z6886 u70 70),Z2080,Z2080⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7665,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z4884,Z1004,Z1004⟩,⟨Z1510,(R Z5766 u126 126),Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z7092,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3639,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1111,(R Z5045 u126 126),Z1111,Z1111⟩,⟨(R Z1672 u80 80),Z6302,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2549 113),Z7415,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4048,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1201,Z5339,Z1201,Z1201⟩,⟨(R u109 Z1918 109),Z6782,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2795 56),Z7533,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4700 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1361,Z5537,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6935 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3057 64),Z7723,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1027,Z4932,Z1027,Z1027⟩,⟨(R u78 Z1559 78),(R Z5805 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2360 109),Z7159,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z335,Z3710,Z335,Z335⟩,⟨Z1143,Z5208,Z1143,Z1143⟩,⟨Z1768,Z6414,Z1768,Z1768⟩,⟨(R u113 Z2602 113),Z7435,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4244 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1239,(R Z5395 u126 126),Z1239,Z1239⟩,⟨(R Z1991 u70 70),Z6819,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2844 56),Z7584,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4746,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1401,(R (R Z5584 u124 124) u126 126),Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z6962 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3153 u126 126),Z7773,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z167,Z3519,Z167,Z167⟩,⟨Z1045,(R Z4963 u124 124),Z1045,Z1045⟩,⟨Z1600,(R Z5852 u126 126),Z1600,Z1600⟩,⟨(R (R Z2486 u80 80) u128 128),Z7216,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z358 16),Z3773,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1159,(R Z5256 u126 126),Z1159,Z1159⟩,⟨(R u107 Z1819 107),Z6520,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7455,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z607,(R Z4502 u124 124),Z607,Z607⟩,⟨Z1293,Z5449,Z1293,Z1293⟩,⟨Z2049,Z6845,Z2049,Z2049⟩,⟨(R u49 Z2902 49),Z7634,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4796 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1425 26),(R Z5695 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2237 107),(R Z6980 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3263,Z7844,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u56 Z3269 56) 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z4810 u124 124),Z958,Z958⟩,⟨Z1433,Z5701,Z1433,Z1433⟩,⟨Z2242,(R Z6988 u70 70),Z2242,Z2242⟩⟩,⟨⟨Z178,Z3546,Z178,Z178⟩,⟨Z1067,(R Z4976 u124 124),Z1067,Z1067⟩,⟨Z1605,(R Z5861 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2506 113),Z7228,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3810,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1164,(R Z5266 u126 126),Z1164,Z1164⟩,⟨Z1840,Z6562,Z1840,Z1840⟩,⟨Z2681,Z7464,Z2681,Z2681⟩⟩,⟨⟨Z615,Z4534,Z615,Z615⟩,⟨(R Z1305 u90 90),(R Z5461 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u56 Z2057 56),Z6853,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),Z7647,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4867,Z993,Z993⟩,⟨Z1494,(R Z5741 u126 126),Z1494,Z1494⟩,⟨(R u45 Z2297 45),(R Z7029 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,Z5023,Z1100,Z1100⟩,⟨(R u64 Z1629 64),(R Z6072 u70 70),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,Z7400,Z2522,Z2522⟩⟩,⟨⟨(R Z402 u70 70),Z3876,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1185,(R Z5305 u126 126),Z1185,Z1185⟩,⟨Z1876,Z6738,Z1876,Z1876⟩,⟨(R u56 Z2749 56),Z7503,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4624,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1322 26),(R Z5497 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2090,(R Z6902 u70 70),Z2090,Z2090⟩,⟨(R u43 Z3005 43),Z7682,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z4895 u124 124),Z1009,Z1009⟩,⟨Z1517,(R Z5780 u124 124),Z1517,Z1517⟩,⟨(R u109 Z2327 109),Z7125,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z308,Z3656,Z308,Z308⟩,⟨Z1122,(R (R Z5054 u124 124) u126 126),Z1122,Z1122⟩,⟨(R (R Z1677 u80 80) u128 128),Z6320,(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),Z7423,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4109 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u56 Z1214 56),Z5368,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1959,Z6794,Z1959,Z1959⟩,⟨Z2830,Z7559,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z784 16),Z4706,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1383,(R Z5548 u124 124),Z1383,Z1383⟩,⟨Z2178,(R Z6941 u70 70),Z2178,Z2178⟩,⟨(R u64 Z3071 64),Z7738,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨Z1032,Z4941,Z1032,Z1032⟩,⟨Z1585,(R Z5821 u126 126),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7189,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z347,Z3721,Z347,Z347⟩,⟨Z1148,Z5221,Z1148,Z1148⟩,⟨Z1775,Z6434,Z1775,Z1775⟩,⟨(R u113 Z2614 113),Z7440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z559,(R Z4304 u124 124),Z559,Z559⟩,⟨(R Z1250 u120 120),(R Z5410 u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2017,Z6825,Z2017,Z2017⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7595,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4774,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1411,(R Z5661 u126 126),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z6968 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3183,Z7787,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u56 Z3273 56) 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R Z4823 u124 124),Z967,Z967⟩,⟨Z1456,(R Z5714 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2246 43),(R Z6997 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z185,Z3563,Z185,Z185⟩,⟨Z1077,Z4994,Z1077,Z1077⟩,⟨Z1610,(R Z5868 u126 126),Z1610,Z1610⟩,⟨(R u113 Z2510 113),Z7239,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3835,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1168,(R Z5282 u124 124),Z1168,Z1168⟩,⟨Z1850,Z6693,Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z7475,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4546 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1310 26),(R Z5471 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u56 Z2065 56),Z6864,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u26 Z2956 26),Z7653,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z4871,Z997,Z997⟩,⟨Z1500,(R (R Z5750 u124 124) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z7070,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3606,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1104,(R Z5034 u126 126),Z1104,Z1104⟩,⟨(R u16 Z1642 16),Z6118,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨Z1189,(R Z5312 u126 126),Z1189,Z1189⟩,⟨Z1881,Z6751,Z1881,Z1881⟩,⟨(R (R Z2781 u120 120) u126 126),Z7517,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4663 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1326 26),(R (R Z5506 u124 124) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2099 u120 120),(R Z6907 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3019 43),Z7693,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R Z4902 u124 124),Z1019,Z1019⟩,⟨(R u26 Z1526 26),(R Z5787 u124 124),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2332 45),Z7134,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z320,Z3680,Z320,Z320⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6344,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z7427,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4114 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1222,(R Z5379 u124 124),Z1222,Z1222⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z7570,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4728 u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1389,(R Z5570 u126 126),Z1389,Z1389⟩,⟨Z2200,(R Z6946 u70 70),Z2200,Z2200⟩,⟨(R u45 Z3115 45),Z7750,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z159,Z159⟩,⟨Z1037,Z4947,Z1037,Z1037⟩,⟨Z1589,(R (R Z5835 u124 124) u126 126),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7193,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z351,Z3737,Z351,Z351⟩,⟨Z1152,(R Z5232 u124 124),Z1152,Z1152⟩,⟨Z1780,Z6456,Z1780,Z1780⟩,⟨(R u56 Z2645 56),Z7445,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z579,(R Z4360 u124 124),Z579,Z579⟩,⟨Z1254,(R Z5417 u126 126),Z1254,Z1254⟩,⟨Z2032,Z6835,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7602,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z906,Z4783,Z906,Z906⟩,⟨(R u26 Z1415 26),(R Z5678 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2229 107),(R Z6973 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3248,Z7792,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3277 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z4847 u126 126),Z984,Z984⟩,⟨(R (R Z1465 u90 90) u124 124),Z5727,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z7003 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z1091,(R Z5000 u126 126),Z1091,Z1091⟩,⟨Z1614,Z6008,Z1614,Z1614⟩,⟨(R u113 Z2514 113),Z7248,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z372,Z3861,Z372,Z372⟩,⟨Z1177,Z5291,Z1177,Z1177⟩,⟨Z1859,(R Z6714 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z7483,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4572,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1314 26),(R Z5479 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2076,Z6872,Z2076,Z2076⟩,⟨(R u26 Z2965 26),Z7657,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z4878,Z1001,Z1001⟩,⟨Z1506,(R Z5758 u124 124),Z1506,Z1506⟩,⟨(R u109 Z2319 109),Z7078,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z251,Z3632,Z251,Z251⟩,⟨Z1108,(R Z5040 u126 126),Z1108,Z1108⟩,⟨Z1653,Z6182,Z1653,Z1653⟩,⟨(R u49 Z2530 49),Z7412,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1193,Z5332,Z1193,Z1193⟩,⟨Z1888,Z6779,Z1888,Z1888⟩,⟨(R Z2785 u126 126),Z7526,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z764,(R Z4684 u124 124),Z764,Z764⟩,⟨(R u26 Z1331 26),Z5522,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6932 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),Z7710,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z4925,Z1023,Z1023⟩,⟨Z1547,(R Z5794 u126 126),Z1547,Z1547⟩,⟨(R u109 Z2356 109),Z7140,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z331,Z3688,Z331,Z331⟩,⟨Z1136,(R Z5205 u124 124),Z1136,Z1136⟩,⟨Z1754,Z6402,Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z7431,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1233,(R Z5388 u126 126),Z1233,Z1233⟩,⟨Z1983,Z6810,Z1983,Z1983⟩,⟨Z2839,Z7576,Z2839,Z2839⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z4739,(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1398,(R Z5578 u124 124),Z1398,Z1398⟩,⟨Z2204,(R Z6959 u70 70),Z2204,Z2204⟩,⟨(R u109 Z3147 109),Z7763,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z164,Z3503,Z164,Z164⟩,⟨Z1041,Z4952,Z1041,Z1041⟩,⟨Z1593,(R Z5841 u126 126),Z1593,Z1593⟩,⟨(R Z2483 u80 80),Z7210,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 Z355 16),Z3765,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1156,Z5252,Z1156,Z1156⟩,⟨(R u43 Z1792 43),Z6480,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2652,Z7450,Z2652,Z2652⟩⟩,⟨⟨Z599,Z4470,Z599,Z599⟩,⟨(R u26 Z1261 26),(R Z5428 u124 124),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2044,Z6842,Z2044,Z2044⟩,⟨(R u56 Z2859 56),Z7623,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z930 u90 90),Z4789,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1422,Z5686,Z1422,Z1422⟩,⟨(R u107 Z2234 107),(R Z6977 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u128 128),Z7823,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u56 Z3281 56) 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4857 u126 126),Z989,Z989⟩,⟨Z1477,(R Z5735 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z7012 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z193,Z3578,Z193,Z193⟩,⟨Z1096,(R Z5010 u126 126),Z1096,Z1096⟩,⟨Z1618,(R Z6054 u70 70),Z1618,Z1618⟩,⟨(R u113 Z2518 113),Z7270,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z389,Z3866,Z389,Z389⟩,⟨Z1181,(R Z5300 u124 124),Z1181,Z1181⟩,⟨Z1869,(R Z6722 u70 70),Z1869,Z1869⟩,⟨(R u113 Z2725 113),Z7496,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4584 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1318 26),(R Z5491 u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2082,(R Z6888 u70 70),Z2082,Z2082⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7668,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z4886 u124 124),Z1005,Z1005⟩,⟨Z1513,(R Z5771 u124 124),Z1513,Z1513⟩,⟨(R u109 Z2323 109),Z7098,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨Z1112,Z5046,Z1112,Z1112⟩,⟨(R Z1673 u128 128),Z6304,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2550 113),Z7418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4054,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1203,Z5352,Z1203,Z1203⟩,⟨(R u109 Z1925 109),Z6784,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2796 56),Z7534,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4701 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1362,(R Z5540 u126 126),Z1362,Z1362⟩,⟨Z2155,(R Z6936 u70 70),Z2155,Z2155⟩,⟨(R u64 Z3063 64),Z7728,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R Z4934 u124 124),Z1028,Z1028⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5814 u124 124) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7161,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z336,Z3712,Z336,Z336⟩,⟨(R Z1144 u70 70),Z5210,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1769,Z6418,Z1769,Z1769⟩,⟨(R u113 Z2603 113),Z7436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4246 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1241,(R Z5400 u124 124),Z1241,Z1241⟩,⟨(R Z1992 u70 70),Z6820,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7586,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4748 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1403,(R Z5585 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2217 43),(R Z6963 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u64 Z3169 64),Z7778,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z172,Z3521,Z172,Z172⟩,⟨Z1046,(R Z4964 u126 126),Z1046,Z1046⟩,⟨Z1601,(R Z5854 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2490 49),Z7217,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,⟨Z1160,Z5257,Z1160,Z1160⟩,⟨(R u107 Z1828 107),Z6526,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2677 u120 120),Z7456,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z611,(R Z4504 u124 124),Z611,Z611⟩,⟨Z1299,(R Z5451 u124 124),Z1299,Z1299⟩,⟨Z2050,Z6846,Z2050,Z2050⟩,⟨Z2916,Z7636,Z2916,Z2916⟩⟩,⟨⟨(R Z934 u90 90),(R Z4797 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1426 26),(R Z5696 u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2238 107),(R Z6982 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3265 64),Z7846,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3270 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z959,(R Z4811 u126 126),Z959,Z959⟩,⟨Z1444,(R (R Z5705 u124 124) u126 126),Z1444,Z1444⟩,⟨(R u43 Z2243 43),(R Z6990 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z179,Z3555,Z179,Z179⟩,⟨Z1068,(R Z4977 u126 126),Z1068,Z1068⟩,⟨Z1606,(R Z5862 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7234,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z365,Z3813,Z365,Z365⟩,⟨Z1165,Z5267,Z1165,Z1165⟩,⟨Z1841,Z6616,Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z7466,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z616 u80 80),Z4536,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1306,(R Z5462 u126 126),Z1306,Z1306⟩,⟨(R u56 Z2059 56),Z6854,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2937 113),Z7648,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z4868,Z994,Z994⟩,⟨Z1497,(R Z5744 u124 124),Z1497,Z1497⟩,⟨(R u45 Z2299 45),(R Z7031 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,(R Z5026 u124 124),Z1101,Z1101⟩,⟨(R u16 Z1631 16),(R Z6080 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),Z7401,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3878,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1186,Z5306,Z1186,Z1186⟩,⟨Z1877,Z6739,Z1877,Z1877⟩,⟨(R u56 Z2750 56),Z7507,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4640 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1323 26),(R Z5500 u124 124),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2093,(R Z6904 u70 70),Z2093,Z2093⟩,⟨(R u43 Z3009 43),Z7683,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z4896 u126 126),Z1016,Z1016⟩,⟨Z1518,(R Z5781 u126 126),Z1518,Z1518⟩,⟨(R u109 Z2328 109),Z7126,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z309,Z3671,Z309,Z309⟩,⟨Z1123,(R Z5055 u124 124),Z1123,Z1123⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6334,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z7424,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4110 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u56 Z1216 56),(R Z5371 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1962,Z6796,Z1962,Z1962⟩,⟨Z2831,Z7567,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z785 16),Z4708,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1385,(R Z5549 u126 126),Z1385,Z1385⟩,⟨Z2179,(R Z6942 u70 70),Z2179,Z2179⟩,⟨Z3076,Z7739,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨Z1033,Z4942,Z1033,Z1033⟩,⟨Z1586,(R Z5825 u124 124),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7190,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z348,Z3722,Z348,Z348⟩,⟨Z1149,Z5223,Z1149,Z1149⟩,⟨Z1776,Z6438,Z1776,Z1776⟩,⟨(R u113 Z2616 113),Z7441,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,Z4337,Z565,Z565⟩,⟨(R Z1251 u120 120),Z5411,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2021,Z6826,Z2021,Z2021⟩,⟨(R u56 Z2850 56),Z7597,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z883,Z4779,Z883,Z883⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R Z6969 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3274 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z4824 u126 126),Z971,Z971⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5715 u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R Z6999 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z186,Z3564,Z186,Z186⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨Z1611,(R (R Z5872 u124 124) u126 126),Z1611,Z1611⟩,⟨(R u113 Z2511 113),Z7240,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z369,Z3854,Z369,Z369⟩,⟨Z1172,(R Z5283 u126 126),Z1172,Z1172⟩,⟨Z1853,Z6695,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7477,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4548 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1311 26),Z5473,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u56 Z2066 56),Z6869,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2958,Z7654,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z4873 u124 124),Z998,Z998⟩,⟨Z1501,(R Z5751 u124 124),Z1501,Z1501⟩,⟨(R u109 Z2315 109),Z7071,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3608,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,Z5035,Z1105,Z1105⟩,⟨(R u64 Z1643 64),Z6124,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2527 49),Z7407,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z5317,Z1190,Z1190⟩,⟨Z1882,Z6755,Z1882,Z1882⟩,⟨(R (R Z2782 u120 120) u126 126),Z7520,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z724,(R Z4664 u124 124),Z724,Z724⟩,⟨(R u26 Z1327 26),(R Z5507 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2100 u120 120),(R Z6912 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3037 107),Z7695,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3403,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1020,(R Z4903 u126 126),Z1020,Z1020⟩,⟨(R u26 Z1532 26),(R Z5788 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2334 45),Z7137,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z321,Z3682,Z321,Z321⟩,⟨Z1130,Z5197,Z1130,Z1130⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6350,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,Z7428,Z2574,Z2574⟩⟩,⟨⟨(R u43 Z522 43),(R Z4116 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1229,(R Z5380 u126 126),Z1229,Z1229⟩,⟨Z1972,Z6806,Z1972,Z1972⟩,⟨(R Z2836 u120 120),Z7571,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4732 u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨Z2201,(R Z6947 u70 70),Z2201,Z2201⟩,⟨(R u45 Z3121 45),Z7752,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z1038,(R Z4949 u124 124),Z1038,Z1038⟩,⟨Z1590,(R Z5836 u124 124),Z1590,Z1590⟩,⟨Z2435,Z7197,Z2435,Z2435⟩⟩,⟨⟨Z352,Z3739,Z352,Z352⟩,⟨Z1153,Z5234,Z1153,Z1153⟩,⟨Z1781,Z6458,Z1781,Z1781⟩,⟨(R u56 Z2646 56),Z7447,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4364 u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1255 26),Z5421,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2038,Z6837,Z2038,Z2038⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7608,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z921,Z4785,Z921,Z921⟩,⟨(R u26 Z1416 26),Z5682,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2230 107),(R Z6974 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3252,Z7810,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u56 Z3278 56) 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z4853,Z985,Z985⟩,⟨Z1466,(R Z5729 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z7004 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z1093,Z5006,Z1093,Z1093⟩,⟨Z1615,(R Z6042 u70 70),Z1615,Z1615⟩,⟨(R u113 Z2515 113),Z7253,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3862,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1178,(R Z5295 u124 124),Z1178,Z1178⟩,⟨Z1862,(R Z6718 u70 70),Z1862,Z1862⟩,⟨(R u113 Z2718 113),Z7484,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4578 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1315 26),Z5483,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2077,Z6876,Z2077,Z2077⟩,⟨(R u26 Z2966 26),Z7658,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,(R Z4880 u124 124),Z1002,Z1002⟩,⟨Z1507,(R Z5759 u126 126),Z1507,Z1507⟩,⟨(R u109 Z2320 109),Z7080,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z263,Z3633,Z263,Z263⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨Z1656,Z6227,Z1656,Z1656⟩,⟨(R u49 Z2531 49),Z7413,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4040 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1199,Z5335,Z1199,Z1199⟩,⟨Z1890,Z6780,Z1890,Z1890⟩,⟨(R (R Z2786 u120 120) u126 126),Z7527,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z767,(R Z4688 u126 126),Z767,Z767⟩,⟨(R u26 Z1333 26),(R Z5529 u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),Z7719,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,Z4927,Z1024,Z1024⟩,⟨(R u78 Z1548 78),(R Z5799 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2357 109),Z7141,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,⟨Z1139,(R Z5206 u126 126),Z1139,Z1139⟩,⟨Z1755,Z6406,Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7432,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4236,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1235,Z5391,Z1235,Z1235⟩,⟨Z1986,Z6812,Z1986,Z1986⟩,⟨(R u56 Z2841 56),Z7578,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4740,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1399,(R Z5579 u126 126),Z1399,Z1399⟩,⟨Z2206,(R Z6960 u70 70),Z2206,Z2206⟩,⟨(R u109 Z3150 109),Z7764,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z165,Z3505,Z165,Z165⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨Z1594,(R (R Z5850 u124 124) u126 126),Z1594,Z1594⟩,⟨(R (R Z2484 u80 80) u128 128),Z7213,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z356,Z3767,Z356,Z356⟩,⟨Z1157,Z5253,Z1157,Z1157⟩,⟨(R u43 Z1793 43),Z6484,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2670,Z7451,Z2670,Z2670⟩⟩,⟨⟨Z605,Z4494,Z605,Z605⟩,⟨Z1280,(R Z5429 u126 126),Z1280,Z1280⟩,⟨Z2046,Z6843,Z2046,Z2046⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7628,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4790,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1423,(R Z5691 u126 126),Z1423,Z1423⟩,⟨(R u107 Z2235 107),(R Z6978 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u128 128),Z7825,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3282 56) 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z4863,Z990,Z990⟩,⟨Z1489,(R Z5736 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2275 107),(R Z7023 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z194,Z3579,Z194,Z194⟩,⟨Z1097,Z5016,Z1097,Z1097⟩,⟨Z1619,(R Z6056 u70 70),Z1619,Z1619⟩,⟨(R u113 Z2519 113),Z7288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z398,Z3868,Z398,Z398⟩,⟨Z1182,(R Z5301 u126 126),Z1182,Z1182⟩,⟨Z1870,(R Z6725 u70 70),Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7497,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4588,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1319 26),(R Z5492 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2084,(R Z6889 u70 70),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),Z7669,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z4887 u126 126),Z1006,Z1006⟩,⟨Z1514,(R Z5772 u126 126),Z1514,Z1514⟩,⟨(R u109 Z2324 109),Z7109,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3652,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1113,(R Z5048 u124 124),Z1113,Z1113⟩,⟨(R (R Z1674 u80 80) u128 128),Z6306,(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u113 Z2551 113),Z7419,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u26 Z479 26),Z4080,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1204,Z5358,Z1204,Z1204⟩,⟨Z1939,Z6787,Z1939,Z1939⟩,⟨(R u56 Z2797 56),Z7535,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4702 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1365,Z5541,Z1365,Z1365⟩,⟨Z2175,(R Z6937 u70 70),Z2175,Z2175⟩,⟨(R u64 Z3065 64),Z7735,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,(R Z4935 u126 126),Z1029,Z1029⟩,⟨Z1572,(R Z5815 u124 124),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7164,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z340,Z3713,Z340,Z340⟩,⟨(R Z1145 u70 70),Z5217,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1771,Z6422,Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z7437,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4248 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1244,(R Z5405 u124 124),Z1244,Z1244⟩,⟨(R Z1993 u70 70),Z6821,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2846 56),Z7588,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4749 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1407,(R Z5586 u126 126),Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R Z6964 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3171 64),Z7782,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z173,Z3524,Z173,Z173⟩,⟨Z1063,Z4965,Z1063,Z1063⟩,⟨Z1602,(R Z5855 u126 126),Z1602,Z1602⟩,⟨(R u49 Z2491 49),Z7223,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z3793,Z360,Z360⟩,⟨Z1161,Z5262,Z1161,Z1161⟩,⟨(R u107 Z1830 107),Z6527,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2678 u124 124),Z7457,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4506 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1301 u90 90),(R Z5452 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2052 56),Z6850,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2921 113),Z7639,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,Z4798,Z936,Z936⟩,⟨(R u26 Z1427 26),Z5697,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2239 107),(R Z6983 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7849,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26727 ok26727)
