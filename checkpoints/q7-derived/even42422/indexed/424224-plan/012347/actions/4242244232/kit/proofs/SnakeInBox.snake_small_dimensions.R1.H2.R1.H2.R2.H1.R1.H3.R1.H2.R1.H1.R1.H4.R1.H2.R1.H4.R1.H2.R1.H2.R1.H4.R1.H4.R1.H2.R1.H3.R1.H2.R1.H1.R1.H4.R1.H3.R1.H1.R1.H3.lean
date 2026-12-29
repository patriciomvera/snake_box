import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29426 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217369) (lf 3589) (lf 3589)) (node (lf 7824008820894862) (lf 26881331216) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740696625) (lf 16385202773004) (lf 8740696625) (lf 8740696625)) (node (lf 30255981217) (lf 13488094214158) (lf 30255981217) (lf 30255981217))) (node (node (lf 4758336132710927364) (lf 204101) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 7663276553) (lf 66649116) (lf 7663276553) (lf 7663276553)) (node (lf 31327621769) (lf 32002359406) (lf 31327621769) (lf 31327621769)) (node (lf 64868007) (lf 22832771114) (lf 64868007) (lf 64868007))) (node (node (lf 27824823947) (lf 214393) (lf 27824823947) (lf 27824823947)) (node (lf 8737018385) (lf 8952246255009832) (lf 8737018385) (lf 8737018385)) (node (lf 13040392721) (lf 29976719408) (lf 13040392721) (lf 13040392721)) (lf 125557)) (node (node (lf 6565395) (lf 47744566) (lf 6565395) (lf 6565395)) (node (lf 16257413657) (lf 8740320219015244) (lf 16257413657) (lf 16257413657)) (node (lf 25473609) (lf 7327988395808776) (lf 25473609) (lf 25473609)) (lf 65923821))) (node (node (node (lf 99979) (lf 202021) (lf 99979) (lf 99979)) (node (lf 15418974875792) (lf 22588444696) (lf 15418974875792) (lf 15418974875792)) (node (lf 101059) (lf 29967808526) (lf 101059) (lf 101059)) (node (lf 118501) (lf 12116681580580) (lf 118501) (lf 118501))) (node (node (lf 7048438653193348) (lf 215375) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15966585309320) (lf 7894102402167838) (lf 15966585309320) (lf 15966585309320)) (node (lf 14651005509) (lf 15971281588260) (lf 14651005509) (lf 14651005509)) (node (lf 17073763371176) (lf 25517652024) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 10884489737) (lf 14044983498768) (lf 10884489737) (lf 10884489737)) (node (lf 25950507665) (lf 8739904949361718) (lf 25950507665) (lf 25950507665)) (node (lf 15421268400272) (lf 14525357653042) (lf 15421268400272) (lf 15421268400272)) (lf 64342741)) (node (node (lf 78361) (lf 17068242825280) (lf 78361) (lf 78361)) (node (lf 5660817894048289818) (lf 34156379256) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 47691) (lf 7330462296989704) (lf 47691) (lf 47691)) (lf 17557085600958))) (node (node (node (lf 39129733) (lf 198961) (lf 39129733) (lf 39129733)) (node (lf 84613) (lf 28494047256) (lf 84613) (lf 84613)) (node (lf 8036632798268098) (lf 14523739169812) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30726757) (lf 31180509244) (lf 30726757) (lf 30726757))) (node (node (lf 53288587) (lf 215387) (lf 53288587) (lf 53288587)) (node (lf 62218917) (lf 34132786206) (lf 62218917) (lf 62218917)) (node (lf 31867640517) (lf 14526159816742) (lf 31867640517) (lf 31867640517)) (node (lf 65920747) (lf 16381571008572) (lf 65920747) (lf 65920747))) (node (node (lf 23798817417) (lf 42807320) (lf 23798817417) (lf 23798817417)) (node (lf 64317093) (lf 8739905486232634) (lf 64317093) (lf 64317093)) (node (lf 32939281045) (lf 31999188024) (lf 32939281045) (lf 32939281045)) (lf 64868023)) (node (node (lf 14863981684872) (lf 58803808) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740695583) (lf 28355620872) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 8317823746088968) (lf 108235) (lf 108235)) (lf 206083))) (node (node (node (lf 39654023) (lf 210235) (lf 39654023) (lf 39654023)) (node (lf 6587436581) (lf 12806265531420) (lf 6587436581) (lf 6587436581)) (node (lf 14114132549) (lf 29973626916) (lf 14114132549) (lf 14114132549)) (node (lf 8601235784829092) (lf 15964957603876) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53813901) (lf 199021) (lf 53813901) (lf 53813901)) (node (lf 50157223) (lf 7472303592996904) (lf 50157223) (lf 50157223)) (node (lf 6020685853485730830) (lf 29975148586) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 25168269071462)) (node (node (lf 3898878483) (lf 13424767036446) (lf 3898878483) (lf 3898878483)) (node (lf 5588619561984085014) (lf 7895481355115584) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 14526166108222) (lf 111255) (lf 111255)) (lf 17144231350488)) (node (node (lf 8194894349) (lf 6415119933788176) (lf 8194894349) (lf 8194894349)) (node (lf 34276212383) (lf 29972568076) (lf 34276212383) (lf 34276212383)) (node (lf 115421) (lf 14312462643212) (lf 115421) (lf 115421)) (lf 197903)))) (node (node (node (node (lf 9739) (lf 212253) (lf 9739) (lf 9739)) (node (lf 25946308241) (lf 30102568976) (lf 25946308241) (lf 25946308241)) (node (lf 17070649) (lf 29972569102) (lf 17070649) (lf 17070649)) (node (lf 15491736379552) (lf 16374323247118) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 22720877191) (lf 206151) (lf 22720877191) (lf 22720877191)) (node (lf 22726658697) (lf 7892865451577374) (lf 22726658697) (lf 22726658697)) (node (lf 8177644761352328) (lf 14522669618212) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16267907625) (lf 15965762910250) (lf 16267907625) (lf 16267907625))) (node (node (lf 54345359) (lf 200059) (lf 54345359) (lf 54345359)) (node (lf 40818991632) (lf 6768205708162102) (lf 40818991632) (lf 40818991632)) (node (lf 30253883085) (lf 14526162438192) (lf 30253883085) (lf 30253883085)) (lf 25579378755668)) (node (node (lf 14429715) (lf 17480967322678) (lf 14429715) (lf 14429715)) (node (lf 10985779033821208) (lf 34144844876) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 23368217) (lf 21510518792) (lf 23368217) (lf 23368217)) (lf 65661148))) (node (node (node (lf 68101) (lf 197927) (lf 68101) (lf 68101)) (node (lf 26147) (lf 7894101596861464) (lf 26147) (lf 26147)) (node (lf 11428729413) (lf 16247764342798) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 22322116646) (lf 120551) (lf 120551))) (node (node (lf 3938827) (lf 211285) (lf 3938827) (lf 3938827)) (node (lf 20492642436106) (lf 25811255326) (lf 20492642436106) (lf 20492642436106)) (node (lf 5984586550283113540) (lf 16385209064484) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17073762832552) (lf 31703726136) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 9575653213215752) (lf 37766672) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 10770410849977362) (lf 30112530486) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 42515) (lf 15972895871026) (lf 42515) (lf 42515)) (lf 33354359)) (node (node (lf 9857674860046344) (lf 14595952257100) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205419664538) (lf 15343537888264) (lf 17205419664538) (lf 17205419664538)) (node (lf 63051) (lf 14311925772296) (lf 63051) (lf 63051)) (lf 33354337))) (node (node (node (lf 43326085) (lf 207153) (lf 43326085) (lf 43326085)) (node (lf 10347921624810502) (lf 34131213336) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8036632797480068) (lf 28358768660) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722597) (lf 11429459545124) (lf 30722597) (lf 30722597))) (node (node (lf 10342373899) (lf 215393) (lf 10342373899) (lf 10342373899)) (node (lf 31721608356) (lf 7893828866436136) (lf 31721608356) (lf 31721608356)) (node (lf 7754883078391948) (lf 15972892725286) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 48883881060) (lf 16795500060732) (lf 48883881060) (lf 48883881060))) (node (node (lf 6203464102779016) (lf 24470383644) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 64054436) (lf 8740317803096122) (lf 64054436) (lf 64054436)) (node (lf 8599858840176788) (lf 28369779772) (lf 8599858840176788) (lf 8599858840176788)) (lf 31780409)) (node (node (lf 8141339) (lf 65095288) (lf 8141339) (lf 8141339)) (node (lf 17062196791) (lf 14525346642952) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 10189288777740) (lf 104091) (lf 104091)) (lf 222127))) (node (node (node (lf 43851399) (lf 203069) (lf 43851399) (lf 43851399)) (node (lf 7663276583) (lf 48788508) (lf 7663276583) (lf 7663276583)) (node (lf 5912387943877872708) (lf 29975199786) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577895) (lf 12116922753062) (lf 27577895) (lf 27577895))) (node (node (lf 4165213703) (lf 207213) (lf 4165213703) (lf 4165213703)) (node (lf 62750379) (lf 8950047231737896) (lf 62750379) (lf 62750379)) (node (lf 8389164252632206) (lf 15350794586154) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288291535)) (node (node (lf 11416119813) (lf 14594742986782) (lf 11416119813) (lf 11416119813)) (node (lf 16930540709030) (lf 28504533056) (lf 16930540709030) (lf 16930540709030)) (node (lf 114375) (lf 16247776925758) (lf 114375) (lf 114375)) (lf 33355371)) (node (node (lf 9998691925767180) (lf 22586347536) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 50165407) (lf 15347297047564) (lf 50165407) (lf 50165407)) (node (lf 114271) (lf 15961736378380) (lf 114271) (lf 114271)) (lf 216337)))) (node (node (node (node (lf 75397) (lf 210207) (lf 75397) (lf 75397)) (node (lf 30241272465) (lf 14588952197144) (lf 30241272465) (lf 30241272465)) (node (lf 25953919136) (lf 15346760698894) (lf 25953919136) (lf 25953919136)) (node (lf 58981) (lf 11289874155540) (lf 58981) (lf 58981))) (node (node (lf 22720877189) (lf 216393) (lf 22720877189) (lf 22720877189)) (node (lf 31317118601) (lf 6556821374921758) (lf 31317118601) (lf 31317118601)) (node (lf 20747787) (lf 28362960932) (lf 20747787) (lf 20747787)) (node (lf 12674634408300584) (lf 16241447170096) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6581132813) (lf 211867) (lf 6581132813) (lf 6581132813)) (node (lf 98993) (lf 8949636793922614) (lf 98993) (lf 98993)) (node (lf 30253883025) (lf 16247773255728) (lf 30253883025) (lf 30253883025)) (lf 64349909)) (node (node (lf 40185491) (lf 48793146) (lf 40185491) (lf 40185491)) (node (lf 16525326907) (lf 34145369166) (lf 16525326907) (lf 16525326907)) (node (lf 65385173) (lf 11425701448712) (lf 65385173) (lf 65385173)) (lf 130687))) (node (node (node (lf 18092549) (lf 207143) (lf 18092549) (lf 18092549)) (node (lf 91811) (lf 25809682456) (lf 91811) (lf 91811)) (node (lf 5840188786643076100) (lf 29972572180) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120515) (lf 13080364874800) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 221525) (lf 11279883) (lf 11279883)) (node (lf 120491) (lf 7895339352758302) (lf 120491) (lf 120491)) (node (lf 5984586550283110412) (lf 14523743888422) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32300651) (lf 13494536666172) (lf 32300651) (lf 32300651))) (node (node (lf 28089589389) (lf 17064345530384) (lf 28089589389) (lf 28089589389)) (node (lf 49114803) (lf 8953897401511990) (lf 49114803) (lf 49114803)) (node (lf 108179) (lf 28369779768) (lf 108179) (lf 108179)) (lf 6741826535768509494)) (node (node (lf 9857679021582344) (lf 17069861826636) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8740173341) (lf 15346490689544) (lf 8740173341) (lf 8740173341)) (node (lf 114397) (lf 14311925774344) (lf 114397) (lf 114397)) (lf 51572699200))) (node (node (node (lf 51726981) (lf 202035) (lf 51726981) (lf 51726981)) (node (lf 10351222038742022) (lf 12529507520540) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 54366919) (lf 14526155098132) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 12116654317604) (lf 61196997) (lf 61196997))) (node (node (lf 4830534739116168196) (lf 200035) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 50160299) (lf 6768203829113896) (lf 50160299) (lf 50160299)) (node (lf 106063) (lf 16795915839526) (lf 106063) (lf 106063)) (lf 48883877964)) (node (node (lf 7330465535301768) (lf 28496930844) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 64047252) (lf 8952248670928954) (lf 64047252) (lf 64047252)) (node (lf 45591) (lf 29985120316) (lf 45591) (lf 45591)) (lf 16271069753)) (node (node (lf 15482395) (lf 66668158) (lf 15482395) (lf 15482395)) (node (lf 50691771) (lf 14311929716744) (lf 50691771) (lf 50691771)) (node (lf 25475669) (lf 11426239368204) (lf 25475669) (lf 25475669)) (lf 201993))) (node (node (node (lf 3359904263) (lf 211265) (lf 3359904263) (lf 3359904263)) (node (lf 14107824679) (lf 14595931543580) (lf 14107824679) (lf 14107824679)) (node (lf 31327621831) (lf 29977296946) (lf 31327621831) (lf 31327621831)) (node (lf 27037223) (lf 15965226037286) (lf 27037223) (lf 27037223))) (node (node (lf 38084235) (lf 218023) (lf 38084235) (lf 38084235)) (node (lf 62738063) (lf 7895340694935592) (lf 62738063) (lf 62738063)) (node (lf 10892384841) (lf 16246161070122) (lf 10892384841) (lf 10892384841)) (lf 17486886587598)) (node (node (lf 9716662896962052) (lf 17064349200414) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 8739122729) (lf 27432884296) (lf 8739122729) (lf 8739122729)) (node (lf 102039) (lf 16797532743742) (lf 102039) (lf 102039)) (lf 128755)) (node (node (lf 10069198377858070) (lf 24465402896) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 66944695) (lf 29967282188) (lf 66944695) (lf 66944695)) (node (lf 48671) (lf 21512091662) (lf 48671) (lf 48671)) (lf 198933)))) (node (node (node (node (lf 75399) (lf 218399) (lf 75399) (lf 75399)) (node (lf 15414813339792) (lf 6555858496933912) (lf 15414813339792) (lf 15414813339792)) (node (lf 25953919136) (lf 14523737596942) (lf 25953919136) (lf 25953919136)) (node (lf 58987) (lf 13488899520532) (lf 58987) (lf 58987))) (node (node (lf 27022140041) (lf 215373) (lf 27022140041) (lf 27022140041)) (node (lf 12117354301576) (lf 8738252460682270) (lf 12117354301576) (lf 12117354301576)) (node (lf 54367883) (lf 14525353983012) (lf 54367883) (lf 54367883)) (node (lf 33481411241) (lf 15966568216624) (lf 33481411241) (lf 33481411241))) (node (node (lf 10884489743) (lf 13420736819216) (lf 10884489743) (lf 10884489743)) (node (lf 50684561) (lf 7895342573983798) (lf 50684561) (lf 50684561)) (node (lf 30253879953) (lf 28366630962) (lf 30253879953) (lf 30253879953)) (lf 127733)) (node (node (lf 41758355) (lf 14594751899712) (lf 41758355) (lf 41758355)) (node (lf 8202769947) (lf 34146942036) (lf 8202769947) (lf 8202769947)) (node (lf 59093657) (lf 11700580406280) (lf 59093657) (lf 59093657)) (lf 17077956207))) (node (node (node (lf 9710085) (lf 203051) (lf 9710085) (lf 9710085)) (node (lf 10280713976038404) (lf 8739763483875352) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 27567426181) (lf 14522665423892) (lf 27567426181) (lf 27567426181)) (node (lf 28627557) (lf 31180509240) (lf 28627557) (lf 28627557))) (node (node (lf 44898955) (lf 217431) (lf 44898955) (lf 44898955)) (node (lf 44911245) (lf 28495620126) (lf 44911245) (lf 44911245)) (node (lf 27567950477) (lf 28363487270) (lf 27567950477) (lf 27567950477)) (node (lf 62773995) (lf 16793084132412) (lf 62773995) (lf 62773995))) (node (node (lf 28093784719) (lf 13424765463576) (lf 28093784719) (lf 28093784719)) (node (lf 63792787) (lf 26892341306) (lf 63792787) (lf 63792787)) (node (lf 6128983214411523140) (lf 29985120312) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65400503)) (node (node (lf 29167530645) (lf 15421668114516) (lf 29167530645) (lf 29167530645)) (node (lf 97855) (lf 15347295998984) (lf 97855) (lf 97855)) (node (lf 113307) (lf 16785836374024) (lf 113307) (lf 113307)) (lf 201607))) (node (node (node (lf 10231303) (lf 214327) (lf 10231303) (lf 10231303)) (node (lf 48057991) (lf 15415736553500) (lf 48057991) (lf 48057991)) (node (lf 54365831) (lf 16246155302932) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 15964957601828) (lf 62245541) (lf 62245541))) (node (node (lf 38083211) (lf 201065) (lf 38083211) (lf 38083211)) (node (lf 62743207) (lf 8949634914874408) (lf 62743207) (lf 62743207)) (node (lf 14918913551) (lf 14523744937002) (lf 14918913551) (lf 14918913551)) (lf 62245581)) (node (node (lf 40708755) (lf 99868) (lf 40708755) (lf 40708755)) (node (lf 15986880051) (lf 7895069038252096) (lf 15986880051) (lf 15986880051)) (node (lf 111315) (lf 31733897276) (lf 111315) (lf 111315)) (lf 33484559065)) (node (node (lf 49102491) (lf 8736188997316624) (lf 49102491) (lf 49102491)) (node (lf 25954184863) (lf 16383591111688) (lf 25954184863) (lf 25954184863)) (node (lf 24422941) (lf 12113434140684) (lf 24422941) (lf 24422941)) (lf 203021))) (node (node (node (lf 9804456457) (lf 222127) (lf 9804456457) (lf 9804456457)) (node (lf 14105727525) (lf 55617564) (lf 14105727525) (lf 14105727525)) (node (lf 31329718981) (lf 29980442686) (lf 31329718981) (lf 31329718981)) (node (lf 61197991) (lf 15965226039334) (lf 61197991) (lf 61197991))) (node (node (lf 41755279) (lf 205173) (lf 41755279) (lf 41755279)) (node (lf 16378902432910) (lf 8739903070313512) (lf 16378902432910) (lf 16378902432910)) (node (lf 10892382737) (lf 16795916888106) (lf 10892382737) (lf 10892382737)) (lf 65923827)) (node (node (lf 55915157) (lf 51204136) (lf 55915157) (lf 55915157)) (node (lf 16255315497) (lf 33338486856) (lf 16255315497) (lf 16255315497)) (node (lf 25473621) (lf 16386432490600) (lf 25473621) (lf 25473621)) (lf 66975467)) (node (node (lf 25677872791) (lf 8738525459543056) (lf 25677872791) (lf 25677872791)) (node (lf 98881) (lf 15349981412364) (lf 98881) (lf 98881)) (node (lf 114335) (lf 11701385712654) (lf 114335) (lf 114335)) (lf 208149))))) (node (node (node (node (node (lf 5637) (lf 218393) (lf 5637) (lf 5637)) (node (lf 7824008685366414) (lf 27418204176) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17071673) (lf 16797519636492) (lf 17071673) (lf 17071673)) (node (lf 15491736383696) (lf 14312731080718) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 4758337232222555140) (lf 206149) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14107828777) (lf 6415121812836382) (lf 14107828777) (lf 14107828777)) (node (lf 31329718921) (lf 32807665780) (lf 31329718921) (lf 31329718921)) (node (lf 60657319) (lf 13491852308522) (lf 60657319) (lf 60657319))) (node (node (lf 41754247) (lf 215971) (lf 41754247) (lf 41754247)) (node (lf 20899323727888) (lf 33330098216) (lf 20899323727888) (lf 20899323727888)) (node (lf 13040390673) (lf 28366108720) (lf 13040390673) (lf 13040390673)) (lf 16271067733)) (node (node (lf 8139287) (lf 51211318) (lf 8139287) (lf 8139287)) (node (lf 16255308313) (lf 30118297676) (lf 16255308313) (lf 16255308313)) (node (lf 31769177) (lf 9776435043336) (lf 31769177) (lf 31769177)) (lf 64346845))) (node (node (node (lf 83603) (lf 204069) (lf 83603) (lf 83603)) (node (lf 18979) (lf 6556820569615384) (lf 18979) (lf 18979)) (node (lf 102083) (lf 14525348215822) (lf 102083) (lf 102083)) (node (lf 124645) (lf 22053679140) (lf 124645) (lf 124645))) (node (node (lf 7048439726935172) (lf 216399) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 87595) (lf 25005945886) (lf 87595) (lf 87595)) (node (lf 10891856397) (lf 15972892200996) (lf 10891856397) (lf 10891856397)) (node (lf 16042568028328) (lf 26324531256) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9573450028423176) (lf 14590444349456) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 91699) (lf 7895892329801782) (lf 91699) (lf 91699)) (node (lf 15421268398224) (lf 15349991373874) (lf 15421268398224) (lf 15421268398224)) (lf 125669)) (node (node (lf 7656975881) (lf 17068653080640) (lf 7656975881) (lf 7656975881)) (node (lf 25684698795) (lf 29975160362) (lf 25684698795) (lf 25684698795)) (node (lf 47643) (lf 8174887233413128) (lf 47643) (lf 47643)) (lf 17557083503806))) (node (node (node (lf 43324037) (lf 201009) (lf 43324037) (lf 43324037)) (node (lf 117413) (lf 30104666136) (lf 117413) (lf 117413)) (node (lf 7473132551373956) (lf 15348372890644) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28625477) (lf 31717382204) (lf 28625477) (lf 28625477))) (node (node (lf 7118946179815563) (lf 207763) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62218893) (lf 8953894180286494) (lf 62218893) (lf 62218893)) (node (lf 29715958413) (lf 15350793537574) (lf 29715958413) (lf 29715958413)) (node (lf 62772907) (lf 15970863194172) (lf 62772907) (lf 62772907))) (node (node (lf 28093784713) (lf 51195928) (lf 28093784713) (lf 28093784713)) (node (lf 64317077) (lf 8951011720338490) (lf 64317077) (lf 64317077)) (node (lf 8600134121530564) (lf 32002333752) (lf 8600134121530564) (lf 8600134121530564)) (lf 8953906156129462)) (node (node (lf 14864921996424) (lf 58820192) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062723127) (lf 29966233608) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 8388192490790920) (lf 128723) (lf 128723)) (lf 207763))) (node (node (node (lf 43848327) (lf 212283) (lf 43848327) (lf 43848327)) (node (lf 7661178405) (lf 14592978742300) (lf 7661178405) (lf 7661178405)) (node (lf 10890807817) (lf 28363538470) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 16239836559396) (lf 118375) (lf 118375))) (node (node (lf 14038137640068) (lf 200045) (lf 14038137640068) (lf 14038137640068)) (node (lf 44912271) (lf 7894516061208616) (lf 44912271) (lf 44912271)) (node (lf 32132931215) (lf 14525355555882) (lf 32132931215) (lf 32132931215)) (lf 25166254492750)) (node (node (lf 11416119827) (lf 13426109218846) (lf 11416119827) (lf 11416119827)) (node (lf 25683650215) (lf 27699223616) (lf 25683650215) (lf 25683650215)) (node (lf 108231) (lf 15350799829054) (lf 108231) (lf 108231)) (lf 33484820696)) (node (node (lf 9996488740972556) (lf 6555857423192080) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 50165431) (lf 15346491738124) (lf 50165431) (lf 50165431)) (node (lf 58043085) (lf 15961736376332) (lf 58043085) (lf 58043085)) (lf 203023)))) (node (node (node (node (lf 4650039322884967428) (lf 215325) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30241275537) (lf 33323806736) (lf 30241275537) (lf 30241275537)) (node (lf 17070641) (lf 14521858541582) (lf 17070641) (lf 17070641)) (node (lf 15491735330976) (lf 8388193296097294) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 27015844487) (lf 211273) (lf 27015844487) (lf 27015844487)) (node (lf 31317118629) (lf 22590017566) (lf 31317118629) (lf 31317118629)) (node (lf 8177645701663880) (lf 15347303339044) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12674634408839208) (lf 16378081343530) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 7258857692533894) (lf 201607) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20899323727888) (lf 7894105623393334) (lf 20899323727888) (lf 20899323727888)) (node (lf 28105874065) (lf 15350796159024) (lf 28105874065) (lf 28105874065)) (lf 25579782195284)) (node (node (lf 8138247) (lf 13426116558906) (lf 8138247) (lf 8138247)) (node (lf 95803) (lf 28508203086) (lf 95803) (lf 95803)) (node (lf 31765017) (lf 11288263542792) (lf 31765017) (lf 31765017)) (lf 65657052))) (node (node (node (lf 3412485) (lf 200999) (lf 3412485) (lf 3412485)) (node (lf 84643) (lf 25004373016) (lf 84643) (lf 84643)) (node (lf 11427678725) (lf 16383592684558) (lf 11427678725) (lf 11427678725)) (node (lf 124647) (lf 22858987562) (lf 124647) (lf 124647))) (node (node (lf 11278859) (lf 212309) (lf 11278859) (lf 11278859)) (node (lf 10492234942923786) (lf 8950045889560606) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5984022775292528652) (lf 14522670142502) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120427) (lf 31972685880) (lf 120427) (lf 120427))) (node (node (lf 9575653213214728) (lf 42803216) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 10774259678340642) (lf 8952248134058038) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 109267) (lf 16383602121778) (lf 109267) (lf 109267)) (lf 31780407)) (node (node (lf 9857679021583380) (lf 14595960645708) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17205419660442) (lf 14519709476872) (lf 17205419660442) (lf 17205419660442)) (node (lf 38427) (lf 15961199505416) (lf 38427) (lf 38427)) (lf 33354305))) (node (node (node (lf 51714693) (lf 208177) (lf 51714693) (lf 51714693)) (node (lf 10351222039006754) (lf 8953893374980120) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 101959) (lf 29969381396) (lf 101959) (lf 101959)) (node (lf 26511909) (lf 11429460593700) (lf 26511909) (lf 26511909))) (node (node (lf 3896777221) (lf 220075) (lf 3896777221) (lf 3896777221)) (node (lf 31721608332) (lf 24471694376) (lf 31721608332) (lf 31721608332)) (node (lf 8318658068976780) (lf 16246160021542) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 25028547102796) (lf 16248963387452) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 7329364009621640) (lf 24445217820) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 64054420) (lf 8951424037201978) (lf 64054420) (lf 64054420)) (node (lf 8600133718083732) (lf 29980392508) (lf 8600133718083732) (lf 8600133718083732)) (lf 16271594041)) (node (node (lf 7616019) (lf 65073219) (lf 7616019) (lf 7616019)) (node (lf 17062196767) (lf 15349980363784) (lf 17062196767) (lf 17062196767)) (node (lf 128667) (lf 7328538688497676) (lf 128667) (lf 128667)) (lf 211867))) (node (node (node (lf 43855495) (lf 205117) (lf 43855495) (lf 43855495)) (node (lf 6587436553) (lf 17067426214940) (lf 6587436553) (lf 6587436553)) (node (lf 5911824443228325896) (lf 28366159920) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31252071) (lf 12116923801638) (lf 31252071) (lf 31252071))) (node (node (lf 10611335695) (lf 209261) (lf 10611335695) (lf 10611335695)) (node (lf 62740111) (lf 7191378370007080) (lf 62740111) (lf 62740111)) (node (lf 8389164252630158) (lf 14527771484202) (lf 8389164252630158) (lf 8389164252630158)) (lf 66969319)) (node (node (lf 9712814068605956) (lf 15419376713758) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 16930540709014) (lf 30115151936) (lf 16930540709014) (lf 16930540709014)) (node (lf 126687) (lf 16383605267518) (lf 126687) (lf 126687)) (lf 33355323)) (node (node (lf 9998691925764108) (lf 8737288508952592) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 66944699) (lf 15348102357004) (lf 66944699) (lf 66944699)) (node (lf 49759) (lf 16236615333900) (lf 49759) (lf 49759)) (lf 220433)))) (node (node (node (node (lf 83589) (lf 213279) (lf 83589) (lf 83589)) (node (lf 30249665177) (lf 39860248) (lf 30249665177) (lf 30249665177)) (node (lf 50691248) (lf 14522663851022) (lf 50691248) (lf 50691248)) (node (lf 51747) (lf 12114507882516) (lf 51747) (lf 51747))) (node (node (lf 27022135941) (lf 221513) (lf 27022135941) (lf 27022135941)) (node (lf 23800924809) (lf 6767927609027614) (lf 23800924809) (lf 23800924809)) (node (lf 54368971) (lf 29973573668) (lf 54368971) (lf 54368971)) (node (lf 33481412297) (lf 13080339183664) (lf 33481412297) (lf 33481412297))) (node (node (lf 10876100109) (lf 219519) (lf 10876100109) (lf 10876100109)) (node (lf 90769) (lf 25817546806) (lf 90769) (lf 90769)) (node (lf 30253882057) (lf 16383601597488) (lf 30253882057) (lf 30253882057)) (lf 125683)) (node (node (lf 41759383) (lf 51213370) (lf 41759383) (lf 41759383)) (node (lf 8202774059) (lf 30120394836) (lf 8202774059) (lf 8202774059)) (node (lf 56994457) (lf 11425702497288) (lf 56994457) (lf 56994457)) (lf 33355375))) (node (node (node (lf 5511685) (lf 208167) (lf 5511685) (lf 5511685)) (node (lf 84517) (lf 26883428376) (lf 84517) (lf 84517)) (node (lf 5840189336398889988) (lf 14521860114452) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 15966582919216) (lf 124611) (lf 124611))) (node (node (lf 19682827) (lf 210263) (lf 19682827) (lf 19682827)) (node (lf 46487205) (lf 27421874206) (lf 46487205) (lf 46487205)) (node (lf 28105348805) (lf 15348377609254) (lf 28105348805) (lf 28105348805)) (node (lf 29152843) (lf 14319173532732) (lf 29152843) (lf 29152843))) (node (node (lf 21647138441) (lf 17068640497680) (lf 21647138441) (lf 21647138441)) (node (lf 48064147) (lf 7261199774810170) (lf 48064147) (lf 48064147)) (node (lf 109141) (lf 29980392504) (lf 109141) (lf 109141)) (lf 65400563)) (node (node (lf 21649239701) (lf 17482178690124) (lf 21649239701) (lf 21649239701)) (node (lf 21723960603676) (lf 14522125405192) (lf 21723960603676) (lf 21723960603676)) (node (lf 113363) (lf 15961199507464) (lf 113363) (lf 113363)) (lf 197891))) (node (node (node (lf 69127) (lf 205107) (lf 69127) (lf 69127)) (node (lf 48059047) (lf 12804386476060) (lf 48059047) (lf 48059047)) (node (lf 60658375) (lf 14527765717012) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 12116655366180) (lf 61196965) (lf 61196965))) (node (node (lf 9434636550935556) (lf 202083) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 46487183) (lf 7260785042027560) (lf 46487183) (lf 46487183)) (node (lf 14919441991) (lf 16797526452262) (lf 14919441991) (lf 14919441991)) (lf 62248653)) (node (node (lf 13380115) (lf 28505319452) (lf 13380115) (lf 13380115)) (node (lf 93751) (lf 33334816826) (lf 93751) (lf 93751)) (node (lf 42567) (lf 31193878588) (lf 42567) (lf 42567)) (lf 31773241)) (node (node (lf 15480339) (lf 66649155) (lf 15480339) (lf 15480339)) (node (lf 25954186911) (lf 15971274248200) (lf 25954186911) (lf 25954186911)) (node (lf 25475661) (lf 11701116228620) (lf 25475661) (lf 25475661)) (lf 206089))) (node (node (node (lf 9802355207) (lf 213313) (lf 9802355207) (lf 9802355207)) (node (lf 14103629321) (lf 53516316) (lf 14103629321) (lf 14103629321)) (node (lf 31325523593) (lf 41985592) (lf 31325523593) (lf 31325523593)) (node (lf 62771943) (lf 13078997006374) (lf 62771943) (lf 62771943))) (node (node (lf 27821153931) (lf 199029) (lf 27821153931) (lf 27821153931)) (node (lf 62750351) (lf 27424495656) (lf 62750351) (lf 62750351)) (node (lf 13040393805) (lf 16247771682858) (lf 13040393805) (lf 13040393805)) (lf 124531)) (node (node (lf 40184467) (lf 17068644167710) (lf 40184467) (lf 40184467)) (node (lf 8739122713) (lf 27701320776) (lf 8739122713) (lf 8739122713)) (node (lf 126615) (lf 16247778498628) (lf 126615) (lf 126615)) (lf 128747)) (node (node (lf 10069198377858062) (lf 8738250581634064) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34275683999) (lf 28356671500) (lf 34275683999) (lf 34275683999)) (node (lf 115423) (lf 14315163262990) (lf 115423) (lf 115423)) (lf 202005)))) (node (node (node (node (lf 99975) (lf 220447) (lf 99975) (lf 99975)) (node (lf 15418974878872) (lf 6766964731039768) (lf 15418974878872) (lf 15418974878872)) (node (lf 50684064) (lf 28357193742) (lf 50684064) (lf 50684064)) (node (lf 58947) (lf 14313536387092) (lf 58947) (lf 58947))) (node (node (lf 27022144137) (lf 216397) (lf 27022144137) (lf 27022144137)) (node (lf 15966585310372) (lf 8949358694788126) (lf 15966585310372) (lf 15966585310372)) (node (lf 8247326714725514) (lf 15349987703844) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31332864681) (lf 16241447172144) (lf 31332864681) (lf 31332864681))) (node (node (lf 6581131785) (lf 13421542128656) (lf 6581131785) (lf 6581131785)) (node (lf 50684585) (lf 27428165686) (lf 50684585) (lf 50684585)) (node (lf 15421268400328) (lf 29977243698) (lf 15421268400328) (lf 15421268400328)) (lf 33484557013)) (node (node (lf 48049811) (lf 15419385626688) (lf 48049811) (lf 48049811)) (node (lf 16524801579) (lf 8953901428043860) (lf 16524801579) (lf 16524801579)) (node (lf 65385161) (lf 7330049980126216) (lf 65385161) (lf 65385161)) (lf 6885977045520137278))) (node (node (node (lf 18098693) (lf 204075) (lf 18098693) (lf 18098693)) (node (lf 20079518696452) (lf 7895475986406424) (lf 20079518696452) (lf 20079518696452)) (node (lf 28641168005) (lf 15347299144724) (lf 28641168005) (lf 28641168005)) (node (lf 30724709) (lf 25543343164) (lf 30724709) (lf 30724709))) (node (node (lf 53287563) (lf 221527) (lf 53287563) (lf 53287563)) (node (lf 62215845) (lf 30106239006) (lf 62215845) (lf 62215845)) (node (lf 31864494789) (lf 29974100006) (lf 31864494789) (lf 31864494789)) (node (lf 65919723) (lf 14319978842172) (lf 65919723) (lf 65919723))) (node (node (lf 21647137417) (lf 14044985595928) (lf 21647137417) (lf 21647137417)) (node (lf 25146779283) (lf 27429214266) (lf 25146779283) (lf 25146779283)) (node (lf 6128138514200037396) (lf 31193878584) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66973427)) (node (node (lf 29167530633) (lf 55658068) (lf 29167530633) (lf 29167530633)) (node (lf 8740697655) (lf 15348101308424) (lf 8740697655) (lf 8740697655)) (node (lf 114379) (lf 7331424369671176) (lf 114379) (lf 114379)) (lf 201987))) (node (node (node (lf 18632199) (lf 198969) (lf 18632199) (lf 18632199)) (node (lf 60649127) (lf 44060700) (lf 60649127) (lf 60649127)) (node (lf 102985) (lf 16247765915668) (lf 102985) (lf 102985)) (node (lf 64342725) (lf 13078728570916) (lf 64342725) (lf 64342725))) (node (node (lf 27552717451) (lf 202089) (lf 27552717451) (lf 27552717451)) (node (lf 50160271) (lf 7050091124785192) (lf 50160271) (lf 50160271)) (node (lf 6020685853485732934) (lf 28364533802) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 121573)) (node (node (lf 47000211) (lf 33328787484) (lf 47000211) (lf 47000211)) (node (lf 8470687271) (lf 26893914176) (lf 8470687271) (lf 8470687271)) (node (lf 114393) (lf 31999188028) (lf 114393) (lf 114393)) (lf 17144231350488)) (node (node (lf 49100435) (lf 37763088) (lf 49100435) (lf 49100435)) (node (lf 34276212407) (lf 16385201724424) (lf 34276212407) (lf 34276212407)) (node (lf 24418845) (lf 8174887770284044) (lf 24418845) (lf 24418845)) (lf 204045))) (node (node (node (lf 9808650761) (lf 198981) (lf 9808650761) (lf 9808650761)) (node (lf 7661177353) (lf 17070915889180) (lf 7661177353) (lf 7661177353)) (node (lf 31325522569) (lf 29985161296) (lf 31325522569) (lf 31325522569)) (node (lf 64872167) (lf 16240104994854) (lf 64872167) (lf 64872167))) (node (node (lf 27824824975) (lf 207221) (lf 27824824975) (lf 27824824975)) (node (lf 16380783056014) (lf 28498241576) (lf 16380783056014) (lf 16380783056014)) (node (lf 13040393745) (lf 16797527500842) (lf 13040393745) (lf 13040393745)) (lf 64349875)) (node (node (lf 55913093) (lf 15419383005238) (lf 55913093) (lf 55913093)) (node (lf 16255315481) (lf 34143796296) (lf 16255315481) (lf 16255315481)) (node (lf 23374409) (lf 16386969361516) (lf 23374409) (lf 23374409)) (lf 66975419)) (node (node (lf 7821947101064334) (lf 7894512839983120) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740698681) (lf 15350786721804) (lf 8740698681) (lf 8740698681)) (node (lf 115297) (lf 12113702576142) (lf 115297) (lf 115297)) (lf 211225))))) (node (node (node (node (node (lf 5639) (lf 220441) (lf 5639) (lf 5639)) (node (lf 25946308249) (lf 27686640656) (lf 25946308249) (lf 25946308249)) (node (lf 17071665) (lf 14519711049742) (lf 17071665) (lf 17071665)) (node (lf 7931769028452512) (lf 15962004813838) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 4758337233296296964) (lf 209221) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14105727497) (lf 6555859302240286) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701663940) (lf 14522132745252) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8671741968485542) (lf 13491852310570) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824823943) (lf 219513) (lf 27824823943) (lf 27824823943)) (node (lf 40818991656) (lf 34135407656) (lf 40818991656) (lf 40818991656)) (node (lf 11828556983210000) (lf 29976721456) (lf 11828556983210000) (lf 11828556983210000)) (lf 25579782202468)) (node (node (lf 6565383) (lf 17066900647990) (lf 6565383) (lf 6565383)) (node (lf 10981929802813464) (lf 8952251086848076) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 25473561) (lf 7328125834763272) (lf 25473561) (lf 25473561)) (lf 33618516188))) (node (node (node (lf 99987) (lf 207141) (lf 99987) (lf 99987)) (node (lf 20003) (lf 7893826718952472) (lf 20003) (lf 20003)) (node (lf 104131) (lf 15349981936654) (lf 104131) (lf 104131)) (node (lf 117443) (lf 22053681188) (lf 117443) (lf 117443))) (node (node (lf 7048439728771718) (lf 221519) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 20486199985162) (lf 8738527338591262) (lf 20486199985162) (lf 20486199985162)) (node (lf 14651005453) (lf 16247770109988) (lf 14651005453) (lf 14651005453)) (node (lf 8741766846058664) (lf 27938289720) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 9575649051678728) (lf 14594739316752) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 7933290003) (lf 28501911606) (lf 7933290003) (lf 7933290003)) (node (lf 15421267873936) (lf 14527773581362) (lf 15421267873936) (lf 15421267873936)) (lf 125653)) (node (node (lf 7656974857) (lf 17480969944128) (lf 7656974857) (lf 7656974857)) (node (lf 13081846043802) (lf 15343269451784) (lf 13081846043802) (lf 13081846043802)) (node (lf 42571) (lf 7330599735944200) (lf 42571) (lf 42571)) (lf 17556546632894))) (node (node (node (lf 51712645) (lf 203057) (lf 51712645) (lf 51712645)) (node (lf 85543) (lf 8952244107526168) (lf 85543) (lf 85543)) (node (lf 8036082504795268) (lf 28358766612) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625445) (lf 32791128124) (lf 28625445) (lf 28625445))) (node (node (lf 72205) (lf 211297) (lf 72205) (lf 72205)) (node (lf 62212749) (lf 6556822717099048) (lf 62212749) (lf 62212749)) (node (lf 31863442061) (lf 14527770435622) (lf 31863442061) (lf 31863442061)) (node (lf 8812479994762410) (lf 16245742149692) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28097979017) (lf 17480959458328) (lf 28097979017) (lf 28097979017)) (node (lf 64309909) (lf 7895892866672698) (lf 64309909) (lf 64309909)) (node (lf 7755433910044820) (lf 32804497464) (lf 7755433910044820) (lf 7755433910044820)) (lf 127609)) (node (node (lf 14864921995400) (lf 17484863044704) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062723103) (lf 28355622920) (lf 17062723103) (lf 17062723103)) (node (lf 108187) (lf 8599298724896776) (lf 108187) (lf 108187)) (lf 208131))) (node (node (node (lf 52236935) (lf 198973) (lf 52236935) (lf 52236935)) (node (lf 5513169417) (lf 47737884) (lf 5513169417) (lf 5513169417)) (node (lf 14112033289) (lf 29974151206) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 16377276037156) (lf 29151847) (lf 29151847))) (node (node (lf 73231) (lf 203117) (lf 73231) (lf 73231)) (node (lf 62740135) (lf 25813876776) (lf 62740135) (lf 62740135)) (node (lf 8389164252632262) (lf 15349989276714) (lf 8389164252632262) (lf 8389164252632262)) (lf 34288293583)) (node (node (lf 3898878469) (lf 14044987168798) (lf 3898878469) (lf 3898878469)) (node (lf 33199842983) (lf 8951012525644864) (lf 33199842983) (lf 33199842983)) (node (lf 126675) (lf 15971288404030) (lf 126675) (lf 126675)) (lf 33484296408)) (node (node (lf 9998687764228108) (lf 6766963657297936) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25684700831) (lf 15346760174604) (lf 25684700831) (lf 25684700831)) (node (lf 113365) (lf 13487825778700) (lf 113365) (lf 113365)) (lf 208143)))) (node (node (node (node (lf 69253) (lf 217373) (lf 69253) (lf 69253)) (node (lf 30249665183) (lf 34129116176) (lf 30249665183) (lf 30249665183)) (node (lf 17068593) (lf 15346492262414) (lf 17068593) (lf 17068593)) (node (lf 52837) (lf 13490531108884) (lf 52837) (lf 52837))) (node (node (lf 27017941639) (lf 213321) (lf 27017941639) (lf 27017941639)) (node (lf 23800925833) (lf 8737290388000798) (lf 23800925833) (lf 23800925833)) (node (lf 104011) (lf 15348108648484) (lf 104011) (lf 104011)) (node (lf 12673603213496360) (lf 23638077488) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 74257) (lf 213919) (lf 74257) (lf 74257)) (node (lf 20899323727888) (lf 25012237366) (lf 20899323727888) (lf 20899323727888)) (node (lf 30253883081) (lf 14527773057072) (lf 30253883081) (lf 30253883081)) (lf 65399539)) (node (node (lf 14433815) (lf 48788515) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 30118821966) (lf 8471737907) (lf 8471737907)) (node (lf 59093717) (lf 7329637663262728) (lf 59093717) (lf 59093717)) (lf 33618516188))) (node (node (node (lf 5509637) (lf 202023) (lf 5509637) (lf 5509637)) (node (lf 85667) (lf 8738526533284888) (lf 85667) (lf 85667)) (node (lf 13578312261) (lf 16385203297294) (lf 13578312261) (lf 13578312261)) (node (lf 118467) (lf 23664291888) (lf 118467) (lf 118467))) (node (node (lf 19667467) (lf 214357) (lf 19667467) (lf 19667467)) (node (lf 95915) (lf 26885001246) (lf 95915) (lf 95915)) (node (lf 5984585725245949964) (lf 15347303863334) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29153899) (lf 14319173532728) (lf 29153899) (lf 29153899))) (node (node (lf 19499129481) (lf 37783056) (lf 19499129481) (lf 19499129481)) (node (lf 10774259140674578) (lf 33333768246) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108227) (lf 55343160) (lf 108227) (lf 108227)) (lf 33353319)) (node (node (lf 5047131659050690568) (lf 53577292) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17205014647962) (lf 28361953288) (lf 17205014647962) (lf 17205014647962)) (node (lf 63003) (lf 16785836371976) (lf 63003) (lf 63003)) (lf 33342017))) (node (node (node (lf 43330181) (lf 197939) (lf 43330181) (lf 43330181)) (node (lf 10351220159693830) (lf 12528165338140) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 20746823) (lf 14525349788692) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 8174203796737060) (lf 62247653) (lf 62247653))) (node (node (lf 10342375949) (lf 221537) (lf 10342375949) (lf 10342375949)) (node (lf 31721605260) (lf 8738253802859560) (lf 31721605260) (lf 31721605260)) (node (lf 8318657665534092) (lf 16247770634278) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 48883881036) (lf 16386402865212) (lf 48883881036) (lf 48883881036))) (node (node (lf 7330463521249416) (lf 26220194844) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32795871380) (lf 30113579066) (lf 32795871380) (lf 32795871380)) (node (lf 45639) (lf 28371355708) (lf 45639) (lf 45639)) (lf 31779433)) (node (node (lf 7616011) (lf 65111672) (lf 7616011) (lf 7616011)) (node (lf 17062194719) (lf 14311926571016) (lf 17062194719) (lf 17062194719)) (node (lf 8811378329097370) (lf 21511567372) (lf 8811378329097370) (lf 8811378329097370)) (lf 216327))) (node (node (node (lf 52252295) (lf 208189) (lf 52252295) (lf 52252295)) (node (lf 14105727527) (lf 50364444) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877872648) (lf 29976772656) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150791) (lf 8174891259944998) (lf 29150791) (lf 29150791))) (node (node (lf 9501844199707654) (lf 205711) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 50155151) (lf 7261747114709032) (lf 50155151) (lf 50155151)) (node (lf 8389164117101710) (lf 15971283161130) (lf 8389164117101710) (lf 8389164117101710)) (lf 62770895)) (node (node (lf 9716662359303172) (lf 42810398) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16929599868054) (lf 33336389696) (lf 16929599868054) (lf 16929599868054)) (node (lf 114327) (lf 16385215880254) (lf 114327) (lf 114327)) (lf 13308367842366522)) (node (node (lf 81439) (lf 6556819495873552) (lf 81439) (lf 81439)) (node (lf 34275686047) (lf 15348370793484) (lf 34275686047) (lf 34275686047)) (node (lf 48719) (lf 16374054811660) (lf 48719) (lf 48719)) (lf 212243)))) (node (node (node (node (lf 99973) (lf 215327) (lf 99973) (lf 99973)) (node (lf 30249665169) (lf 7892177451498520) (lf 30249665169) (lf 30249665169)) (node (lf 50691232) (lf 15347297571854) (lf 50691232) (lf 50691232)) (node (lf 54887) (lf 8174888844025876) (lf 54887) (lf 54887))) (node (node (lf 22722978441) (lf 211277) (lf 22722978441) (lf 22722978441)) (node (lf 31317117577) (lf 7893827524258846) (lf 31317117577) (lf 31317117577)) (node (lf 61709003) (lf 28362962980) (lf 61709003) (lf 61709003)) (node (lf 33481412265) (lf 13492657616944) (lf 33481412265) (lf 33481412265))) (node (node (lf 6581132809) (lf 221567) (lf 6581132809) (lf 6581132809)) (node (lf 50684585) (lf 8950049110786102) (lf 50684585) (lf 50684585)) (node (lf 28105347729) (lf 16385212210224) (lf 28105347729) (lf 28105347729)) (lf 65399525)) (node (node (lf 40185479) (lf 17067437518906) (lf 40185479) (lf 40185479)) (node (lf 8202774043) (lf 8952252160589908) (lf 8202774043) (lf 8202774043)) (node (lf 59093705) (lf 7329775102217224) (lf 59093705) (lf 59093705)) (lf 33353327))) (node (node (node (lf 9705989) (lf 197931) (lf 9705989) (lf 9705989)) (node (lf 20071465632772) (lf 7895338547451928) (lf 20071465632772) (lf 20071465632772)) (node (lf 5840189336935760900) (lf 14522128550932) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8530729332999330) (lf 41973816) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 37558923) (lf 213335) (lf 37558923) (lf 37558923)) (node (lf 46487181) (lf 8739764289181726) (lf 46487181) (lf 46487181)) (node (lf 31864494795) (lf 28363485222) (lf 31864494795) (lf 31864494795)) (node (lf 29152811) (lf 16243326221372) (lf 29152811) (lf 29152811))) (node (node (lf 23794622089) (lf 17480957361168) (lf 23794622089) (lf 23794622089)) (node (lf 63794867) (lf 25818595386) (lf 63794867) (lf 63794867)) (node (lf 15727897109) (lf 28371355704) (lf 15727897109) (lf 15727897109)) (lf 66974455)) (node (node (lf 21649239689) (lf 14596220692558) (lf 21649239689) (lf 21649239689)) (node (lf 42429610554) (lf 15346759126024) (lf 42429610554) (lf 42429610554)) (node (lf 113355) (lf 16236078462984) (lf 113355) (lf 113355)) (lf 199555))) (node (node (node (lf 3936775) (lf 210231) (lf 3936775) (lf 3936775)) (node (lf 44387975) (lf 13216704909340) (lf 44387975) (lf 44387975)) (node (lf 52792967) (lf 15971277393940) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 8174890991509540) (lf 64346853) (lf 64346853))) (node (node (lf 9434638161548292) (lf 207203) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 50160295) (lf 7894103744345128) (lf 50160295) (lf 50160295)) (node (lf 14919441935) (lf 14523476500522) (lf 14919441935) (lf 14919441935)) (lf 121579)) (node (node (lf 13383187) (lf 30115938332) (lf 13383187) (lf 13383187)) (node (lf 8470687283) (lf 34140126266) (lf 8470687283) (lf 8470687283)) (node (lf 36375) (lf 31197024316) (lf 36375) (lf 36375)) (lf 6777679273082794040)) (node (node (lf 41760403) (lf 66684542) (lf 41760403) (lf 41760403)) (node (lf 34276212411) (lf 15972884860936) (lf 34276212411) (lf 34276212411)) (node (lf 25475613) (lf 11701117277196) (lf 25475613) (lf 25475613)) (lf 198925))) (node (node (node (lf 3359904261) (lf 215361) (lf 3359904261) (lf 3359904261)) (node (lf 7663276581) (lf 17069842143260) (lf 7663276581) (lf 7663276581)) (node (lf 31327621829) (lf 58540088) (lf 31327621829) (lf 31327621829)) (node (lf 64869095) (lf 13491315439654) (lf 64869095) (lf 64869095))) (node (node (lf 38084231) (lf 200053) (lf 38084231) (lf 38084231)) (node (lf 13080367549582) (lf 8739765631359016) (lf 13080367549582) (lf 13080367549582)) (node (lf 10892384785) (lf 16383600024618) (lf 10892384785) (lf 10892384785)) (lf 32303731)) (node (node (lf 55913107) (lf 17480961031198) (lf 55913107) (lf 55913107)) (node (lf 16257413687) (lf 28506630216) (lf 16257413687) (lf 16257413687)) (node (lf 8670640303869078) (lf 16383609986128) (lf 8670640303869078) (lf 8670640303869078)) (lf 128699)) (node (node (lf 10069198377856014) (lf 7894100523119632) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 66944671) (lf 29967284236) (lf 66944671) (lf 66944671)) (node (lf 114383) (lf 11289068849166) (lf 114383) (lf 114383)) (lf 205077)))) (node (node (node (node (lf 75403) (lf 198949) (lf 75403) (lf 75403)) (node (lf 15418974878864) (lf 7470652178059288) (lf 15418974878864) (lf 15418974878864)) (node (lf 35395) (lf 29967806478) (lf 35395) (lf 35395)) (node (lf 58915) (lf 16237689075732) (lf 58915) (lf 58915))) (node (node (lf 5921439234722948) (lf 210255) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8174891678910600) (lf 6768202486936606) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 105037) (lf 15350793013284) (lf 105037) (lf 105037)) (node (lf 33481396905) (lf 16378886649904) (lf 33481396905) (lf 33481396905))) (node (node (lf 10876099081) (lf 13216054804496) (lf 10876099081) (lf 10876099081)) (node (lf 46486161) (lf 8739767510407222) (lf 46486161) (lf 46486161)) (node (lf 7895689420968080) (lf 28366633010) (lf 7895689420968080) (lf 7895689420968080)) (lf 65399525)) (node (node (lf 41758343) (lf 50415168) (lf 41758343) (lf 41758343)) (node (lf 8471209515) (lf 33344778336) (lf 8471209515) (lf 8471209515)) (node (lf 56988313) (lf 12112896221192) (lf 56988313) (lf 56988313)) (lf 34290392767))) (node (node (node (lf 18106885) (lf 207147) (lf 18106885) (lf 18106885)) (node (lf 86693) (lf 27688737816) (lf 86693) (lf 86693)) (node (lf 30791801541) (lf 14523470733332) (lf 30791801541) (lf 30791801541)) (node (lf 27576901) (lf 26348652604) (lf 27576901) (lf 27576901))) (node (node (lf 40705675) (lf 210267) (lf 40705675) (lf 40705675)) (node (lf 62215821) (lf 8952244912832542) (lf 62215821) (lf 62215821)) (node (lf 28105345677) (lf 14525354507302) (lf 28105345677) (lf 28105345677)) (node (lf 62248651) (lf 15969252575292) (lf 62248651) (lf 62248651))) (node (node (lf 28089588361) (lf 14594741413912) (lf 28089588361) (lf 28089588361)) (node (lf 8527424342803602) (lf 8739768047278138) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523092) (lf 31197024312) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66973415)) (node (node (lf 11015690987656) (lf 55674452) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740697631) (lf 14523736024072) (lf 8740697631) (lf 8740697631)) (node (lf 128735) (lf 7331836686534664) (lf 128735) (lf 128735)) (lf 203659))) (node (node (node (lf 4722237929827078151) (lf 202041) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 8104935117636742) (lf 17065010286620) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112034373) (lf 16383594257428) (lf 14112034373) (lf 14112034373)) (node (lf 64342693) (lf 13491047004196) (lf 64342693) (lf 64342693))) (node (node (lf 38083205) (lf 207209) (lf 38083205) (lf 38083205)) (node (lf 62750385) (lf 7190828614189096) (lf 62750385) (lf 62750385)) (node (lf 6020121941324106766) (lf 29975146538) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 121549)) (node (node (lf 7400970914441363) (lf 34142485532) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5588619561984091158) (lf 7895343916161088) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 32002333756) (lf 111303) (lf 111303)) (lf 33484826856)) (node (node (lf 49100427) (lf 21244165136) (lf 49100427) (lf 49100427)) (node (lf 50691743) (lf 15343538936844) (lf 50691743) (lf 50691743)) (node (lf 59095765) (lf 18806239244) (lf 59095765) (lf 59095765)) (lf 206093))) (node (node (node (lf 9808654857) (lf 200005) (lf 9808654857) (lf 9808654857)) (node (lf 14107824677) (lf 58769436) (lf 14107824677) (lf 14107824677)) (node (lf 31329723081) (lf 31733923948) (lf 31329723081) (lf 31329723081)) (node (lf 62770887) (lf 16377544472614) (lf 62770887) (lf 62770887))) (node (node (lf 54338191) (lf 201079) (lf 54338191) (lf 54338191)) (node (lf 16380783053966) (lf 8951421621282856) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040392777) (lf 14523746509872) (lf 13040392777) (lf 13040392777)) (lf 64874163)) (node (node (lf 14588969297028) (lf 47737891) (lf 14588969297028) (lf 14588969297028)) (node (lf 8739115545) (lf 27702369356) (lf 8739115545) (lf 8739115545)) (node (lf 31765077) (lf 16799286225004) (lf 31765077) (lf 31765077)) (lf 65922747)) (node (node (lf 7824008820896918) (lf 25807585296) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740698673) (lf 15352397340684) (lf 8740698673) (lf 8740698673)) (node (lf 12391577405141072) (lf 19074674702) (lf 12391577405141072) (lf 12391577405141072)) (lf 213273))))) (node (node (node (node (node (lf 9735) (lf 211229) (lf 9735) (lf 9735)) (node (lf 30241275545) (lf 28491950096) (lf 30241275545) (lf 30241275545)) (node (lf 8740172337) (lf 28361956366) (lf 8740172337) (lf 8740172337)) (node (lf 15491736383648) (lf 16236883769358) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 20573393543) (lf 201031) (lf 20573393543) (lf 20573393543)) (node (lf 14107824649) (lf 6766965536346142) (lf 14107824649) (lf 14107824649)) (node (lf 7614145052117128) (lf 15346766466084) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 119401) (lf 14316489177130) (lf 119401) (lf 119401))) (node (node (lf 54337159) (lf 199555) (lf 54337159) (lf 54337159)) (node (lf 40815054864) (lf 8953895522463784) (lf 40815054864) (lf 40815054864)) (node (lf 28105874121) (lf 15349990849584) (lf 28105874121) (lf 28105874121)) (lf 13096848487663700)) (node (node (lf 14430743) (lf 17068650459190) (lf 14430743) (lf 14430743)) (node (lf 10985779033828392) (lf 33339535436) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 31765065) (lf 7328538151626760) (lf 31765065) (lf 31765065)) (lf 65661164))) (node (node (node (lf 6836920372497540) (lf 208165) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 22051) (lf 24467500056) (lf 22051) (lf 22051)) (node (lf 100933) (lf 15972886433806) (lf 100933) (lf 100933)) (node (lf 117411) (lf 15964972306468) (lf 117411) (lf 117411))) (node (node (lf 7048439728771716) (lf 201041) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 20492646372898) (lf 8949633572697118) (lf 20492646372898) (lf 20492646372898)) (node (lf 14649952781) (lf 16383598451748) (lf 14649952781) (lf 14649952781)) (node (lf 17073763356840) (lf 31165806648) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 9575653213215756) (lf 15419373043728) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 15450533427) (lf 8951423500331062) (lf 15450533427) (lf 15450533427)) (node (lf 43603) (lf 15971285258290) (lf 43603) (lf 43603)) (lf 126583)) (node (node (lf 9855475836790792) (lf 52528712) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17205419664554) (lf 14518904167432) (lf 17205419664554) (lf 17205419664554)) (node (lf 42523) (lf 18269368328) (lf 42523) (lf 42523)) (lf 8989227831901374))) (node (node (node (lf 39131781) (lf 204081) (lf 39131781) (lf 39131781)) (node (lf 7392742919) (lf 33325903896) (lf 7392742919) (lf 7392742919)) (node (lf 8036632260609156) (lf 29969379348) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30722629) (lf 6203878945082404) (lf 30722629) (lf 30722629))) (node (node (lf 3896777227) (lf 213345) (lf 3896777227) (lf 3896777227)) (node (lf 23666968716) (lf 7471616398224424) (lf 23666968716) (lf 23666968716)) (node (lf 8318658068976836) (lf 15971282112550) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 121453) (lf 16383181627452) (lf 121453) (lf 121453))) (node (node (lf 28097987217) (lf 26213891100) (lf 28097987217) (lf 28097987217)) (node (lf 46745748) (lf 28502960186) (lf 46745748) (lf 46745748)) (node (lf 8600134121530516) (lf 32807643192) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271600185)) (node (node (lf 79387) (lf 65073187) (lf 79387) (lf 79387)) (node (lf 8471211551) (lf 29966235656) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 9776971914252) (lf 128715) (lf 128715)) (lf 209815))) (node (node (node (lf 39657095) (lf 199997) (lf 39657095) (lf 39657095)) (node (lf 14103629349) (lf 17479207775260) (lf 14103629349) (lf 14103629349)) (node (lf 14114132489) (lf 28364587050) (lf 14114132489) (lf 14114132489)) (node (lf 27577927) (lf 11704606938150) (lf 27577927) (lf 27577927))) (node (node (lf 4165213707) (lf 204141) (lf 4165213707) (lf 4165213707)) (node (lf 50157199) (lf 8738940997632040) (lf 50157199) (lf 50157199)) (node (lf 7825252091006094) (lf 14526160865322) (lf 7825252091006094) (lf 7825252091006094)) (lf 66969323)) (node (node (lf 11416121877) (lf 14590448019486) (lf 11416121877) (lf 11416121877)) (node (lf 13081309170838) (lf 7895893671979072) (lf 13081309170838) (lf 13081309170838)) (node (lf 108183) (lf 15972899016766) (lf 108183) (lf 108183)) (lf 128635)) (node (node (lf 9998691925767188) (lf 7048438636105744) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 34275686071) (lf 14522663326732) (lf 34275686071) (lf 34275686071)) (node (lf 113357) (lf 14312462645260) (lf 113357) (lf 113357)) (lf 211217)))) (node (node (node (node (lf 71301) (lf 220445) (lf 71301) (lf 71301)) (node (lf 25946305169) (lf 11565283686424) (lf 25946305169) (lf 25946305169)) (node (lf 11263474171670576) (lf 14522126978062) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 54885) (lf 15964432289812) (lf 54885) (lf 54885))) (node (node (lf 20573393541) (lf 214345) (lf 20573393541) (lf 20573393541)) (node (lf 31319216807) (lf 8948396622106654) (lf 31319216807) (lf 31319216807)) (node (lf 20748875) (lf 14523743364132) (lf 20748875) (lf 20748875)) (node (lf 12674634408824872) (lf 15966568214576) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 2285640201) (lf 210303) (lf 2285640201) (lf 2285640201)) (node (lf 90793) (lf 8738530559816758) (lf 90793) (lf 90793)) (node (lf 28105872017) (lf 15972895346736) (lf 28105872017) (lf 28105872017)) (lf 65399539)) (node (node (lf 14429703) (lf 48842298) (lf 14429703) (lf 14429703)) (node (lf 8471737899) (lf 33340059726) (lf 8471737899) (lf 8471737899)) (node (lf 56994505) (lf 6203875186985992) (lf 56994505) (lf 56994505)) (lf 64084188))) (node (node (node (lf 9703941) (lf 204071) (lf 9703941) (lf 9703941)) (node (lf 87715) (lf 8949632767390744) (lf 87715) (lf 87715)) (node (lf 11428727301) (lf 28361959444) (lf 11428727301) (lf 11428727301)) (node (lf 124651) (lf 23664293936) (lf 124651) (lf 124651))) (node (node (lf 7085579) (lf 217429) (lf 7085579) (lf 7085579)) (node (lf 87691) (lf 8739489411272734) (lf 87691) (lf 87691)) (node (lf 5984586550283113484) (lf 15348109172774) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 28628523) (lf 15970863194168) (lf 28628523) (lf 28628523))) (node (node (lf 21647138445) (lf 51191824) (lf 21647138445) (lf 21647138445)) (node (lf 10774259677545490) (lf 34139077686) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 124627) (lf 58488888) (lf 124627) (lf 124627)) (lf 33353271)) (node (node (lf 9857679021583368) (lf 17069853438028) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8809174868251802) (lf 29972566024) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6237280849675981850) (lf 13487288907784) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 31769153))) (node (node (node (lf 51718789) (lf 199987) (lf 51718789) (lf 51718789)) (node (lf 5299825683971458054) (lf 41434140) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5876288089845695494) (lf 15349983509524) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64344805) (lf 11704338502692) (lf 64344805) (lf 64344805))) (node (node (lf 9431338016052228) (lf 197987) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 46487207) (lf 8949360036965416) (lf 46487207) (lf 46487207)) (node (lf 8318658068973708) (lf 16383598976038) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 25028547102796) (lf 16386939738172) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 7330465535302796) (lf 27431573532) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 32795871380) (lf 8741142436823098) (lf 32795871380) (lf 32795871380)) (node (lf 61017) (lf 28374507580) (lf 61017) (lf 61017)) (lf 31779385)) (node (node (lf 15481371) (lf 66649123) (lf 15481371) (lf 15481371)) (node (lf 25954186935) (lf 14527762571272) (lf 25954186935) (lf 25954186935)) (node (lf 113245) (lf 11288800413708) (lf 113245) (lf 113245)) (lf 198921))) (node (node (node (lf 70153) (lf 209815) (lf 70153) (lf 70153)) (node (lf 7661178377) (lf 52465692) (lf 7661178377) (lf 7661178377)) (node (lf 5912387943877871624) (lf 28366684210) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150759) (lf 22295900198) (lf 29150759) (lf 29150759))) (node (node (lf 9505142734590982) (lf 209263) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750375) (lf 7895065817026600) (lf 62750375) (lf 62750375)) (node (lf 107089) (lf 15972893773866) (lf 107089) (lf 107089)) (lf 66969295)) (node (node (lf 9716662896174084) (lf 51199006) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 16930540702870) (lf 34141699136) (lf 16930540702870) (lf 16930540702870)) (node (lf 126663) (lf 16795922131006) (lf 126663) (lf 126663)) (lf 130811)) (node (node (lf 10069194215795726) (lf 7893825645210640) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50163359) (lf 18812268556) (lf 50163359) (lf 50163359)) (node (lf 65119) (lf 8599299261767692) (lf 65119) (lf 65119)) (lf 214291)))) (node (node (node (node (lf 71303) (lf 217375) (lf 71303) (lf 71303)) (node (lf 13215790084240) (lf 21246262296) (lf 13215790084240) (lf 13215790084240)) (node (lf 25953919136) (lf 15348102881294) (lf 25953919136) (lf 25953919136)) (node (lf 58983) (lf 13076581087252) (lf 58983) (lf 58983))) (node (node (lf 27017945737) (lf 212301) (lf 27017945737) (lf 27017945737)) (node (lf 31319216777) (lf 24469072926) (lf 31319216777) (lf 31319216777)) (node (lf 61710027) (lf 29973575716) (lf 61710027) (lf 61710027)) (node (lf 31333388969) (lf 14317294483504) (lf 31333388969) (lf 31333388969))) (node (node (lf 10876100105) (lf 209281) (lf 10876100105) (lf 10876100105)) (node (lf 46486161) (lf 26891292726) (lf 46486161) (lf 46486161)) (node (lf 30253882001) (lf 16797529073712) (lf 30253882001) (lf 30253882001)) (lf 65399509)) (node (node (lf 48050839) (lf 14044996081728) (lf 48050839) (lf 48050839)) (node (lf 16524801587) (lf 33341632596) (lf 16524801587) (lf 16524801587)) (node (lf 65389273) (lf 8174200038640648) (lf 65389273) (lf 65389273)) (lf 33349183))) (node (node (node (lf 18094597) (lf 199979) (lf 18094597) (lf 18094597)) (node (lf 20079519484450) (lf 27420301336) (lf 20079519484450) (lf 20079519484450)) (node (lf 28642218693) (lf 15346762271764) (lf 28642218693) (lf 28642218693)) (node (lf 117349) (lf 25543343160) (lf 117349) (lf 117349))) (node (node (lf 40704651) (lf 214359) (lf 40704651) (lf 40704651)) (node (lf 62218923) (lf 8739901728136222) (lf 62218923) (lf 62218923)) (node (lf 31863445189) (lf 29974097958) (lf 31863445189) (lf 31863445189)) (node (lf 28087851) (lf 16380765699132) (lf 28087851) (lf 28087851))) (node (node (lf 28089589385) (lf 13421544225816) (lf 28089589385) (lf 28089589385)) (node (lf 63796915) (lf 8950049647657018) (lf 63796915) (lf 63796915)) (node (lf 15725791765) (lf 29981968440) (lf 15725791765) (lf 15725791765)) (lf 65400551)) (node (node (lf 21649238665) (lf 54101582) (lf 21649238665) (lf 21649238665)) (node (lf 42429610524) (lf 14522662278152) (lf 42429610524) (lf 42429610524)) (node (lf 128733) (lf 16373517940744) (lf 128733) (lf 128733)) (lf 199939))) (node (node (node (lf 10228231) (lf 213303) (lf 10228231) (lf 10228231)) (node (lf 60641959) (lf 14591099686940) (lf 60641959) (lf 60641959)) (node (lf 60661447) (lf 15972888006676) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 22027464740) (lf 62245573) (lf 62245573))) (node (node (lf 9434638162336260) (lf 209251) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 46485135) (lf 25008567336) (lf 46485135) (lf 46485135)) (node (lf 14918915655) (lf 15348110221354) (lf 14918915655) (lf 14918915655)) (lf 62248653)) (node (node (lf 4938833749578622995) (lf 83484) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7664854567) (lf 8953897938382906) (lf 7664854567) (lf 7664854567)) (node (lf 6165082517612825622) (lf 31730751548) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33485089513)) (node (node (lf 41760395) (lf 20438855696) (lf 41760395) (lf 41760395)) (node (lf 50691767) (lf 16247762769928) (lf 50691767) (lf 50691767)) (node (lf 24422989) (lf 12113433092108) (lf 24422989) (lf 24422989)) (lf 199949))) (node (node (node (lf 5509489161) (lf 219457) (lf 5509489161) (lf 5509489161)) (node (lf 6587435529) (lf 54041628) (lf 6587435529) (lf 6587435529)) (node (lf 28104297097) (lf 58540092) (lf 28104297097) (lf 28104297097)) (node (lf 61198023) (lf 14315952306214) (lf 61198023) (lf 61198023))) (node (node (lf 27821153927) (lf 202101) (lf 27821153927) (lf 27821153927)) (node (lf 16380783056038) (lf 27692932136) (lf 16380783056038) (lf 16380783056038)) (node (lf 13040393801) (lf 16385210637354) (lf 13040393801) (lf 13040393801)) (lf 30729779)) (node (node (lf 40184453) (lf 44123688) (lf 40184453) (lf 40184453)) (node (lf 7664849433) (lf 30117249096) (lf 7664849433) (lf 7664849433)) (node (lf 111193) (lf 16248993536104) (lf 111193) (lf 111193)) (lf 66975475)) (node (node (lf 5155429569463331854) (lf 25002275856) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8950050334534814) (lf 14525347691532) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 130783) (lf 11426507803662) (lf 130783) (lf 130783)) (lf 206101)))) (node (node (node (node (lf 83595) (lf 199973) (lf 83595) (lf 83595)) (node (lf 7894515137982608) (lf 7892864646271000) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 36419) (lf 28357195790) (lf 36419) (lf 36419)) (node (lf 6381115388755739682) (lf 8177087867297812) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7047339141565572) (lf 213327) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15966585310344) (lf 7471889933956126) (lf 15966585310344) (lf 15966585310344)) (node (lf 10354461197) (lf 15352403632164) (lf 10354461197) (lf 10354461197)) (node (lf 17073763371208) (lf 16791205083184) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10884489741) (lf 13770105589776) (lf 10884489741) (lf 10884489741)) (node (lf 50684561) (lf 27696602166) (lf 50684561) (lf 50684561)) (node (lf 14390073069712) (lf 29977245746) (lf 14390073069712) (lf 14390073069712)) (lf 65399509)) (node (node (lf 48053911) (lf 51216448) (lf 48053911) (lf 48053911)) (node (lf 5660817894048293914) (lf 34150087776) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385113) (lf 12112897269768) (lf 65385113) (lf 65385113)) (lf 17557085609182))) (node (node (node (lf 37032581) (lf 208171) (lf 37032581) (lf 37032581)) (node (lf 44386949) (lf 7895888303269912) (lf 44386949) (lf 44386949)) (node (lf 28642216581) (lf 15348104454164) (lf 28642216581) (lf 28642216581)) (node (lf 27576869) (lf 27959271484) (lf 27576869) (lf 27576869))) (node (node (lf 44899979) (lf 212315) (lf 44899979) (lf 44899979)) (node (lf 46484109) (lf 33327476766) (lf 46484109) (lf 46484109)) (node (lf 31864494733) (lf 15349988228134) (lf 31864494733) (lf 31864494733)) (node (lf 62248619) (lf 16244131530812) (lf 62248619) (lf 62248619))) (node (node (lf 28093784717) (lf 15419375140888) (lf 28093784717) (lf 28093784717)) (node (lf 47008405) (lf 27697650746) (lf 47008405) (lf 47008405)) (node (lf 32940337861) (lf 31730751544) (lf 32940337861) (lf 32940337861)) (lf 66973367)) (node (node (lf 14864921996436) (lf 17483252431956) (lf 14864921996436) (lf 14864921996436)) (node (lf 17062723131) (lf 15348369744904) (lf 17062723131) (lf 17062723131)) (node (lf 114331) (lf 8177086256685064) (lf 114331) (lf 114331)) (lf 205711))) (node (node (node (lf 37556871) (lf 205113) (lf 37556871) (lf 37556871)) (node (lf 86569) (lf 17477328719900) (lf 86569) (lf 86569)) (node (lf 10890808841) (lf 16795911120916) (lf 10890808841) (lf 10890808841)) (node (lf 60132005) (lf 14315683870756) (lf 60132005) (lf 60132005))) (node (node (lf 27552717445) (lf 209257) (lf 27552717445) (lf 27552717445)) (node (lf 62743183) (lf 7261197358891048) (lf 62743183) (lf 62743183)) (node (lf 6020685853485732878) (lf 28364535850) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 122479)) (node (node (lf 76309) (lf 12528863702046) (lf 76309) (lf 76309)) (node (lf 5588619149531696150) (lf 27430787136) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126681) (lf 32804497468) (lf 126681) (lf 126681)) (lf 33484826840)) (node (node (lf 12803069781130) (lf 8736601314180112) (lf 12803069781130) (lf 12803069781130)) (node (lf 66945727) (lf 15344344246284) (lf 66945727) (lf 66945727)) (node (lf 59095757) (lf 13487825776652) (lf 59095757) (lf 59095757)) (lf 208141))) (node (node (node (lf 4757210232804084740) (lf 202053) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14103628297) (lf 65073180) (lf 14103628297) (lf 14103628297)) (node (lf 29180138121) (lf 31999213678) (lf 29180138121) (lf 29180138121)) (node (lf 62770855) (lf 12117460672554) (lf 62770855) (lf 62770855))) (node (node (lf 41754251) (lf 203659) (lf 41754251) (lf 41754251)) (node (lf 90673) (lf 30108860456) (lf 90673) (lf 90673)) (node (lf 10891858449) (lf 15348380230704) (lf 10891858449) (lf 10891858449)) (lf 8813030826419378)) (node (node (lf 77335) (lf 47793718) (lf 77335) (lf 77335)) (node (lf 16257413673) (lf 28507678796) (lf 16257413673) (lf 16257413673)) (node (lf 23374361) (lf 9638996088840) (lf 23374361) (lf 23374361)) (lf 65918651)) (node (node (lf 7824008820896910) (lf 8950044010512400) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17071677) (lf 15972885909516) (lf 17071677) (lf 17071677)) (node (lf 30257029793) (lf 13075775780878) (lf 30257029793) (lf 30257029793)) (lf 214297))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e81653e4cf8602c9b763e484993dbcf6e005500b47f90d13e4ccde1749b853e1c44a1ad84961248cde02c9b861759b093dfd1fe4724f7b7a386153dcc842224c98a2244f6b20e8c8e29b8869260cb1e2a3496f260896e2e64f1f48390993c3cf9240241670599b51367cf8647d4c2742891fe41c4a6b3568cca3648c3e470920e46747331cc90990b7cf0e2db8f1d059db620b79b4220381666c08d9e3dc8c1e30985766cd8156154906a3da90ca3de9b0e19f8a693dedb026d883c21db4f733678cb20599b020b79b426d8880e4339b8a29a8f7215d867e6cd9b0e11381560f080661db90ca43490d63da8f7a3df906a47b8fb615481aa30c893a3848a6629b9b7a3f8c8422244f730599b020b79b426d8880e4339b8a028809a6de9b0e0f08a6e1db90d23de91ee3a78e1529adb4a1148d9e0b79b426d8880e15d8a6a6cd4d9f36780a221082de6d09b6220390ce6e29b821218c820599b02473893a2249e5a2998b1e3f8867e6d28dee38491ea47b8f723de9086434876e06686113f8d79e3f851cf0b79b426d8880e4339b8a6e08c820599b0247c9b4a19f9b0e0f0876e47390d547cd0ce6e29b823208dee47c91ca3de91ee5e651f34339b8a6e08c823684d9f4339b8a6e08c820599b026de894e36791cf3df91ce3684d9f6de81666c09b824339b8a32082de6d09b622038d9e6c3867e6d28dee47c979b3a78e094f2cce635053c34408f9747691f1367c94e01b883a32083c229b876e21a9e5243441670b79b426d8880e15c9b3611381666c3867e6d28a6b1c99e861cdde661da473348390c9059c2de6d09b62203809216290ce6e29b821218c8215c9b36357844e06297a25e693c22998a6e29a9b7a210889224e8d9e47091c63da8f7241a90867a185521cc873605981622d7917a3e58fce09286114f0c2de6d09b62203858a4339b8a6e08c8215c9b36357844e4f08d9247091ca3da8f7a41a8fe647b8552385800600487060b653c34339b8a6e08c8235782de6d08d9218291d76df91c5433db6247585726c093c20b79b421a286826c39b526d283c2019880e11482a61d990ca43390d23da8f723de909a4218fe679d860a1bb82d54f0d1d615c9b020b79b421a09b526d2880e1c69b7617385c26c2829a6ca822213486ae4f087ae4f25e733eb9b7f4859085475db3611382de6d084564759b823579b621659e720249e8641a90721a286823da8f7a6c39b526d2908247090a20a9880e1849e76197860a08686a61ab8c221419b2a3659b7e24e8cf2071802e12e5e7379c9b35475db366d891d679cc72679c51d71629b026d89b3611382de6d0868a6c3881679b4f8f3e391d57a5d20e414505b3de905946bd07e35ecc3e3e391ad35dcd7635e8b997a4c60a7a3d05248390817a2c8161825e877a1854e6c08d5e1629b817a1c1561525e834159e7f485906d79ade6a1da5e7b33c8d4179dc2a61945e731a09b49429cf7e4295e6f0f081561d99e6b1529e6779390c9798c5b66c25e5f7938fa9796c8420288cbe2224fef21080a232f888d3e1cf863fb5e4f4839069427d216427499f114800e029865a1a984b9159cbce26742df7939b7a32f85826e09b6215f9b021599b3612081563579e5a6c382de6d286826e28c826c380660f08156357979e7978d9e06a91d23eed1863ee5e5f210893a22288922c78fe32f28a8d0b7c0660f08842055844e1c982a6155906a3da8faa3f881aa0b7893a2998891796cd5e113867e1a29b526d29b8a1c98c8237b855641a90723da8f7a43291e6428876a38286ea1955e4f15f9b021599b3605585826e08d5e1139b62321894e7969b4a1c985567939069796c06e20e867e1a09b0e6e283c229b81aa21a9e573ec9e5347f90fd793cf6a4708d9d792d1ca791d1fe41051a73de91a630f5e4311380b21265e3f3f39e3b488902178dcca234f5e3332b8f0978bcaae40a920645b5e2b55f9416075971d789de2a7899406278940978ad4025b889ea5b95d5b78a9d5a1ff9d4978ac8062049d65789c9fe27c96f9788c0ae3348499787c53e14c8ca634f5b5b3a98e9a6d651234789121354cbe62ca8a323024d4f3548c423535e1b2f98b2e3035ddb2f98a1224989cd684cbea77657f36859a122ba57ef5fb97f22ba5e173bf8efa31a5e132108a8232d8891783cb3a0e05e0b2ce8385781d18e348d21a4554d1f3488c1a3475e032ec8a760f29dff4569dfb481901577dcbaa0f28bfa77cd012486918d77bc91e2555deb24c89d9779cbea228892628389cd778ceea777c55a1d55ddb22889d5775c8a2774cbe628689cd773cef63d15b1f2f98a262ef8c05489ceea3c6514f6c79b3a1389b4543ec35e282d0224888ff50e2d03246592250dec38a2b083791d3c8c62188a0a43e9216453474b1d38b961d25dcb0cc83aa1015dc73278d3d770cda636c8c6976fcbe20e49db176ecdaa36d8c6976dc3b20fe5db31e09daf0c683e105bc16e05d8b9976ac44e1c7854d769c44611c5da302381c5) (ReplayFast.packedGroup 6 0x45588d1811df320d35b872f9840e6e1604328b842d80fcbe20c183e180ecbb20b39f3580dcee63b88c69447d2064474a7729382ce7cd9dfe29d50f303e86fa80c50ef31a9ec23998eb540cd03243b881d407d0f240760332ec82ce0d39f2e7cd50a347f90a180bce6a7fd602b39aa0272cf9ff5808ce723b1601f38c8eb97d1cbf22288a1e7d1601b34480f621488dd2a3cb262a3506b2fc87e641a60172938a75804c19a0f4600f1f58f41802cbb2465c2ce4655c2b35c9f9d6eddc2a6ed83c274c600722688d97eccbb67ec60032f29efd7ffcb3e3af5ffb39c9ff738c8ebd7fcc4561a45fef39a8ebd7fac09a0be4f8300591863e04a8f3928a8d7f9cc9a31a5fe30c183557f7c0ee0d75daf2f8879a76b47cf2fb87cd7f6ca4e0af8a793f5d0f23f5513b48891397bfceea2a8ce323c443633ba9efd0d3c3622a8834d7f5cbc27e9cbe61039fa52a7caa22a786c12a1ca562a15b0b2959b097f4cd122c380f622689f22365fcf2b08ae63af5fcb2f38f09260ca562f28e4a2605fc707c84417e4cafe7e45fc373d894a6e84a8f2958bca2a3514f736850e4535b7738c9b757efc2ce0f35fbb2958a8d77ec3523ffcbb60668ffe77e83c97edc2f60ba804d7ecc19a0f246d33928f111b3c6ce2b986d16dfce7e7c0506f41b9b7e1815e0b2f99fa5047c12e782410f047810e0135faf2fb8ede39f87b63d050af1ae873e42b90c748690c57eaca4e2148a7142ad22242a5fa72cc8c0d7e8cdce7e7516748891662ab5f9f39d8e7a31a5f9b19186b9451d1e24515f9703c835d799ce4a7995f930b383557e3cbe67af4a8f0bc8a8d7e2ccf2351416f05b804d7e1cee23c45f8339c8ebd7dfc6322095f7b03c835176dcbf276d5f770ea804d7dccb022818bf976dc7a676d5b772959b757dbc1fa7795e9b2959e9940dd0f240d5f6b1f786d57d9cbbe28b8c097d8d02a1ae90b348190b17d7d1927d6d2063ff5f5739b8e6631a5f532f09f4f3ba8f117bacaae3fd922245951ef47f91ed408cbee1f083fa2e58f413bcdeea4084eef3bc8eee31a5f4b2978eee37f5f4707d89cd7d0ca562f18a8d7cfca562a34a8721b8a85718dc6e2039c617ceca562a15f370e787620f35f330f39f2f4048ff97acc3920c19eb20f85f2b28283557c9c3067bd414f22a8ae9052c14a006814d7c8cede7c7cbc23c45f1b3399f173268d457c4cd0e3b15f0f3738dd631a5f0b03c88d57b4c2ce2939ed17c1ce6a7c0cbee3b78f417bfc6621d45eeb4889189465cafe2939ee943bd19643b521f488921d7bec21e0f250cf19886d51f3c7ce4335ed72f99ed57bdcbe21de83a20f85ef318c88317bbc8de455d1564869119456d2064565eeb29e83567b9d1564868ff97b8cef639a9edf2fb87aa3d05edb455921a4095ed72cb9ebd7b4ca7a7b3d15a48190160f35ecb3398f3d7b1cebe7b0ce1a38a8c69404d21a4045ebf2f08c0d7aed02248890e17adc39276f9eb30f39e6b40892224035b870c99db56ddcbca2c88a8d6d4ce6a6d0ce3e6cdcb223af5b2b22688d56c6cb0a2fe447301e84716c2cbc621b8a89482c7022c5835d473c9327754d073418d022ba50cf3bd906b39f8f41414cc763a68d15036c45a34180d9410c56231a500748291964014f933268d41224d04247f91ca36444a30599b1a1119b521289b4213a889240e920e414906a6ca9e6a6dd90ce6cd85ce3e49b09433de6a6dd906a6ca889240e920e6d481666c684a26d084ea4739eaa433506b79a9b76224903a483906a0599b1a11185c217785da6e19b3579adb521289b4220081666c684ea2249e6340f92166e0d0861825b4b1819b036df903d224db520599b1a1289b4213a8891402d00a4104dfb2cd8ae91b2c46237e86ca6d284b93e1cdfa2ba44a36d484a26cd81666c6844615b9b82322856a6c0806a11d903a48390523e144a36d481666c69e6a6ca84c61289eaa79851cf35a91cd79adb520599b1a6d8844616b85aa6c29b760589e696e1db866c29eaf35a9ea1224c1666c684462245e6b1fd871e79a5eab02c84467aa849a3068c2a11b9e127a85eab1119052415920e485903a41b846e3079ea1128c1666c684c61119b761ad9b62128920e40e889311b979e11a8c8a6e288926e050d747690d57a9ce323b78f117a8c16215451cf33791cd7a7ccde3705e9b2ee8a8d7a1cb3634e8ec13e1c1666c6859e1689b2a6dd84c63e15e672f28f11128d05241a84a1784de4e40e5107461910576ade9640e44a31c7854e1528c2a00284a16dec8aa013486720e8a6e2195b4b00c86796c3cd6a76a57a30f091f5224ccaa0599b1a014807a01c806a6de9b0e6c088422a088915e7c446324846d5e6cd5a36451f7054822206740db03684b93b2c09e7844ebb3ae8abe3b251b71828d1642283bb47f91b50edc3ba0ed804d47cc44e1c787fa79b51eb029804d473c44e414906a126800a1544faf4858fad434cbce3c450cf6e185e66c24f673d98015432c222181509b11286ae1954167)) (q (ReplayFast.packedGroup 6 0x18a8825887c59e1d2621b0e2a155885de56218617f075a17e26f621334e8ec5883c1d6092620b07583dd881c8ea75261570e8a155880c0ee4854dd3442904d372cdd23728c6987fccae22261eb3cf8f4236f877287a89c187ec39276b61f70e483e187cca72838896187bcbae77ba0e229c61eb45290360f961e74039e3a44ea18b86283dd6f9c1d66f961e33bd8f4d877ccee77161db22889c9875ddc280d8f09874c3920f361cf2479169872ce6637f61c732d888d870c1d60f961bf226a01986ec1ee01361b72238cae265420710181ff07f820601361b384e8f1986bcef22fe61ab3b7a1a739a8f3d868cd8e3c2619f34c8c69866ccbe3f861972808bf9863e18e29e6193805a18f348918e2fe618b2aa89b9861c9e680661831e383a2822617f2d583dd85ecdd63739ec185dc0c614d617340483c985bcbbe786616b3ba8f157d7df5e7dc61672b789d9845c19a84561633b78e7e1f88f41857c30e1bd9f9184dc89684d615b2e38f197bbc8522eb9eee80561571e5a03d854c096222614f0c181d60d4a14b7d69141851cae60fe614322681d68509141826e09a29e614344788d984fcb2a303610f2c48e022a5884e237a10e235613b2e3899984dc0de2446133257a12f44d901984acede1fa8f41849ceba848cd3a34c888981ee07a0d3611f1f68ef63d0414f451902d033c0ce053611b25d82dd7f6ce027f661172ed901244b83ca2d58955844dee60d348771f7a095049c12621d890d2abcaae44888d9833c3b210151ff020813d0cdc336833514340a914247f610f2aa8ea20d7610b2c89b7638b82be7ce8352213a1072aa88d5840c8a227360ff0c386f60d760fb22689b945bcd1645b91b183dc08a22160f3484813d83bcb2e30160eb0c183920f760e704c8b3634ea075838d13645748d32eb8852234a015837cb1a7e343330cc804d836cb9227660d71fa9f05834cd0e3b060cf19982b9832e0363c460c724989c9830cbc23045b4b6d29da582fcb5626e60bb0cc82b9455d15623560b73929f3982cca9679686a182bcd8e0b760ab3b78f45780cbb60b39f922149e0145ccf8245c60a72f0a0a32ca8c05827cca2222609b7b98351825c4a61b760932ee8b1a301607b3a78a7981ccede3cf601b24789b57dccbaa8215ed319886cd7acdf3a7cf82f62225ea334e8eb979dc09e2225e6f2f29f39788ce3e7cf5e037b9a01577dcb3634e922f2448ade3b052232ef8c05486cf763ec52171bba071484c0820228a89483c0ca2ba520721e9f39480c95226d913a44a51ff2f6a0791d3c83a1d351fb2f89eb1478cbb27b4499f116899d477c44e79b51db2939e01471cbd677d51bf2bda01946acbd67dc44733258471468c44a7a8519f1149e75461c4e678843e72f883e5124c44a124465b1148659195c452195465f114865d194c452194449b1128499125c44a12545531138551152c44e15245571138555153c44e153486320e886121ac83a21a446f111846d11dc44611d49bb2f689b929eca4e29e4a732938a710fbcbe20fb43df2f883dd0facbe20fa4f372f78f35270cbda27049b72f689b526fcbda26f446b11184693ddd1fe3dd4fe747f8fe53e8d1fe3e850bb47f90b93b6d2163b6516f485916d3dbd2163db503f485903d460d21647140bb47880b944dd1e244d4fd34788fd13f7d2063f742af48182ad45fd206480511348691113e2d21a3e2512f486912d45ad22245a50c348890c1437d0de48b517b43791dd45dd0de46f510b4379109227d1862274fa74618fa542fd1da42f4feb4768fe930fd20e30f4f674838f653f0d20e3f04edb4848ed9398d1fa3984c3f4678c3d45cd1aa30f516f4688c3d2d7d1822d7516b45e8b5d444d17e2d74aaf45c8aad443d1762ab4fdf45b8aad3f6d16a2ab489f444889d3e6d10e22742af3f782ad3e2cfda0ab40bb3e680b9005cf8a0054f773dd8015823ccd2127c44a127608b0c683e32f883e1821cb0a2fecbd62fe4a872c78bc62a15db32f89db17b2cbee7b25f672f99f65808cb3e8085ebf2fb9ebd1b2cd021b24f6b01d8f697abc44e7ab5dcf2fb9dcd77acbea77a48832108881223c8422234dff2978dfd0aeca620ae44bb11684b9304cbe63044c0f2f98c0d302cbe63024c072f98c052a5ca562a54a8b2958a892a4ca562a449372128935221c842221488b2108889273cbea2734c172f98c15274cbea27449cb2fa89c9275cbea27549db2fa89d93d3cbee3d34f3f2fb8f3d3d1cbee3d1467b1188679100cbf210043f72fc83f50fecbf20fe43ff2fc83fd3d0cbee3d04f4b2fb8f497d2ce767d25b1f2ca9b1d772cbf2772601b27fa019101cbf210160831dca03d81fc8a62ba607b0f78b5626e60772288a1e24560730c39b1b2c28bd60d79f5e6c6606f249899581ac07e04e60670a18149315cc5635060630c386c17b2ce7a7b2605f3b79069816cbea2288ae9815d0c640960532398ae943fcd963dfcf7e43f604f3298d45812c32e0e0600f2fb8ef680348d3) (ReplayFast.packedGroup 6 0x5f1994a161991a64b992620397fa150a3fe04a8be62fca40710e98c15fecbea2f98bf257195be630843a070827e5fe95b9900c60a42f908d8ffcbe62fca3fb10d98c18fdc5aa16e85b664399526069e427a09ead8fbc0b233484998fac25a5d863df09798c15fec9e664f57db26697c615ea3d9266c99a320c5768f6499b320847a2df8b7a2fca3de5f4a3ee03797ea26682be19f836e1d697da8fa872654294320c18b0a0d48ffa40494a656dc3922ea83c9266e3de5faa3ee5f48c8211e8ad22b58be62b68bf22ad95b61fc899a10c821a18f82665f597ba05898fa1818c2a35a908a42098024169e4e790854a5f2871e17797ed266c47a320a3de8fb97ea2d895b61fc97be2fa8b762f98342107a3f65fea3fa2908a4623b89998fed7e22fa8be62908a4624e897622d89025fd97fe01d8c7a218910242f8ea61c463f74f48bea2f995fe27d95ed56dcbea2f98bf210d843a04b82860a097e25fe97d620395c656f89ee56d63ef8f7847a8fba3f32de8b623c463ef5fa974a5f48b7e2de8ada2ad86821a283825f8875a5f697be0d2872650c63eb5fa97d22df8b7a2f9875a5f6872656a63e7462a2398f8cb7e2dea3e188ecaf288e63e319887598f7c58a8f6cb7a2d88f15569cbea2fc950a07595a557cd9ba2fa8ea657c63d745d90658f4c0be08563af2b48ad62b68ab65f5980216e97ed641daf6177999963ee3ae1814c835f08572162857e63498fa63b98da63a880e357860a42090867939182153872663886826418c8236463cf01a84698f1e3c669e9a0213c99258f2cb3e3b163c78f19a1e13e99198f1c4ea1419945051cb362cf8145068c06e2189e5606863c30179da58efde4a36563bb055a3b18edc8ee79663b335a860e8ebe28a15463ab02c8cd21839e8f7a384998e9cc1a30a8d958e8c15615462eb1eea2e97d9cb321089f654d5c89a27b89b94d4d3564d4804d8bac4128ba634f2b98f3e1778f415bec07e096a34d5b8d6e65b889ee5be56e727989fa5b9639f2c88bca38b9f398e6c8f6328808a223522f2cd922d883c9ea88361f329e9dfe7ec4ef32bda1f105ec2b205e804d29acc7229a4a9b2a68aaa2fe8ef20f8639737b90998e4c08a32888f6222638f4c192861bd937a4c1928646592b18e2cbca2f38fe18e1ccae32d82dd8e0cbce36c8f158dfc6a20ad86797e8df023b79fa18dec01e00e82f98ddc4ce1369ca58dcc97e290636f0db81398dade4e15363671888825863caf2863627f2bca27d8d8c19a095635f2848c058d6c4267e363578968d418a1c2ce82b5e338a1902577ce1ae0f74b472f28e4278c9f390f5ddf20f443c70f18b460f54e8733a8e858d4c0968d3c16a07151bb05c81c5227c83e333889e46e8d191afc44a11486bd8aae2aa4634b4b40b914640a8be2075889a3f78b4a26e634b3779dcd85cd0260668bb685c63472c583558d0ddba3c5493324c804d8cfcb921015b0b2c79b098cee0363c5633732685398ccdf9e3d2632f07881ea013411304881120135f5f7d79f918caceee8c9cf427e8dfa23d15edf3bd9edd8c8c4121e9882d8c7cb8e263631b0ec83fd8c5cb7277863134649f7107bc8b207b89cd8c3cbce7d34dd3374886182ec3aa82e630b2bc8baa4099e3a4048d2246283ca80589462fe63072f3a30336e8f1582bcaf22ec8a020668bfa471918e2d5912e348895e82b8a7989ac19689a62ff2718a418bec1728bdc07e07162f33d494918bbc55a1d2629b2e38f450cec30e8a643330ce83318bac1f20ff62df2efa2dd7cac2ce2bf83927ca62e72888c11526c30e0c19499533ce5639494cd851c7ba07c8401408e1463038abe2b09021851cb722db87c285187c23d04c172ca8a323054aaf2f6889a2ab51972ec830e46562e30e4a03d8b7ca2e30460ff2c580f283f62db2269e2d87ccbae214a1f18b5c91e58f5f2b0c69f2a822614f226a14d8b4de463ec62cf2b08c0d8b2c7921e695498b1d6163d496218b0c3067caa03d8afc09e3f8614f03ca14d8aec9b23cd48e323e88e22ba62b733b8cea2ba62af8ab89cd8accba229e62af17989c98aad12e25760e32eb895e8388a79896cc9e896500b11b900a1db62a70c383558a8c852805629f3948e56595629b0c195318a5c7a2777629318d85998a3c60a8a2de7e421628740483d18a0c306855902a3a79f5a7e4627f3bca23989ec70603b834d89dca0206691c5820e08220962732cb9ff97bec3060e48afe0b38bb28268a7a454916278e901e7be83dd89bd16a40360af380a0ad89ac19a0638017218910a00562671e78825898c632897c7ae209625b32682dd895ce320cf8e721ec86de3ae8ebe2cd8cf20b78826326851e35162532da8c05893c0de122853d7f7c7067f7624b2128b99891d17600562431dc882588fc0f6094623b2e88bf988dc4b201362333398c9e31a50cf2b08abe1e790cd0d8c3b20d85feb19883621a586920ac9fe934dc4a614d4d2f34b8d3631a622f78ea15588accaa889cd7231a6223))) (q (q (ReplayFast.packedGroup 6 0x1d4d5ce1d4950e15a818a2f98bf2187858e156855e5d7982210d84622b68ab604a838214c82b60bb84a612a867a319804d5d7cbea2fc98c2636a3ce40f9086181821a08d97be8f4975d574d82263c47535748752601587738c8691601cbe65b555d31d48bee5b787523d496da2b58ab67fd47532df8b7a601982261d95d21d4862631b98b72fc98b6548c78a1e1877e54858b72fb8bf262d96221de953562dcbee2fc87761e0954d31bcc6e6835877543856a0628ad62b686d61b685aa170858d614c8122059a01608cbe62fc8439574cb7e2de8bee2fc95d21fb550f543a3f1601d8ee20498e95fad8ee636880e63a550f5438b7e2de97e9600cfba06748cf6ae88ce68a57eb1a095d31568759543c47a54395cf2f995c62fb95d22de8b623d48aa2573550f11e950e2f98bf25fa876263b843a18997f7697881a68257ef099810e15781855facbee2f995b352c8f5a52f550f11e8bee2f995aa3d695b1542cbee2fc950a2fb8bf25fa950e1e595d15facbee2fc877a1df951d5f6cad62fb8ada2fc87ee17686d954ec79a1e495395f1c0ae575579f2fb8bf21fb85c21a9979e657566f1e3966d5d7cbe62fc821a10e975d5efcbe62fc821a088843a60457af1ce86aa1954ecb1ad8495058c1621544c6f2059a95262cbea2fc816a3b248cf2039a85167d9761709a9515ac8ce15a859e2628c6e233856a167898a182856a2f98bf21fc97ae203843a63a57af2f98bf210e98ed577c7fa2009a5d569cd6a1544ecb096a3d131bc21a183499b3328d19262c44642290827919e4e11c846a11b8006017807231b8c1e31f8c92322899a15e8552674987667d898a2a0a2bd266d7ae6bb459f15a88ce5fa899a3b2859e11a4ecb324980631f97fe32597f601780725d297c65ef499b5fa846e167d03e4219e8915acad22b58ada2ad859e2668eca15a85a25fb4ecb233899a577903a793859e56998023b29eaa5f6984a16f9ad95f6c5ba16d98593b2d7da3b2580367285ba67b57db0588552357a3ae16199066b455a7577903a7939e965698d6a7ab855200295d63b2ceca16d85aa6084ecb61285ae65f499b16788ce26697d668397da16499ae3b2903a7a59e4e6009a2a17785e66579eaa60b580335a9eae154982e00285da575995d5f6c59e68397d6233857a6888c8a11b97d340e9e9617385c2174982e6579a2a5eec0b257555a3031804d4f1cf521c3459f2df8b7a1dc9dde23393c6568856a577903a7a597d216785a65f297ba02c84915f4c56a16797ca1ad97e1568d3c623397d615e9a22322846e40e9e96568995e5e786b6680579f125849233780b268a85d660b55a315e9a22322846e4138f8e172979a68a53c7233899a4f197d6682859266b871e3b2903a7a59e4e6c39a2a153854a30a800a058849a60b85e26574ecb1118ad22b58ada2ad847211a979e5fc807268b898a3b2987d4f1c8ce56893c5577c44611c846a11b805e01c8c7e3248c8a60097ae16197f65d297be5f19805568cbee2fc861e18895a6577903a11b8c8a5f6871e542d5a2542878a56c57af5eb98b66be9ae65f1ca828e655df35a9e967939eae6c38552610800a16b95d665d55a75f485866798c8a356889211b53c723395a657793c65f485868f653c75f181ca7aa85b24f185865f253c74f18d5e66657c75f1991616f9851645c58616f97b9600daee16197fd5f6dab216197e95f1cd8e35785b216f93c5577d80267b9af26ae858631f871e6bd846e35797c5569c8ce577980267b9aba161871e6bd8d5e32295a55f1e36a40e55df2fa8bee33997fa37885b216f8d564f199e6656982a32280b211b903a7a584921ad99b94f1d3c66149842322871e569c54e784846d4f1c1627aa855266690723229e4611b48cf2668b7e2de97c65f6991623395de654993e646861e18985ba16f992e1d59936606871e56993c564fd7fa17f85915fecce62fa8bee35c8de1577d9162fa8be635a97fa1fc862264b8592646993e64d994a606816263e821a577594b1fc8d6a2fa8bf205a85da6438cde652821a08580a67a48499652d8fa181800a7a3593f36f8bea2fc87726c385f617b9e4e05a80d2420821608686055fed9162df8b7a5fe993664f991a187992e1d5871e56b593f36f8bea2fc85fe17d85ee05a80d28f782155fed91664f991a5fe85da60681622f98bf2652a3b15fed91664f97fa643594b086a4055feccde6468bee2fc992e5fe871620587ee1a999477a4849564fc5aa8fd8cde64357fb6458d6a1539e4e4209e8a64b55df08ca37264f55d73378499233d5d626688ce5f155d72668be62fc95d6901834265187f2188991a1c49925575c99a5f197da0d09916189991a57795d65fe55df0868d5e183908a4208fa27938552001800a05880fe8fa9819576cd6a63e48cf2f98bf28fe98c22f98bf2233843218d827615047133a9a4021c455d710798c1233d9462fa8ad22f98bf22ad98c210c81c209f827664f89165d888ce57795da27995d55fec99a) (ReplayFast.packedGroup 6 0x65d433789782e715a8bee2fc904231b82e61999a0e1fb86a60cda3f21ac84b21a0868a17085de19446b38fc8bf22fb87ee12fa3c65e78c9e12d8d410cdcc6e2fc8bee410866668387ee68282e65fa856a0cd979e17085da543466731b904215a86661ac83362f446b32dd856a4108c6e19984be1aca3c65e784b61708f9216446b32dd856a4108c6e19986a60b984b217085de1b186b2194d8ee61898e263499020a9872635a86521534b7741082e663c46672fb8bf21fb866654743370b997ea41084b20cd98f112cc2e654285690cdcad62ad84b612c85c217685de3af84821158b7e2de8b761a283363099ec20138d8a16281852f4cc6e410856a8f1979e1998bd21b198752f4da6613a99350b9c2e62f44c272fb8be62ad93350b9c2e661497f5199c4be2fb8bf21fb866668342e715a904231b8c2612f8bee2fc97be0b987ee199da6613485025d242e715a8ad62b682e611886664c59a661b784ea14084b264d97961d4868219f96128e693326b8989e29b9ac50b9cad62fb8be62b68ab61b6845a12c934a0e082e64d1534b2b68ad61b684b21168b7e2fb8be62ad836e0cd934758493374d293363d49ffa4d1531715a8ada2ad84621b186665d787521a0867e4f18382567a39a4c597cb69b84d266157bf15a904231b8c262fb8ada2fc8ab66829a0e1fb97be11886c6199979e1d4868219f9a2e0e0987e8e69a164c5ca6e4cc93155efcbf22fb9a0e1fb8ad62b686da5f685c2543c5de60b99ae5439a29309cbee2fc97be6829a0e6809a1e1fb84e214386a6657977617685c217786c60db982e66b9a2a67f8c2661f57bf2fb8bf2320836e54787ee1a997b617685c217786c656697be1419aaa69499de62b8c2661357bf697988e60e99ba68d8c270a99eae1c9865330986515edd7b665b84da69e57b71348506664551f69985066b34c6f2df8b7a156875a31b951d4c5d316608553b1bb9f29542d50a636551f2de8b7e156875a19b84628f8871615a84be2b58ab68f1858e164979e5478c9a5ed8cf212e801a00d8c6a3558d423af8e3e3dc8bd254e98c2325807a11d903a793854e66b84ee5dc57b726297ab5fe95ce17c966f33c84b9573c0c602f85f1547cb7a2df855a1d6a3e215a84be2b58ada2ada3c6164979e3268cf212e80c60e0868654750432df8b7a1dc9dde57395261dc92c6410562b157a235410cb7a2b58ada2d886de1b5845a12d866a76e8f1a1a08e464108591584cb7e2dd8be62b68bf22ad843610e93160e082ee013855e07881b206153172df8b7609d97ed4b1cbee2fc93164d287964b1553b2b48ad62b68ab664e97f213a9a6d549cbee2fc98b6549953a59b9555549d8b62fb8bf2549962a1e596115e7d75e680991a131995d5d7d75e64384ea65b575f13484c2649574b65f97965d1ccf203184b9583cd5e15455f354094fa3d494fd567d88e134986d566daf21419a85547cebe350550f7ab9076435876a1c7872668386c667f550b63284d263a53c76a384d2669508f0998835320d08e32097a9423c50a1409a793cacd5a3654c83141850a5e14bd32f98bf210d49b301983c2600472b5d297b65dc82227aba28a18447135f884d25f246b31a2a3f1168c21e02a80fd167c38a3cd456b15aa366167456b15a85a21ac99c2055859e1888b7a062858e32085961fc8bea2f98b626978dba3c486821a29a3e62582a61c4821a08f8a426a8471363e860630c8d6a4229aba42885de19686ae65d46b315a859e1888b7a168818a163847a2d886b21c483c23c486821a298851c4cad62fb8be62ad94be52c8f527fd94b91acc59e1fc856a0628622168858e11e8c824238726165950a67b860a4208fc24228fa20ee90a21ca87ae1dc8bee2fc99ba1c48bd2547959e1ac89b12f4c59e168856a0628622163847a1dc87ae32087f242387261ca860a42283ba165871266e950a67b90823f08fa242e90a22fc8f2a54587262f989b24f1959126cd7462f4831a860864e1ab902a65685da33c899e60a84ba054822203181de5dc89b2015810603f8b123f7471366e97461fc8bd22b58bee2fc8ab66778ec63a9871257c951a566960e0ce8d1e2c4a03e397a2d9542d7fa17985de677982a65682228ea508f1da90d64238609320c7f268299ae0558c6e1cdd9fe1c987361524c6f2de8b621a08f11168c5a2157859e188856a3208c6e6469a0e5f4a3cd31bc7f231b8bea2fc99368f3903e42190ca181984a086823608580be5e54c6f1fc85ce17085d25428c6e182990e4229e468f3550b654985a8f39b024324c6f182908a791905a8f397ba60648cf1ab94a11d4cb622ad867e1a09f3d168c59e188a241167c752168861e573859d168cb7e2de85a21dc9dde54245a3543859e189982263c98c216d85a216a98126349eaa632459f1d4950e15a818a163855a31b85c217485ce23397be5e7880e64b98425d7859d5e7d91a5e79daa8f357bf649983a65b975f8f395df76a97b931bcc6e1d455cf5779a0a1fd9a01)) (q (ReplayFast.packedGroup 6 0x1e28782595591b1299821645ce463899f0d643d146457590734184b9312cc4a3168d3d18dc63620d40a3028a199220e38622059037b2a35563dc90235358f311e86a163be37e1a458eb3268541638d12e256521323b921222258db11598c3117858d258c54234b98c1256c95a2d08961634d8d21e5878e59558d35a8879a58558cb11e858d588ce4a58858c3150853233c9dc562dc47a8a458af23aa09d627c1d626e589702f8139613ce5661347331cc8765623c6c619e588732d80963f8587f0c1a20961dce7e3d24ab72ad8b99079c1e686e586f40a9f5a5ef58633b78f15616c55a17d53174c5847a85d813d58ac5fa58a85f534dc47a34d585327996c5613ce52597584b4bf93060135843031814160ec9d227688a2292582f03ca10d588d6227cf479f1e78662209a21e1b356232c7a0b1553c4561a355371e0877a58855235489536553414f24781d60f7814e26e582b1f19ed1608c47a14c581b2118a5a2ba41b306c81ba013581316c85aa3d3580770b9d6229b9d71600dd2a74b894274d57ff75a9d622509d6554dc77a54d57f7245890e3288fe14a9c0be01f81414a8ca4e2eb91114a6d2a24a9804d4a4d29a4a4804d4b0c7e239f832e8254df71a8868e37d86794afd2be4b0804d4f6c77a1e093d95fcc7d28c644030ff84022dca2cd5fbc1fa5faca1e84057e33b78f428c98abe2d157db0cf87de10057d707e8dde2754c0b2888c0a2ae8ac22738b920fd57d32eba2a154dc7761df95355f2c4da8ea57c32eda0115efcb167f757b72bd9eed234caf623457ab020a36d5e8cba286341272c78125294cbaa87442af29482ad3e2ca523e24f9b20f8f995d2cbee5d24c8332d8c815e7cce63e457972efa35d5e3c41285147cb2cb9fed0d8c7ca0d8447311184715e1caf22e8a191327cb1a327577f2cca359408c41a40857772f0a0ed5dcceea799576b19b9f4924cc9d627488b224c49b727b889a26d520324792015d8c3b22fc8eea2f38b995d7c3b20fd575324793555d2ca5a2118b3e39a8ae95d1dc621fd87fa716569f7549bba2539d455a4c13228d56633d493a9584ce320b755d307e89d9567c12a351559b2c68bba7ce55272e58f15547c622897550f18f8835542e22e454533739f933553dceea2e654d71e5a1c1516cba6279891e8aaa2394f1c842211812e2ce890d0f5cba20f5a2394c4d3124d2cb3e7fe53472cf8a5a2118e724cdc32e2ba47c31f0a3654cce27e0f8531711e863615052c71f89f05478c7ae19e51871e88829410c7be8d950071c0a3453dcc47a1a44c9f2ee8a89320ca822234c6f34aa19d309cafe4784bd32cc9ebd2ddc09632b8f712d8cf525b54adb118845e1d64ad73628c691d4c44a46147370e8a03d1cac12a10d4713148974519ad04a3e980fd15acfa641242e70b9856a16e85b618886262fa8b7a2f98b623c58dba1618a42608981264097c263d822626a940915ac2e618886265748ada2b582e6188871254986de11684b61b5866a189856a12f8bea2de8ad22f98b622ad8f1636e9ffa8d59dba29088424b1890a7899d591c4cb7e2de9ddd12cc0c633f84b90cdc0665e842f34018ea90b9cad62ad9ff60b9856a12f82f28f1979e33c8336031a25e12e43370cd84b264684f65dd44b314084ea5d84337680992613b97850bcc2e61fc856a12f84820cd84b28f6857616287360bc99ba5f881561c497b632080c612e8cfe5668d6a1549e4e4208612086822204e983a63a836e176988e47c951d1c4d9ba05587f25fe9a8635a85527939082184821a088823608f983a5e19a7202f865324081410bcc7368f6858a15d856a0cd84b20b987f212f850614084d20bc8bd28908c26194872a20946530bc87368f6858a15a959e1c4856a1cd86520cd84b28f6858a14182f212f857614084d22f482e68908c261fc91de0f087262dd87521a093c68e697ca29b94c61bc94f51cad7fa17697aa1ca9751309d7b65ff9ace62b85da17783c2019984e56691f67979ead2f4d772656974667742f315a87361348502141a3da15d833612c82e619f82f21bca2422de8b7e0b9a29615a84be2fb8be62f48b761c9a2c50bcc67e15a87361348502141a3da15d833612c8b7a2df82e68a584be2fb8bf20bc961e54c96621e58bd21c98b750bcc67e15a87361348502141a3da15d833612c8b7a2df82e68a58bee2fc86ee0bc87721aaa2ca208977e0db94950bcc56a2de8b7e0b9a29612f8bd22dd87265358bf255283920bc4b77691977e6948b766594bd3672977265699de2ddc5da5ea42f315a86ee0af8bee2f98bf25ab954a5a7945a76b82f25a48dba8c296791cde3da162857615a833612c82e61fc99ae5f581562dd867e1cd4b778f6858a5f5857666b856a0cd84b212184820b987f22b48ad62b68ab661f91de0f0872667f87521a09a2e2dd94f629b97f236e8fe12ddce9e68046b31708825199ce2631a465319484d21359785194d96e140976912cc4be6829a5e14185021349aaa5e39746) (ReplayFast.packedGroup 6 0x1e38b0e07583a20fbcb4a0fb59ef1de99ed8c6de5606a53372fb9335483c32a4836317116845e17c416f0c8816d8bbcbc230160d32268bda2c48a4e0b38bb282683523808ff640091664488e4e834a0058b6ca4e80e901e4434dfb3518d4239c8df98b3cb222f29fc50d6c6ee03b8359008c02219e61cb13d84de725590373b84c672f524b3b79901387df462e0a05919bce1e19ba1c92abc89a2c58aae4438ea63c39f951eac7aa8d9524749292468b162cb18888218b1cb2e2f0a2bf5848e3238e9fc5773c3b28af5c2b7c88bc23ba8f1632a9f0270a9dcd8afc7d277862b32f09efd85ee07285e9fed8aace6a85ea0717f1cf123ae8ebe33aa0350d5c30e1bd83556b8df9e81c4e3b38e8c9a3ae5adb0fe9fc610157476b697466b89c698a9c60a422905a5ee4f4b39a8f492b5ca5a2978b822e18ad5223cca2223416335781614f0c9422318861383ca6e21993c238362a35b1971a3d69721878cb628785da703684ba0358ae9577d5de769401f00b801e050629371784c2714628300b801e04e627f74a9cba1309ce9892cdee196456b018856a041624331f9da588fc4c67696237126800a154622f8d496fa243621f1e291f9844c6e68a94c171058c15828ca328285e0b1089e097e5cb127e560972e98a028215e8b1099e0968ae1125f44e1344e9e3a0e49e89367cbb6661959a0af884e68a83c5302ca2230242db0a98a6e37b82da3678e11244c2da82588690b5c2a60b548a7229891132dccb685461f32cd8b2e29261e77e7892f24b89d9878d6da5ce8f5a5d04b638748b625b761d33d58f5e5cf54e32e88ba62ea94e1870c456116853115ac56a11c5df30e48b062ea9df17eec41e5435cb358195fe3d49609719c4163545c437199c410e1c54a7a084950dfc3860df80be0208179728dfb666143472c48aaa0d188d92c9cb267ee550b2bf8bb28a0950a75a4ecb1348ec971cc7b220a419f01983c20675c4f05481a5711dca272c84da7245c437109c461419c4d719dc6613c84ea71c5c6771984fa71661bf39786c186ecbca3b78f097a4ca067a461b72a989ae4444c0b07d8c0a1058b6a2dc89ce2b883f5783c21a78396d5868c2ce8b056cb0b391f95a1c3a21de83e5599d6661e5877a5b25667599878a5a1619f3d697317bbd13a78e9eed481c60288f4e3738d8b22481552354d9521302c416302619b2bca2b181fcaf281f57d32bd97d14a9c25a4a9610b2f2a109865cbb287c4b4b27c8b49780cafe780609b2bfa0991d3c0621d361678598f49864cd263ad618f38b8a85862cb2238b9f8185fd3fa3d6941985dc9f6856e15a8f9514b075914a26f615b27da12d83cc4a222ca0f1851c7d687861373baa301785cc6e1504eff3498ec53becefa3bf8c6e7858e6e3b04c3f30f8e0984cdde616f8a0d718dc625ad5f432c89f41485c0fa485612f44e9e3a075a0bf0fa83e62aaa0bd6b4ca1e6b46103287829982cca5a8925e0f5ad8a064fe554f118954d046c11a783609f24989d1159c5662658a8285654471c09445825cfea440607f2e88a71815ca622978679804c9f658f5fdf23580de0e05f0b21f8a897bbc1d685f8aaa2704a0f2498a0e8765ed31f5a3257aac7a27785e9b1eba2217a4c0f20945e8f2e9a1951edce7e1ed8f497a2c91e78fc1d68625ddf1f898121b759533b7995105bcace0ca816d22bc8ae2ba438b0e283ed75cced64a85d6b0b38a796a8cdba0709aa1758ce4a4895d5b24f92a171ddf3e2a58b1e7965c6327b96c532bccae3f85c570179c2f3229da56dedeca34f9dc63c24c830278c816c3c55a715506745e9065616c7c66165afb380a1a154dc78a54d5af7392998568bc66268b5af31f59aef7af8abe7c05ae713597c56b8c7f62009c5d6b6d74671d5ad322897d51d2c4621178749588cbca5885acf22689e22355ac703484b96aeccae32a9f396acc08e0be514b45290360f75aa311e863a1665a9711e855a16450fb0c190fa0f75a8f28a886e2645a87815874169ec0be0135a7306688524765a6f86d899130fcc3e4795a67191873d093c24e0f95a5f1f5a315694cc7e11d5a47286963d68fc7d68bb54d70e894d5507c47a5075a2f1f1a2ed643c8526439a2d68dc18a0a75a2f278a1bd68ac91e84b8955688c86e2c7996e045890d687c7028b0487b21e9599685c1d6247a1e60f45a0f34495f5680c19a84c97c167bc782586590f64399ed67fc85267b59f728696b567bcafa2eb8a71679ce8281f59df18095fd674c6fe1ba95915fdc8a228797f5199ce4619959cb2469111670d05a3ec59672ca993d222de5a659888966ec9ea77b59af75d894e6f359a7213a135666c9ea26e59932b28f3d661cb1a7a6597f2ca88a2286890d65bc8466de596732b8591657cd8e256582b1299829656c9fe7c2490b32b8c9a242424f78f824d646c61e6464d371878d0e34d594b2f89949654ce7e3cf594b24781d627a814e0f78aa6444902564fca1a301593b04c8d3f3268d3d64dc91e4a85927)))) (q (q (q (ReplayFast.packedGroup 6 0x30189de5d786fa3af8eba5658aca3998d0e34e8d3231b962e03c97b658d8a1224a963e801911a404a03a58683b23be8b995d7cb2e30189de53280ba51382ce5d7965e89b962e03ca03268a961a58d8a1258f996e834626f2cb8c0653280ba5139b1e286963658f891e627a10b7bf961965bc2fe1f4a0cd627cbde2ec8a4e0e7a03a3b5a26d5d7c0ba51394ca39aa11e3ad961a80c80f203b962e34e95952d4c37a59283fe58980ba5138afe53282ce2ec8e024f887027d4961a0e7a03a1d8a0323d5901603780f2597915a58b8ede8058b2a6c78f0a2138c0658d8d8e65f89de8b59a010ffce021068bc27e38ac23c48b960fd437b4f896520ff964a62793e2594996e2d4961a53280ba51382ce2ea8b0a2fe91927d6918e3489626110975e0bf8ae67e490061be965a0de9595627d96e5928b5258694ca02e944e0b397862138baa2c28bfa4649f5a38087a683382fe7e4835203780f203b962e5659df660bce9e5964b5353280ba51382ce2ea8b0a2fe918e4048bd680e989e58943ff59493e265b94ca02e944e2ea8b0a2fe91927d6911e38083fe589982e5868bca2d496362a1962e03ca10e8429659843e10e0af834e0d48ea20d14b5353280ba5138baa2c28bfa46390120e79fb20af87c26dd8b5160bc3fe58996521e9a0ce2b9982d85ec2fe2b094ca02e944e7ce9f3e21382be0d4a11603c9edf58d8a8658b582f7b7965e3d4a00259643ff59493e265b94ca02e944e2ea8b0a2fe91927d6911e46390121fc844260b961a0ec83fe1f683ad60bce0253280ba513839e1d89f365f082be58d8a867d08bc658b982e5964d531089ed502ecd5202e965e4bf93063d5a1798a5de9e7ff6253399a23776e9611879defe596596f65b8a0658b4d535898d520c5d2fe4c1831685ed65a820cb3e7fd9e9f5848e6e3999db97a1c7a28d94b2738f8b2575cc84e0afa11565bca028049de658d589f34894ca29ea0163809d715fcce2e8b34b532d4965d5a1c2be7ec4b533d4965921ccae67fd43170a580bb02e83161f096250f9ddba0b743170c596523d7965a83580b90c5c0ba039c40e2f440bb21c965202e996e4f840bb21c96522cc80ba277a2ed02ed4ca5fc96267a1961a1d8952e67b88725948b320e480ba48896362ed819a0f49a16403963e78e8dde0f981ca89489d102ed4ca5fc96267a1961a1d8952e67b887259483923c893024bea082065819a06396362898a1258b963e22681d684b9686403902640b90c645189c26278d662d48b421d0873e7cd85520a9907241f8f7645e80e60c59e9e02e608353297f25899e86586876254b99ee21c96522cc8392820963e075a12e5a1900e40b83d20f191462d08bb22ed82be26e964a58d9b0a226962d820cbc23b794ca0e492fe4c18dde2848a1a86aa07258d962e5968ade39e8e762ed9dba0f48f0a40390163809e3a45699fe0f9964a0728b468795e8721c96524bf93066a3c7d670a5a170e4819a27a9a15688db1e58d596f1088bd15fcc872354d77e5944873410887258992fe4c18f5e5968b3e85e4b937b09fed22ac12a0e0487339a965a3d7904258943b736286650ebcf5a597437f7b58f56596437b0d48a7a03c8e027a1962d0acc1f25fc42973d4965d047c87228a92fe4c18296513837a04742974c192fe0ac964a21c8a2a0b38afe0df96520a5952e0eb83320ea437f2bf82ce2ec838e2dc92fe4c18d527198b2a10a952e58983060df83b604588aa243884e80591524589e3a3c3901e80f9f921fd83cd0dfcbb258699ee1d896c90a5d3064bf82b20a596490acc8722e48b7228a9b0a6a382b206d9a227ed429721c8a2a0df82ce0a5944d0dfcaf22ea8a2a0df944e0c1996e4059f5a4569f920d49d6a80580de3808e9e213965a2cd8ebe2b7890d65bcbaa2e4838e2dca1b12dfcaf22ea8f5e3d6965a5979f061dca2c220496c90dfc87228a82970a5837b7d9965210796263d78f5a596a02a59742974bf9306047416f3d79659047cb3a04b8b962df8b720de837e047816e0a548732e48b7228a887288d43ab5328baa0eb83aa2e48b8a0e38b722fc92fe7d1963e8208bfa27789e658da1b2405915a5e396263d78f5a596965e2cda18e39a964a2baa01665b884e88dc1be26461b30f2818a36e8995820c3b258694ca46390127cd978e5895e4318fa0824099e4254b841220d608329b8e02404a08254b830656d818a1c8961a3ba9f4e2dca295820c63e2e88bd675ca3225865d73404884e0e783ca06291a21f09636597893e75c5e430e4a0811c8d01229483922138ba22938bd6468963624f894644487224cc51a32f38dba86c49172cd89150dfc17a0ca837d1b3c46211686cd2b8ccde35aa2352b4de967939e4230a91a114bcad22ae8ae22b1a2b614b88e635163af126a3d634563ab0e481d643e637f1f69f058dccbc621b898d3d3c7ea0848f4e2e38b962768ae2101636f27ea2398dac21e0d4635f2908a86291635b1e0877a587475f118845e1d76347395831a) (ReplayFast.packedGroup 6 0x58d80ba51394ca5949f724668fd64649f5a4629e3a2c293e24c092fa54b84320c1839280fa20a0f7877258f81ca07481ce779962e03c9f960d482c20b28f7641c84a28b296267c999ee1529b0d128c77253283c21fd84a2095437b00580ba51394ca5948baa2c29f724638d2275a964a39293e2532819a24e965200580ba513837a58b8a4a03c9bde6e288b301f813e0fec02e071437b00580ba51394ca2ea8b0a7dc918e3489d6a59293e22c78bca7cf9d727ce401753280ba51393e2380801654b83060e4837a0fe80f258b88b25948baa7dc918a4639e3a40483de08781820f2964a0af8b1e2f29f3d22cd3e202e944e0fe80f258b80de0de801654b8e0268894ca0e480ba513819a0ff964a0b38afe4768182213900e65f8e1258f43ff532819a2ed839202e944e0c1959a661884e0afa1167ec90264068b520f7913658f81ca255891a77543fb0de94ca005952e0e480ba513830638093e20fe964a0ff96362ed819a22c959a661884e0afa1167ec90264468ffa4068b520f7835244d963e0728b122558efa58b891a77448b34f894ca0ff96360668bb60de801654b839202e944e0c1965210c9f726c6918a463919a78e90123f5a03e0f4a3621dc87f6128c5fe20896250ffd3e2005952e0de83fa59280ba513830638094ca2a1962e2c484a20d482be66183fe594911e8c444a34f8801654b837a0fe964a3808a86532839202e944e0c18ff67d69e3a464a20a0f79f7258f81ca5949dda284998622c91fe12843fb532839202e944e0c18bb20b38afe0d48ff63fe9f5a78e9012348919288281827eca0167dc963e062963621396522498bbe28489910ded4ca005952e0e480ba513830638093e20de83fa59282ce2bf83523fd8ffa78e90120f7822606043fb4f88e0227789c282496510ded4ca0e480ba513830603c823a08b962e0f79026404818259289c22a1965258d968666141832ec82ce0f240174f880ba513801606080de03c80ee565962e277837a82996510ded62e277a012228837a596839b3d78f5258987c2597437b34e8915060c016277837a4f88182589839a5948bc21068c110e6c21280442472cd9fed060c01627780ba51381825928afe53282ce2ec837a07293e24c092fa0e6961a7cda032405901a1c09f5a4568fd2596835280597760c0830a3239652281a26a20682450e6c7f200594ca02e944e060964a0b3837a4f880ea5948442280a01258d820208289265d88a62617975a020984903ace027d44017060964a0e6965200580ea5898e020fe9f5258643fb2f094ca02e944e4bf930680c87021be965a5658b2e3ae8d327f140eb380841a2f09a2a2b08f122e587ba0fe40170e696524f880ba51380f258b8b2a24d93e202e944e0e69652060964a532837a072801680e9dce586401702e944e03c962e03880ea0378afe53282ce2ec8e024c092fa403901644e9f5a45689668058aaa0c0884e323997e58f89ba2478922005496702e944e03b959603c962e53282ce4019ea2596439b02e944e060964a2bf94ca0b3837a07293e24c092fa88e97864668c8e3f5896658d839a06294ca02e944e0b397862138e02468439b09291c603a80f203883960e68015259d4ca02e944e4f881828a19649060c37a07281820848965270ca062809edd259c0ba51396522c28e0253293e24c092fa58fa0128d79f724629192466913a4479f5a3f589660af8b4258d8a862f1962e03c9356226a0067a4824a0d383528438922270850631d8cca34581960c0830a8914b4302e944e5329f724668fd6463912e462913a066891e24a999a5d4824a213889658b80de2c7890d259c0ba51394ca8049f724649f5a447918e44b918a44e963e2c28e020ff963624a9752213962e2c78a910ffce0202e944e2a18bc67d0962e59680f284341830de8e022c68bba66183fe060893768a9625060ca562fc94ca4bf93061d8961a0ec92263baa30e36a8b9a060893621ec20a7ed43ff380959a66182be213837a53293e20ff83c62d4821258f43ff380959a213837a4f892fe4c183fe2d4963e080820a72843ff38093e2532819a58d8a8658b99860af8b1a0de80ba5138966586839e0f38b4268a962621e83fe1c0965968ac41a7e349674f88e0256699862ee8bf20ec89650ffd3e202e944e03c81ca0d38ff644e821258f89f283e437b38093e20de83fe656965a68a961a2ee9f4d259ca563ba8b9a532818a0669636259896e1595a2b56699860278bba2c694ca65b96261d88f56597a1ba301897687f89de58d8a1a06699bb367963d65bc41a837595b4f89772586959a661809e2138bba2c6887a2d4963e5e58c065edd8ae3ae487b532839e56699860af8bba4bf93067ec96365dd887a5d7c9763c2a03639b9b413bec0ba5138896228962e2c499592d4d01a44d901644780ba51394ca24a96362a1962e2c480f227c9b2924acbb606699b90ffc37a2f0837a59283fe5898e024f88b525968b2e02e944e2bf94ca0b38bf24bf9306)) (q (ReplayFast.packedGroup 6 0x58f5a5899f4e586a1568ba952d092d4ca2ea80ba5138b0a456a016213a19a38097d227b96367dc918e404824a2d583ca06291a1092c0ba51394ca27b9f724639012462913a2268baa2c2915a80588568668c8e2938bd626d9356092815e07683960c082ae0f3916a7d78fde37b872e3cc8d623a38cd63b68e61057c1520578181076ca4e5328baa2f5801608680ba51393024be8f763f1839a0ff917237a81d90ffcbaa2f58d62076d16a0e481d90e6cb0a2f58cd607683063f7424b02a830a0d4418f10a9e19049c41220840174f88126277801682496522818a02804962e58d892636ea371005c1264f8964a063965228096362f3824a596a10a04993e206396522809636804892602e944e2bf80165328bb20b38a7a458901e277839e86c42cb2f39efd092c18e59480ba513801653293e27be839a54b418f02e944e2bf80165328bb20b38a7a458901e4f89efa54b812627797762f0818e5968c065898f562afa03a597a11e586420b2ec9d69063cbc204989de0824127049965a4f894ca0929636063801602e944e0b283fe5928afe865839e8ac96190ffc18e049965a2cb824a2eea09238f9f3e7ce82f65ed42cb2cb80ba51394ca0af82ce5928bba78841274f894ca02e944e0b280f258b81260af82ce2609649049c0ba5138b164f894ca09296360668126589818e00583fe1d8961a2f0977285a964a363a1962d5a0e10ffd3e202e944e0b280f258b8b16532824a58d819a2ed818e00583c6405915a75a964a8248a1a39299b90b2c12658980ba51387022c594ca09296362ed818e00582ca0d38ffa4048d227cd9d6a0ded61a5dc96490b2c0ba51394ca0af82ce6bd9649092c126589818e02e944e4f89b1e58b80f2092964a2c6979658f82ca59687020de82520d3437b02e944e58b889a4f880f22c4818e4009122235884e0d1ce4a56642cb092964a0638e3e656424b4f880ba513818e6c7962e03c8b122ef812658980165328bb20b39d6a4588f0e407834e80e8702080e1e6586412706394ca02e944e4f88202586839e0498bbe0ff824a58f9b1e082962e03c82ca1068c0254b83068828b4a850a3aa3938d0e3a58ec659642cb532801602e944e4f8a0de786964a5968bb275a915e44886367f49595092cbbe284820b00593e202e944e532a092304964a1069efa54b41275328202586839e063801602e944e4f8963606682c25928126082900e4069e3a3f4824a65b81ca54b82ca80fa15658f87725978dde8a6a165082d4ca0e782527ec412753280ba51393e20058202586839e58d82c2592818e094818e4f880ba51380f258b94ca0058202586839e58d82c2592996e54b820a04942c30b38afe86542030b0818e53293e202e944e005820254b9efa59283060ff837a0d1902a4479f5a0d4835e0af99863279b0a213962e38f88de3a996590ded3e202e944e03c83790ffc0ba5138b120dedb1e58b434706394ca4f880ba51380167be964a2ee8b1a0e4830688283de58f81ca2849de683c9dd90b0d4ca4f880ba5138016080952e7be964a0e4830606396360b0962e2c480f20949df90b0c20254b93e258d94ca02e944e0059efa592818e2ee8b1a0b082ca64f963d0b2c19a3848fce88342c3080952e08282c2049c0ba51393e203b9596037963653280167be964a06383fe06683927ec900e384963e28691ce65f88a204981c62a09b950b0c0ba51393e2080952e53280167be964a06382530af9af5082d3e253296360668bb602e944e0059efa59283920c1818e07283de409902e404912e3f49fb209282be0d28c9e213a35277b9a466f0420306381971069db62b09a29063c2ca00580ba51394ca5948baa2c29f724638d2275a964a0de96362f1919a3f5919244793e208081962a1818e58b82be0f080f21288a96095965a213887e17f88de3438d124c59595065c01602e944e53296522ea8b0a7dc918e3489d6a3929649063c2ca0b0801602e944e53296522ea8b0a7dc918e3489d6a592837a58d8bc64649f5a44790124f893024be8a8685e962e03c83520d38aaa0c0830a0d188d63438c7a2139f3a2a58b220bd965a1c1959608281ca06383ca0e3839e10187a6586418f065818e3d990f621a420b4f880ba513962e03c82ca53296527dc919a3f5825217f9315080c2ca0b0801602e944e53296522ea8b0a7dc918e3489d6a592837a58d8bc64649f5a40493e24bf9306245961a1e9820a392a17a764a0ce8d7820221e420b0b2965202e944e5329f7246390120058baa2c28d2275a964a0de9636245961a39293e202e944e0de963600594ca5948baa2c29f724638d2275a964a6c2962e03c82c20b287a62f191927d6a17a2a59b72764a0ce21f813e082a35d245d4ca2ea801602e944e4f8839e0f383d20af818a6c2962e03c8dba39298b60529b71128ce3e7d042cb0de963600580ba51394ca5948baa2c29f724638d2275a964a5898bc653282ca1d8961a36e9d610b2c0ba11080163929c890b0c37a) (ReplayFast.packedGroup 6 0x319867a00a8e3258498ee1a582fa102858220d42471048245401c3928c2a1f93f6ce723f5cbf20cf98193f2c39285ca1f53f1cd5a3228d92792a3c13e5d41a56081d65c84f8b2dc9525344c77a5aa4cd70c18cd503dcd1203d9b5532accaa31a43ef35683ed063c5ce20940e3038818d2abd8e62ab4f670e78b12214819a0b391d935ec44a3378d793cedb161359c95190c6422084f331f69aed3c9cede6de4efb1319d1d30fc20a0458c8e30f4edb39f9ddd3a4d12a2574e8f03c8b0e0c1a1423a98d31398c2ce2ec8b0e398a0063a98e9a0d39ee675a4e6344691263488f0e81e4e1f2ec8b12455811521dc33e39c88752a9c0f2075a1424508d0e3b18e4e2d28fde2d3a209053cbb60e48bde24789ea053a20a4528aa64098f264444deb2c49f79358cbb20b3878a88788122464d3307589f222683068529f9533ecbbe7a24cd72c480f28504c9f293910d30ecbb6066839278c9db1300c6e60c389168024b7f246881221f4b531b991952d0c9022924a973a799fd2a0cb6e36248331eb883128cde4a11c4a2b27d9df1285c6e60c389d380e9f2e7e449c3392a1b926ece6a80349b773884f2734496f8729b25259c81e7ae9dbd24dc30e7e5491b0e48afe86843bf010804a0efa0b1008ce4a2f289822a59c7687f80221a749173809f21237ca0288048d710aa2e5234c0ee22fc3a243e487f2ec96c921ecbb6685486b7cba111219c3928b0485738091951f4c9e67dc47cb2e98bf91c8c9ee88e44a325e98ad0ffcca2854439733484e20e5405b0d2805a04243ef33789aa0778dc645e8fc9040c34204043af1c586790eac6ae125439b01d88650e5c0b28eb437f1479f890dec3ba41c433310582450c2c61e163429744f902682f424b2cd8e72884424707c97d9080c7821b99f2907dcbb20b3877a1d891f907bc3322ba41db1de86ea40ca18106dc31a397879a0fb418f20e8c8e21890f64408f963828c3a37b8f8a3d9416f1f49b85047cbce84d41170b3a01502ecbca2959b7638ba39e3c2809e25ba1fd005c0ba51394ca00582be0b3964a6bd96526dd965a7998ede0a5401700594ca04596522f0811e589842a063a0a27e3a0de304a2de596962e2bb964a2778a2258d8bb258f97d2214891e226915245788d244e912244d8d1226e9ace77b959607280de06286420a4411f04596522f0801602e944e532811e597a0a258b816e54b84166bba0de8b787da592963658697d277fa03905bc116594811e59792fe4c1816e1dc9c2a67b416f532839202e944e04596522f08016047965e828962e2c49a1e596815f38c87c9047d4ca02e944e0459652005811e54b83060e4878a0f8902640a90123489f5a401965a5dd8a3228b962e58d8bb65f49f360de411f045965200584160df41170479626045964a3d6965e3d79b52596411f04781165928e4a4bf93061ef965e3d4965a0b78e3a8b3411f7df8015045c0ba5138b0a5328baa0458ffa7d690123489192866a0167dc8e02047952e0c195b606289461c896368c39619047c1163fe901205796265328baa02e944e2c281163fe8d22805a19a7908015045c0ba51380160459016047830654b815e06f9625057d4ca2ea9f363d78f5a586965a8df965d047c0ba51394ca04591927dc90162c28baa0d480de057963e27996362f3816e54b811e58990067cd8201047c0ba51394ca7dc963e27b962e00589e658d811e8ba416f02e944e53291927dc89de405902a005839256d83de2df818a072962618c8299057c0ba51394ca7e48b0a0d481164649f7240a8a4e2f581b658b816e8db88be34896363f68e4e3a4965a076815e54b41db24980ba51394ca7dc89de00581f62738aba7fd41b702e944e5329f92045801606d952e06f962640186fa596a0e656541bf104950d06dc0ba51394ca40a815f00583920f88b7e1dc9f7e589411702e944e2c294ca2ea8016456a19a805884e045963e0579f920d480de05b962e2288a1e2438b3660b416f5328baa02e944e2c2a01621380164bf93065f488c658d9f722f38a16249918e07b8992404818a06f81b60f295b6013839e54b8a625d89619057cbea5328baa02e944e2c2a01621380164bf93060c1952e07d815e58b97d258d8bce285892627489ce07b89922638cfa2b181be06d8db280d9f762e6415f00580ba513830654b81f60bf8b0a2879a120ea84060fd84125898f5a5978f3a3878b3605b411702e944e0058116589815e0bf83065e3952d057c24a58b915a86694ca2ea80ba5138b0a805884e3809f920d480de60b92fe4c18b3648b8ebe349a251045c3ae092962e456a19a38094ca2ea80ba5138b0a805884e0e5918e404918a44e8116323839a58d89e621782467d78aaa0c0830a86189ba05781d9091ce023a78246596439b3b790d10e5cede53280ba5139f7227990d258d411702e944e53280162d5891a24796362f38a2a047899206281be06d81824039e3a0e5965e2fb8ede2e68ab22b18a622438116612439702e944e))) (q (q (ReplayFast.packedGroup 6 0x4e18bc25df842a3c483464a192b24978e027be937900ac02a4c99dce4b747e7395830e45946337ce868a2a2459f1f683b28038ae66b643eb2f9884a2968bc253d42cb31282ca8ac93990f7c79a397859e87e42cb0b293850c5cbbe1059e190b2cac20b2935a4e683160f7802a26e93250f7d36e4b7802a3188c5a37893264ea8f5a4cf83de7ee92850f7cf5a4cf89e62e98bda2c28306821918a78e921e0f780161e69dae39783ea2d38b5a8ae91650f7c6320c192b20e483de07298590c5c2ca4e68ac21f98bf6290803601082164db925e2fd92de4d6843a0c547e700a93262fd8a4200d8042085936e4978c623169ee237887e607592dd1f9c9f670592de1f993a92b0cc4a3988c9d21ccac221c4e630ec87a67784c9f4cf939a3278f5a4ea4c9f8df8c490b2c2ca4e647e727d8f2e85687e50b2c2ca312c02a4c94b1f1dca1f5038c2ce844402b038802a4e6424710aa2dd00ac2462c780292ffcbaa7ef47c32fb87c12c7cf5241093a900ac246038936e4e1977e4a192b21c5884200a804a0d18bc22c782fa4de93aa54292de1068c1284f89de312934e0b39c1a70788ca3984b1f2f08be64084b0f2b0978d1f0c7c240c431727a9be5091cb0e091933e0388b1e24892b229688462ca83162ff92864cd89ed2ffc1f63d592de4ea8e7e3f543170058f564ea83164a1830e4524b1f4de82462c78ba32108bca82d4b0f0389399091c2460388a934cf89234e688d33d79385091c0e24cf8a9231287164d3939a09192b20e787622c3802a01292861c083464de82fa2ec82ce2488a7680c88d24d688c6232925e28b9c3d2a4c0e24cf939a27bcf564ea49af105a2dd248cbb62148a75234c70203ca04520cc91e2ed9a011e4cb161c188d10c5c716091cbee2f08ede7f583bd038d10e038961236e935906dcdba58440e32ff936e038831606d82462e9891e27d8ed62f69286821918e1f992a20e792b1091d28a4e289f609192b9190c3a261f42472c288420e79f7246390120919fb247193660628e3246841b706d910e4ea424721082be0b38a924df41b706d933e20c87923c88c623168de24978c5a00d89224b78412091863207c85fa19084b9248c02a012804200d87ba1eb92bd20cc7921a9871621089224b747931e480e24db883200589ee2e88e5e0c187960e88ed62f6911a2938afe855902640a90364448fde48a89ae3cd49ef39783061e583a23b580e24db8bda2c2a03e40990362e8922a3cda1b632787e520cc9ee497863220c49ef1eb83da03883167df84311e4d2860c5cfda1e483161a9871621089238e7901d1e4d2de0c5910e1e480e2248831a4e189ee1f9510f4108fd9440c7be20947931e387924ba4fdb06d933d0c5c0e24d283164bd4d6386ba1f527bc9ee4cc4bff03893852e8cba24aa8bb24464ba32ea8ba244349230e8839e4a340e306d933e5df8b2e06d80e24cf91022489a2a4b449234db80e206d933e2488d62247893a00a910201282fa2f987162f680422938bae7b5841a10a928e07192360e782ce27a819a7ec9b964038bfe45a8ece0ef4d632cb9a2a49b492303881b64cf89222ef9e1a10692dd248cb2e68a92c91f4c4167b540e306d936e038933e7b58bc2210a39e0e883da2f9871610a83be3b38ede1f4892244392462ed8721248c91e0e88bda2eb92a21c8902685592691f4c91e0e88bda49e92324a292a240994d51c8c30665240e30f68b2e2f981b61c5936e2f688428e79ed62f09776038872228b9b1e48c923e50383062c4889a29383be3b7926a855902a3f78e4e7fd47234cb842a49040e35dd89de2f088428e783a20f68be63a287164db8bda00a804a01080361c892764d483062938afe88283be4a7902640a8ece2ec9efa0b38d227d69112045a14e0d4892201880e11c8c3a24a18306882902a7d68d621f98dea0b392b106dc7221f48b2e06d8fda7fe92713f6c1b61f48be64d1801506dd36e1c88fda4b787d24a18be60e887164558bc20ef8ede45081d64d687e64ea8d622bd81b5455d2b21f98d521d88bb2685925d1f4c7d24e14fdb1f487224a18fda4e151434979f664d64fdb1039ed51f4c7d24b78fda1de83a23d689ee1f993320bf831a5d2931127bd36e27789ee27d934e4f1925d3f6c7224a147d33d6a0d64ea47231f491424e187d21c8830e3d693aa81780151c8c7221f9c8428e793791c8d36e1f4914245286a63f68b361f9a03a404918e4e187224d347e74aa8f5a1f992b9450cb2e3f69102450937a452d2b22748015450cb2e3f6830e0054d636c7934d1f4c7d2210a39e4de81f64ac47cb27987c91f4d36e35888424ba8ede8e78bee4b487164a383be80e8bc22f390124b592ca46387d1358d2de45091024ac8d624de51433d692aa3589119449c8428e7937d446c8428e79371443c84200a804a01080368e792991f9c02a012804200d92921f99f05274c6e627451032108e3e56650d37cc9fe12a4cb2238f8a91408d02240ccede0ef43472108345407c04a) (ReplayFast.packedGroup 6 0x18145a35db81a266a99b614099be5f3807a6448ace2ac98720e083c20d2941d124c1a266a84927a59ae5124c0ae06899aa140807a6448f9e42d80fe1c3834a1ab849261c452706899aa5e79e7a67a99563de9ae5127c266625444b66f97ce11298720f081a266a99b620394d9112c07a6448b861a28b663c441a301e99121608b862d98f1a66d844a5db807a644857e5f3805666f8ace2ac868a61c83820f0834a507868213799b265582d616b8fea6098fb608781a1124c67e66c444b112807a644849e16d99c661c845645a97ce66d8b8a2e18aca2b399be1d583c2124868266c86d61aa871a530449301e8492644449f01e991211280be149826a5ea98cd112c07a644844a1a284932e18b661608f19112d82666d807a644808614984562e28b822968a562988aca2b3987215f85825f3818666f99e205480660f0804e02980c6655844a11b86821b699b21ab82a652892963dd84e23ec99da06aa39a25399cd11bcb862d98f19068c152067408b339846d01ed9b602299aa13a807a40f9086068446f2978a5a326a225068d9aa66f880e182407b02299aa13a846a11b807a32299e101eca5601e806a6738b765f3410b2e18b663c5408b18899be022995616a99c61fd8b8a2e187562b385ae10198262b18b8216c89da67a8aca604966a0428f2e555410b599879663389aa07599d60a393fd02cc0aa08a8105022c49e1318a56306904a3e9808a3258c8a3248c7e67399e267c99da2dda39a5f3976e01a80ae168810603f88b60d28c8261c408b127868616d84c6306904a3e9808a673807a04297ce02c86ae66c84621a1916a5db80ae068816a1278a5e1a98a6219e99be12284662b38ab266a85322038492164897e071808e61c83821e8834a50d468730680b21ab99b229786a6298867a66f871641190d61a199aa20387691a1c4c6306808a673807a60995de67a85ba12740b3306903a7a5849e13180b1124d76e6738ac62ac99d624388c609093cd068c21a098810623199d502cc4961248cde02c99ea1799825042d8ce04284660688a621a88082295914d068c466131810a66f81a266c868661c83c22049009068c48a2e28b862958a622b28ace19186da1d681a261c808219ac2fa0db98cd068ca620af8df5042cc1a02299ce01e904a3e98fba12784c65db80ae1688106633976e23199d6168818a01e8466295858e0a385b650398262149c4d022d04a3e9810a5f3808a41391761318a56068866a5dba39a23b99da8718cd241499f119ac06a12784c62958a6202b85a219a80fe61c83420be45a30878885022c49e131808a027976e61c80ae0d2866a168888708d982616d99a9068c10a5f3806a13199d6068808a027976e61c80ae08e8669068d9d65f3904e45d904a3e98b822958b6606899da3348d1a22d9a6e22141a3295a39a223976e22d80ae3f5410b41391764128fa61318a560259156676a39a223976e22d805e02b810a06883424529871455ca560258cd23468d1622d8ea287199f1306cc1a1318a5645c449f1318a56127905640f915645ccc9632299ce6788b768f397cd455c49e415903e306e23e014805e01c976e61c865745598cd127d9c61ad84c629586563c7903a45ca08e12799da306a23e01e805e673a39a5db51731318a5600080ae88fa2425db8c96676a39a673465766f99c61ad8aca2b3848a1b784c62e28b862978a621d5867a66c84961c68c2e195516b01f8a5a298816a69e51572958a62453c36e0be514b2958a626ac5143626834a5e4510f624834a5e24ab72ac8ab519ac4ca017834a19aa23d0fbc2260fb506f33797ba4198dc540dddba85a50332bd9fa9408c2ca10e501f11c9c2e75f4fdb35a97c67a085513f5c23a04143ef02c81520fb42b70ad82f90ebc70e1da86a60eb4f4f3bd9ed1315c07a31545a301585a10d5cb160d547c31ea87c1237cba623741172bf811538dcc864f0420b2bf82090e6cc8e0e64bc72f18e35258de162584efb8c59629398c83a89a45672f28565383cb0a7f84dd379a97c1358c7ae1c44c9f39b8cf28f24c632ea8d61244c80a18241a30d28109004cc8e29b81a20048911315cc963748471153cd6a41b854d312cbc67c24b5b3238e0d2d3cb4e2d6914e14185026cb4b5b2d39b22734850a7384b4f2d38b5a13584da6d54b5b2d39b3a1399d1d2d3c4d213884de6d149b726d8b4e71184d21389ca926dcb5a26d84ea13e9cd92d6dc9272385067264b4f13084ce3be4ac33a896052a2cc4631549f71879a950c9cdde0c987ea0848f4e1018ade83649ef1e89ef10b2cbc2304a2ee2cc842d00acc4a0b2802a27b87aa2a2938527bc02a0b296624e1402b00a8c4a0b289f627b8bc24cf9f8e5df9f4e8378e02433a38d27dc02a6bc8c49234cabe81c402b3128ac21f3930627d82ca1ba802a3128ac223483ea0e39db21e08e560c6902a42c86ba1919a3d2b0c9f627bc9ee0b249f727d933d2a2cf5e4cf49f70b289f63d48c4a1ea93a927dcc4a3ba802a)) (q (ReplayFast.packedGroup 6 0x14581021c486d61eb96690e1c09a1c98b8a0628b8615186461d683ae622954e1a5815617f854a3318ce633f98aa61a85061ab8385152c3aa165444f121a22616543af15185fe06283c2163847a529815615291de41e860226c409b0268466191868d0eaca5e296a229026d92a0eb873a113809a6a485de6ad409b696844e65c83aa15180990eac6ae1158a5e2968cb26ad8d7231a8cc60ea90564279e7e8e88c3219682a6624444f69681565699072416844e153997101ec07a660454f13486ae33784950eac4d20ea444f05595a641e8dbe0eb873a12184821138cf2153444f1158156151844e0628b8a2e08a5e2968a562988c6a2b58dae32b98926a49a9a01982a620e8f82029866a01345a335a95a6332907e45e8dc1155cb8666443af6968156151844e0628b8a2e08a5a29883ae195903a112989201982a6168865e4678c3630c86a61ab86aa15590723dd80a665c845a33f85e212e8186177804e11f9931195de4e15243af0eb9ab5168d0a641d85490ebc15656990727939082206854e0eb9891112c06a13a84690ebd0a2791815611380660a9919e19786a61ab86aa3088c3611d8f76029844a12f83ad112d0ca112981664285da64c454f05595a679390822069aa6149c506182444b0eb851665c43af59b9971040c80e2b38ab20e081024779755040c2361409432153834a62e400f17f800e0628595026c18a17f8595003c47a115808a004839a323806e20e8156329844e2958a620eb844a5e0988a6969a8208d809a19f8d6a5699a3241c872637b90a23e891a61978cc60038d4622d81020be444b0e68012115808a0eb8156112849208d852619f989262e880e57645270e6845602280120eb844a124823601b81562e28b861d685262039ab668e95a63f68dee41c99724288fa233c899e7c588b6041452732984562978a5a2b28ace5769ab6695872663e8d5631a8cf21b6999e1ab9589124c01205597b25d5978a35a95a619f880e63e90725de8222428872637b974e5eb909a5e485da5d9444b115808a3238156329850213497b25d59766569867e33c90725de8d4247b8dee3a28e090ebce0229b8ab22b382be0e0815629586960eb83c247c94ae508844a5e09a8208d95a6797819d112ca56140914213486ee5d986c653143af2ac8ace0e08a56696978a443850250e439b32380120558456021852a112858202283ae29b849214989460d09ab66a795a663d90723a291ee385434329b806e00481560f085a2442839a22d86560678fb23ea8fe679382e256983426baa06663f465708695ce05045a30558fbe3fc907e47d82e256998fe615849f0d0849d149c06e0558f6a43d910a7938fbe56981aa0f09ab5124ce0201b9a060f084928c68f69124caca2ac89461499a190ebc456112808a160852a323883a0048156113849225183ae6899a0661e9a1a35a867e24099fa7c5872637b8cc646b85550ebc52a3808012055844e1688d6a56990720eb98926a7867e2409a3a7c58dee33191a50ebc01205595a641d90d641c90ba14a80861158a5e298865619f988a629880e24098f67c58e8a33c986a13483ad195c012055818a2e28b822968a622b28ace19580c61c4804e1b5866b1768185195d5a641c905a41f8d6a113865630b8dee68c9962692880e134890263e849a08680a605046574698d7a331998a2409f15168c456022852a2b28ab26ba85273af98f5124c456112808a160852a0218c8e01b884e00481560628b822d98492168867e14989922409f1633c86563ec8faa4289e4e5699a82695999e1c9a395195c1a6086814a050836e02f98d6088980d168c06e05598ba61e8d6a154907241e9e523ee886206988b6086822205080be6024527115844a022852a323806e00481562e28b8619f875a59d87266958d6a154907241e9e523ee886206988b6086814a0db98dd124c4560228c8e20e8ca611398926ad867e35a9a3a1548dee41c9e52469886233188b6351444b380846d004cb862d980123c5407b24e80a1004c01201e858a64441a31aa871a1cc919d004c52601e9912124808611281a266a99be5f384562968a562988aca2b399b61658486168a39a02299ce01b8656134995633c87123588d461b58efa20888b6240868219f849e67599f261c834208f89460f08011195c49229585a28e699ce66d852611297ce66f807a6448b8a2e18aca2b3865661c83c252b8a6e67c868266c875a529871a19a99c5195c07a6448492021865519acd6265586da23345a301e991212480862958a6219a81a266a99b6676850614997ce66f8aca2ac98720f08ec63a994b9149c07a11e9911124c07a644847a5f3976e01581a266a823611287f201e99122958a622b28ab2165848266d8502168868a19f99f266c84926768ec23a898ce4f5841e0be449306899aa140807a644848611585263a2808a67a84926558cf206899aa14085263a28dee35188b61a18f9e42d81061c380a61a9966d1a1cf1e26781063e99092) (ReplayFast.packedGroup 6 0x19807a66784be6608c86253815247291d27948fe63ee8f6a65c99a20f0868247d81ae658981e08d84820b5976612798c50cdc19e0a9c00e15d8011067c09a64284ea65a4153356894e36541031178a5e2968101026c1520678cf202641a364a84f26a9409b068809a65041a313a84f269d419f0038012062815217f86a21178a5e296856232a8599054c00e004845e0cd81525e281521409a59054c00e0048342067845e0f081520e1868215782a65de978220381a217097910e1c38611b42a72968a6202195a1054c386140850a11b83c2019818a1a09a3269d84520a985c60e6983669a815202a91f620e92190e6cb822958b660288fee23a89950e1c45e2978a5a35f8cb231a434333c8342140850a69d434333c83425e985065e043430038342004419f003801206783425d58502622434311783372968a6202180c6157804d067c45e2978a5a29580a661984f213b98aa5d585c633ca39a60298a2054822232584764128fba069819e040cd7e7f9407b040807a6224103040800e1758011040c3360f083420e18102003801217f818a166845e02286a20ea8cfe64284f2663438704080a601e983647d8fb2791a3ce648434301e8102029800e004845e0d084c211a903e42181aa60d434317f818a60591f63ec905a0d099420dec4da8fb434302285990cdc07a69641ab088860d040c07a696807a622800e00483c21178d860409a762978a5a11e848631a8cfe65a84da52d41032978a5a3398ca631a407b0038012172807a0038012361845e2978a5a040848631a4103040800e1568011040c00e00485d200380121758ce6331807a11e8a5e2988aca2b386de19e869638081aa003801212083361178a5a298810215791e90cdca5e2988aca2b386de19e996265c997a1aa871a56241ab134850666341032b38b8a1018a5612690564179e963eb90be420810220086b618194a2563870a7be9505040da926268336611407b0038012361845e17f818a29886a216681020ea8cc633f853626d81aa01e8df506ac68e00380121c586621d181aa112992a619990a64c83c21ad94a106ad03a4119e9643583423b29a9206a98990d0d97261a81ab20383c21d9407b2b28ace01e419f62c894e62841032978a5a88c407b17285d21b7400f17f818a151858e003810233f807a118854617f818a2978a5a1134103062810201e8462003854617f8aca2ac83861a0847a165808a3b0819e0d0850606a94b60f083990d0daa666383c213494b506ac5062b0419f2ac8aca3b098be61a98aa1368ac1040c07a0038546040988a118818a69699220f085fe2978a5a11e84861658d720228c6a52d9a7633f84da65a41031198385029c06a0199865026c506648407b02698820039a3a47c9a42019815615185fe06280a60678fb2165854617f807a693808a115858d01ed05a791807a694991d01ecd722978a5a1158cb231a8cfe65884da8fb8079029c22201ec5e660c400f040809a055800e6959a3a65895a6793908268c880e1348609003c386040815615185fe295868211e84820de800e6229a8265a9a8a01983c2569907241e905a3ee9ae606781aa5e0823e24e83420289a69003c1020e1837a11e8a5e298880e00398ba66791f20f084d26b591de0eb94a9003c1020e1837a2038682055854629595a641e9e4e3ee908214980a661a99a266380660f0800e01e81a9029c1020e1837a20381565699e4e420852641c905a120847a1a085462978a6233784d26b9849657695d61a9821a08f80a619e871647798be62a849219498a50dec682055854629599726ad9abe69684d20de8fda6a9978a003a39a6a643af1c591e10e1c54617f818a1634103026810268e83860e681566ad9a5a64a95a678484490e6c6826af4387040845a1518a5e2968a560e1839a6a98cf2329800e2b58c6a6a68dae028439b38086a10e1c1560decc766ad9a5a569837a33285063a88d15040c09a040880e6229a322039a820f080661fe880e055854617f8a56569907241e9e463ee819e47d81aa08f8236180893a8f383861a080a25e09a8a69a851202183410e1d9321769815040c09a055810233c838662e98aa5699e4e4208526622438705591f247787160e695a60e19e4e69390821499a310e6ca5e29883ad040c09a040839a1c591dd0ebda566239ad50e6c3c247c806605583866959a42569907a3ee91f617698310e1c3c247c806605585462978a56298867a1b19a626b595a641c907a7939e463ee9082112819e06a852664c823624e9aca1a097920289ade0e69ac1040c09a0558a5e298988262e95a679390820e1867a04086c61c798990e1c09a62086621518b8a2e1875617f818a163847a12e988a17680c6602975614090c9040c15662e95a6793908241c9e4602698821518a56622844a149986662a868214598be040800e8e698a1026c1561518b8a2e18aca2b3864602687261d683ae622868e203838662e95a641c9e4e4169082153852661a98aa))))) (q (ReplayFast.packedGroup 2 0x648406702684c2134992202684da13584d201e800e004845e0628a5a298819e6229a8269f978269d80660f080860e69a6a3218152474855e3ee804e47d80be60d419f02684d2696409b067809a0628b822958b660cd82d60288fee0e6899666388ee14297650b5c09a0cd9996067986a) (ReplayFast.packedGroup 1 0x103040992a33c990a3318a62205994615686a637d419f47d9e72183409b2d982a62e18f15019c00e004806615d809a13084d2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14519686682125),(4,55399466),(5,93238),(7,13766481745545),(8,4367837800157506708),(10,105667),(22,4758338403678032390),(25,14519686681101),(30,16452313702925),(34,16455825729186),(38,14521994338829),(40,28507736741),(41,14521860102661),(44,4758337853920645636),(46,8813234024190106),(51,4439367835581750919),(54,26757124263),(56,5047133657292880409),(57,34284584601),(58,59078261),(61,4184133853673181713),(64,1121353709190596077572132),(66,121043),(67,3500503712831706249),(68,3500750621911618697),(69,11969020128410137),(70,13833189533831),(71,105147),(73,13288406597265),(81,8775843361131652),(82,13766483845257),(83,2290613471667301393),(84,12814753958234637),(87,66974433),(88,40025478671),(89,14315832778760),(91,30248091289),(94,3500503850672786564),(96,9998206727893516),(99,25950246543),(101,30249678495),(103,884114828144941572),(104,8177296161661481),(106,20897308089869),(108,6836920374336134),(109,127693),(111,50675345),(118,2182033334934986783),(121,3735817411837107844),(123,595841864647958121852769412),(125,2995146320525849),(127,6836922119429764),(128,2995145783654937),(129,1792762621682012202116),(130,23380213643801),(145,30252827281),(146,33472999081),(147,738988346639628114956),(148,59091477),(165,14642206966562318),(171,14816060118673427),(172,25140739729),(173,14592593963652),(174,12252775786643),(176,2092666194026312209),(178,15489849965712),(182,2111207811313576452),(183,125164),(185,223),(188,5066311414682005560),(194,22861400204),(197,17141402517137),(201,34279866009),(204,30247042705),(206,8738252460667415),(209,59091651),(211,19248976242696),(213,19257708261908),(214,2584131375349496293393),(216,49114783),(222,20217631886863),(223,16042292241063),(226,13479879285156878),(229,4229353632452111),(230,8319551822711436),(237,1182855642612630435746978),(238,203625),(239,8811378325157022),(241,19524392069132),(245,1750392832666121228),(247,4476813809827357),(248,19662099985430),(249,16800093406370),(250,30250202778),(251,3912966606691853),(253,11016497343630),(254,14038137638532),(255,16039071025805),(256,15487425658510),(257,13078081645710),(282,39202081284),(284,39209685029),(294,20217226874374),(296,16039741299332),(300,16448426692233),(302,15829951401606),(331,16042291978889),(340,40024692234),(341,66968787),(345,8318177032612492),(346,1299467168106156550),(359,8987433864347288),(360,8673579783690),(396,15147331848357),(397,50680480),(400,10068167183053329),(404,4204719950711295108),(407,21043475932690),(409,16867739141282),(411,33619830459),(414,16655125669522),(428,25950246567),(431,10915271776421398),(434,16998722261159),(435,49901219),(436,65648853),(452,31320526473),(456,1126911498020117295633),(458,4041992300807135881),(461,19662107328025),(466,49903267),(467,1804823127164985353),(468,39487557129),(471,17205419656858),(484,2181820919266419214),(487,50689719),(490,66945723),(493,34288009911),(496,34283292353),(498,24202298039885),(499,66942647),(500,33479278225),(505,3811435706829984263705),(524,997568116725929751569),(533,8626019847911961),(536,11406618723912196),(537,1587452352362983956),(538,10033602097852948),(540,127639),(541,33468273311),(542,2784864855931409),(543,2994940296313369),(544,28507738309),(546,7191382288585860),(548,39354422372),(551,1895035650505986054),(553,8178677567555720),(554,7611458537466001),(555,4439684908055109270),(556,7191376240384649),(559,1587346799245663240),(564,66968793),(565,15491464528529),(567,3418182885061137),(568,4439755275993715350),(578,8354461990884038),(580,40818729512),(581,66962037),(582,2994939759442457),(584,33344816705),(586,11686650724760081),(587,16386830994574),(588,2198916836179791387780),(589,9856648237298193),(598,11688643994617868),(600,1159216066543118690894984),(601,600638190021158911517),(603,2996169743513440806),(608,55939732),(610,29968112265),(614,12674015933009960),(619,30252809873),(621,15966584522793),(622,66974395),(623,11759150178276366),(624,66967765),(626,16383207118022),(627,14321487285390),(628,1533514919330460182),(629,16383207115918),(630,16383071587470),(635,25953124497),(637,61961897),(642,147225),(643,31998188233),(645,2995146326817305),(650,1117778194814444511758),(652,49007579173),(660,9999035523676692),(666,4018660937335842),(668,11970670340647492),(669,850138489812765391385),(670,11970670340647444),(672,8390129952855210),(673,32805067465),(674,33349817000),(675,109209),(676,33344816832),(677,11971012995617337),(678,1750639124755791386),(679,10913279717174822),(680,65663708),(681,158090122471261836142235707780113),(683,101562124514147057047972376748552),(685,17209454072986),(692,26737658318351),(694,33603536538),(696,10505161318092839),(707,29175922321),(711,19679414073878),(713,33477995161),(720,8213379964543113),(721,33614573781),(722,2649236575264828042257),(723,15966584508457),(724,4087237056412185),(726,2165852236374354436),(727,7570346339377648666),(728,34150121593),(733,31865277069),(735,2995146723179033),(740,4602448639852381346),(744,56732355),(753,33480354509),(756,34284585113),(766,24202299093072),(767,5119507910001701913),(768,4601593953532000793),(769,30256771280),(770,30253334161),(771,30256771232),(772,30256767136),(773,30251761297),(777,4087236378506265),(782,1389399799974607377),(783,215649430980113407581558491593241),(786,14872049166469),(789,5232362016805),(792,1750498386051349014),(795,4494115958587740834),(807,33480855193),(813,16863704746637),(821,1876317633397928465),(830,30252827289),(833,8142874722520726),(836,8949629261741599),(839,24755145314344),(840,213845),(843,4367733621030212258),(844,2784589441151505),(845,48058985),(847,17074301029576),(851,33347178664),(852,33479275153),(861,8354875116201114),(871,1154336520415557232638476),(882,4602202692574348450),(884,10103214249882641),(890,9856644067895313),(893,12806293366930),(894,1102436881185352412123286),(895,17212950832818),(899,9858297498448404),(900,7442766773364734481),(903,785430348292074779144),(909,11407237869474308),(910,65395429),(920,472901975265379155712518),(929,8953906156130998),(931,2182562408059122193),(932,7425738431041672204),(942,65399016),(950,17557069062806),(955,8989294401258658),(956,2093475991198667276),(958,2198664035712297933956),(959,17144227934409),(963,221977),(967,199475),(969,17556813756616),(970,25028816324684),(972,17553714659487),(973,13449173917031486),(974,2996169743511343652),(975,34291182830),(976,34291182782),(977,34291178686),(978,34290916542),(979,17554119161506),(985,1533938094405071377),(987,7081983121665035268),(988,64054441),(990,20280848437264),(991,187205),(993,4385324640052536982),(994,120987),(995,208749),(996,17074301029544),(997,8951007966985231),(998,13799293733342726),(1000,203529),(1001,207625),(1003,201485),(1008,199439),(1009,7642502154761),(1010,1389292250501490705),(1012,217873),(1014,3908425618297865),(1015,7588219999861902358),(1016,15696548432516),(1018,204565),(1019,28506688165),(1023,9892103855810577),(1025,1173118641306393655828),(1028,213789),(1031,5268521353662712324),(1032,14319463251088),(1036,11970670339856969),(1037,8530453103998626),(1039,201509),(1040,130753),(1044,24754742676520),(1046,203559),(1049,188199),(1050,34291150495),(1051,3912760045882895),(1059,13286519414409),(1066,211767),(1067,295535712162958065967576086),(1068,215863),(1072,211771),(1073,213819),(1074,10700453748678157),(1075,29175936695),(1076,435270455999620188746260),(1079,208769),(1083,2300843185038520583330),(1084,1533796807164049945),(1086,1587239527471389704),(1087,22348487510092),(1088,66945712),(1089,207685),(1092,7516303143849202714),(1094,17141265645652),(1095,215881),(1096,217929),(1097,17488218487892),(1099,213837),(1101,217933),(1102,211791),(1105,217935),(1110,215893),(1113,7444104811786046486),(1114,14521590422153),(1115,567737355584182770225186),(1117,208745),(1118,208751),(1119,215929),(1120,201581),(1121,50689696),(1125,4087235848452633),(1130,24202299085329),(1133,2165429203032367656),(1134,14041762306692),(1135,5912985871642284561),(1141,187185),(1150,1659510221278818836),(1152,1016519721563463126084),(1153,4902736169602916878),(1154,9859947972275208),(1155,4439367835569164935),(1156,2106899606564699736713),(1157,1750639125022396953),(1159,211839),(1160,30255718605),(1161,32811104443),(1170,34290651816),(1193,13766481484425),(1200,34273579673),(1201,66974391),(1228,1750392832935080982),(1229,8986886527348377),(1234,65367705),(1266,17074569463976),(1270,3357091582829149712),(1297,1718831175732067594806),(1302,3806589404092940),(1318,12528158519831),(1331,17479206497820),(1336,28507685469),(1346,2292091768809470489),(1347,50675857),(1351,98999),(1352,8949636802314815),(1357,8949636777934367),(1358,1533409089457764889),(1363,83604),(1382,32808217284),(1383,4205462953214157449),(1388,8952246238990364),(1389,9999031630833676),(1395,16378902418055),(1396,16383071587473),(1397,20218434833926),(1404,34156429340),(1411,40025478666),(1412,127724),(1416,55941268),(1435,16036109831814),(1444,4042592983527531145),(1447,8316999641102392),(1464,14183645102673),(1465,14183081222733),(1470,27417975433),(1489,25547587649),(1495,603199422489406258602673314),(1498,34289608379),(1500,109243),(1501,65389264),(1503,59081369),(1505,6677218756628),(1509,30255718093),(1510,48884406884),(1511,17074570515112),(1512,7984500744212),(1514,5922058382938758),(1517,8777704307526276),(1518,20218434833935),(1519,9859944751049745),(1520,9997661133616145),(1521,20218434833929),(1522,7222131957775),(1524,23376050819604),(1525,17551438220433),(1528,17552105897122),(1530,14252096430734),(1531,27836125841),(1532,17141807285410),(1533,1996074709655453241476),(1534,32140284639),(1535,4258729892171250748),(1536,4258729890292201520),(1537,4402422449830132796),(1544,23666707592),(1546,49114793),(1550,4295322396969738382),(1552,7048441742037636),(1555,34139075191),(1556,7261187830225472),(1560,66967772),(1563,10106235355671569),(1565,34288008375),(1569,16864779537037),(1573,5921439236297348),(1575,2290824376312674841),(1579,16039743163012),(1581,31726064268),(1584,23665395340),(1586,23666971276),(1588,4583551327031819807),(1590,46220940),(1592,14679315622168588),(1594,8354456611932296),(1595,16800081865892),(1596,64049812),(1597,17073757835401),(1600,3752846776486359593),(1601,2051487103507484191878),(1603,2183831177381321289),(1605,17556412662946),(1606,48059016),(1609,4583551040603061791),(1613,7516303142908893722),(1614,4475925569089118857),(1620,66968759),(1623,11697508807116812),(1625,30256766665),(1633,32808217236),(1641,8177644727994889),(1643,3753900662279150140),(1648,151309),(1650,7519155002404807706),(1652,4041640382981767737),(1655,7892857121956369),(1657,4169151857939541654),(1661,7930873924063296),(1667,7470648022837321),(1668,16383207117454),(1674,30255710879),(1675,95927),(1677,7330465535302669),(1679,66942642),(1687,66960059),(1689,5662827526694663706),(1692,813190677333598021649),(1697,5174429134292276250),(1699,17553716508322),(1704,53826193),(1710,16317309628629),(1713,15829951401615),(1716,34279887505),(1718,4041993743646666902),(1720,8988401584932002),(1721,20218437193225),(1723,34284600480),(1724,34284598944),(1725,59091604),(1726,33612163693),(1728,156453),(1735,59087561),(1738,5911824444034418696),(1741,33484826837),(1744,65400021),(1746,1803695023394660356),(1748,66974421),(1750,16785837707784),(1757,65383060),(1759,66944183),(1760,52630151720),(1773,4185543092987781149),(1803,20080727443972),(1808,15966583996457),(1811,9434636551461380),(1813,20080727443977),(1816,7261750340919872),(1817,15491462938257),(1820,25952075935),(1836,17488091893800),(1878,3848347209169083053069),(1896,14038809516682),(1897,2273100658525699920039),(1898,151333),(1899,19670830431770),(1900,19662508932634),(1902,16661983364258),(1903,19662508932637),(1904,8530935485400226),(1905,17075374771400),(1906,25543124622),(1907,95903),(1909,15489718391438),(1910,15489719176334),(1913,27836912270),(1914,16383070510219),(1916,2183160605466438670),(1917,8777703231672968),(1920,1533938094002418198),(1921,181077),(1922,30256738961),(1923,7895069034315793),(1927,4475677003494018184),(1929,14183645126737),(1930,8739901734449167),(1931,5174290599591316502),(1933,17073763356869),(1934,211743),(1935,3085761198471752987665),(1937,203557),(1939,199467),(1940,203589),(1941,166669),(1942,27432946341),(1944,39342596648),(1945,128213),(1947,32805857988),(1949,15695473642133),(1953,99003),(1955,24202298038801),(1957,199463),(1958,50687657),(1959,33485063330),(1961,66974428),(1962,50689690),(1963,40026002959),(1964,4403550420481710280),(1965,1659615777616837140),(1967,34284613792),(1968,8777776389260450),(1969,4494256695679222946),(1970,34291176167),(1971,12004201134830612),(1973,65389216),(1974,174879),(1977,174873),(1978,5066204208534424598),(1979,14538715573272081),(1981,19662509981206),(1982,4087232486191633),(1983,65386683),(1984,66972862),(1985,66974398),(1987,8988677133927586),(1988,33484812393),(1990,16455825723560),(1991,65661153),(1992,66971873),(1997,9998692604721684),(1998,16797136956100),(2001,14252096437905),(2002,34289608370),(2004,64078523),(2005,8777913827689634),(2006,215833),(2007,1750392832129249814),(2008,5174288396266005526),(2010,16929599864470),(2011,27836912273),(2015,50691217),(2016,33484288183),(2017,64087772),(2019,59093152),(2020,9857472864203286),(2021,9856648229432337),(2022,5590769657777778198),(2023,8989020060222626),(2024,17554119163042),(2025,30256742041),(2027,66945719),(2028,9997656972077073),(2029,7507624615810182),(2030,50672273),(2032,4257248285623089190),(2033,4494185913276007586),(2034,33618516173),(2035,65398935),(2036,11548799724179985),(2037,59063961),(2038,11979542804607061),(2039,794076782710791342316096580),(2040,9857679023157780),(2042,8599580869226136),(2043,34290919640),(2044,64054435),(2045,65400024),(2046,65384631),(2047,33484826777),(2048,65383099),(2049,5912387943879447048),(2050,4087235841634838),(2051,66972859),(2054,11759150178277958),(2055,127720),(2056,33481125529),(2057,65399961),(2058,66974361),(2059,66974424),(2060,1533514919464677896),(2061,17279518606498),(2062,9998211568384537),(2063,19662099985433),(2064,4060607311704833176),(2065,849633063622406318088),(2066,14868009003144),(2067,16042560671909),(2068,2273154701721233337481),(2069,28368792755),(2070,8670227180917398),(2071,66940575),(2072,5588619561984085017),(2074,5921439235773062),(2075,8318658069502604),(2076,66972910),(2077,8177645567419016),(2079,23380216818244),(2080,33471153305),(2082,19662106279450),(2084,59091664),(2085,24202295128593),(2086,2092913033848825864),(2087,16383207119502),(2088,30256763537),(2090,66968766),(2091,3418735590516753),(2094,23932512403),(2096,59089056),(2097,16383207119558),(2098,8600822928737442),(2101,66974367),(2103,59091616),(2106,19657938711054),(2107,33479309520),(2109,14595962014345),(2111,9859949053882897),(2112,3736064664379398280),(2113,5911824443227778568),(2116,9857680237408788),(2117,7514824228755220497),(2118,32804018885),(2120,8776947720344196),(2121,8777703634588292),(2122,66972831),(2123,14536653850295825),(2124,27836912305),(2126,8847524772546700),(2127,30256763552),(2129,34290130107),(2133,19670831480345),(2135,9859950664497689),(2136,130743),(2138,61978811),(2139,33479301792),(2141,3418735867608593),(2143,17480554693136),(2144,38401764895),(2145,11759152459979334),(2146,65383095),(2147,33476156105),(2148,8777846451187913),(2151,17483226720321),(2153,34291184366),(2154,66974446),(2159,5588936221332884502),(2160,23666706056),(2162,5851883828957705),(2163,3811453721503374023194),(2164,34150085185),(2165,2254870369535062803618),(2166,16383207118025),(2167,17075374756039),(2168,34156429504),(2170,1206513730503194565161998),(2171,1071499419523797518348),(2172,17140329846928),(2173,19662099986966),(2174,19670830431773),(2175,16313948932740),(2177,8211797773416504),(2181,9471478259026436),(2182,26336620723737),(2183,1173027864454951612948),(2184,50691241),(2187,1996002546301737705101),(2189,17143690790050),(2190,47270111824),(2194,21043877537298),(2195,15966585245193),(2197,33470901919),(2198,119525),(2199,50687664),(2200,50687633),(2201,25953136304),(2204,65389239),(2205,1750498175462418449),(2206,9859944751048721),(2207,3537025986808805417),(2208,11565311006345),(2209,3418735590519313),(2210,156459),(2211,40147903016),(2212,6203878411358757),(2213,17143949771929),(2215,8952248132759136),(2216,17484865962062),(2217,3909869935545871),(2218,17556951106722),(2219,14321487285439),(2220,65389243),(2221,8213862748890262),(2223,17140734330018),(2225,33479296162),(2228,150285),(2230,285751209068872729145651734),(2231,30252810385),(2232,19662099986969),(2235,59093200),(2236,17475179954712),(2237,14038137640073),(2238,14041762306697),(2239,8424486197076111),(2240,65648845),(2241,128205),(2242,5173551107811849236),(2247,8847524773337796),(2249,8989225404431522),(2250,8987851014896802),(2251,6836920374337156),(2252,4602061611485199522),(2253,4277481785309874312),(2254,8319347952026786),(2255,13975596903566),(2256,8812754063426722),(2257,2182526809497419281),(2258,34279881915),(2259,34291142295),(2261,33347194024),(2262,4474127646628019743),(2265,99006),(2266,2584130318511991168525),(2267,24202297252425),(2269,6203733590430247),(2270,28494080651),(2271,34290890399),(2272,65653453),(2273,117445),(2274,30659676804),(2276,31326309001),(2278,31328406153),(2279,65383108),(2281,48883879500),(2285,14389802781321),(2286,3908838338076685),(2287,20149464254540),(2289,15972895377449),(2290,33484820633),(2299,20217629527567)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29426,get4 s29426 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29426 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x221499f55d81f65a64757835875522fcb363ad475705788be4b1899e50b87567c1499f1fc84362ec9f0686a87722df89262bc946e0058bce76f831a4098c6240489de7bf945616e85e668d8715249df061dc8b7e3b7946a2f38aa1235ca2e48848bf221942e221815e1f8df0686a94862bc87721f88dde005947a0c689e631848877c187722df875739aa00e1f887551e9c6b64094757551863b2858015039d72e06596d2221863a1d587a603995711e9c7565cb81965b4863a1e988873d597311e9d6d24de93762f0a1623b79e0a005940e1e99a8e5a347a776f902640483921d897c28c096fd1c5c39e1d883d118ec7161d5972e18e8f565cc8ede4de93761e9463b1c594825cb87021d58bc206595720e483063d5973222180163959db21e0902a7d690b248286c2037848a04096ea3c9a0fe03e940e57d863a14f4103040a13d221d72e3d5a1625cc47a71faa3263919f21084c2128cf9dd51d5c7165cb8f5e5c9438b76e83891c5c1965b442b310582b11aac4c272f44037bf8b727aa43fb2ce812e5fd438b2219225065c1960e28f224dd937a5df9726820899d0e2d0425cc42f32799725065c19653c41bf00683f9065c38a06f81960bc94810e3c19a2ed891e3848e910bcc38e5bf81be0e284025038eea2f08f1238087aa1c587a288895725cc95f60c1814e5c599665ba86de2c48e525ef9a0e1c182f1100c42a27b438b06f838a1068bc284fa0c20e386aa1008a3d1aacb0e68a438b5a394820e281be1aa87564dd937a8b147572f09716659940e54796ea26c972d1aacbc223597150e2d68e520838a0e396fe2ed875650390421aa97311d5c1be1c8c42a543440310687ba08484011aaced61c895710e2c3920e7953d06fc1be1ea8eea1aa83b21e987565c9838a26746ab06f846a10c918511ac7a27df438b584856e209437f60e8a4106fd4f25a394825c9846a0e396fe0df8b0a0e78e3206fa256503a2760af98f200588de57d437f5c9846a0e396fe38c961238e86d60df90420e7801655c830e1e3854e27789e65cc86aa4de97163b58e5e2cd88a20e28b6a7f1437f1eb837d1aad5721aa96e91e4c9da190cb6a2e38f1111ad726410899d0e3c93a23b838e33e97250e3c11e5208ab22ef838e3048a12277a2de503a16e6c7904211a972e5ba97165cc8e522f680f271c80160c386f62ab446b190968d0e3c38e2ac9b1e5ba438f0e38ab210695710e3caa624987922ac8bbe10a846a5e5940e2ae8aee77681ca52080f23ba8ab60e390fa5cb86f643380151e4cab26c796ea2ac841a10a8aa6284892611a97962ae8aee77681ca410948255c940e03c83061e488be5a38a6f0e88ed61e5838922fce525cb47935a5973622f87921bd8a6e5934aa72ac841a2f3802a2b1a0ee2778aa64b3a2c52a9c42a50394822cb802a2a9936a8b14aa70c18b122f8889a2a94ac75cb8ab210a940e10694825c5882255c4ac3075889a27ca1e92acc93a23b972526cc01626c8a0a83f4a6f7a695f9223dd4a2239d55190db1e2efa16e3038c128b78aee2778a12503948255c96ea5cb97160c18cd61908d323a58b49296c12e56749b3005a18255c48ef5bf89b2233899623b49b35bf904206d899f5cc8f525cb49972f39ea5264cbce36e986123bd6d23d7972d233c8ce5cc48d32768029233cf5a5b4488f26a9bf90dfce327f3837d221c68216446df5cb9efe5a3437f39c9ffa38c96123ae88261b78b3638e837d208c9f23a3449f04b849d18cde5a18c480f6ae844904fcb3604f48031309cdd1fedec20b747f73dea3ed1edc27620d41872da8b72061476b09c85f11d9dae6733475b1458cf26b14747211884a27280291cee18287e945d1ccdf563b1471f39282dd1c6c30608291522099e3a2c7470f2eb90311c2cbca3b88e223c446d700980460be954d1b1d4725c094ea55a820a7b6a2e11adcbda64d46af27e8c611aac9fa15346877d58ebd19fe2b6352466b0e89a86860466321489fa5e1465b3758e7a85146572349f8d181dc6a6c4850e720454f0c18b0a318454b4f48a02579432b3108c528cc411b0ca8119149cdd287e449f2cea0750e2c9ca2738dbe072838a3cd44972ed9eb5124c2ce3ff9f9111dc13277d446f213a07d11acb2e5e544678d695321dd95490adc2b61a442070cf87de081444f31b8eb9112d59a79d99850ebcc8601b88610eace1a37f43873c58bce071434300aa32a37842d708a81628a2860d0a9c7b6005407b01e9b2506acbaa46a419f0879b2501ec07a73c4103828842d029ccb28cd409b6cf84e674c407b13f9c95019cb3e7e0401351094b657d887e545400f019809a029807a11a903e421800e0048102205880a6a485ce06a983d040c06602680a601e9e6211a407b026807a04098660298066003801264a83c206798160b582a617199090cdc8ee83d42d717f85c614d419f088819d040c5fe02681020628599040c09a019800e04080110a9d94e2e18aca3cf94be2058f2e8a999321739815) (ReplayFast.packedGroup 6 0x328a1d684843b33d6972502ec7d202e80e28359126119a19e0ec8a8e149db760af8b222ea9ffa5aa9f364059f5a00594922c2a111119d72a80096a22a384235c28bb66dd82be7cd901243990167d6900e42a87628e7809e38b8b225229ffa595a1121dd86e62a7881e0d384d684996010ecceea0ec8ada2fc8bca0ec8a566dda39e0278e2e2c8866e489a1fe35d9aba7d5a19231a431727e92150c0c9ce00a41f71b986fa56440bb038831624ea0d607da18e02e9b760afa18e2a3a18a5cf8baa5aa96f652480167cd8b0221a40bb2fc83b23ba80b907dc8ee5ca40eb2ec8421038c0e21ce8ac65a9876203a941621d81f67f5957e2cca2ee277899e0c0970e149887a5f080165c7900e405832e2869e3a447915a5bc9ef65f48af62148aaa0af9fdd0c0cac6038873a5a98ed61d880ea505887607d9fd655f8aa62cca2ee277899e2ec9b1e28496f25c79e2a84b82963f3900e43192061c58742119960507dc0e22a886a61ce8ac65a9938e4e5948e627877e3b5839e1d8a03a40390c21d08d6e309873e37b9016456921e2ec8afe29d8c8e2f78e0a30f91e63968f1e3cda24a33683028b640eb21d8bc278280e221d873a2a8833203a8aa62ac948d03ac73a03a96ae52581f65614aa31ce8aa1038c73a2b18eea21d8bc27d48f163808d8e038948e2cc816e782a2ee55f9416277a3065c3838e066971e3bc8a1a5bc40e31ce83ce038957e0d880152b1c73a03a9741119c18a15184652abc02a8cb46932f6a1cd1a3c68e1a44aa71df878a552499f0e4839e55240e328580e121dc0ea1ce87c71fca1e11e9c7467d543cf0b383cd1e1c94e73a42ab7619cbe1339ced038cbde2bf8a4e2d4830e03886e639787862a98ff63fe9f5a459883a32390aa4878d2286f86be0aa86b91cec7c65dd9ed62cb80ea2ec87f238ca2728ac801621d87ee548873a809a01e39b8e661e987622679eb60af96122b2980636e98ad267d2da4b7a2351e9d31e4c9a2351cec0ea1fc8ace10b899e2358a220e78ed6285946e51e942e1e9873921dc7c689c80168ac8bc22cb80ea7f588762678a164a092868af499f1e18e5e2f78a4e515931a4c88afe03886e62d4830e3fd8ffa7d68aa642a921e4598d2232386ba86f82ab33882a91f1c0ea1f1a0263998e6e2678f5a4e1938288d499f8098e6639b93aa4e8a2351f1ca662ab8ac600587c62b38f5a26794852b3d49256081f65aa4ac72b18f5a1e195762df94852b1d49208095812abcbb277388763d694865a682ce0e787623b5877e7cd900e40590c27d6873e03886462ab801521dcbb252482ce5aa9f364059f5a038801621d9ffa5828b3643c96f51f1c7c62b1480717085310f3cb7e1ff83922ec83ce4059f5a2bf91fa2019fe12b2c2ee2b2466f3ba866d2b2c4821a84ac738c9fe91d5ce021d54aaf39c833e7da47577e080150fdc35208e818107fc1fe0fd468f7f6868d197ca12831446718798c90c2c47a15683090aacdee2bf8bde2ec8a4e30f8e0a3b491e63cd8f1e359865e0aa8b5d108dece5f4440f3978bde87e831a78b40e32bf80e10f5c30e1b99e0103ae16200587560f580ea2f4840e10884662ab8ede2b1a30655f8c3a5c34ac703a8bd210887565054aaf3b78bee2f083be1d89f223c5932a55293f28c18e463898d8e28f967a0e38dca5a0459f1679f21204c92628f44670f587567d48e46119930a4c38f4d119c3d603a8bd2103875611987fe2048ac676f831a40a90b28039a3e3939f99119c3d67d48e4603a8b322f4842210387561198aae2b18c3a4d793626a34ac74b992e26a34aaf5e5802a1f5874a3d3446749892666a343e72bd9a710f5c0160f987562ab8ac61198ede8c183d63b7a30655f970e0e4831a4cc89fa27996f26b4971d2b1c87e1969a5e248939240d4ab721f865a69790352abc7565ce48ab2af8ae622a49d32f38ede8e08f163c48da66459ae121fce265da43d750596a65c3839e1d88a0206683d520cd18236443e703a87560c9802a1fa8ede84a8f464e48e7639e99160f940eb858875603a948d167ce466458a3e3c543eb6459f2103ac59e0fa80ea1d5833a119883221f89d103ac75616780ea4c3930a6a340eb1b980ea46548331d58762300961d0fac7560fa859e1fa8ede2f09f026bb8f462af8e7639e84163738dde8bb802a2778aae4c2961e4f99642199839e1d88f0a3639dc220c96392abcc0216743eb0fa859d1f6cbbe1d7ca1281b43eb1f68ef60ec875e0fa9a8d274d5322749549167c59e1d5948e2ab87722accb7e55f4aaf6df859e1d58016523820255f49f776e89f5167e05e1d5859e2a84aa72ec9f927b98115167c7f21674aa35a98016285948d28fe07236a9f9d27bc7ea17d438f27a838d007c07e00781c526cdc6a2069c5d1b8d44a1b8943d1a6c2fa1a64927377802a7c348873bba1a51f8c7ce005475780a87561f88b2e1fca0d610b9ebd1f8e0d622187564b187e250b80164eba1aa1e08dde85d94791f8d42a1f88925221e0d6)) (q (ReplayFast.packedGroup 6 0x68b816e2cca2ee27780ea0e48be203e80e202e9f5238080e60058a4e2be8bb23959dbe1e082f20c6902640a902e1149012348917e42c8fde3f48a7a29c8eaa1b080b60b18c7a22e8e620f48816093825607584e6227416f05b80fa02e80e603a93ae50682021f8416f1fc80ea0f6842e03e80ba0398eea0e48bc20f381027d48e463899f8e2af92824a194921958dca51e8ac251940eb1258bc205b9e0a0f1839e1d883462f0816e82880ba3c982b203e80e60868bf6038955a50b82ce1c086de80c8c2603a8c8e1d388ca5598a2e75743c70ac834603e80ba03980e2551942e1f39f521c08856005434756082b32f0816e7198c0a0ac83463b7906a105a2de1958dbe30489de03e80ba0398bb22f080e20058a16519947a51b889a214990e6be92010d1cbc271980fa02e80e626b971252496f621486dd0acc16e10582b23b7906a3cc8bc271984168b780fa02e80e6515801659c83d659d42b35aa82b205bc16e0d18ede2f08be60f19fd60ef92da16743c703e80ba03983c6858863a3b7942e1fa8f464a192820fa43c70f1a05e55143c703e80ba039891603883c6515919600543c71ba94450d1c34650680fa02e80e605b80e25aa94921c08a1680c801603780ee64696090d1dfd656042130ad98f105bceea05b87d63d18dde00a874a6a3416f084816e56042131fc82126bc9dce10b42137739581057c7726df93d903eca8e12580e20578b161c09af60af87f208483c60d1958203e88661d887825aa9a2e00543c72c687420f1887250643c70579af60af80e208487425c48bb65dc96aa7cd901a44d839e1c087628118bba2c68e4a7ce884e03c892a21a99665c842132c688d608497725aa87623928a865bd815e0388b161c08bba2c69f3a2139af60af941a03c834e3fe900240491220f18dba06285661d789de6ca9721057c0e21fc815e207834708486a5057c0e20d19282057881d03ec0e22c5870256097120e480f921cc4167e3486b12596f5207cf5652447e73378dc501dc0762d642db01d82d91f7c74624c46df2ec86dd0ebc94e0eb43ab39983a9045cbb204547770188e35128c096128473f3d780e102ece8a02e46e787089610b6cc8e0b646e32c587e51b7cafe29d46cf26a906d125cf5603842076c799665c4887a5c840e303880ba08180e50bcc31a7d89dbd081ca8e12582065dc82f282489de2ee80ba1b88e4a6bd959a0af884e5c3a1163fe86ce659971e1cf86dd1b3c0ba52386e61b347433929f211b8c2f28248e4a8469599125c2f283780ba1b884961059415125d77202e873e08182f202e9af60af970e125957d1b8c2f282480ba28b9415081c20600546cf52389365bc42531fa9fa1084e09239289c225d9599081c0e202e80e608482f22ee8b1a09487de301979600a86e23929af656682ea25d9fca2e586ce08146e30bd8c49094c2120bc8b1a1fca0de23586e1084c2520d880ba0bc82525c3833208487761d086de5c7477702e873f1d896a51b7c19a0bc8b1a2ee8c0627786dd084cb1a2e887de0cf82121cf474302e94151cfcbba2c68e4a6bd9eb20bd82ea3138b462e58205094c2520bc87f21bee0de1b8ca8e10b46df3928d9d094c2f22ee9e0a02e82521d89a2e5a9425302ea16209497411a9ce4a5669af60bd8bc2270810287f42530bc80ba5c3957e5238bb6094a21d149cbea3a088ad119c84621288d10bcc0ba1fca1e203880ba03981f73b79e65057c7ea5f840fb2ed90d102ec1f603e8bba2c981f603e80ba38f99860bd959a2cb87f2837a09210b88d65ed40fb07da27207d8bc202e80e203e8d525039572005815e1d886dd057cc3a06d96fd03ec1f65dd89de2f09ed62cb80ba03887f20bc842e040821a2358a225bf957200594825ba97161e0831a76f86e62c4889a409902a40b9e3a4049f5a45190e20d7a01a05786de03e97321d88ed61c5881e8ee86690bccb9e2ed8c0e301a0425bf41f703880ba07d82f21198bca2a38f5a7bf8525119c2f286781f50bcce6a6d0a02a7c1877286a81f655c88ee520854e0bc8dde5c541f707da18a5c941f744687f21a997262f28a8e10d95766499efe1fb846607d9c6d1a9db5280a964651f86e61a9876226e96891a9c7f280a843671a44231e0896507dc1f61b841e707997e907fc2be21940bb03880ba07f84220d186f9027db768e7809e38b83462f086a65dd46fb38b8bc25dd86fa1cec4627fc46fb6dda39e0278e2e1a9d7b68e78e2e2f1975d108e2b28359fd689c97325039776520968e00586e60c3839e1d8877e3b58e5e42b8646108881e43990ea4049f5a5f09f965bf8a265ba442338c940e1808f7257d41ff02e80e21088f5a07f8a8e5c941ff44697266dd82ea0bd87f2110887279993822e581fd108c0e21a986fa2a384226d48525108db525a881b610846fb1fca0d623397291a9c0e2800a37e5cc40bb1f480b90ecc41683740bb03880ba3d683b22c88ba24e09e9e6d044676dda39e0278e2e2f29b423ae8e6e3999382) (ReplayFast.packedGroup 6 0x74e40b3166805a1b786ea1b49d9e02c9cc91b4c59a01685921c586d202c83fe7629c0e68483c51c5dcae20686b25364703090822a70140b3166859201786d23229c560ff904a22d8fa602c9bfa701881a0909b491b7c59a01687027679d8e7328c8a090805e1b74703166805a1c58fc67628702754471772b9cbe1c0c81a09094da4ed80630978835016c06201642e33568485018c0ae12880627299d3a017901e40e9e9657540630b880621c09c1273284520179b0240747036b990567a5903e4209c561149be90b8dd9e7319ae60179daa40740630189cba7328c863569ae602ac8324154063164805e407903a40f9e964219ae624485ce75b405b1c586ea128859205c80621288172017901e411904a4138fea3e98f8e1b49d2a6fd9d3674e9d1a32580aa356870236581c60239c260d2805a21482e11b4c6d21bf85c21d2471716487161719c951c5c4a2164805e407903e42186a61c59cd51d7e0360e1474f7009c127038c963ca46eb7359c9673d9bee1ba9c551d2dc026fd9bfe11c9b02244474374d979a74e473f46e85911c5c9121739ce5018dca672e9cae6fa822a018845202a908a3e880fe0d29c22712808e09f81c51c0c27e6f886fe71746d30179d7e7519d2a7008c8a20686d11bfc4721bad03e42184511b7db4a1b6c81a75546d308a9b491a9c5c616443d702f83d50f4c9020f4469f0318cf21c4814204e88e60cb8df9196c4c23228f2a47091ca7a59e46575800270b465703185221594653177834118ecc2a12645ff79980a1167c9fa53743cf24083cd159c07e09e8651125c94231544876b990661f9445308a860d110c06e08f894688581ad108cad240e84710fac06e25383ae79581ad0f5c26e05043d3339852a81343cf0a28a490f1c9aa53b438b4ed94de03c94250d1d41267796d50c9c07e625430b2f098610bcc92616e98d90b6c62220d425724782550acc2da0ac8d125b742db55495821df95450acc78a1e59669038c0f22c4911e7d680e1095cbe2444902644f9e3d049c7b204941db5ad88525af40eb2539d79038e10637a40bb1ee841a20b40b71cf80ea02d80ba1fc80e20f380e67998ede87840e309581da03880b6817a1d1084c4f271241db00580e207680ea02d80ba28580e62f2a1d23b786d1076c0e202d8f5e5a681da02e80b60d1420711e8211080c44271440eb1cf80e23d580e9057db3e74b88c674a40eb03a82020818326076a1621d880b603882b20b696164fa8e561ba9dbe1e09aa22a3847a0bc9026057968a1918d222be868d0b6c0b621f87d61d2865a18789f60c29746211802a493827e5f542b31d880b65a680b621f87d6196855a6979a3e1d286460ac87824f792f618983890acc0b603899d200580e239582f1095c0b655d42070ac82020c981da081801603a80b60388e561ba831a76f8782095902a17f90b21b0848a504812a608420702d80e2674820600580ea2a38ede02d80e202e8e560c69dbe1e082560bc902640a8646404917e42c86c203995fe5a68afa2ec84da7cd8eaa0af8e020b6a3061a7924a0289d79081c0b603899d200587d61e09d41080c206080876202d9699080c2020ace16207642030f1820202d87f2086843a0ac85fe26c43c7081820202d87f2086843a03a80e2550957a0f1952a0cb92c254486fe1809c5a3b78ed90f1c76208080b61fc821a10e80e21ba9c69081c0b602e82060d1c7d61d289222ad432702d820255d429712b80f9093db3e0879bf5081c0b65cf42031cf80ea02d81da0c987ea00a8ede84a93823d18e7a39d9fa26459dba121a25a8e18cc1076c0b602e87c505bcd6a02b8cde126906637040fb11e853503ac0e23d7948602dc0e23d580fa02e80ea03983ce03e80ba0388bc202d9e0a0398bc282894924a092865198ede7c8a3063c58e023918e2651b8a3e36f8dca643947902dc0e23d580b5057cbb22ed96fd02dc16e080820685880ea0f687f20b289de2f08be63b783be05780fa5038bb20388afa29383922f893ee005925a49492561d88e561ba9dbe0bc831a0769eb6409902a40b864a3f782d24048d2245f90b245183d21b08ce202d824e50181923db90567c88f163808e4628f870e29c8eaa36f8f9a24f837a26f424f6c78a12500889a50242075068203080a16205b824e03a816e08096aa1de83da03e80ba0398ace0cb8b320e48bc203887f20b282065bd82965c488825f088524059d464568a950a5c9de4ea93a20f68be68c18dba2848b863b38ee60b78f965c886660a58e8234190c669986d90acc016095c0e21ba8421080c0ea0f6820205b8bc22f98ede0ef8be203e80e202e80e60059f223c58a4e2be8bb239586ea76f87820bc831a3808e46389902640a84524048d2245f90b23f78a7a29c8eaa1b080b60b18c7a22e8e621c5931e204420303a83da1fc816e1fb95360938202005424f1d896a9080c0e21ba9d4105bc0e205b86fe08087ce60a9609080c0e205b86ea005416f05b925e4959a8e506416f))) (q (q (ReplayFast.packedGroup 6 0x1b6c71601046d3492a1e11b3dafe6da9b6e6d783ae356894e32190fd0fadbba75483ea751469f6bf9b6a2539b5d059dafe08f81650b8c01e16593b61d2804108ac02a8ce41df08d9bda6f582e26e840430109afe0889b05025caba276404308a82366e3402f08d9b6d007c042077801e0108002024857207196fa4ed802e17c85f614494b68a0860253687ae1ee801603684ba5279dea34094ee8f281d653f86f26fe403b7b09f563b18aba342401f01081de01080020b98572329852a024845607196fa007803a24087de53b93b653989ea17c9a9e1a7405b050814a2cf920d010c002010809615c805a1a9c1c252d405f3d49501016c4be02c805e097805a3a9860f58494fd0c2cf5e3d594fa0c29501017c0b2097805d025c04200085721a994b618380021a994b63298cf2351821a02c827e0979a1202594ee7939082184881a22346a714580b209785f1196dd567549cde6fe9d4a35686cd010c002024857201081c605a85f1142c50a1359cf1183c60e6c986571349b4d183c4d613bc502737449750494163d494190f1c24271f40ab6cc9b6e6c9860a42290824169e4e2b84043000809202a81c600b803a010816a07084be59b8efa1eb94da18093b50c8c22a6c4409702585020b5dd567409eae6fe41c30709b661409d4d070c50a1419b4d02ad4b611e8001025db326da81626c1405f6d39bfa75482d6740405b7449b6676582d67024003000805a72980960179cd61319d19025c0960168006166405f02580c6017859a01f805a6819a0a00084be1648172117813a0508b3a6c78a0e00a804e0c8990617185c27179dca5478439017c096016859a001859a01780970169ca60009b3e13d9d19016c002166859201681c202580aa725817b1349cad02ac4ea20040974ed85c21808826536405b0008592166817201680aa7318096725a376730a39272e86da05e9cbd025c05a02a80020259cc21419cad025c592171809502ac002164859a05c84f213080aa73c9cf68e49cea1b69cee05ec94253940ab16680025be84ea13c9d4e025c0c6166807e1648172117a39219587121d1804e15685c277298765399502534949e1e597fd01cc0726c5850a730407313c84ee6d9405b000805a6c5850272b405b00084ee13a9b4d014cf3a13b84c26c9400709d9c5d000c00274d9d3a7298c8a356805a6cf859a001874674b805224e8d964729e4611c9c2e74a807225c898670983c6166807e6819a0a164845e02f85ce05e9d262e68f2e3b79501014dd3674e8d5a729859a5be9bf61b39cd60149d328e4852274a8942579405374d9d3a3228cca0259d2a01491b2414899a74f88b632d405374d8c8a4608741001c59a01680026cf807e74d9d3a3569ca6164817209e81c6322893a25e8d9628c9d29000c59a164805200181c24ed800272f82321d29be9000c052001859a07093b6164800276382321d29c11000c052001859a07093b652d859201680aa24e849682794ee1968c8a3ca91c24729e967919c2e00095d61839bee08c9ced183c522183465b7628232703460f3228f2a47283ba183823227c899a702460f76186de75244971d2859102ac93a6c59b626da9b6e1969b2607093b608c85c66c14007016859a16480066c581de8be4007001859a02a81df09d80b320d89b253640ab166805f01f873d001c0520169b626da9b6e0179b0608c89aa183908a4209e463f09c2e0008006077405f0169b6a6db805e1a99b25025c8c2125405f3228d5a0179c2e00080aa5754053166805224e897a02c9d9e7329d8232284724138f8e45da3a60259d9a3458ea675540b3166805225e893a16480b27319cba3568c8636591c23e39e96425891272d85ce6fa97ba1709c9502cc052166897a24e805a16486ea1d280b21d39c0e1b49cf502cc65602c9d967548c7e1b740b332280b24729e4611c9d7a1b79d451d3c0b247091ca7a59e4611c9c2e73a8002575474b0638717536880a20685ce75046ff5ee9c011badb6a6d78a3202c4053016859216681720149b6e1b6c07e09e81c5025c4a2760847240f90861b68609014c05a166805209f827a6c4405301685921668172071805201f80966c59b6a4078d5a32288911b7ccca3a9881a46d46d375f97ba76a8471114c81a6e0405f3568891016c05a01786d10f1dbf682783c5017c05e016859a1149d8e09081c24ed4453017805a166893a07093b60909cbe1149d89017c05a01786d324e9ca674d9d3a114cd5a322a3be715405f016859a25e893a0179d9e7329d82715903a4139e963e3a3a61149cfa1a986fe704445302b8499017c5920179cc672e8d5a3218d964708f8e7a590966b9845272585c66fa405f164805e407903a413903e7a58f8e4219ae6114874e02c85c673d40b33228f29016c05a037854252d405b166805a02c859a1b480ae1b79d9e7639cca090805e715904a4418fa61dd810676088b60ff46df6b990567a5903e420860e0909cbe7159d8902cc0b21b4dca674d8fc6) (ReplayFast.packedGroup 6 0xfbc4da1349d4d05ec4d605e82821ec84d258482e632980860e298f61b49a5a754878a2099d5675285966ee85ce0fb9bf91ecc28274d84d605e87b21659bb258486d20e298f60639d3a74b83ee6fd47b30a09a06135817a0b98ca602196121e2405b3ab8eb2016478b1b48d4e3508836241a2b609d80c1195c78a729405b8148059135c28219584ed026c09a13684d66d944ef73584ee6c946570a084df13784d619544df6cf84de746417b0a0878a05e9ca51e2c4c61309d1919fc05219f9ca51dfc7320f384e10a0c6220a046072768a4515fd70e5c18f525c443f30fc843513ecb6e84e42830b78e320a0428f02d94250a2d7125af8f5a5c142831df857e87886d23b78f162da8bca2f380a20a084fa0a2828e181877513eca42377983a16da0a90a0c6da0a094e501ec6d201e85010a0c0b65af407b01e828213e426b09a87311e1d5ca02d94b51e0d6d602d94f915fc62215f877f1dd84e21b485ba1dec2de38ca1e11ddc60216e85031dd850116ee1aa16e9f05180c6021ddc0b657247632cd8149075d5ee4f481d6545474f6409d491d2d3824ce8f5a4e847331cc896e73747331cc84ca8729cad1ccdb161319b4d138c7321389d4e1319cc11d0db626bf82266c143973a983951cfdeae6fa47137669eae70247031d09b6d133c7021c4822670284ce6fa47136e784ce6f444fb7129c521339c81138c4e21cc44f713d9cc26c5850e72b44f71c484f613e9b651c4dd4e13f9b4d138c4e21339cad1b6c6da76287126f544e70879b1501ec4e601e432b65485aa0ca84b9139c73e13384e66c547436cc9eae6c1473f7309b661329cf11ccdcf272584fa73747132519d7d1c0dba20899bed1b6d9ae25289426f246332c686311b3dd32746882613885de73546a710d9c5d19fc4ca6cf424f0939bb119add32197c4e2746465b74688263a985de0e59cd508ac22e6fd400315180020b7822a1968bc23c58d821978e2a2cb92b21cc465f1968bc23c58ede3ba8ece0008dbe53495020c294fe394977e50980ba52787968868f35196c2de38c830a183d04257c460356c94a917ec13610c455b0dd836a2ba422b0b78e32896800233982de1519dc61568bc26598229156e25a00082de15195f23898925151c4561178591140d4ba52a8f5e52c44437219c7a2509c7d109c426071442b09d950d059c1ae059442701f85310fac3ea13084da73043eb72584f273c43d773b894273a43235af8322518439b6fb84c26fa438b32993c90c8c3ea5a742e375e9c025f29ce907bcbf207b424772084da71441af09082366f340cf1c09b6208c9b05007c3226f840030079d3a00080ce2ef814253b82de3c58ede5408f2e7498e326c794de0c294fe33e82461ee81ae50940cf584800253f80ce53e400358480010a9d33e4ea8f5a4e1400300780020c294fe0a994fa2f0977e3c594263b88ee60b894b61c19d190b8d2b21159d1a20d8ea610a9d3234b852a0e29b3d0a9c01e74d94fe4ac94e600084563d495023b782de81c986232e9f9e2da8bca36280a215c9d2a2539bb1007d61200740b32f3a339007c01e0c294fe03394fa6c78cfa537942605094ee02c842a10681af4ed882252741431978aba5e540cf3d49502032cbce618401f000801e03380ca05093b60a994b6539808602c841e10a942653e860e3d48706540969e6188cbe8e2414300780ce52d85961518602536855a5349042209951e54087721ee80163b5866a52740cf00785961d2800200780ca14494e6165854617e8772033881a5369e9a1ef87ba1e88016540949e5348ed619a40cf14484be5a7a3b619640cb03286a6032801e16580ce1ac853d033c01e00080ce086830a536881a0b78e2e02881ad033c01e16586da4ed40cb0078002033a3920a980ca7ee94e6509961214a94b653f87065a740cb000801e16580ce0a982e68e4852a0218ca611580ca1d180c20e6814222d890623982e21c48ae90e6cd4e35088b624182e28ad40c3030813a0da88350b8d7e66ab9a9a6a78c8611042a7584830905fd6be5b496b619896d5050c2e614a80863298d46050814a33a80c22cf9ffe8ad868a00340cb24083d61198142052883603280c20dd842628e892e2768b824839f5619f40cf0008ca6007859611582e208682a64ac94e6033817e0288e3e1cf417f52d81ae140869d033c0020078ca60b882a653992b252d85961158d4e35088b633c8cea1b380a223a88f20e682e60a6817e0339fb626046cf1b384d66e8878673d473f6cd87131589f55003c00e5f941af6ee9b4e7559d525a79d4601581ae3218fbe3e381510fac3ea0d2869d0fadc3a6e4894e70c42a70b8821a007871222d8d3a1cf883653982a66ee9d520fa894a881473f1c48d3a0c2d4da0c294fd1c4c00214582e2086801e79687121cf883658482a7107842a53e942653f8f521bd82a6540473f00782e208680021459e5a1c4881a536471781ca1e11c4db4e6ee9d565a79cde0159ae667081ad1bac0a223aa091)) (q (ReplayFast.packedGroup 6 0x83240b32808289002c7760029bee6fa84c66fe400b00284e1024cdb6007400b002878202d8f5a0289501007d412495801d002c4e20029cfa73284c6755400b0008092161821a32680b214b800a0f3890225a8605002c9d6002874d02cc21a05e80ca02c84e66e740cb0679ba102cccde1329b321c08d6a41f917a37189a236e8a41024c0021198c9a1898091028c5ba492409348e93f6007ca3e85f400b26a96c5000c0ca0029102000400b584800a03280021ac800200780ca0028596028800200780ca002809220d859609788260b78cba11684ae177846680d8f162da83b5028dcb2058842a06f409300280ca16486b2000404f1ed8071000d612024847a02482de1de8ede1a0800a8d38f8a032800202d933e00795ca1b4868a0ae80a20138595028c45a06c80c606f409303285921de800a17280921708f49024c00a0328592013c5ca1708151007c00a032801e16586b203280020138ede3c5801e1668bce0b78cba02d800a116933e4fe96be0669b9a0948439013c0ca002801e16586b21de401f013847a00780ca0808009007c04e00780921efa221024c01e002804e12b80ca1ac8592145851220d88261ee85da10c80923aea3ca2cf8ae61a28381024c466013800a1448092032845a12582de32e875e02ca03605d857e0df80ea0339801007c00a01380ca00080b64fe80a217085da1648512007843a27b8779013c10a002822e013410b01380ca00080b64cf9612002845a87899160b7404f05c80ca20d88261ee87ae10c804e58480ca00080b600281ee0b981be031836a0dd84ba0428d0506fc1c274c9d1a1439b3d013c04e0028cf23299612350417300282e6584a1e21c5899215599522af8ae606f9905013c04e03285921ac800901cc0727299b3e13f9d31013c0ca00080b64cf95ca1648172002845a09084f6710a3c6031807e81a836a5ea843a0138376298a0ba64186761b2a0221c54243032800202d933e164800a1b48cf211685621fe422f032822b1778825087c5da20942031728591071c0ce08a9b3d05ec21e1d0416333ca355019c05a01940cb188800a16c80c9054e0aa87840cb00285aa028e0aa1de400b584800a73d822e735800202d815212f80a203285961669ba20589cf231c9cde0638ea66fb90ca42290860ee91823478d1622d83228e9416373d9cd66e8859a00080b612f852a6c982361869086460830a7f0894e0c89cee23a9ce9032c0a20029cf608b9cd600080b605484be0329cf231c817a737882615c816217986de73e417b0eb80cb03280a208b8546054852a05e8441032c22e054853e0029b260289cf608b800202d815212f853220d80ca097857205840cb0249cf673585727338162357816a071893a032824273b84a273a8c8609f41637359cce6fba28e05840a3028849a0029cf608b800202d81528788ede0b78f162f38bca5af80e66219cea0f581da09e8136080432324e894e7969ce90c2cd9a3078da103ae38a3c5400b03a815200298b5093c7ba10c4043010824d032c0ca125400b5848152002847a0eb400b002849a03a822e151815214a817b164817201f883609d88260b783862648b862de8df205e9e9a1ee83223a18432240a1de156417b21088f68e6830a29fa1de33a855a05e400b12680ea08b800202d815212f8442002822e05480ea1268536110c52a164883605c82768bd43232f3a31e3c5430b21b9e3509fc60a4758d95077cb021ab40eb09f9612028c22e166800202d81528788ede3c58bce2f280a2077852a0c280ea5af41df08b859a8788ede3c58bce2f280a2000859602d854605496be1b6869e077853e8788ede3c58bce2f280a202d96be1b689de1e080e60b78e027b297a202d933e8788ede3c58bce0b782be0c888aa1998d861c541df00080b65af8396290819a2689bb207785d6010400b15c96fa002427f584822e00080b68788ede0b78f162f38bca62184d209f827a09d84425af427f08b815214f84d208b80028788ede3c58bca0398bce0b798862da815212f9eca8969dc609f8ede3c585720b780022da80b6151933e1998e262498d8909fce02000821a06280b61e096be2bc84d6277827e28796c687b885a2179c4a6d29c5d135c18a135825e11044d72bc88b608697ea5b189e687b9b6272f80ae15a44d38788ede3c58bce08b800202d815212f849a8bd96fa05c859214a8009126c22e60881510a0cf7a6bf9ae66f640eb5a78ea676580ea6f4400b0a0860a42290824169e4e1348ad27039c0a5838cd20028499134dd120de9bf10ebc22e14d815108ac22a74b401f0079c5d0c2c30a02d96d908bc61e054421f08b9bce0879c0508bc23a08b9b8d0e5d3b602d93f90a0dd367359d327469bf631c8395054c282054961200080b607bd5ca4109cb105ec1ee10c41530a0817a73581520e2dcf21419cdd054d61205e9cf6135828235388f673a8c8622d997665c9cd673784ea7258086329838a1e29cfa6e881523df83ad05ec28205e866a) (ReplayFast.packedGroup 6 0x8dba000800a0188076026857a04280ae0eda3920008c9a002857a08687f2117818e20d8826025841e104877203f801102be39263d80ad042c0628e48002326800a35f8076026857a2d080ae1d1845e7d5818e20d810a2cd8d267b1410b351814a33b840a2759e2603a81d670140af72c857e02b80ea251a27d01ac06a184908a791905a04284727259cca5ee9be9042dcea1bf9d8101adca602a9bf674a806a11ca2d2713410708f822270140ff03aa27e251806e1fc818e04286124218fae7138399025dbb26f69ba202ba2a66e340770188002326800a35f845e8788dba8e480fe0418d3a34a812a048807628d826e025407734a8d3a8e78e8a0008c9a1d19f5631b9ec280d828a3798ebe3c48aba2da89ca1e082b65b988ce70d9d76764885201d410703f80620008dba8e4800a15b857a180a27e02b81060a18179041c0ea251828903fc0620008dba8e4800a15b8b4209a80b203a9cbe74b9d7611c903e1149d4902bdbb26e884c26e74063026853202b809a0148062000800a35f845e15e810636e80fe0008c9a20d82721199f5638c8ebe2ae88fa1e48a35041c00215e93d2063804103fd5fe00793d20a8829a1078412072944252d95160e4a0ea40990122948bfe0af9b7657d40af026805214c8601026c00215b8009018c062014853272c4063878862a1cc9cb1007c01e0189d2e06b9b61018c23a08f9b3d007dbb206b9afd003c5fa292400b003a01e000800a0038062160801e32c845614a8dba36a8836026826617c409b2d087467d59ff68098761018c06211e8009025c46680d9ec27d58f123af8b6a025406305a8062000800a32c801e00384560dd8836209841e10487721da80131d197f2004406305a8002002800e36e8daa000858a32c84560dd93d2059a1f27fd92f27d5405702680ae735401f003a01e003a1aa05a800a00085f236e805614a8d3a34a801e01881fa28d4063002816a003a1aa17c805614a8d3a34a801e0008daa1628cb211587460a89f567b09ffe07c8435007c00236e858a32c80622928c66059801d015c00236a800a05a85f20038cb211580fe0158086573826e0518e321d1868503fc00236a8dba05a85f2003800a32c845601580866258b421e9a02502add2a2519d2d018c58a115826a0a981667708a49015c16a003a1aa0dd8601003c16a003827e003800a000802f1158a92024400f00b816a87885f2423800a11e8002002816a00b800e87885f2162808672c989620d836e0d195f1003c02e002852a492802e002852a0b98002162808605aa1e217c908e62580c220d836e08b800e681402f05a800a00080560188f2202a802e08681061fc858a03f4107015816a0188f2202a80ae14f850100bc16a018827e015816a0188f2202a80ae002800216281760ae802e08d9b320e19b6502adcd673f9d3a6cf809a05b4063015816a02a80ae01840ff02b838208540af02683ad02adcd6026806314f9cb1015c0560e2800a05a8156015837611580021408ede7b29e1e0f58a1e00a8091015c156086816a000a1e217c806201580fe87887f2085861657c80aa422908236e905a793857e0d2819273e9d1615480ae18e40ff05a8375015c00a05aa1e205585f2018821a1159cd674e9b3e6ec80ae01581e207e81ea00a83765f190623e98836746810603f827222d815d055c2820e281550a0c3220558f220ee84be05a828205d82ba08d9b4e20680a90f5e07239d8ade2af8ede11587462439dc217f43230f3800900bc02e6f64157055800a05a84960ee83ce05984be0008dba87887f21258a42268832208d80a9055c00a05a83ba0f384be7359cfe74e9b3e6ec81563f643cf16280010eec16a492a1e21fc837607b43b70a188350ebc50a6c9438b05a827d0e1c156168438318680aa422905a0d29cfa1d49d990d2e3ba1d9415f057834a3fb9fb6709437713784ed0d1c3460dac3ee0e24347735865e6ed43236f69ba26ea9afe35a8485059c1666cf9bb208e9d2d0aedbda6e89baa05b9afd0a0c2ba73542176ec82826e8416b0008582002c16a085858e00285f209685310c2cd3e2b78abe88b42bb73f9d3a05b9b3d09fc7be17b416b0008dba002821616385f205a842509ae17e5044217187800905dd3fa5058f5e504400b05d8216163800a01885f105dc21605d800a1fc800217b87ae1e887ba07b8dba36d8772090d5fe4bc92ee00595ae545854a5fc831a0e8933257d4177085858e014819e0028216163805203395ce159817508bcf9235389068ad42171888009080e2f252341c37b09fc5067c27605ee292712417717c85ee1ee95ce05a92a608589062398a0e88b400b002860286a8501002c00a16385f201495ce09680ce00086d286a8173033805215980ea042834685f8a0236e8289042c65673540eb74b86aa73b40cf0fa9cd68dd9d31014c67e0149cd5024cdb628f400b1dd800a09a85b682a87760008dba024877e1d340930008dba277874602480b302c8781032dec2)))) (q (q (q (ReplayFast.packedGroup 6 0x140805602a803a00f809a1b48502033800232c805615d845602c800e3b7800a35c806a0a79f9e3d087ea0bc99167d28f1210d8672061810d026c002002800e02980b2000800a0038bee00f803a39a9f060a6806a0a7809a636a2aa3ae409b3268ce67c68a5a24188e6636808a02640b300e803e003800200280b21b48502033805609b828636e857637785ea1fa8a3604b82461a940b30038996000800a003803a03f8d7236d98da7c18dde0bc8e1a02c40ff35c8ce67c68a1e23e802a6368b91029cdde37585e6175801e163407725f8105018d6da02d94fd00ec61e003800a375803a36e800100ec47a14d800a0038dde018800200f8ede00e847a03f857a01d85e67c1830a3d0407712f85ea1fa80a634e8176071813610f9c7e01d9c5d029c3fe7899cee75d9cbe70184227434063002800e00e847a03f8dde018853a04c82760299c7d018c00a000847a018803a002800e37780fe00f8d3a14c827626c9c7e71896d503fc00200e897e003800a03f81073778a4103fc03a11e827a14c40a75b896ee5c189e25c6409b0fc8ae900ec03e003800a0008dde375809a029817603f8a4200e8012179801d03fcdd63778d7236c80fe00798c20d040ff377802a174858e11589d1029c00a0038dde00a8dd63b7803e00080a603f8f420078e76163845e76e40ff1fa85e60a7872a0a640a7002800e3758dde0008d7211e858e11785d20d08db25a480a5026c00a003809a7c140af28d88e202c406314d8532339993900fd042003403b16385d6004401f35c845632c8341003c00e807803e018801e000803a20d80fe09d80ad03fc03a018801e0028826026c5d2632403b0268002002803e35c801e003806203f852a163845e00e855e3198ee20ea867204440ff007806260840eb3d69501026c002002803e35c8ce637881fa018800e00780ae01f812a09e857a17a809a2b78eae190a2ad026c00e000800a35c801e0188ce636e8d3a222a39e00f8de207e85ea01a8c9a1b580ca7b08b6a3af8aba8ab403f018800e007800a026803e20d882617987ba174858e80784560008e3a35c8ce614a804249780bf31a9f563869ffe10c403f003a01e000801e01880ae00f897e2d0403f000800a35c8ce6007800e018809a02b8d3a20985e601a8dba38e803d02bc58a14c409b018800e00780020028d7209a809a17580ae163845632c80ea02f808614a8eba3c1805a33d8ec68f2813d03acd7205989c68bf8de229189763398b3622940af026800236e96fa000858a0188532007409b09a806200380020028d7202680420048db636e98da2d0a1f22908dda0a990ed026c062003801e000800a35c8e3a8078ce634e8dba1628a4a14c806a00fc8b22cfa2f600f80977b08685018c61e007405b0a980c900ec2a631b400f003805a025a1e1003e1e2016801e02680ea20d882602180ae1fc84be002800217480fe003821a04c82860188dba222857e00e86160b8908a251905a73b9c060de9d85003c0fe878805a007809a20987ba20d8002125801236e800d03fc3ce03ac0ae016853600740af026805a878801e000800a3398d3e209883604d8132093409b016801e002800214f8d723398de234f853216280428408495016e1e218a801f007805a02b80970268009007c05a02b8096002800203aa01e000858a32c845635c8ce637881fa08389c609a801e021813a80982a67d540eb1808d72033805233980be1758de216381fa05c405b025805a80740b300a8a367d588bd016c05a02b8096000800a35c8c9a3399f1a3788b367db8a1e5fa806a2da8b8e3c480ca38b802663697f609d88361d2405b025a01e02c80ae02580020028d725fe8ce67c68de22289de60168376000800a35c809602b80b25fe8ce63789f1a2289de6326805a54793d2010857a17a87721ee87a2090405b3268b4201a89ce2da8b822e380ca3c48026030805902cc096807826a02b800a00080b216280420f4801102cc0020028d723398de27c69de609a860202b80522d080b203a40af025a01e000800a35c8ce67c68de284c86221808002189862209a85821df80b21d34097000800a5e79cb202b809687840af72c979e16084e100edbf674c9d2a31e8659004c012041803902ac2660919c5d026c5e620940970da86cd018dbb26e880626f4406b211884a0c040130259b8d002c012002a0aa1738012000800a119845e024403b6fd822674b4013000800a15d806a0048536004806a033801272c8002002845e35f92f200e40976ec82326f3407708c9be101ac06a0008576002406b01a862a01a800a00085a6119801235f845e00e87f213881ed01ac00a00085a6119801235f845e878803b38e8039018c7f66e3403b00e8eb9004c00200285760008dba01d809a018801220d800a06384be000857a1fca39202a821a0a1806a02540ab018a3920008c9a0028d7e0268076004818e119882620d857a1fc845e2d0809602a8d2a7d59ec27ff824d02ac49615f810602a4013) (ReplayFast.packedGroup 6 0x176801a034845a6b1966e3108c5a01c9fa2180402f002800617185e2163802e12d9952000801a003a1e21808cb206f8d462cd9ff900bc002001800a171858e32c845a176800e6b18c5a7e880d259b801a00381be180401f2e98315003c006002845a00085e217684ae003852220981523d28eba0a98e1a76e400f001800a17885da0068152002800617685e23d2801a00385c6000801e150858e34e803a09a874600b97467839b620f19d2d00bc006002800238e800e12b85da116802e3179db900bc4ae11680ca7b09f5602f8b727f39ffe6b6401f00f8009006c00a0878005003c00a00185c600681fa00a85da11680020039fa232c98e9003c00a001800e087a1e1006c25a144858d003c00a00185da1788f4a087a01e07c81fa12985da171875a34e858e098825e5d180165b596de5549c621e69d65001c00a00185b2116800e1468466031832a006801e878400f00680060038002187877616084f5006c622001c01e0018042004c00a000a1e20138cb236a807600b40071fc8042007800e001800a000904207b849600c80c6004858a01fa06a01a98420308b3a006a25e641401b0689a05004c00a000800e01087f2007904207b8006125803208a801a00480c600086b202185f661080c21eb88fe0b98dba00d9905010c00a12b801e1168002010a1e201e846681c8e7676e407b878845a35c80762a48c4676e4043002804214484ae12f800e11680021fc882617785c2163846676e8de61c28b76028860a74e9d327299d1a74a9cfe332844631f8ea620e8d6a45b40430078006002845a000808a8788176071804225f8a423778079022c01e003800600090421258042162854101adaaa68284f264b40372e0837d00cc0421628071007c00e807401b1ac858d003c00e0008c9a0028cf23e4801a16c801d006c002003800a00d803233c8f923268d7201d82a600640370028002003a25e00d803333c80323e4403759b803633c8f923268d462cd845a35c808a5fe9f56769400f003800a1168002026846601a8092878406b119800a148851e0008c9a33c80061168d3a221826a01a8041026c00e002852214780023268cf2001845a35c80760a9a1e209a809603281c62f3a1f1003c00a147882617785c21ef87ba002851e145858e1198836148800233c8006116800e12581c625f837e36a8666190406b071803b25f8a49003c46600280023268cf2001845a36a80bd001c0020038586000803a003858a001804f2fb800a4108ede8d3804e155995286aa07214086d22af80720319905013cede410800a0008d7217780767c18f42896850239f84b201c4007003800200e858a002806a119809a00180a60139cb1029c002026a01d001c60201c800609d8212720409b36a8db6006816101ac00236a8db6003803a162800a33f85de378806a807a1e272c882e09d807101accfe116979e01a9f19014d6de02d9501003c626003401b1168cf23518b36025400f000800a003809a006803a878800e0028002807803338e801f119845a33c8d462cd8daa025401b0008dba0008daa209800a170858e00e87ae03687a21ef883610787f2003821a0068cf2005a01e72c81be0a189d60079bf67469d2e74e89aa1bc971d007c6124209e4e01485060b5401b0008cb200e800a036800e119845a12e8c6a006803203180d6297870a0be829a0b986661a586421b289da28d80ae23881be72c400f00385b2002400f002803a00080a6172858e32c8cfe35c845a1778076007a1e201a9f1a0a9800d01aca1e5fa8b3601a8b6a07040a708a800900ec62e00e40a342290827919e4e02884727609c027ab9d09028dcca1cf9c9d014c712744403b000800a00e8052026c45a01ec466024407733f845a3778651014c05200e405707696d1014c00a33f800235c845a37785de36d834100fc516807403b00284ae12a845a000803a014846606c80568788db600f405700e805200284ae119800206e800a1168daa76e870a18d841e1998205014c03a00285de209a1e20a9800236d800a12b84aa11681b200fe03676e86720ea403b00284ae116800211e858e35f85ca1708466209a1e27b08db680d9fce3c49f562dc840600385227ff84360a4400f7b08eb9002c03a00f8002015858a00286d21408586033400b000800a003803e00e805616e805201d858a83587864088179014c05200f803a0008056162800e16e80ce1e1405300385ba7c1800a1798002002803e00e8056026806a015800236e800a3398c9a00e858a062803e0038d723638dde01e819e014407b4bb94b603280b62f28079026df1a162818a363897e09e84a228780528e794b602d807b56e95c656f945a5704057003803a00f800a0008056160807a1dd8dde02885ba16f8dba290817613382a901ec00200f803a015858201e805616e800d015c00e00f800200280560268dba02981760418011026c00e0028002029805600f809a0048395026c00a0038996041805700e803e02686d2)) (q (ReplayFast.packedGroup 6 0x1a8e023898f063c08a7a0ef81320af83c203e814e0a59cb1053c6f21b08eaa12284da26d858a6eb40fb38082e63438e863aa86f272c847a1b98df6298855901acdba36d8a8e2b28fe203e9cb201a86f21b086ba12286462d3836e1a540fb0b9847a63c8f7263b83720d9a0563e1406b3438afa72c8d4e2a286f201a88b663b8eaa1ae86be162857638187266e98e62741404b5a69652860902a45f90263488a4e2be803620f88968a798d22ec80020b78e023898a7a0af804a0539cb211e80fa1708591053e18240a90b245f831a1bc8eaa1b086ba1af84da193872e5cf9d2229a83dd012ce020b98d0e3a18eaa1bc9cb211e8df6164804a298856215686e5051d1623c3a15e005413f125977e4eb413b01b805d001cb1645f9f5a42c8eaa5ef835e0018d0e89394b500ad61236d8e321cea01e2f0a2c604a8c5a00a847a6598d4504dcb862dea2b680d413380da34104bc47a04adf8663b40673808e4a019408f0c38359002c00a826408311e82b60238082201412303b8019046ce6e2cd8efd044cdaa76e9f5686440c70319575043c3065ef8a0a0f8410b585954254e9451041dfb212480e903fdb1e659946e053947903ac2be6bd8195036d4264ed94d2540949e855830661b40d3080948502bc2be02b86b901dc31201d406f034806e0658af2293808a2fd8bd603687aa03183921e8879e888801672c831a03a8f5261386f24e793a603f89a2041857e2809e8e89d88de77c918a46482be0b482c608081d207391664478f6e46f8f9a5bd8cc63338ce204684ba8d59ce1041c11e03640ff086808a3e58a2a5c840eb02280d203687aa031879e005831a1e8806e0658af22fd97421e6a176318971e2808a0615f96f284c8825036c0d201b81962bc808a2ea80da02195467eba3660e4877285d967e586a08a0c690263188d2228080c259d8ede2f3a38261887c23c48da63899f9e372a071036cbf60e780d201b81962bc808a410951e03180161e3a08a0c690263188d222778a0215f8bce36ea3060b78b8e380846e26340c70319581034c40203440d77ff8eba8969f55034c0d201b819638c873a8098e6e39980d60afa0ae06d935a88d40d74d28e328098e6639b873a1a5867a012a235034c06e086808a2fd84320b640cf0e48af20c1a03e15382ce409902a4049f5a0fd40cb4649f5a46390124629e3a0e482ce0c1a0ea8da8181031cf5255f406f031806e2fd80ca1ea8495032c46a01b40c7100806d030c462115868d02ce36e781870d01bd04201b93ee021819602c9fba51540b302295465aa82ce898801640181b659d406f0e7819602c80c20b3806e506863e1c68e020b78dba5c4a30a860951e00540c32fd800203082027ee8495030c0c27ee9256497a081030c1961b580c101bc7963b5839e2bc8a4e2ea8bd60b3a1560c1854e409902a8c2901234891127d68182045815a0d4806e23181a63ec9e520828c8e21840c34a1a01e58481b68968d8e36a946e7d59ff62cd94668db866221489fa46383c263840b302292da4b795824ee8f527ee957e50ba01e58481b60b3a25a36a95667d586627fd8b3655640970bb80b1022c08a03080b64ce408b02280c22fd80b62d8933e02582de3918251025c0c202d933e36d8251022c0c202280b60188b3e8079612809a25a36a8e6e4cf8095030c7ba022840a20a40bf1ee8825022c09a02280be2fd80b6030807205d8ede2649e665afa28603940c3026808a83580bf2fd8baa878807209a81b658480ca363a0960668a02463901244b895e2568b5621381828e788cd022c0c602280be0268ede41a9e6603980160308e0246586f601840c302d809a02f808a03189923b79e6603982ce030933a0b7864236d9f4600a8251031c08a0268bf6878408b83580be02681b65848db603188ce800a18a02240c702d80ca38c86422fd82ce0318b367d19ffa589830e03397867d7884e1bb847618040cf2fd89e68a840cb2fd8289031ca66030cbf605f40bf026807101dc2c601d40b311f86a102bc6461a540ab484833501dc3a601d406b0c7806900fc9e200f40071bd8005029cbba18c40a31ba9e59023c4821a8808e163409b1eea365022ce321c28bca2c88ba263b84567f140875aa8f525a9407f005a15e5b6407b02d80e901dc64a0ab40730a3946101ace561bc848e1b04067082819500fc8522eb803d016d4261cd94d1013c7d68d24043405915a082403f226920100ec69244a892900dcbe20c68e5678ba18100cdeee3cba12d00bc89a03c89f2387401b2bf82ce0d44013518800f1bd8015002d55e03c93bd001ce568184003002800616b8002002800600385e217185da087801216381520968326116916a01f898a006832e019a021006c25a0c98c9e6b140130038002021800a001821e034801280781467fe8759000c00a00185e2176801a054800a00c84b6003800200b858a0068006178995218080723268d462cd8e721168ebe3c18daa0164033000800e00b858a0028006) (ReplayFast.packedGroup 6 0xe78e0201083c9006c01a7f59461006cb2e536805a2ec8a4e0148bde2bf82ce02796b66c796be00896c627a891e0238d3a0928016397830e0289f5a4568fde00699a604540a3066901644c9fb2257839e363966a2f0a169023d4da0b38bb21e1808e4059fb20e79dce59a408f2bf9f5a456808e1d58a79027c2ce2cb8bb222d809e5b197965af81da06683e627f80e22d59132255409f03c82ce2bf8a4e27c889a027801639c8ebe380820a45791227c4a005027cbde397830e7ba8de9016c00a026809e01696be36e871d016c0a22ee9fa601c806282489de2c68a56536800a2f980a65ad89823929e660af959a016884e02aa1160058ffa0d540ab0cf99e5029c93a02888b63928449028e3863909599004c00602480120e5805202880a655483b202640a72938bde02894da55484163028c168b796c65ad81da22687d20189fd601c81160cc91521b88015028c0b63d5949e1f48061004c0520e5801201ac00a01a4013028809a0188bc23d59e0a5369462542830659a9f52380a00a004870660a8785028c3da2eea09278281022c68a2e392880e0b7409b53c80b65b440930018781020cdb6020401f0078135021c01e04c4083007811101ec01e0354077007809101bc01e199406b007a2c5019c01e645405f007a2a9016c01e80d404b0079f9d00ec0064ab8e3200a94fa01e94d900ac01e0b78e3a2f08b2e7f140232f09965007c0064ac80b64cf400f3b58e5e0c683a26728a6d002d33a02d92ad001c00618f805a7ee88260028e3200e808263c400b0169e865479042001863e209877254384127ee8022007800e38c81b6584803a1b5864236d8daa065804a0e7805e002957a54a95125588bde3b5830e1bb802a3fe9f91002c39e2f8800a8b88ed6409802a58c953a578405f0e7904250a927e522944a51aa1fa7d58ed64099ff61ad83de2ae947636f95d1016c01e003973a001863e209877254384127ee8022007800e410951e03180d28a796520c1a2e22c5805a1bd902a039886642c8e4a02b405b1c68e9e246404b04295a9008c01e00394f9007c722001400f001863e2fd801e0089fba54388261048772012806e392803a07d873a0b7899e08080c636ea03e2c2854e0c19622409902a27782be0bd82ea4049f5a56d835206280de0038299012d51e001950e1048bf6012949e00e81965848daa36d8e32190873a06d87f2000876e43690de18f88261dc9fba008801e509949a3d892b2534801601694e67d583a23b58e5e4099ff64cc86b62ae89de29b94ed012cbf6183403b392873a00dcbca584a39e2c88db62109fc5008c01e2fd800618f8e8a2c180227eb812600e806e3d480860319fba2099e6652493a24ea8e4a0e787722e383060b7a03e36e9e3a15f962246287ca07782f60ba972207996f5008cb063a2801e2fd8036410803a01b808a39280860808016031870a0b786f61e38dba07f802100ed042017401f007977201b401f001863e89980361ea8bf657c9426584811e38c866e4ab92b200594e636aa236113811a52d801e53740377ee800500acd2240481827568115003c1fa2ab400b522965654e9601001c62202f8006002a2b289c8029002c00638c873a188883610c8a8e8a592b201b9385001c00e001841a0b640070038bc25df80067a1862254788261dc800a3929af6799959a0b7812a0af8ece2138dba11e858a029996650594fe267948e0ce803655a9532546956e2ed819a1bb97de00e40373f2970d002c6222098772547800e2f0977e0019e86065800a36e804a53f899e00d8e0201986c500dc99e36e812a11e948e00d833a55a953254686ee124404b18888261dc951e0038bc25df80067a193b64ef93b24f9804a54e8e0204b93d5002c1965df82de380804a00286c653f899e019c2c2523400b6c794fe2ec948e0b3833a7be8009012d3b64ef871a4ec40370b3a2e20c1902a3f29f5a04895e9003c09a001904257c82da10c8a8e01b9739001c0067a1800e5df8bc2188951e02e949e50b8036545847a04a8e4a01981460654037003977e001862202e942e4ee951e2f09e861c180ee01281962c6a0923929e6e0b7812a8e18dba02880aa00d404b003977e001862202e942e4ee8706527951e7a182ce89e8ffa4048d2201982de36e801655195660c3839e04140376d69b55003c006410809a031400700d8bc25df90427a1862254788261dc800e11e812a3808e4a06580061c6813e515944e524831a8608ed640980fe51983de348a3461c38dbe51e814251b400753493b6533942600587360c186f60019029003c622209877254780365df806a52d94422c5800e012406b410803618888261dc806a5478bc25df83da7a180da0e4810e51394920c686f203f9466353814a03d406b4ed813e4f48b161c1804b24680ea2194037410849600083da7a182e657c82da10c8a8e065813a2938afa2ec969a188951e20998d28a796520c6a18200d902640a8896348917e42c8076030804a36d8daa))) (q (q (ReplayFast.packedGroup 5 0x2289336005a182013966900bc006000802e00e809200f94da03980565ad96be8db866202c89fa46383c2380912e65782dd00fc1f6003403b001802e00e96b200396ba0019b525b3a1aa36f9612363803e37796c100ec00600b96be5ad800e6d496d2536866280a82ce004402f00380b600b8092008803a16794e500ec0066d494e202d94e602694de88e8852462918e78e912e584a02a36380122548b5680fa0d65274037264800d00cd34202d92b500bc7fe000402b2da8a81008c7f20248f5e018401f0248a024fe401b0179fed004c012524828e4109461004cf22003c00600a805200396da3d48021003ce3200a802e536805200282de00693fa004801e5b48a4e2bc800e005934a7fe94622cd82ce5ad866236e96bd003cbaa5548e32190831a1e6840e318800e59a9efe2f396be27e98525fb96b5003c9de225839276b90262f78ed600383de26996c5007ce3200d401b38c82de00a94da00b95520e48052002801a1e080320059dae1e69e3a46281aa5ad8b3600e96d20079e6500ece320b78af20339e8e51896be369807900ce18a4d29ffa5b494622bb8b3603281aa5ad402f00a94da022802100ac02e01440230018092004801b006805200883da08682ca277802a5af8a125b18032445915200e8dba0b7403b08683da0b28a125b19b1e5ad89de00e86fa026403b38094da2268a4e2ec9efa2bd840e5188a7a0058b320af8e3281280620379fd22368d361e1402b086801a0f682ca2778bc2014802253683920028bb600a8e0200e8b32010809a293805a3638f162e18ece3b98eea09582b25b18a1a5ad870e454806e78ea1fa87d80160bf8525016c19a277838e3bc99f65b140430f694da0e48e022a3803b086807210b82c200e402b08683da0b294da0e49f1e0b78eea363966a0e396c628696b600a807210b8f6600ee0de026402b086802a01882ca27796b60b78d8e536819a24e8a8e02688823bc81da0f98e9e0af9bbe16286a100ac00a00a402f3d5806202d8039006c05200680233d5806a018401f3b88f02020401b5369552016801a7f58072007818a06696be6c7a30636e96b61f684fa5b1884e00b401f5368bc27f5807202382ce0188bb2002821a0f290167d6915a010807e08280220cf8e023a68e9e6f19f1e0d3a25a00780f22ca96b5023c39e59a8eea3c48e0208291623c3836201f404353682ce0189f5a456a27a082878638098f1008d4da01c82ce2ec8a668de9da20478dba59a82de) (ReplayFast.packedGroup 3 0x96da0038002004802e2cd8019004c0063b784620098046115803280a8e327998699000c006000933a3918e260038ede0198f3e39e804a01d80861588029000c09200194da3a2800e3b78f122f280e619082de00b800202296be554839200589de614801e87697ea072803a00482ce8c2a0e900ec8a22ce849e0fe890a02593c9005c00602295520e48e8a4ce8ede3c48bca0398afa2e78b660b78d8e2fe918a463919278e913a4049f5a00583c25e8807636d8daa3a78dbe0128e0e7c080121dc8b3a87d8a9a0bfa18681696c5005c00602295520e4818251680125b18b3a)) (q (ReplayFast.packedGroup 1 0x200380067c88bc2019807661840070018009000c036003802e0008b3680b40030088006) (ReplayFast.packedGroup 0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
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
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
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
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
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
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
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
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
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
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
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
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  intro h16 h56 h64 h78 h86 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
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
  have good : Claims4 f s29426 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 11 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z775,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z775,Z775⟩,⟨Z1630,(zp false [5,54] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨Z2479,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩⟩,⟨⟨Z163,(zb 33 3 (by decide)),Z163,Z163⟩,⟨Z1006,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨Z1882,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z341,(zb 59 2 (by decide)),Z341,Z341⟩,⟨Z1218,(zp true [19,47,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2064,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2064,Z2064⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1432,(zp true [37,41,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z829 u78 78),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z190,(zb 38 2 (by decide)),Z190,Z190⟩,⟨(R Z1041 u92 92),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1955,(zp false [17,51] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2676 u120 120),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z372,(zp true [7,37] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1244,(zp true [26,38,59] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R Z2099 u120 120),(zp false [24,30] [40] 1 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z565,(zp true [31,59] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1490,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,⟨bk45.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 (R u86 Z926 86) 90),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,⟨Z1778,(zp false [9,24] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 44 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u86 Z1134 86),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1986,(zp false [18,33] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨bk113.2.2.2.1.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z396,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z396,Z396⟩,⟨(R u90 Z1342 90),(zp true [28,38,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z2201,Z2201⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1578,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z990,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1849,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1849,Z1849⟩,⟨Z2574,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u86 Z289 86),(zb 53 0 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1185 87),(zp true [19,31,41] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2021,Z2021⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z460,(zp true [14,26] [32] 0 1 (by decide)),Z460,Z460⟩,⟨Z1385,(zp true [31,38,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z688,(zp true [7,19,26] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1608,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1608,Z1608⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 13 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z811,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z811,Z811⟩,⟨(R u64 Z1638 64),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2485 u128 128),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z173,(zb 34 4 (by decide)),Z173,Z173⟩,⟨Z1018,(zp true [14,19,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1887,(zp false [17,20] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨Z2648,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),(zb 60 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(zp true [26,28,31] [] 0 0 (by decide)),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2077,(zp false [23,33] [40] 1 0 (by decide)),Z2077,Z2077⟩,(R (R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1439 u26 26),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) 126) u128 128)⟩⟩,⟨⟨⟨Z35,(zb 18 0 (by decide)),Z35,Z35⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,28,47] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1742,(zp false [6,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1964,(zp false [17,54] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2680 u120 120),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1275 u26 26),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [24,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z587 u16 16),(zp true [37,41] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1515 u94 94),(zp false [3,6] [46] 0 1 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 23 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z957 u23 23),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1782,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z256,(zb 47 2 (by decide)),Z256,Z256⟩,⟨(R (R u86 Z1143 86) u94 94),(zp true [19,26,47] [] 0 0 (by decide)),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z1991,(zp false [18,51] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z400,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z400,Z400⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [28,41,59] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2205,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2205,Z2205⟩,(R u64 (zu 59 0 [58,63,27] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1585,(zp false [3,30] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 29 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z994,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z994,Z994⟩,⟨Z1858,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1858,Z1858⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z305,(zb 53 4 (by decide)),Z305,Z305⟩,⟨(R u87 Z1189 87),(zp true [19,31,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,(zp false [20,33] [46] 0 1 (by decide)),Z2046,Z2046⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z477,(zp true [14,41] [32] 0 1 (by decide)),Z477,Z477⟩,⟨(R Z1408 u92 92),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1612 87),(zp false [5,20] [46] 0 1 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2382,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2382,Z2382⟩,(zb 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z821,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨(R (R Z1672 u92 92) u94 94),(zp false [6,18] [46] 0 1 (by decide)),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z179,(zb 35 3 (by decide)),Z179,Z179⟩,⟨Z1025,(zp true [14,26,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk45.1.2.1.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R Z2654 u56 56),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z356,(m.conC 6 (by decide)),Z356,Z356⟩,⟨(R u87 (R u86 Z1229 86) 87),(zp true [26,28,62] [] 0 0 (by decide)),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2084,(zp false [23,53] [46] 0 1 (by decide)),Z2084,Z2084⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,55] [32] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1470,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1470,Z1470⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1754,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 (R u86 Z1072 86) 87),(zp true [14,37,47] [] 0 0 (by decide)),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1969,(zp false [18,24] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨bk49.2.2.1.2.2.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z383,(zp true [7,59] [16] 1 0 (by decide)),Z383,Z383⟩,⟨(R u90 Z1281 90),(zp true [26,59,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 58 0 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z591 u16 16),(zp true [37,59] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1522,(zp false [3,17] [46] 0 1 (by decide)),Z1522,Z1522⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u62 62) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 24 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z962 u23 23),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z269,(zb 48 1 (by decide)),Z269,Z269⟩,⟨(R u87 Z1176 87),(zp true [19,28,31] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(zp false [18,57] [40] 1 0 (by decide)),Z1996,Z1996⟩,(R (R (R (zl 53 0 [55,49,61,37,21] (by decide)) u22 22) u56 56) u62 62)⟩,⟨⟨Z405,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z405,Z405⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [28,47,62] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1600 87),(zp false [3,39] [46] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 31 0 (by decide)),Z146,Z146⟩,⟨Z998,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1869,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1869,Z1869⟩,⟨bk49.2.1.1.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u87 Z329 87),(m.conC 9 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),(zp true [19,37,47] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(zp false [20,53] [40] 1 0 (by decide)),Z2050,Z2050⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R Z485 u26 26),(zp true [14,59] [16] 1 0 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1418,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z825 u78 78),(zp true [11,19,28] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [6,24] [40] 1 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z186,(zb 37 2 (by decide)),Z186,Z186⟩,⟨(R Z1036 u92 92),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2669,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z363,(zp true [7,11] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u87 Z1235 87),(zp true [26,37,47] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2093,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2093,Z2093⟩,(R u126 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 126)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1474,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1474,Z1474⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 62 0 [60,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z906 u22 22),(zp true [11,37,59] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1770,(zp false [9,20] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 42 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1127 86),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1976,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1976,Z1976⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z388,(zp true [11,26] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R u90 Z1290 90),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2176,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2176,Z2176⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z604,(zp true [41,47] [32] 0 1 (by decide)),Z604,Z604⟩,⟨Z1572,(zp false [3,20] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z979 87),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u86 Z276 86),(zb 51 1 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u87 Z1181 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2015,(zp false [20,24] [40] 1 0 (by decide)),Z2015,Z2015⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1364,(zp true [31,35,47] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,11,59] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1604,(zp false [3,54] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 11 (by decide)),Z159,Z159⟩,⟨Z1002,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z1877,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1877,Z1877⟩,⟨bk113.2.1.2.1.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 57 3 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1197 87),(zp true [19,38,59] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2056,(zp false [20,57] [40] 1 0 (by decide)),Z2056,Z2056⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1422,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1422,Z1422⟩,⟨bk43.2.1.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z756,(zp true [7,28,59] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1625,(zp false [5,30] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 11 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z776,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z776,Z776⟩,⟨(R u64 Z1632 64),(zp false [5,57] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2482 u128 128),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z164,(zb 33 4 (by decide)),Z164,Z164⟩,⟨Z1007,(zp true [14,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1883,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1883,Z1883⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z343 87),(m.conC 8 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2067,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2067,Z2067⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1433,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1433,Z1433⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 17 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z191,(zb 38 3 (by decide)),Z191,Z191⟩,⟨Z1042,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1956,(zp false [17,51] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),(zp true [7,41] [16] 1 0 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,(zp true [26,41,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2100 u120 120),(zp false [24,30] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u126 (R u90 (zu 57 1 [61,49,25] (by decide)) 90) 126)⟩,⟨⟨Z573,(zp true [31,59] [32] 0 1 (by decide)),Z573,Z573⟩,⟨Z1503,(zp false [20] [40,46] 0 1 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u90 (R u86 Z927 86) 90),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨Z1779,(zp false [9,24] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z244,(m.conC 4 (by decide)),Z244,Z244⟩,⟨(R u86 Z1137 86),(zp true [14,59,62] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1987,(zp false [18,33] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z397,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R u90 Z1343 90),(zp true [28,38,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2202,Z2202⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1579,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z991,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1850,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1850,Z1850⟩,⟨Z2575,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),(zb 53 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1186 87),(zp true [19,31,47] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(zp false [20,30] [40] 1 0 (by decide)),Z2032,Z2032⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z466,(zp true [14,31] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1397,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z692 u16 16),(zp true [7,19,28] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u87 Z1609 87),(zp false [5,17] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 13 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z812,Z812⟩,⟨(R u64 Z1640 64),(zp false [6,17] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2486 u128 128),(zp false [6,39,54] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z174,(zb 35 0 (by decide)),Z174,Z174⟩,⟨Z1019,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1888,(zp false [17,20] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R Z2650 u56 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z348,(m.conC 1 (by decide)),Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2079,(zp false [23,33] [46] 0 1 (by decide)),Z2079,Z2079⟩,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1466,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) 126) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1746,(zp false [6,54] [40] 1 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1067 u22 22),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1965,(zp false [18,20] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2681,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1276 u26 26),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [24,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z588 u16 16),(zp true [37,41] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1516 u94 94),(zp false [3,9] [40] 1 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 23 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z958 u23 23),(zp true [11,59,62] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1784,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z258,(m.conC 10 (by decide)),Z258,Z258⟩,⟨(R (R u86 Z1145 86) u94 94),(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z1993,(zp false [18,53] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2757 u22 22) u56 56),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z401,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),Z401,Z401⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [28,41,62] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2206,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2206,Z2206⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [55,59] [32] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1588,(zp false [3,30] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z995,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1859,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk49.2.1.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z309,(zb 53 5 (by decide)),Z309,Z309⟩,⟨(R u87 Z1190 87),(zp true [19,35,37] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(zp false [20,39] [40] 1 0 (by decide)),Z2047,Z2047⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨(R Z480 u26 26),(zp true [14,47] [32] 0 1 (by decide)),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1409 u92 92),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [30,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z697 u16 16),(zp true [7,19,59] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1613 87),(zp false [5,23] [46] 0 1 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z822,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z822,Z822⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp false [6,20] [40] 1 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk49.1.1.1.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z183,(zb 35 5 (by decide)),Z183,Z183⟩,⟨Z1027,(zp true [14,26,31] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk109.1.1.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2662,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z357,(zb 62 4 (by decide)),Z357,Z357⟩,⟨(R u87 (R u86 Z1230 86) 87),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨Z2086,(zp false [23,54] [40] 1 0 (by decide)),Z2086,Z2086⟩,(R u126 (R u90 (zu 57 1 [56,61,25] (by decide)) 90) 126)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1471,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z883,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1755,(zp false [9,17] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 42 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u86 Z1122 86),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1970,(zp false [18,24] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z384,(zp true [7,59] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u90 Z1283 90),(zp true [28,31,38] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2155,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2155,Z2155⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z592,(zp true [37,62] [32] 0 1 (by decide)),Z592,Z592⟩,⟨(R (R Z1540 u22 22) u26 26),(zp false [3,18] [40] 1 0 (by decide)),(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 24 3 (by decide)),Z88,Z88⟩,⟨(R u87 Z967 87),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [9,39] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z270 u22 22),(zb 48 2 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1177 87),(zp true [19,28,38] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,(zp false [18,57] [46] 0 1 (by decide)),Z2002,Z2002⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1360,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1601,(zp false [3,51] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 31 1 (by decide)),Z148,Z148⟩,⟨Z999,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z1873,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z330,(zb 57 0 (by decide)),Z330,Z330⟩,⟨(R u87 Z1194 87),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2051,(zp false [20,53] [46] 0 1 (by decide)),Z2051,Z2051⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u90 Z488 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1419,Z1419⟩,⟨bk107.2.1.1.2.1.2,(zp false [33,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨(R Z748 u16 16),(zp true [7,26,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 14 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z826 u78 78),(zp true [11,19,31] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z187,(zb 37 3 (by decide)),Z187,Z187⟩,⟨(R Z1037 u92 92),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1939,(zp false [17,30] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨Z2670,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z365,(zp true [7,14] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u86 Z1238 86),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2096 u120 120),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1475,(zp true [41,59,62] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R (R Z908 u22 22) u26 26),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1772,(zp false [9,20] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u86 Z1128 86),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1981,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z390,(zp true [11,37] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1292,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1292,Z1292⟩,⟨Z2177,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2177,Z2177⟩,bk107.2.2.2.1.1⟩,⟨⟨Z609,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z609,Z609⟩,⟨Z1573,(zp false [3,23] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 27 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z980 87),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1837,(zp false [9,53] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z277,(zb 51 2 (by decide)),Z277,Z277⟩,⟨(R u87 Z1182 87),(zp true [19,31,35] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2017,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2017,Z2017⟩,(R u126 (R u86 (zu 53 1 [49,61,21] (by decide)) 86) 126)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1365,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1605,(zp false [3,54] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk45.2.1.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 33 0 (by decide)),Z160,Z160⟩,⟨Z1003,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1879,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1879,Z1879⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z335,(zb 57 4 (by decide)),Z335,Z335⟩,⟨(R u87 Z1198 87),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2058,(zp false [20,57] [46] 0 1 (by decide)),Z2058,Z2058⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u90 Z505 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1423,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨Z772,(zp true [7,31,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1626,(zp false [5,33] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨Z2435,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z809,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨(R u64 Z1634 64),(zp false [6,9] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2483,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2483,Z2483⟩⟩,⟨⟨Z165,(zb 33 5 (by decide)),Z165,Z165⟩,⟨Z1008,(zp true [14,19,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1884,(zp false [17,18] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2626,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z344,(zb 59 4 (by decide)),Z344,Z344⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R Z2075 u56 56),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26) u62 62)⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [26,59] [16] 1 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1434 u26 26),(zp true [37,47,62] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,26,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z192,(zb 38 5 (by decide)),Z192,Z192⟩,⟨(R (R Z1063 u22 22) u23 23),(zp true [14,28,59] [] 0 0 (by decide)),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1959,(zp false [17,53] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2678,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z375 u16 16),(zp true [7,41] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1266,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1266,Z1266⟩,⟨(R Z2101 u120 120),(zp false [24,39] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 126)⟩,⟨⟨Z579,(zp true [31,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R Z1513 u94 94),(zp false [3,5] [46] 0 1 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z936,(zp true [11,47,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1780,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z247,(zb 47 0 (by decide)),Z247,Z247⟩,⟨(R u86 Z1140 86),(zp true [19,26,28] [] 0 0 (by decide)),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1988,(zp false [18,39] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2731,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z398,(zp true [11,62] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R u90 Z1353 90),(zp true [28,41,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2203,Z2203⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z617 u92 92),(zp true [47,62] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1582,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z992,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z992,Z992⟩,⟨Z1853,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 53 2 (by decide)),Z300,Z300⟩,⟨(R u87 Z1187 87),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,(zp false [20,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z470,(zp true [14,37] [32] 0 1 (by decide)),Z470,Z470⟩,⟨Z1401,(zp true [31,38,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z693 u16 16),(zp true [7,19,31] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(zp false [5,18] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 13 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z813,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z813,Z813⟩,⟨(R u64 Z1643 64),(zp false [6,17] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z176,(zb 35 1 (by decide)),Z176,Z176⟩,⟨Z1021,(zp true [14,19,59] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1890,(zp false [17,23] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z353,(m.conC 7 (by decide)),Z353,Z353⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2080,(zp false [23,39] [40] 1 0 (by decide)),Z2080,Z2080⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,55] [16] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,28,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1748,(zp false [6,54] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 41 2 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1966,(zp false [18,20] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z380,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),Z380,Z380⟩,⟨(R Z1278 u26 26),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.2.2.2⟩,⟨⟨Z589,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z589,Z589⟩,⟨(R Z1517 u94 94),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z959 u23 23),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z262,(zb 47 5 (by decide)),Z262,Z262⟩,⟨(R (R u86 Z1147 86) u94 94),(zp true [19,26,59] [] 0 0 (by decide)),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z1994,(zp false [18,53] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨Z402,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z402,Z402⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1591,(zp false [3,39] [40] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 2 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z996,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1862,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R Z321 u23 23),(m.conC 3 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),(zp true [19,35,38] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,(zp false [20,51] [40] 1 0 (by decide)),Z2048,Z2048⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1410 u92 92),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 60 0 [61,62,56,52,28] (by decide)) u62 62)⟩,⟨⟨Z724,(zp true [7,26,28] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1614,(zp false [5,24] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z823,(zp true [11,14,47] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp false [6,20] [46] 0 1 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z184,(zb 37 0 (by decide)),Z184,Z184⟩,⟨Z1031,(zp true [14,26,47] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk109.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2663,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z359,(zb 62 5 (by decide)),Z359,Z359⟩,⟨(R u87 Z1232 87),(zp true [26,31,62] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2088,(zp false [23,54] [46] 0 1 (by decide)),Z2088,Z2088⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1472,(zp true [41,47,62] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R Z904 u22 22) u26 26),(zp true [11,37,47] [] 0 0 (by decide)),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1756,(zp false [9,18] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 42 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u86 Z1124 86),(zp true [14,37,59] [] 0 0 (by decide)),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1972,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1972,Z1972⟩,⟨bk49.2.2.1.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z385,(zp true [7,62] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u90 Z1284 90),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2174,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2174,Z2174⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z596,(zp true [38,41] [16] 1 0 (by decide)),Z596,Z596⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),(zp false [3,18] [46] 0 1 (by decide)),(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z968 87),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 48 4 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1179 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,(zp false [20,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,(R u126 (R u86 (zu 53 1 [52,61,21] (by decide)) 86) 126)⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1361,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1361,Z1361⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1602,(zp false [3,51] [46] 0 1 (by decide)),Z1602,Z1602⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 31 2 (by decide)),Z152,Z152⟩,⟨Z1000,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1875,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1875,Z1875⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 57 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1195 87),(zp true [19,37,59] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,(zp false [20,54] [40] 1 0 (by decide)),Z2053,Z2053⟩,bk49.2.2.2.1.2.2⟩,⟨⟨(R u90 Z495 90),(zp true [14,62] [32] 0 1 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1420,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2241 107),(zp false [39,54] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨(R Z749 u16 16),(zp true [7,28,47] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z827 u78 78),(zp true [11,19,41] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩⟩,⟨⟨Z188,(zb 38 0 (by decide)),Z188,Z188⟩,⟨Z1038,(zp true [14,28,31] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1943,(zp false [17,33] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2674,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z366,(zp true [7,31] [16] 1 0 (by decide)),Z366,Z366⟩,⟨(R u86 Z1239 86),(zp true [26,37,59] [] 0 0 (by decide)),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2097,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2097,Z2097⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1477,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 (R u86 Z920 86) 90),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,⟨Z1774,(zp false [9,23] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 44 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1131 86),(zp true [14,47,62] [] 0 0 (by decide)),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1982,(zp false [18,30] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z392,(zp true [11,41] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1306,(zp true [28,37,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2178,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2178,Z2178⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1575,(zp false [3,24] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 27 2 (by decide)),Z113,Z113⟩,⟨Z986,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1840,(zp false [9,54] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u86 Z285 86),(zb 51 4 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 Z1183 87),(zp true [19,31,37] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2018,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,(R u126 (R u86 (zu 53 1 [61,37,21] (by decide)) 86) 126)⟩,⟨⟨Z455,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨Z1383,(zp true [31,37,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u87 Z1606 87),(zp false [5,6] [46] 0 1 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 33 1 (by decide)),Z161,Z161⟩,⟨Z1004,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨Z1880,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1880,Z1880⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 58 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1199 87),(zp true [19,41,62] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(zp false [23,24] [40] 1 0 (by decide)),Z2060,Z2060⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1430,Z1430⟩,⟨bk43.2.1.2.2.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z773,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z773,Z773⟩,⟨Z1627,(zp false [5,39] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 13 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z810,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z810,Z810⟩,⟨Z1636,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1636,Z1636⟩,⟨(R Z2484 u128 128),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z172,(zb 34 1 (by decide)),Z172,Z172⟩,⟨Z1009,(zp true [14,19,31] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1885,(zp false [17,18] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2628,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),(m.conC 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(zp true [19,59,62] [] 0 0 (by decide)),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2076,(zp false [23,30] [46] 0 1 (by decide)),Z2076,Z2076⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1435 u26 26),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1731,(zp false [6,51] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 39 1 (by decide)),Z193,Z193⟩,⟨(R (R Z1064 u22 22) u23 23),(zp true [14,28,62] [] 0 0 (by decide)),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1962,(zp false [17,54] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2679 u120 120),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [7,47] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1267,(zp true [26,41,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1514 u94 94),(zp false [3,6] [40] 1 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z944,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z944,Z944⟩,⟨Z1781,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1781,Z1781⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z249,(zb 47 1 (by decide)),Z249,Z249⟩,⟨(R (R u86 Z1142 86) u94 94),(zp true [19,26,41] [] 0 0 (by decide)),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z1990,(zp false [18,51] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2734,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z399,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z399,Z399⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2204,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2204,Z2204⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z618,(R (R (zp true [55,59] [16] 0 0 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨Z1584,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 29 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z993,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1856,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨bk49.2.1.2.1.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z302,(zb 53 3 (by decide)),Z302,Z302⟩,⟨(R u87 Z1188 87),(zp true [19,31,59] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(zp false [20,33] [40] 1 0 (by decide)),Z2044,Z2044⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z472,(zp true [14,41] [16] 1 0 (by decide)),Z472,Z472⟩,⟨(R Z1407 u92 92),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.2.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z694 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1611,(zp false [5,20] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 13 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z820,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R Z1646 u16 16),(zp false [6,18] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 35 2 (by decide)),Z178,Z178⟩,⟨Z1022,(zp true [14,19,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨bk45.1.1.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2653 u56 56),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z354,(zb 62 0 (by decide)),Z354,Z354⟩,⟨(R u87 (R u86 Z1228 86) 87),(zp true [26,28,59] [] 0 0 (by decide)),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨Z2082,(zp false [23,51] [46] 0 1 (by decide)),Z2082,Z2082⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1468,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R u126 (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) 126) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,28,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1749,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 41 3 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨(R u87 (R u86 Z1071 86) 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1967,(zp false [18,23] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z381,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z381,Z381⟩,⟨(R Z1279 u26 26),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z590 u16 16),(zp true [37,59] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z960,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z960,Z960⟩,⟨Z1807,(zp false [9,30] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z268 u22 22),(zb 48 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1175 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,(zp false [18,54] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R (R Z2759 u22 22) u62 62),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z403,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z403,Z403⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [28,47,59] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1599,(zp false [3,39] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨Z2329,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 5 (by decide)),Z141,Z141⟩,⟨Z997,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z1863,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 54 5 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(zp true [19,35,47] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,(zp false [20,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R Z484 u26 26),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1411 u92 92),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨(R Z746 u16 16),(zp true [7,26,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z824 u78 78),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [6,23] [46] 0 1 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z185,(zb 37 1 (by decide)),Z185,Z185⟩,⟨Z1034,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1034,Z1034⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2664,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z360,(zb 63 5 (by decide)),Z360,Z360⟩,⟨(R u87 Z1233 87),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2090,(zp false [23,57] [46] 0 1 (by decide)),Z2090,Z2090⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1473,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1473,Z1473⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z905 u22 22) u26 26),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1768,(zp false [9,18] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨Z2522,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u86 Z1125 86),(zp true [14,38,59] [] 0 0 (by decide)),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1975,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1975,Z1975⟩,⟨bk49.2.1.2.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z386,(zp true [11,14] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u90 Z1287 90),(zp true [28,31,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),Z2175,Z2175⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z602,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z602,Z602⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),(zp false [3,20] [40] 1 0 (by decide)),(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u87 Z969 87),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z273 u22 22),(zb 48 5 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1180 87),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2008,(zp false [20,23] [46] 0 1 (by decide)),Z2008,Z2008⟩,(R u86 (zu 53 1 [52,37,21] (by decide)) 86)⟩,⟨⟨Z429,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z429,Z429⟩,⟨Z1362,(zp true [28,59,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u87 Z1603 87),(zp false [3,53] [46] 0 1 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 31 4 (by decide)),Z158,Z158⟩,⟨Z1001,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1001,Z1001⟩,⟨Z1876,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1876,Z1876⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z333,(zb 57 2 (by decide)),Z333,Z333⟩,⟨(R u87 Z1196 87),(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2054,(zp false [20,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1421,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1421,Z1421⟩,⟨Z2242,(zp false [51,53] [46] 0 1 (by decide)),Z2242,Z2242⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z750,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1621,(zp false [5,30] [40] 1 0 (by decide)),Z1621,Z1621⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z828,(zp true [11,19,47] [] 0 0 (by decide)),Z828,Z828⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u49 Z2505 49),(zp false [9,39,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,(zb 38 1 (by decide)),Z189,Z189⟩,⟨(R Z1040 u92 92),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1950,(zp false [17,39] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨(R Z2675 u120 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z369,(zp true [7,35] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u86 Z1241 86),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R Z2098 u120 120),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1489,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1489,Z1489⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 20 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u90 Z923 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1775,(zp false [9,23] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 44 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1133 86),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1985,(zp false [18,30] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.1.1.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z394,(zp true [11,47] [32] 0 1 (by decide)),Z394,Z394⟩,⟨(R u90 Z1341 90),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2195,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2195,Z2195⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z614 u92 92),(zp true [41,62] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1576,(zp false [3,24] [46] 0 1 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 27 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z989,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1844,(zp false [9,57] [40] 1 0 (by decide)),Z1844,Z1844⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z286,(zb 51 5 (by decide)),Z286,Z286⟩,⟨(R u87 Z1184 87),(zp true [19,31,38] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2020,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2020,Z2020⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z459,(zp true [14,26] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1384,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1384,Z1384⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z665 u78 78),(zp true [7,14,59] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1607 87),(zp false [5,9] [46] 0 1 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 33 2 (by decide)),Z162,Z162⟩,⟨Z1005,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1005,Z1005⟩,⟨Z1881,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1881,Z1881⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z340 87),(m.conC 2 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1201,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1201,Z1201⟩,⟨Z2062,(zp false [23,24] [46] 0 1 (by decide)),Z2062,Z2062⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z512,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨Z1431,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1431,Z1431⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z774,(zp true [7,31,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨(R u64 Z1629 64),(zp false [5,51] [46] 0 1 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2476,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2476,Z2476⟩,(zb 11 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
