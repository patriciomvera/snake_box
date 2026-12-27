import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s40756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 140753059340392) (lf 57349)) (node (lf 8191210140077751713934) (lf 139649520787582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013001) (lf 7822239229252087496734) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1004380791356112904) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 3244331) (lf 1153035862943596552) (lf 92918464454791)) (node (lf 57728185999399) (lf 138552693514324) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 7600959370658021179432) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 1004396184921784334) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3342691) (lf 140748629737510) (lf 113809185431691)) (node (lf 819754100241744018) (lf 9371765723749927010320) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974937) (lf 138552693588052) (lf 974937) (lf 974937)) (node (lf 62129722695761) (lf 17181696160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136316053) (lf 107215269855256) (lf 1153049058962374692) (lf 117110136316053)) (node (lf 12953567392) (lf 1080962876816883736) (lf 12953567392) (lf 12953567392)) (node (lf 794717) (lf 954873085050912840) (lf 794717) (lf 794717)) (node (lf 17114783975) (lf 114354779979824) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3547567) (lf 666607514862911496) (lf 1597579)) (node (lf 1008911880453030032) (lf 105565331415094) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13758980235) (lf 9371846796239801221150) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 950373879711924232) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 140748226920460) (lf 7379382255801213173892)) (node (lf 92919873962120) (lf 774702708455309328) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858317001) (lf 1135030262674751528) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307900154029) (lf 950350790772703252) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3457393) (lf 129753110380592) (lf 9346855575561)) (node (lf 31339772796967) (lf 8855355968876922372112) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 113262584037454) (lf 1728663) (lf 1728663)) (node (lf 141303419347153) (lf 140752454975524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 819744752982736926) (lf 114354578456624) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 1144019868669952024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 138552693751892) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 1004410480989077554) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 3358995) (lf 140748226887688) (lf 10000343173)) (node (lf 125905692598437) (lf 112163273834572) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323595) (lf 1144052854421438494) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 122606285062156) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3391821) (lf 936836692953399310) (lf 11476787339)) (node (lf 95119165653132) (lf 6715371526736136437776) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353737) (lf 918834391085056054) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 1062965520469164052) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697059469) (lf 3408255) (lf 130852622024760) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 774706007527112728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 138553498959968) (lf 14564368585) (lf 14564368585)) (node (lf 2007157) (lf 1071979318001647654) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 138551552622622) (lf 140751447654456) (lf 10330573028832560971784)) (node (lf 4899528711) (lf 774711505487986718) (lf 4899528711) (lf 4899528711)) (node (lf 141302345375905) (lf 9371900862525073948744) (lf 141302345375905) (lf 141302345375905)) (node (lf 2089087) (lf 17181597752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 1044909887320358920) (lf 11208302727)) (node (lf 100616656707719) (lf 1080973874818842696) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465414) (lf 138550546071592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388457) (lf 1004417075508805644) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 140748226986004) (lf 7527046280383705464964)) (node (lf 130853293572238) (lf 1008900884195442704) (lf 130853293572238) (lf 130853293572238)) (node (lf 1744981) (lf 927851485944463432) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 14966587448) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 1071984265401319528) (lf 10134659219)) (node (lf 4228309023) (lf 819749700382408728) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1135019268497834038) (lf 1810635) (lf 1810635)) (node (lf 16443416757) (lf 1044957720505810986) (lf 16443416757) (lf 16443416757))) (node (node (lf 172045) (lf 12886310979) (lf 172045) (lf 172045)) (node (lf 99135164195684672269221896) (lf 927836091842150430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 9371900865823608832078) (lf 1876163) (lf 1876163)) (node (lf 9445881518900173848766) (lf 1098994320709419076) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419248833) (lf 1099008066416705644) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 12886376611) (lf 106113677910161) (lf 106113677910161)) (node (lf 7969930299079227113608) (lf 9371765731446508404766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 122606285029384) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3244337) (lf 720654015100207116) (lf 110512261111943)) (node (lf 57727649128485) (lf 1080987068958376032) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412305) (lf 8265060171711282511912) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224444023324234301610) (lf 950367283044712462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 3342697) (lf 855777398426681386) (lf 10671497359)) (node (lf 99517816152213) (lf 954868683783176208) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 1144037462198173792) (lf 679959) (lf 679959)) (node (lf 13577312605488510992464) (lf 116009482977316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087250813074) (lf 954852741401444376) (lf 1044926379994841126) (lf 954862087250813074)) (node (lf 140750441922720) (lf 7822239225953552613400) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305045) (lf 1144024269400817736) (lf 15101305045) (lf 15101305045)) (node (lf 17249001705) (lf 127558314950704) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3293449) (lf 1153002877594271752) (lf 1089541)) (node (lf 417827) (lf 927848737836482614) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1135019266887221278) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 1062965519663857672) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 936825693676175372) (lf 7379454317793767399556)) (node (lf 127554691580040) (lf 1134990678644949008) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573321) (lf 100067639132214) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091597) (lf 116008409235476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 3195253) (lf 97867272749106) (lf 44531361898505)) (node (lf 65424767508519) (lf 8855364976076177129488) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023623) (lf 16913006772) (lf 2023623) (lf 2023623)) (node (lf 1153054011731837136) (lf 950357389050527782) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10671546503) (lf 900809546275553310) (lf 140750642249776) (lf 10671546503)) (node (lf 125908377215173) (lf 8265060162915189489688) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 1144037463540351072) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 1062965522482430002) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 7674584199774221926408) (lf 11074117765)) (node (lf 125906229502117) (lf 123158188548192) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 900814494748966952) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227529) (lf 1004396184787566604) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140957189) (lf 3440975) (lf 1153011674090078222) (lf 1140957189)) (node (lf 12819194023) (lf 7822176171160722800656) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906966728) (lf 1080963977670688822) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856897103) (lf 140751649538068) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520417976457) (lf 3539327) (lf 1044939577892864062) (lf 88520417976457)) (node (lf 1405154423445192728) (lf 7822131139562495524888) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1843417) (lf 918839889314283574) (lf 1843417) (lf 1843417)) (node (lf 204517015322708) (lf 122606955397162) (lf 204517015322708) (lf 204517015322708))) (node (node (lf 88520954912905) (lf 878301994170105896) (lf 8560226103384309628990) (lf 88520954912905)) (node (lf 15503843527) (lf 7527028273677414498334) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 1144052857240010824) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14093884496544365527102) (lf 1004417078864248894) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 936823494652919816) (lf 13356032135)) (node (lf 15503515783) (lf 954875282128011340) (lf 15503515783) (lf 15503515783)) (node (lf 131405666967751) (lf 8855256902879259574312) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175145161) (lf 1062972117002059788) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3539291) (lf 90170691289124) (lf 1171471)) (node (lf 167129056083984) (lf 819754097892048912) (lf 167129056083984) (lf 167129056083984)) (node (lf 102762974726248130400632900) (lf 138551888281672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452495) (lf 122608701145156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 954870333050617872) (lf 747687701318516772) (lf 12013723795)) (node (lf 12953575607) (lf 927836091439497240) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 8265096208204882935862) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 1071979318270083114) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1288081174635470870) (lf 112163273670732) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 114912455614661) (lf 138550009118750) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 8855446078252865290324) (lf 1892547) (lf 1892547)) (node (lf 141304359002305) (lf 1062965524495695952) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 720652915320127496) (lf 1335429)) (node (lf 123705863905425) (lf 113262785364046) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443753096) (lf 954868684722700318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 1004396184519131144) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3227955) (lf 1153002877862707212) (lf 92919001325701)) (node (lf 31339370061833) (lf 138553499082848) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388905489) (lf 8265069178910537269288) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429734148749317144652) (lf 1044957718626762766) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124955787) (lf 3260781) (lf 1071950180540858410) (lf 113810124955787)) (node (lf 99517749035156) (lf 1144019868133081104) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038938879508502) (lf 105565331554358) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 1004407181514620964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910035) (lf 138551552573464) (lf 1153049059096592422) (lf 1677910035)) (node (lf 1614019) (lf 9371765728147973521432) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 138552156880972) (lf 16980353237) (lf 16980353237)) (node (lf 1153056760913527000) (lf 134154579509296) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 87970057420808) (lf 4630585349)) (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 8265096195010743402526) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 1099000913752653832) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033271307) (lf 3342661) (lf 9002947933666353479692) (lf 5033271307)) (node (lf 1342130965958639626) (lf 6715326490739862650896) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573265) (lf 113261778665550) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104127590573) (lf 122605479067668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398541) (lf 3252619) (lf 1044932980823097394) (lf 44533509398541)) (node (lf 105015642841255) (lf 9371900831738748370960) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 138551888347208) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 1004407181648838694) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 954852741804097566) (lf 140751447654448) (lf 1253401)) (node (lf 125907840311429) (lf 8855392002071987912728) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 7600977402648716738632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224653533) (lf 122608700391480) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 747672308692598792) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 16913006755) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 1080958479844114472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807456308923179341512744) (lf 1004400582834143244) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787531) (lf 3391829) (lf 855761998687174670) (lf 112709673787531)) (node (lf 16040583339) (lf 9371702673355143708688) (lf 16040583339) (lf 16040583339)) (node (lf 8855446076609906933904) (lf 112163072344140) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13503584177088541573198) (lf 122606687879206) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 720655664502898824) (lf 756683906732064784) (lf 1044942876427747396) (lf 720655664502898824)) (node (lf 516147) (lf 9371657641756916432920) (lf 516147) (lf 516147)) (node (lf 1777817) (lf 1080969475899916342) (lf 1777817) (lf 1777817)) (node (lf 139104664576213) (lf 122606955462698) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969714099905612644488) (lf 138551552704552) (lf 8781695128555888640080) (lf 7969714099905612644488)) (node (lf 44535120453701) (lf 8855193846986918133790) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 1135023668020805708) (lf 876647) (lf 876647)) (node (lf 141304358985967) (lf 1071972722542493758) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 7674701293364533772296) (lf 22541666230281)) (node (lf 26940786663461) (lf 1144026468625399884) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297806) (lf 918839888374759464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855486620552901755048) (lf 1099000914021089292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3440993) (lf 1044925284241702948) (lf 43432789811215)) (node (lf 1369155862660448272) (lf 1008905282241953808) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 134704470204565) (lf 1080976072298594380) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017742) (lf 127557510103144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425491) (lf 1144021517400522768) (lf 1153014974101405732) (lf 5704425491)) (node (lf 17114341567) (lf 138550009069592) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 8855446061760190873654) (lf 1728667) (lf 1728667)) (node (lf 8523800631) (lf 140752455024682) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357615247) (lf 123156846370912) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455614601) (lf 954862087652933662) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 9372026969911710318676) (lf 1925283) (lf 1925283)) (node (lf 141304358904033) (lf 140751447679056) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1152998479547695112) (lf 1335431)) (node (lf 1008894837821472912) (lf 123158390014048) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 1144019869072605214) (lf 5302214667) (lf 5302214667)) (node (lf 16443613413) (lf 122604673761288) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3227961) (lf 87970325921804) (lf 110511187435657)) (node (lf 92919941079177) (lf 139654889193507) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 8265096200508301541416) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 140752454795278) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706439) (lf 3211631) (lf 104464342564912) (lf 13892706439)) (node (lf 1098977826827436180) (lf 8265042144118633463824) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 138550680387638) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 1044957720103157796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175955) (lf 94568940027934) (lf 140748897255466) (lf 3691175955)) (node (lf 46734412161093) (lf 954868684320047128) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 138552291098702) (lf 794719) (lf 794719)) (node (lf 140753999036632) (lf 116010422566962) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 936836692550746120) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 138551552819254) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827885064449117683724) (lf 1135030262003662878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 1004380791624548364) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3457353) (lf 87970460073998) (lf 10403029131)) (node (lf 95119232770189) (lf 8855148803294062952464) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 16912908460) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368016167084) (lf 1004410478975811604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 107762877497400) (lf 10035389090457605750792)) (node (lf 135802505322663) (lf 1135039057157292048) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 138552291000398) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 1044951123167608870) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 1080971123556745246) (lf 1071986461069115440) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 9371954879332323426328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 8855365006862502707272) (lf 123709890896033) (lf 123709890896033)) (node (lf 1153060609606975708) (lf 130856044576824) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 7674611221371986198536) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 918844288233209928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 105565197238312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 1004407179904008204) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552868493) (lf 3359063) (lf 87970862792724) (lf 112711552868493)) (node (lf 16040386703) (lf 900814493138354192) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 131954281644144) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 14966587440) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936836693155233928) (lf 107214464483344) (lf 1071971071261786192) (lf 936836693155233928)) (node (lf 1007667) (lf 8264898033328603856920) (lf 1007667) (lf 1007667)) (node (lf 1007691) (lf 1135017069474545718) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 1004410480452206634) (lf 16980549845) (lf 16980549845))) (node (node (lf 972865490711117960) (lf 100067102187574) (lf 1153052360450097232) (lf 972865490711117960)) (node (lf 44535120437257) (lf 819749700785061918) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 1135039061183823948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 950373883738456132) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79790579942186610048679940) (lf 3260711) (lf 8560226073697495678984) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 1144027568137027662) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523156041) (lf 1080969474960392232) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960491) (lf 122606285078542) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593089371192508422) (lf 3539297) (lf 936839992696242214) (lf 9961593089371192508422)) (node (lf 100617462112403) (lf 864791193677381648) (lf 100617462112403) (lf 100617462112403)) (node (lf 9002984002601856041108) (lf 138552290934862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946225) (lf 130856850292846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 107213927677976) (lf 140748494602276) (lf 117108257235091)) (node (lf 140200551833759) (lf 900818891721736216) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 9372026953419035902006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023655) (lf 14965735472) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 16912842787) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107668906181) (lf 864791194616905758) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 1144052859924365424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 1071984268823871592) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 1071986467847127148) (lf 90117)) (node (lf 88521357598865) (lf 139649520484419) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035209) (lf 8264961087021922041886) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 950340894362599432) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3326251) (lf 1153049057083326472) (lf 110510650499207)) (node (lf 57727112241161) (lf 138552693776468) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 7822320299542938452008) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846282987) (lf 122605076348942) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3178857) (lf 93469226172458) (lf 87420906365063)) (node (lf 1089971177462849698) (lf 900825488254631952) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 729111) (lf 1144030865128407124) (lf 729111) (lf 729111)) (node (lf 62129722695729) (lf 1004393987374891044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283269) (lf 900827138058944536) (lf 91263223595046) (lf 117110136283269)) (node (lf 17181450430) (lf 138550545940504) (lf 17181450430) (lf 17181450430)) (node (lf 6241820749) (lf 1008916280579457096) (lf 6241820749) (lf 6241820749)) (node (lf 17114783927) (lf 116012436029488) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7231790284410349322248) (lf 1335443)) (node (lf 303139) (lf 107215270101046) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 7822338308443889827870) (lf 15772278987) (lf 15772278987)) (node (lf 15369543845) (lf 936823495659749384) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7674593209172499939340) (lf 7379454313395251101828)) (node (lf 127554691580068) (lf 810731505474273296) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709085573325) (lf 9371954888128416448552) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091621) (lf 1004393986301149204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 3482023) (lf 130852622024752) (lf 26939175854093)) (node (lf 34638441930791) (lf 1135019265947697168) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 116561118920788) (lf 1827015) (lf 1827015)) (node (lf 141303419314385) (lf 950352991003951142) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282175639) (lf 878301993499017246) (lf 127550328602672) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 7822320290746845429784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 1144030866470584404) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 950373882530496562) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 3391763) (lf 6125057697579801018376) (lf 11074084997)) (node (lf 99517145063557) (lf 113262785462350) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082829) (lf 98967590600744) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1004392886252634124) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 1044923084010487822) (lf 7453250302387237781643)) (node (lf 129753983303844) (lf 864783497095872528) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085524113) (lf 927841590339813430) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 1062972117538930708) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 3441023) (lf 17181179960) (lf 88520417992841)) (node (lf 1107989974220062870) (lf 6715326495137909162008) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777877) (lf 138554572701808) (lf 1777877) (lf 1777877)) (node (lf 204517015437412) (lf 1099000915765919782) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 88520954929301) (lf 1144001175226966046) (lf 7674728344649111994430) (lf 88520954929301)) (node (lf 13893181639) (lf 810740302506950686) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005191888) (lf 8855446071655795523656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 69826975227967) (lf 17181696056) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 1071931485487235080) (lf 13355786375)) (node (lf 127005875314855) (lf 138551888470088) (lf 127005875314855) (lf 127005875314855)) (node (lf 100948774286038799349235726) (lf 864791195287994408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638241481) (lf 1044951121422778380) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891648401546) (lf 3440987) (lf 8781587009179482718228) (lf 918828891648401546)) (node (lf 130854635782286) (lf 1080958478233501712) (lf 130854635782286) (lf 130854635782286)) (node (lf 64327672045637) (lf 954873083708735560) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773485263) (lf 116011228725310) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 1071986464424575084) (lf 10403094675)) (node (lf 8523341879) (lf 105564660236312) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 7822347328837284118582) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1062965521945559082) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 156136825323532) (lf 13087801516) (lf 156136825323532) (lf 156136825323532)) (node (lf 99135754527523827993837576) (lf 954857689606422558) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876131) (lf 8855446074954330406990) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 1099000917779185732) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 9482770506746634698944) (lf 140753327775852) (lf 1106053)) (node (lf 123705863954577) (lf 13087801524) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560226109437932765320) (lf 900825489194156062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 1004392885984198664) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3309873) (lf 1152999579327774732) (lf 84122371432581)) (node (lf 31338833158153) (lf 138553498271779) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 1135019267558309928) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941613) (lf 1004410478573158414) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3178861) (lf 936842191719497770) (lf 113810124972175)) (node (lf 134702322573477) (lf 1008911879311720464) (lf 134702322573477) (lf 134702322573477)) (node (lf 974919) (lf 138554572636272) (lf 974919) (lf 974919)) (node (lf 13577312605488510795824) (lf 122606552743972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087049461892) (lf 954870333587488792) (lf 140748628885542) (lf 954862087049461892)) (node (lf 17181450400) (lf 8264961083723387158552) (lf 17181450400) (lf 17181450400)) (node (lf 15101305037) (lf 927853686309896268) (lf 15101305037) (lf 15101305037)) (node (lf 17248985321) (lf 129756532932656) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3178765) (lf 738678308946083848) (lf 872488965)) (node (lf 1351843) (lf 954870335600754742) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 9371864810638310735902) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 1062972116733624328) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3227973) (lf 140746884055052) (lf 1138699)) (node (lf 127554691563656) (lf 6198817656675055681552) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178595529) (lf 12886376620) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091565) (lf 122605479002132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398543) (lf 3228021) (lf 855781796473192498) (lf 44533509398543)) (node (lf 34638307680295) (lf 1135020365459341328) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 139650863104126) (lf 1630359) (lf 1630359)) (node (lf 1153054011731804368) (lf 116009617260582) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 1044949469739221040) (lf 12282224791)) (node (lf 117111478853765) (lf 1135019266484568088) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 138554572800112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144052860663513322) (lf 1071972721737187378) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 8560027915313891016712) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 123158390112352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323533) (lf 918828893258481704) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 116007872364556) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167521805) (lf 3457359) (lf 7010510423617259749390) (lf 5167521805)) (node (lf 11476983951) (lf 8264898028930557345808) (lf 11476983951) (lf 11476983951)) (node (lf 8265082710607389065360) (lf 138550680322102) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826572574799) (lf 140752454844436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 1098982773421408318) (lf 114908697043081)) (node (lf 171527639580712) (lf 8264852997332330070040) (lf 171527639580712) (lf 171527639580712)) (node (lf 15101272217) (lf 927847088569040950) (lf 15101272217) (lf 15101272217)) (node (lf 16980549875) (lf 950357389318963242) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307817394325) (lf 105564391890984) (lf 1153035866567475262) (lf 119307817394325)) (node (lf 13893165191) (lf 7600815249972386922526) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397715736690848) (lf 8265069198701746569292) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 14093884494345342271550) (lf 1044951124778221630) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 1044909887320424456) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 954875284275494988) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967695) (lf 1135007172930224168) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175145129) (lf 1071972719187050508) (lf 16175145129) (lf 16175145129))) (node (node (lf 17043571204107) (lf 3318163) (lf 801730904363253796) (lf 17043571204107)) (node (lf 167133284016168) (lf 105565197041680) (lf 167133284016168) (lf 167133284016168)) (node (lf 102762089264516544363790356) (lf 1144024268058640456) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 114359947386960) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 1008913528579162128) (lf 747687701855387684) (lf 12013756563)) (node (lf 106115691372703) (lf 954857689203769368) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 8855392018564662329398) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 1098994318964588586) (lf 2023543) (lf 2023543))) (node (node (lf 1288081174635470862) (lf 113262785298510) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 128106595147973) (lf 1144008873956327454) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 1135030265627541588) (lf 1892515) (lf 1892515)) (node (lf 17249067249) (lf 1062972121565462608) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 630578717843881992) (lf 1597573)) (node (lf 123708011454617) (lf 116560313475156) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 1008911880251244574) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 116007603929096) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3424567) (lf 747685508469276684) (lf 110511187370117)) (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192781) (lf 8855364989270316662824) (lf 62128917192781) (lf 62128917192781)) (node (lf 1639370194860933196) (lf 1062972117136277518) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13892706443) (lf 3309933) (lf 140748898172970) (lf 13892706443)) (node (lf 134152566751396) (lf 7527172381168909221904) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777875) (lf 954863188640956470) (lf 1777875) (lf 1777875)) (node (lf 141303419363565) (lf 1004410480049553444) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 1153051258119880742) (lf 2080579607)) (node (lf 1630403) (lf 900825488791502872) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 1144026468424073292) (lf 16980353229) (lf 16980353229)) (node (lf 140753999134952) (lf 134155384815664) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 801728703729385480) (lf 1409392645)) (node (lf 1351717) (lf 1080963973643788342) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 8855392005370522796062) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 140746615840776) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3375433) (lf 1153035863212032012) (lf 2885804043)) (node (lf 11611234443) (lf 864777999537651728) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595473) (lf 116560313548884) (lf 132505178595473) (lf 132505178595473)) (node (lf 130307497500845) (lf 950363984912433172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398537) (lf 3277175) (lf 1062947379332612146) (lf 44533509398537)) (node (lf 100617327796375) (lf 8855446040869469945872) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 954875283268862028) (lf 6510288981) (lf 6510288981)) (node (lf 7852679219) (lf 950367284655325222) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301641) (lf 954870333990141982) (lf 1062977062656868400) (lf 31337759301641)) (node (lf 8412670172896167502018) (lf 1135023664531144728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 8265060189303468556360) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 122609505796152) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7674593206973476683784) (lf 7231862348606289805445)) (node (lf 1368103) (lf 16913031360) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 138550009200680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145191) (lf 116007872430092) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835723) (lf 3424597) (lf 140747018272782) (lf 112711552835723)) (node (lf 16040419471) (lf 98967590404112) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609772716176) (lf 113262583971918) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503584176538450182222) (lf 116009886548010) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7674566190327676371080) (lf 94568939913232) (lf 140750643003460) (lf 7674566190327676371080)) (node (lf 516139) (lf 774711505085333528) (lf 516139) (lf 516139)) (node (lf 761931) (lf 138551351492662) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 950363986388828202) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972865490711134356) (lf 1144021519011135528) (lf 1153049061915164752) (lf 972865490711134356)) (node (lf 40136939708425) (lf 1134999475677626398) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 9371900864724097204300) (lf 942183) (lf 942183)) (node (lf 141304358953199) (lf 1071979319612260414) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 8560145008904202862600) (lf 40133852274697)) (node (lf 31338833174565) (lf 954876383787122766) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 927847087629516840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 140752454778892) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 3473761) (lf 140748495519780) (lf 43432789794827)) (node (lf 1466419) (lf 1080962876280012816) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 138552156717132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 127558315409512) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 878288798956634136) (lf 90163711967268) (lf 5704458261)) (node (lf 140200686117023) (lf 1144008873553674264) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 1135030263614275638) (lf 2056395) (lf 2056395)) (node (lf 13798732086116386390070) (lf 116010422517808) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 105014166282395) (lf 123158389948512) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595147913) (lf 1008905283181477918) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 1144052858045317204) (lf 1990851) (lf 1990851)) (node (lf 141304358904001) (lf 140752455336016) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 720654014831771656) (lf 1597575)) (node (lf 1008911880453079192) (lf 16913031348) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99740291179273090748661770) (lf 7527172388865490616350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676933) (lf 1004407179635572744) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3277113) (lf 936836692819181580) (lf 110512261177481)) (node (lf 128104447402149) (lf 139654889496702) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750363153) (lf 1135023665604886568) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 116009215361044) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892837519) (lf 3244399) (lf 107762877497392) (lf 13892837519)) (node (lf 134152566636692) (lf 8855337954478412857360) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777815) (lf 1144014372990861366) (lf 1777815) (lf 1777815)) (node (lf 141303419363537) (lf 1062972118612672548) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3691241495) (lf 107213927727134) (lf 140748897321002) (lf 3691241495)) (node (lf 55530505183301) (lf 1008911879848591384) (lf 55530505183301) (lf 55530505183301)) (node (lf 778319) (lf 1144027567935701070) (lf 778319) (lf 778319)) (node (lf 140753864818904) (lf 122607492333618) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 1044923083607834632) (lf 4630683653)) (node (lf 1315106069256880132) (lf 1144021519950659638) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827939109294114947084) (lf 9371954882630858309662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 950340894631034892) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3162443) (lf 801728704132038670) (lf 11476770955)) (node (lf 130303739125925) (lf 1134993977179881488) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 139650057732222) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 950373880517230612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 114359947362360) (lf 10035389090457605734408)) (node (lf 855784546461073558) (lf 9372026932528314974224) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 1008922876843917396) (lf 6510288921) (lf 6510288921)) (node (lf 16577880243) (lf 1044957720237375526) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 138549068587038) (lf 140753461166128) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 1135039057694162968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345474209) (lf 8265096218100487585864) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153060609606910172) (lf 130856849883192) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 74770549178376) (lf 2617368583)) (node (lf 12282306727) (lf 927851487487967304) (lf 12282306727) (lf 12282306727)) (node (lf 8707854109071898083468) (lf 900818892795478056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257833) (lf 950367282910494732) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835717) (lf 3424599) (lf 855771900063236116) (lf 112711552835717)) (node (lf 16040583311) (lf 918828891647868944) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 16913006764) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 116010423418930) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155217544) (lf 878301992559493136) (lf 1098992669026058320) (lf 936836693155217544)) (node (lf 1007659) (lf 1134999475274973208) (lf 1007659) (lf 1007659)) (node (lf 12765696389844770111562) (lf 7822338321638029361206) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16980549813) (lf 950373881993625642) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579283) (lf 107214598930486) (lf 8781713156148537688168) (lf 10671579283)) (node (lf 57729259970569) (lf 105564660285470) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1144052857508446284) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 1044951125180874820) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 8707800026287440527368) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 138551351377960) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 1004392886386851854) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067773902854) (lf 3162467) (lf 1044926383753330726) (lf 9961593097067773902854)) (node (lf 133602945179827) (lf 7822239221555506102288) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 1144027566593523790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913489) (lf 134154579869812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 98966986489880) (lf 1044925280483213348) (lf 117110136283283)) (node (lf 17114325151) (lf 918833290231250968) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1144052856032051254) (lf 1810525) (lf 1810525)) (node (lf 2023607) (lf 122608297689136) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140627843104918) (lf 16912842915) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502109321) (lf 7379517371482252951582) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 122606553030692) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1071984269629177960) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90119) (lf 17248952513) (lf 1071986468652433516) (lf 90119)) (node (lf 106113677910169) (lf 139651064365182) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668906121) (lf 8855256897381701435422) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 1004384089891045384) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3178801) (lf 1153051256106614792) (lf 92919001325703)) (node (lf 31339370061861) (lf 1144030864524427348) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523123217) (lf 8265042157312772997160) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 950357387439915022) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3211625) (lf 801734202898137130) (lf 9731956871)) (node (lf 1089970077883973778) (lf 918839886764146704) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680007) (lf 1080987067414872160) (lf 680007) (lf 680007)) (node (lf 62129722499121) (lf 950352990869733412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 810731505810817156) (lf 918841536568459288) (lf 1044926379994775590) (lf 810731505810817156)) (node (lf 140750441922720) (lf 1144013271600185368) (lf 140750441922720) (lf 140750441922720)) (node (lf 761941) (lf 1080973874617516104) (lf 761941) (lf 761941)) (node (lf 16577781943) (lf 122609505796144) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3178761) (lf 7674512142180183867400) (lf 1597587)) (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 8265060166213724373022) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041038983332) (lf 1004417075240370184) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 1153014972490792972) (lf 7379454317793297612932)) (node (lf 1044928033423917192) (lf 864774701002719248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 1135039058767904808) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 950352989795991572) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 3506545) (lf 134151156957232) (lf 44531361898509)) (node (lf 65425170178103) (lf 7822347307946563190800) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023647) (lf 123158188687456) (lf 2023647) (lf 2023647)) (node (lf 1153054011731837160) (lf 1004396186532397094) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546515) (lf 105564056305694) (lf 130849266139184) (lf 10671546515)) (node (lf 117111747322053) (lf 8265042148516679974936) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 1080987068757049440) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 1044951123972915250) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3424531) (lf 738665108900970504) (lf 13221568645)) (node (lf 125906229469349) (lf 116561118781524) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886871693) (lf 819749701456150568) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 1004393985764278284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3359055) (lf 1062937482520002574) (lf 1155085)) (node (lf 129753983303820) (lf 7527028265980833103888) (lf 129753983303820) (lf 129753983303820)) (node (lf 132505178546321) (lf 954863188104085558) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826572574827) (lf 1071972719723921428) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059465) (lf 3473791) (lf 882809991307231294) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 864778000074522648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 139654889635966) (lf 14564368537) (lf 14564368537)) (node (lf 1675403390463279188) (lf 140752454991910) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 8560172060188781084734) (lf 84122774184073)) (node (lf 15503794375) (lf 6715371534432717832222) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 1135030264822235208) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 1004410481794383934) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 140746615554056) (lf 11208351879)) (node (lf 12282290311) (lf 1144024269602144328) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465358) (lf 7822239234749645635624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241449) (lf 1044957718492545036) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891447050372) (lf 3473755) (lf 747687708834709540) (lf 918828891447050372)) (node (lf 130854635749518) (lf 138550009004048) (lf 130854635749518) (lf 130854635749518)) (node (lf 64327672045589) (lf 1008916279237279816) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114718443) (lf 122608298491966) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 140753327358060) (lf 12013707411)) (node (lf 8523341855) (lf 900814493675225112) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 8855364996966898057270) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 1062972119015325738) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 109962706837576) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 1008900885134966814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 1135030265224888398) (lf 1925351) (lf 1925351)) (node (lf 17249067261) (lf 140751649931332) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 140753327874156) (lf 1138821)) (node (lf 123708011454623) (lf 109964250480712) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262138234951729288) (lf 918839887703670814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 1004393985495842824) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3326257) (lf 6567707499954620760076) (lf 92918464454789)) (node (lf 57728185999397) (lf 138553498820704) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 9371864816135868874792) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144652) (lf 950373880114577422) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 3195245) (lf 1044928582776586282) (lf 13892722831)) (node (lf 134702322573461) (lf 1080969473349779472) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 1144046258291196016) (lf 581655) (lf 581655)) (node (lf 13577312605488242360368) (lf 1004400584444756004) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087250813060) (lf 1008913529116033048) (lf 1153029267886997542) (lf 954862087250813060)) (node (lf 565315) (lf 8855256894083166552088) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 954875284074168396) (lf 16980386013) (lf 16980386013)) (node (lf 17248985305) (lf 129757338239024) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 747685508200841224) (lf 1409359877)) (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 1135020366398865438) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1071979315988381704) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3260741) (lf 1153029266142167052) (lf 1006739467)) (node (lf 1400875) (lf 774706006990241808) (lf 1400875) (lf 1400875)) (node (lf 114912858284177) (lf 109963243782216) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057627309) (lf 950357387842568212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 3277173) (lf 882803394237464626) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 8265096187314162008080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 1008916279774150728) (lf 2023575) (lf 2023575)) (node (lf 1153054011597586640) (lf 122606687027238) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 1062963868517138480) (lf 12282159239)) (node (lf 125908377247941) (lf 7822347312344609701912) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1144046259633373296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 122608297689144) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 1153011673687425032) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 131954281570416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 954857690277511208) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 122604942131212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 78069084061710) (lf 9887797105876965343236)) (node (lf 16040419495) (lf 8855193839290336739344) (lf 16040419495) (lf 16040419495)) (node (lf 8855378520966094717072) (lf 1144014372453990454) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584177088541573222) (lf 122606553661476) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114909770817677) (lf 878288798419763216) (lf 140750240350270) (lf 114909770817677)) (node (lf 171527639580696) (lf 8855148807692109463576) (lf 171527639580696) (lf 171527639580696)) (node (lf 1777865) (lf 954868686333313078) (lf 1777865) (lf 1777865)) (node (lf 16443662549) (lf 1004400584847409194) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394313) (lf 107215269986344) (lf 1153035866970128452) (lf 119307817394313)) (node (lf 8486430125394151096454) (lf 7822176178857304195102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 8855365009061525962828) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1044957721847988286) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3260709) (lf 140746615619592) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1008918479804039244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 9371765736944066543656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789159081) (lf 1071979316256817164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43431850270731) (lf 3375457) (lf 90170691354660) (lf 43431850270731)) (node (lf 1369155862660448272) (lf 918833289694380048) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762974726248130400632852) (lf 954875282731991116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911055) (lf 116012436684880) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 8560036937906308562980) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 1008900884732313624) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 1135023666544410678) (lf 1728715) (lf 1728715)) (node (lf 8523800691) (lf 1099000916034355242) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777367054) (lf 116559776604244) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 110514274869385) (lf 819754098831573022) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 9371954912317672259668) (lf 1990891) (lf 1990891)) (node (lf 17249067233) (lf 1071979320820219984) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 630578718380752904) (lf 1138823)) (node (lf 123708011454609) (lf 116561320247380) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302231115) (lf 1080969474289303582) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 122604673695752) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3178809) (lf 87970325856268) (lf 110512261111941)) (node (lf 57727649128457) (lf 138554572824688) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395921) (lf 1135020367069954088) (lf 53331750395921) (lf 53331750395921)) (node (lf 1639371844329701452) (lf 1071979316391034894) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10671480967) (lf 3342701) (lf 97867272699952) (lf 10671480967)) (node (lf 134152566751380) (lf 7600959357463881646096) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827033) (lf 1008906384169500726) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 950373881590972452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910023) (lf 756691601501478942) (lf 1153052357631524902) (lf 1677910023)) (node (lf 1663171) (lf 918839887301017624) (lf 1663171) (lf 1663171)) (node (lf 1135030266232471756) (lf 1008919579114340430) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140753999134936) (lf 17181597744) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 87970057486344) (lf 2483134469)) (node (lf 1315073083908046852) (lf 1080971125167358006) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100344827939109294114947140) (lf 1135023664933797918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 140751649439752) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3408201) (lf 1153055654421626892) (lf 5033517067)) (node (lf 15772000427) (lf 7526983229984559317008) (lf 15772000427) (lf 15772000427)) (node (lf 123709085556937) (lf 123157383315552) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 1004407180440879124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 1071954578587369522) (lf 10035389073414974177288)) (node (lf 135801968418983) (lf 1135030261064138768) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1008918478797406284) (lf 5973385289) (lf 5973385289)) (node (lf 8255365235) (lf 1004410480183771174) (lf 8255365235) (lf 8255365235))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 1071984262045827120) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 9371900836136794882072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890961569) (lf 8855355999663247949896) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872513900345131228) (lf 127558314950712) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3440925) (lf 8560036922513145774088) (lf 1105927)) (node (lf 10846928731713944436742) (lf 139650862964862) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707800064226900869260) (lf 1144008874627416104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 122604942196748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743109) (lf 3473749) (lf 1153035863346249742) (lf 95117487743109)) (node (lf 12819161231) (lf 819749699845537808) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 116561118855252) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 122606956314666) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936828446616682632) (lf 107213927612432) (lf 1044949473497514064) (lf 936828446616682632)) (node (lf 1007679) (lf 864783497632743448) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1144019870683217974) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 1004407181917274154) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972861642219094152) (lf 12081004707) (lf 8781713142954398154832) (lf 972861642219094152)) (node (lf 57729259986953) (lf 9371702681051725103134) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 8855446073854818779212) (lf 942187) (lf 942187)) (node (lf 141304358953151) (lf 1099000917376532542) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 7674728314962298044424) (lf 40134926016521)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 954868685393788968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 950340894765252622) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 3490145) (lf 91270202916902) (lf 43432789794823)) (node (lf 3691405331) (lf 138550545874960) (lf 3691405331) (lf 3691405331)) (node (lf 8117540287063797563540) (lf 1144026467081896012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 129756533358700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 878294296514854936) (lf 936838887815643172) (lf 5704425477)) (node (lf 12819292319) (lf 819754098428919832) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 9371954895824997842998) (lf 1663131) (lf 1663131)) (node (lf 2023667) (lf 122607492284464) (lf 2023667) (lf 2023667))) (node (node (lf 105014166282391) (lf 131952939393136) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107132035269) (lf 138550545989662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 1135039062526001248) (lf 1990819) (lf 1990819)) (node (lf 141304358772929) (lf 1062977069569114216) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 7674485120582419595272) (lf 1204363)) (node (lf 1008911880453079184) (lf 139650057658494) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893214411) (lf 8855337962174994251806) (lf 13893214411) (lf 13893214411)) (node (lf 15906676901) (lf 950367282642059272) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3309881) (lf 1044923083876270092) (lf 110512261243017)) (node (lf 128104447402121) (lf 139654889193539) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843385361) (lf 9371900844932887904296) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639757) (lf 950349691261059092) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 114359947362352) (lf 7600770206283894702214)) (node (lf 1499191) (lf 7600977371862391160848) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 109964049154120) (lf 1728711) (lf 1728711)) (node (lf 141303419347177) (lf 1071979317867429924) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 98966986539038) (lf 1153035865225297962) (lf 10268893331)) (node (lf 97926681115943860034904130) (lf 1080969473886650392) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1040479) (lf 1008922877649223764) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 1004407182454145074) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 1062937482117349384) (lf 4630814725)) (node (lf 99517413531813) (lf 109964049014856) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 1135039058096816158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 1004384090159480844) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3342667) (lf 87970460139534) (lf 13624254603)) (node (lf 130303739125901) (lf 9371657637358869921808) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 105565331488822) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368015970476) (lf 1044951121959649300) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 3359103) (lf 127554087092280) (lf 79724190736521)) (node (lf 1107989974220161190) (lf 1144052853481914384) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 138552693653588) (lf 5973286937) (lf 5973286937)) (node (lf 16846315699) (lf 1062965521677123622) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 138549405138974) (lf 1153035865762168882) (lf 10330573028832560988180)) (node (lf 1630279) (lf 9372026936926361485336) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8855392028460266979400) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 134154579509304) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 855758700152225800) (lf 9597689991)) (node (lf 11342766215) (lf 954873085252239432) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 1008905283852566568) (lf 1695823) (lf 1695823)) (node (lf 128108608430249) (lf 1004410478438940684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774698310208405636) (lf 3490135) (lf 936836693356052500) (lf 774698310208405636)) (node (lf 104465014505614) (lf 927836090902626320) (lf 104465014505614) (lf 104465014505614)) (node (lf 1990867) (lf 139650863038590) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 122607493185586) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 105564056190992) (lf 140751448309840) (lf 1204243)) (node (lf 1414197357364789290) (lf 9371702677753190219800) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1827037) (lf 8265060179407863906358) (lf 1827037) (lf 1827037)) (node (lf 16443547861) (lf 1004417077522071594) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 12886310947) (lf 1153052362060709992) (lf 10671579275)) (node (lf 57729796874249) (lf 900814494077878302) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 8855392031758801862734) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 1062965523690389572) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 8781587002582412951560) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 1080980469741125716) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434573) (lf 1144019869743693864) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846266603) (lf 1004393985898496014) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 3260771) (lf 1062940782262845478) (lf 87420906365067)) (node (lf 133602810945683) (lf 8855256889685120040976) (lf 133602810945683) (lf 133602810945683)) (node (lf 729171) (lf 1008922876307046484) (lf 729171) (lf 729171)) (node (lf 62129856913457) (lf 134155385176180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190661) (lf 107214464548888) (lf 140748494667812) (lf 99516071190661)) (node (lf 1144019871287656606) (lf 954862087250280472) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321749) (lf 918844288031883336) (lf 6510321749) (lf 6510321749)) (node (lf 17114783987) (lf 116011630624816) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104910) (lf 16913031340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595131529) (lf 7527091324072197799966) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 950336496316022792) (lf 7315726437) (lf 7315726437)) (node (lf 141304224686305) (lf 1099005866588143720) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155655) (lf 17248821441) (lf 1099008065611399276) (lf 155655)) (node (lf 123705863954585) (lf 107214598996022) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769540) (lf 1135007172259135518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 116009215262728) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3211569) (lf 1153052355618258952) (lf 110511187370119)) (node (lf 26940786647049) (lf 1144030866671910996) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 7600977385056530694184) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 1004407180038225934) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431687) (lf 3228009) (lf 93469226237994) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 927847086018904080) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974931) (lf 138553498894432) (lf 974931) (lf 974931)) (node (lf 62129454063665) (lf 1004396186398179364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954846693886673028) (lf 927848735823216664) (lf 140748628820006) (lf 954846693886673028)) (node (lf 140750441922720) (lf 864791194214252568) (lf 140750441922720) (lf 140750441922720)) (node (lf 761933) (lf 138551888445512) (lf 761933) (lf 761933)) (node (lf 16577896681) (lf 127557509644336) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 8781316786604770230280) (lf 7158066364012550996100)) (node (lf 352291) (lf 918841538581725238) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 8855355976573503766558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892455) (lf 1044957718224109576) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 140746883989516) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 7822104113566684741648) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858316945) (lf 1144052855092527144) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057823917) (lf 1004396185324437524) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 3178869) (lf 17181179952) (lf 26939175854089)) (node (lf 31339772698647) (lf 8265069165716397735952) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826967) (lf 131954281709680) (lf 1826967) (lf 1826967)) (node (lf 1085498367919587536) (lf 122606686961702) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159251) (lf 107215269904414) (lf 17180327984) (lf 12282159251)) (node (lf 112713432342661) (lf 7822338305145354944536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 138553499058272) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 1044957721042681906) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 738665109437841416) (lf 10000375941)) (node (lf 99517413499013) (lf 116561320345684) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323589) (lf 105564660367400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 950352989259120652) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 3408207) (lf 140748226936846) (lf 1140957195)) (node (lf 129753983254668) (lf 7600815242275805528080) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353681) (lf 1008906383632629814) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929871) (lf 1098994317488193556) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114909770817679) (lf 3506559) (lf 936853186835775550) (lf 114909770817679)) (node (lf 31339772715033) (lf 7600770210677578252312) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 900825490804768822) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279188) (lf 116009885630506) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520954929289) (lf 107214464679976) (lf 1153029269497610302) (lf 88520954929289)) (node (lf 13490512007) (lf 864783498035396638) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191840) (lf 9372026963314640552008) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 14093884496544902398014) (lf 936853181668393022) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 7674647250169005228040) (lf 11208417415)) (node (lf 15503646887) (lf 927853686511222860) (lf 15503646887) (lf 15503646887)) (node (lf 100949364644900102929432590) (lf 8264961092519480180776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108474212521) (lf 1062965519932293132) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401540) (lf 3490139) (lf 765702107344224292) (lf 918828891648401540)) (node (lf 62125695639569) (lf 1144008873016803344) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 1080973873275338824) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943823) (lf 116011631378500) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 954852740864573456) (lf 140753461575790) (lf 10403111059)) (node (lf 69823216672799) (lf 918828892184739864) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 9371873831031705026614) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 1071972721200316458) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288081172555022350) (lf 109964250415176) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 99135754527527676485861384) (lf 1080958479173025822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 1144052857642664014) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 140752455237700) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 140753462091886) (lf 1204357)) (node (lf 106113677861009) (lf 112163273736268) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769480) (lf 927847086958428190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 950352988990685192) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3162419) (lf 7674512144379207122956) (lf 110510650499205)) (node (lf 57727112224777) (lf 138553498271811) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 7822347321140702724136) (lf 62127843418185) (lf 62127843418185)) (node (lf 1639371844329750628) (lf 1004417075643023374) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10671480971) (lf 3244397) (lf 1062942981286101034) (lf 10671480971)) (node (lf 134702322458773) (lf 138551351181328) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 139654889570430) (lf 974871) (lf 974871)) (node (lf 13577312604388730732592) (lf 122606552809508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1153035864956862502) (lf 1237015)) (node (lf 614467) (lf 1135007171856482328) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1008918479602712652) (lf 14832804045) (lf 14832804045)) (node (lf 17248887001) (lf 130856849883184) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 765699906710355976) (lf 2483101701)) (node (lf 1400995) (lf 1080963973643681827) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 9371873817837565493278) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1098994316682887176) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3293509) (lf 8560226075896518934540) (lf 2885787659)) (node (lf 7181000715) (lf 810734804009205776) (lf 7181000715) (lf 7181000715)) (node (lf 132506252353743) (lf 112162267037772) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127590605) (lf 116008409301012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 3342709) (lf 936846589766008882) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 1135023663994273808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 1080973873812209736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1990771) (lf 950363986120392742) (lf 1990771) (lf 1990771))) (node (node (lf 6715326495144419672198) (lf 927848736225869854) (lf 1071971067906097200) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 8265069170114444247064) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 139654889734270) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719085) (lf 116011630624824) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 747672308155727880) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 131954483134576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629901) (lf 1008900885806055464) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960349040680) (lf 950357387305697292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95117487743115) (lf 3375445) (lf 140747018207246) (lf 95117487743115)) (node (lf 12819193999) (lf 1134999474738102288) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906966672) (lf 109964049088584) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143666995278) (lf 116009618112550) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114909770817673) (lf 756683904920084496) (lf 936856485370658884) (lf 114909770817673)) (node (lf 171527639466008) (lf 1134993977716752408) (lf 171527639466008) (lf 171527639466008)) (node (lf 14564270233) (lf 1008911881861857334) (lf 14564270233) (lf 14564270233)) (node (lf 16443662517) (lf 116009885696042) (lf 16443662517) (lf 16443662517))) (node (node (lf 720660063086346376) (lf 1008913530189774888) (lf 8707908152260916215888) (lf 720660063086346376)) (node (lf 1646665) (lf 8264898036627138740254) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 8265096220299510841420) (lf 876645) (lf 876645)) (node (lf 141304358985975) (lf 1062972120357503038) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 7231979435594699227144) (lf 13745036271623)) (node (lf 1384489) (lf 138552156905548) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 900825489865244712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15638012073) (lf 1098994316951322636) (lf 15638012073) (lf 15638012073))) (node (node (lf 43431850270727) (lf 3408225) (lf 936838893184614436) (lf 43431850270727)) (node (lf 167133284016144) (lf 954862086713409552) (lf 167133284016144) (lf 167133284016144)) (node (lf 121510330671253) (lf 1008918478260535372) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718415) (lf 122609506451536) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 138551552507920) (lf 1153012775078117412) (lf 1220629)) (node (lf 12953575583) (lf 1080958478770372632) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 9371900852629469298742) (lf 2056403) (lf 2056403)) (node (lf 8523800679) (lf 140751649718314) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615255) (lf 116561320181844) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035271) (lf 105565197156382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 1135039061720694868) (lf 1925315) (lf 1925315)) (node (lf 17249067201) (lf 1098994321514725456) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7674476113383164837896) (lf 1204359)) (node (lf 864779649745617040) (lf 123157383241824) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7181295691) (lf 138551351296030) (lf 7181295691) (lf 7181295691)) (node (lf 15638241445) (lf 950357387037261832) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3211577) (lf 801728703997820940) (lf 92919001391241)) (node (lf 57728185999369) (lf 1144046259834699888) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418129) (lf 9371873823335123632168) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 1098994317085540366) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124955783) (lf 3162479) (lf 10737877040) (lf 113810124955783)) (node (lf 1098977826827436180) (lf 7822320286348798918672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 1080963978207559734) (lf 1777863) (lf 1777863)) (node (lf 141303419363561) (lf 1004417077119418404) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691192343) (lf 878294296917508126) (lf 93462246850602) (lf 3691192343)) (node (lf 1613893) (lf 927847086555775000) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1080977173152399438) (lf 1826911) (lf 1826911)) (node (lf 135256306680024) (lf 17181696048) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630618117) (lf 3326223) (lf 855771899257929736) (lf 4630618117)) (node (lf 1315106069458231330) (lf 138550679355427) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100344237589254090412032012) (lf 9371900839435329765406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 140752454746120) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3424585) (lf 765699907113009166) (lf 9597722763)) (node (lf 1053936882281627786) (lf 7822131135164449013776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178579145) (lf 131953476337776) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 950367283447365652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 104464342564920) (lf 10035389090457605750796)) (node (lf 105015642742935) (lf 9371954874934276915216) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 954876382780489806) (lf 5973385241) (lf 5973385241)) (node (lf 16846332147) (lf 1004417077253636134) (lf 16846332147) (lf 16846332147))) (node (node (lf 48932092846101) (lf 1080953531370700830) (lf 140753058463792) (lf 48932092846101)) (node (lf 8412634141899923931268) (lf 1135030261601009688) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474257) (lf 8265069196502723313736) (lf 141302345474257) (lf 141302345474257)) (node (lf 1153060609606975724) (lf 129756532932664) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 1153012773199069192) (lf 1006706695)) (node (lf 10847144912192706764834) (lf 139651064529022) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8707854109071898132620) (lf 819754099502661672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404841) (lf 950363984375562252) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112709673787525) (lf 3539285) (lf 87970862727188) (lf 112709673787525)) (node (lf 16040583335) (lf 105564660170768) (lf 16040583335) (lf 16040583335)) (node (lf 679955) (lf 123158188621920) (lf 679955) (lf 679955)) (node (lf 16175194347) (lf 14161281072) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 98965710462992) (lf 1062963872007028816) (lf 936836693155233932)) (node (lf 417835) (lf 7822176175558769311768) (lf 417835) (lf 417835)) (node (lf 1007699) (lf 8855337975369133785142) (lf 1007699) (lf 1007699)) (node (lf 16980549861) (lf 950367284923760682) (lf 16980549861) (lf 16980549861))) (node (node (lf 972865490711134344) (lf 13087703212) (lf 1153051260938453072) (lf 972865490711134344)) (node (lf 57729796874309) (lf 98967590518814) (lf 57729796874309) (lf 57729796874309)) (node (lf 942115) (lf 1135030265090670668) (lf 942115) (lf 942115)) (node (lf 141304358887615) (lf 140751649882174) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 1153029265873731592) (lf 40134926082057)) (node (lf 57727112241189) (lf 138552291123278) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 1008911880922333224) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 116009215311886) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 91270202982438) (lf 9961376916589078724614)) (node (lf 11289920813158002606098) (lf 1144013271063314448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834406036) (lf 1008919577772163150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 129757338665068) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 94568939978776) (lf 1044925280483147812) (lf 99516071190675)) (node (lf 17114325175) (lf 105565197107224) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 1135039059707428918) (lf 2056347) (lf 2056347)) (node (lf 2089207) (lf 14160429104) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 131954482970736) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455598217) (lf 1144013272002838558) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 1144052858850623584) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 1062977070374420584) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1152999579059339272) (lf 1335435)) (node (lf 8265006124671624741008) (lf 139651064430718) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15772262603) (lf 1135017067863932958) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 936823494854443016) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3326265) (lf 1098966279404814348) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 139654889758846) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 8855446054063609479208) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 1004392886789505044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 3342703) (lf 127554087092272) (lf 1187857)) (node (lf 34638441930803) (lf 8265060158517142978576) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 112163072409676) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 140751649669156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 107214464598046) (lf 104457765847088) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 138551351246872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 1080980471687282772) (lf 778271) (lf 778271)) (node (lf 1040507) (lf 950367285460631602) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 1071944681372106760) (lf 9463472261)) (node (lf 95119098552453) (lf 109964250579016) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 9372026940224896368670) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 116009215295500) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403045515) (lf 3375437) (lf 882793497424855054) (lf 10403045515)) (node (lf 130303739076749) (lf 774711504548462608) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 900819992575541302) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298226494919463764140) (lf 1044957719029415956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417992845) (lf 3383707) (lf 129753110380600) (lf 88520417992845)) (node (lf 1107989974220161174) (lf 6198817661073102192664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 1144030865665278036) (lf 15101272277) (lf 15101272277)) (node (lf 9224480056519836713138) (lf 1062972118746890278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 138549068849182) (lf 140750642249784) (lf 10330573028832560988168)) (node (lf 5302198343) (lf 1144052854018785304) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441441) (lf 1135023667752370248) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153060609204256988) (lf 134155384815672) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 936823494652854280) (lf 10134560903)) (node (lf 15503532199) (lf 1008916280780783688) (lf 15503532199) (lf 15503532199)) (node (lf 61028331806735) (lf 1080962877890625576) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145189) (lf 950373879980359692) (lf 16175145189) (lf 16175145189))) (node (node (lf 918813498284261508) (lf 3359067) (lf 1044923084413141012) (lf 918813498284261508)) (node (lf 130854635782310) (lf 954857688666898448) (lf 130854635782310) (lf 130854635782310)) (node (lf 1728659) (lf 918844286689706056) (lf 1728659) (lf 1728659)) (node (lf 17114734831) (lf 14161281080) (lf 17114734831) (lf 17114734831))) (node (node (lf 10109185075051545919507) (lf 107215269789712) (lf 1062977066146562152) (lf 10109185075051545919507)) (node (lf 1564735) (lf 98967590469656) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 8855355989767643299894) (lf 1810643) (lf 1810643)) (node (lf 16443547829) (lf 1044951123436044330) (lf 16443547829) (lf 16443547829))) (node (node (lf 86871821664394) (lf 12886311075) (lf 86871821664394) (lf 86871821664394)) (node (lf 99135754527527676485877828) (lf 918828892587393054) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 1135023668155023438) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 1062972120760156228) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 84122371432583) (lf 3195179) (lf 9002947931467330224136) (lf 84122371432583)) (node (lf 31338833174537) (lf 1080980471888609364) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 7527172394363048755240) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726091) (lf 950352989393338382) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 3309923) (lf 1071947981517602854) (lf 9731956875)) (node (lf 133602945163411) (lf 1135007171319611408) (lf 133602945163411) (lf 133602945163411)) (node (lf 729159) (lf 1080980470345105492) (lf 729159) (lf 729159)) (node (lf 62129856716849) (lf 17181597856) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 1153035864822644772) (lf 117108257235077)) (node (lf 141300197744801) (lf 1008905282778824728) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 927851487286640712) (lf 6510321741) (lf 6510321741)) (node (lf 16577880247) (lf 122608700391472) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843072142) (lf 139649520484387) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668971721) (lf 7600878300367170224158) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1004379691844468744) (lf 7852597349) (lf 7852597349)) (node (lf 141304224686273) (lf 1099005867393450088) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p40756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42024abd05f20d20aec1f5826f12ae0b4c16582cf23ce414c8388af385d649ac92c4957a0be41a415c901707d608f415d826f203a0554091895705d2221440788731046414c14d82cd23ce1c9c5794823a4b2016c838882304b14a3e4398937110a0ba2946c00d056d0cae112825704b20cac02d9071059e4072411c62f10454a2e05d92898d024a0611582b6a4b30894191825704aa18bc02d907d05a64072929c62924871bf43274e218592414a625c931121d2bb627084e720ea24b61c883bb889a0eea494c38d0c16139c1d1488f8a8213da427c937111d2086410884e90470b4483e47bf8ae6115a1f5c3eb20d11ede3db85630f7d13960f0901687d70fac30e84e5202e08ac4118929125a093a560c391077524a62728aec90470fac30e8ac10456419c41192430496013418a482387d60aec22d481780d214ba1f5c81724ee01441c8905f158241fc83d9253189618142729017104641641f584290776138492c830920ce1ccc3a389291022221c1a880cb20e20bbc16891e687d7205c93b84e5202e0fac833892d86124962488c5d50e850fae40b8ac120fe41ec9298c4b0c0a0bcc39983eb121e2054495874287d70e44560907f20f6181482f822b1c42389434986950ce61bcc38191e720f218d42fc86710eea0fac39f85730f4e1bc4169846e902f417c560907f20f6494c625860509ca405c1159075071a00dc21981e1204a0134127830920ce1ccc940839f079e24b440b89110d2a1bcc38191e720f24a1e31a8670925b139480b907b158241fc302925318960784812822b009a093c18490670e6624b2940cac120fe41ec30288ad102e24b64968742a4ff22b492dc91d1259494e272924315db013492d4823958241fc83d860509ca0ab4162924b15d91396115804924860ae415f90591896093c27292532049139682f804924860afc560907f20f6312c30282b920b219dc11380c51c46387c93f84e109ce139483a8391077610a4349890b121a203c408887d110e0ac41a9835b016a02cc838855b203a237c4118839026a0bbc16d91e6a4ff417c0249243057e2b0483f907b0c0a0ae482c867724fe09e482992810d1e243c40a892b0e914a068f3835305ae41c293fcac120fe41ec3028677044e012482f8749124e24a4495880f1022205443e8887121e0ac417486930156047c21480dea4eb1a3c1758c5fa5062432625d07b20be185c12490790e060a4c62f8c5918963182921d05f0456093430b861d20f241ec381829318a2311c6298c4b8ffe1cb23a2c8ad102e24b43a24aeda0ea405c82f907b08aa10cc5768c4b2486479c13c82d920a52bb633b822724fd2b0694092750572405c15d907b0c42417c1158ac124ee093c83a8455001e10cc926906706a241c4167901d02aa048c5764ac1a02e417c185906920ce0d4483882cf059240740aa9053024609e41908ac106d22b0a942c82d250724e44435275a5021884115924b04960934185800d0092419c80b907520be08ac1a882b720e21a04167907b08aa49d2940d0590c4208ac1ab906706164934007824ea4ff02bc219927ea48b08ac922527f8d22242c407887d056149f683e927b85b6407248ac81d122949e649b8872a4ef08ac0288623049d49d62199242a4e7205443b49018bb2207448052718d6e49be33e867f0af149b6175926b90e624dc442426b8bf2009c13585f9004e1e14934c1ad0685499e1758889102a241c3275265927221fa931c39100a2188c1db52618722014431183b8a4bf150c27c525d844a095a92dd01724b307848125257926e21f222dc35720b1001e114800700aa0bdc18e826c88ab116c2b08454a4ab108422b483191d620c2929c30924a30d5c833524f926222aa926c7390609492e11580510c460932924c90f248f24c4435524586020c0c00785df04a1490e80b901d02aa048c56d46c18b1214fc2e246bd8d7a17743605241844e016c12c523f907248f649f885aa47715d422952398a22217c49a88da962b2c5491d9239091e11e45944b15a47a48e458d847d162948f691e8db508fe36e291ec497091636c291dc49d092212146e65239963a2c842418b12a46f016431582588b7f16842df85bd0fb615cc23648b9924622e291ac5a10a8e130c2e252338b42128c20e846ea463037c2c5821ca45f168c90543f987f20fac297522d9efe3df42974e579cae3964297522b8d0a1bc28f9d1f3040210460ee80268817104428b840aa4530e44278861f07751a1634286830af1489e2a781d4a427484c40552258a9e075a911c8ef244324ec468521f8b0a13ac0f1921d91a624d442a521b8b02078c2d6921990a624ec4775217882a10da90ac42508e9484e29785790ef21dd43d285f8854f08ac11682a68f9f169429787cf0af148460c081d4a41f168c1e1841d094211ba906c5a10952482e1e18472a4130f0c903c5a1095211ba902c5a1096a162c2e15203883a1142900d04f20b60a0483051ff90b624fc42351fd8aa2075a8fdc59f0f3e07ac8fcc7c703b3218c47b8946839f076428d81cea3ef19dc34751f58c5219e436751f3834a076c10051f18d3a1abc2fc51ef8d3e1ac42fc51ed813a10328f5c5990a6615f42d751e9833607a28f3d07d20f61be482f51e58b32127c29d85b2a3c714ec2d540bd817202f42bc51e1844608e28efc04701bd) (ReplayFast.packedGroup 6 0x6dc14d907912ae416413780af0c6221f4407888505d61bf42ea4631836e255c82c82270c620ac23ecc81d125d18c633c85d585ae41f2193c3eb036e0a6c83c83270c5241f42ea863120e11e6e38182ea8f271e4c28c879a864f0fac0db829b20f209bc82f832725120c2c83f85ff0baa41c4318907d0dfa499a369c931120d18c616b81b68bab255c1a99058864f255c82c925112ae4164193928a855f015401341b792ae416492883eb04de41a482982af20e20c8c4ab9059044e06dc12b845ba52e21ca157c2af036e116c4ab905320b20fac137905f064e090c184830b204a175483d867709ca203c5764327864e32aa2eace2504560fac15486170baa18d433d8711055e1ae436986bb0b2618c43fd87b88da715cc3d187d90bf21bc41c982db08dd18c615783eb0552175438886170cf61aec35c859312ae18d40db905320b209bc1158cab13c617e416d82fb0e7a40743dc80b300b649043eb887706fa1bc440a81e508ba20cc07d45d5855e06dc1f5845b12ae414c82c826f20be41f433c84e5101e2214174811f15e632ac12183090baa4092272c22710e621f412c8329800a0ac2193c36924890abe0db906912ae414c82c822707d609bc157907d0cf20c9c12b825924820ca40028055056221f443f880f1022221448c901d12ae416483e867907d608f41af845b04de417c174811f210240e40fb837f023a2fbc22e91fb0da50c9e4ab905920fa19e411383eb04de417c4398875101e2044442887f056202bc80b82bf23ce0baa157c3eb047a06dc4ab905320b2089c137905f055e0c7412b8875102221fc16d901d01660ac433b907b057e405c0aa812306d22baa157c95720b218c427282af064d139611583eb047a255c82c82270c620c040b29025056219dc83d82bf09c918ce49c882c8c630fac0db895720a64164137887f102221d4920927a864f255c82c8227251906de8349053252a0c8c838832120ce0c9c18e83eb1c4208f4317907d0c6218cc1158e231c3e40e484087d706fe34ac3e58943103e236c28883010a6241a40b28169204a07540db8b76a52b414c317907d12ae416494d895720b2089c1f5826f0ba20ac443e880f112a0d2c8344e21a0a618bc83e85d107d641a44ab9059044e09bc71080490486405c94a80af05b60ac4838887d06464a5a710d0530c5e41f42e8895720b2089c71082b125370d4c059927b20e138868348e2107d609bc43e9297901e22541a54e2192ae41a42e890530c5e41f4191907120b2089c710880f10fa4a3615880b324f54a062c987b89c43417c11583eb0552185c12890531c42409422d826f15db2214174811f0bab078406e901688b717542e9845b20ce4a04006905307d609bc82f822b0552185c12883090616409483f929710fa203c442890b124e0ba408f929f0baa1734317907d251a4074091901701ce10a4576869320f54a364ab928d20b1175622d9067001a08ac94083eb0552185c128895704de0c2481285d520a64a6c82c529f801a08ac94083eb0552185c128845b20ce0c2481285d512ae414c82c826f0ba24a6e920901d016e139294bc5d50156255c8299059044e0fac13782b106a6174433c9071248249f22eac45b20ce4a04055800d12ae4164113822b10e621d44078811124e21fc15885cf0baa19dc83d861d04a20c24185902520fe1394576caed0e8d4a069409289a0ce116e4ab845aa50302ac4ab905320b2089c1f5826f25124a0483d82c50cee02dc158901d252322049399240a5034a241f5823d015600744ab905320b2089c137822b057e405c948928104ad4a461f5895720b2089c137905f10e621d44078811110a21fc15883530cf241c483e82db252d4a26055895720a6416411383eb04de417c2e8862f056241f443e880f110a0ba4944907b057e405c091901d251b0b6c945c35320e14a261f5826f12ae416411380ab0ba20ac4829887f102221d411e801d04561a2c16280b7203a016c12a9281863a0c02710c30920ce0c848344af3a52240e2406c80d0011255e94090711c424a048388af312ae41a41f5826f20be08ac944832120ce0c2c83f928b056e0b44339868120f6479c3029274a51741a411283eb04de417c05d80c1202e407409182e924d6208a944d28120e2255c82f92890176030480b8155203a048c56b836915a94a26112928120e241a41f5826f20be0b44167901d104621cc407888505d64a248f35281a0d20fac137928d101e21cc940925920a54a061f5829b20f24a041af895720be0b2c94d928b20f61c0c66c8d0b253b1fec1c1529ba02e0fac14d907912ae417c80e815502462b8c16686fd20f94a06946880f10e6255c83483eb04de417c94080bb0182405c0aa901d02462b5c92c90530536096c166872b15aa1fcc1b18ae6a5034a3440788732536255c940529ba0d20fac13786810d0e41f4393829b20a60894191862f04ad4a6637982eaa51b221494683eb04de417c05d80c1202e4a5e80e929382460ba2946d289110a0fac579824312ae09bc82f82eb05d2479c08f82d301ba40740919016a513255c9444af392ae08ac949861704a2012494a82d3059e41c457991e70d024a3294ad01720be40740aa812315a52bce1f592930536414c834826f15e6417a949c95707d6417c83c82a9059a41f437e8cab196e2014395529186fe)) (q (ReplayFast.packedGroup 6 0x32c8504c53900216342e34c51830213da2d5c539093216aa627c10b241d313603981b6988f02f40134c458f461ee2621c4b308e52f063bd8794957f162c25d85c28bab175462a859d18a6310c6238abf189e201c2a487950ef631141068bc106ce47a443188f7128e1e7c94f4b538cbe4c3c2fc4abf988e4c2c6288b530baa31542ce8abf17824c0c6288b530326311c2ea8c550b3a23b449f885b03d231261af8382957f310c3c986470b0231445a985d518aa167494d88ed11e224fc49a893d116e212c55f93110f292afe6298c4704122afc6288b530a76150c2a68c4d189249f4039849b26370f9498ac50d03754c462ea8c550b3a1dac3bd93111889314e98a8c4f0b42405c629531598a22d4c98a8bc10326311c2ea8c550b3a160494d88ed127e216c0f4835f07014c6603981baa62f0ef41f25315988e4c2c623931386de0e12988c79f06c61f1a987c6970f4a1ed2628cc4718a24c2e3fd8c52901f169c1b5880f00ba07fa407c5a706d64ac4407930983b6009a628d3091782310c2a887950ef631142ea8c5506ce1e4c623859d23d2216c49f88ed2616084c1078c4f157e16049868c490cd2314424f85b0a61b14e424d85aca6170e2c6235309988615443ca877b188a311c2ea8c55040a0d8c1b7914ca60f164427b5305821a483a981c58125354c060848220a5ff159497ec5770f79387e26c8e1ea5f74a6c0c988f903d221964528864a5f3162c25e85c4a5ef15dc3dc4893926a224a97ac5810a764a6c0de92f391e24bc649a884aa5df1de43ba85f8a5db1444423893f11b124ae498892aa5d7126c8ae52e98b4a0dcc0fd85770fb94ace959885aa5cf1ea43d385f8a5cb13743d3873e8bab311c3f787770b4a310c62987a10f6e17543ed52e38c2219c2970c599091a16b292fc4d924bd4b7e085846ea5b7136496d52dd877a14ba96dc58f09ed4b6626c84f6a5af0e9427952d5894e107422952d388261162968c4d909e54b3e47b88f484af164c33d871104ad4b364298848a3ff47fc0de52cb8b4a0dec36f87e0815306a41e3852e814f029c00580a8a59316941bd87dca58f16343dc50598cbe41622eac7950f26153431a86110ba94b163238798a5871b9437585f8a58301cc1f052bf8e9e1d7c2fc52bd8dbe1f6a95cc7eb0eee16943a587570f424ae295dc7990c261da295cc7db256f1b5436c85f8a56b15440e9507d8b3a41f2959c93f11d94ac62d3836b035607ea957c76b0f3141f62d788ed127e216c49e907ca55715448294c43a556310a946c5a125194ab60ee80fd03f14aae3ad8c52a4b314dc26a9258a55315343348798a54f23b4952c93f12794a8e09081e2a543164c35487baa53f16743b883670f8d4a6e29d85aea51b150c2c4928ca52f168480b52958786103a946c8070b8d4a2e1f3928991a24a0e49d88b4a4fb05bc0b98b5320f3154483c48d3926a234a93dc4d50a6613b491191eaa4b313b40de91e791a224ec424507d83d2143c3e3507b91a224ec42e50178a92405a83cc20520d3067c0e9505f8c6a1f6a82cc7770b4a194c2fc87a90daa1f6a829c1a303a541263a587570bf1407647b886290a724ec42950178b1a1fe42e3487d83461e0c19f487390b624fc42846c18b421b02435c7611047150c3ca4815877e0f82407c1dd03f508e601e82388c87163c1d284f489cb109490443eb8c86190429743bb845a190c1f5416b8bda17c40b583048657011c0724329856a17e212bc6110d7506de0db907101ce0d4483341b784ae06dc407904884af06dc824822304ae414c16482d705aa416483e901d10fe2204498886b0775095e12b9059036e41241dd887510ce407449b82db1029095e073906705a241f4317832b10e624dc43383ba81cf06dc824822320d2417c14280e710ce24dc439901720a6095c838832920b20b3c411901c8653095c838901720a6039c433893720d206dc824905f050a139443a927c84af405c82980e710ce24dc43e887320d206dc824905f050a088c191925904ae095482c85d10651405e80b907101ce219c49b887d036e412411182c905ae0b5483c9058a02f41a482f81b720920a14118822306a6416416582cd203a49ec80b82b720f6479c30482eb24a208da93dd069036e412482f828524f50ade34080bb057a0ada93dc12301ce499e1749251a50621a2073d069036e412482f82850775038e071800d01cd49160d8834e903f1534297433584621cec19a881f04d948a639d852ea0ff013c0ea4e238462388a83cd07d203a21fe33c8e20877706dc8248223077521d602d822310ea09642e685d1046e255c7104875844621cc43a89371272219c43f82370b9e38821ddc237103a08d4304907f077641ea2dfc5170a3216fa711c165061a4932710c0b30561387e2c484f695e71dec576c54d0cde1e5a4abd25710cd22be47588ae925f49e44334445888a113c2bc49198cee1a4a483c6370bf1204637a881090ef0f1c013482d871a139c1d0481f802e0c1a1ddc619036e4124014803d007200d483a9025202e0e4427883ba903b088c3068236902b41f4272c62f0cf21392408c6750d1d203e82f828520d118c630986708bab1c4433843eb80d209b2193c04f245106de4ab90592516417c1f581b7064e0a6c83c895720b209bc2ea9017057e41ec33b87030bfa49d22ead05f07d6) (q (ReplayFast.packedGroup 6 0x23c29792df07de334c0db86cb0f8a1c342878291111d13ae29d807709320f941de850d0a5e06ec26c817319a90cf619e8cdd0fee1e842d2877725790cf63fb8b630a761e7c19e8cbd107e150c2a68cd5199e13540b984eb08ee12042468cd319a210742c986a908a2115c1cb80c5243d13ae0b984d50a7616042cc91e3243623b4477893f1276237c468855b09da13ac215874119a21aa43db483f8fee4f4a385c77b07e31d6c3ca433d8f3e1fdc5b1853b0b0216641b183470ee2065c4478847109624fc49a893d11e21f348f186c326a90cae19587770fca1544628432b865633642a885d519ba0cf466b85a10b1a1fe480b85c3276a08445ed8ad705ce4e9c66780750c964f4c66e87f9276a2f6c1b285a1202e084456b85510b1a170c23b837d197a41749bf81c910b64c1c49f8cd50a6a4eaa19ec79f0b3a0cac66c85510baa16049cb8bdb0b4e067c4318ad7093e0b9c2d888ed11ea23c447c893f11ee24d445288c511be24f449288b7107e4ea465e877b2766333c3858f8106be0cfc1a18265067a14bc1f883ef244e388c3cb433d833e169c4ef89e309be13742b88305040203a4087938f06793e062d3859d0f8e1f2428386c30d96156c669841302360f0c23a470b8b3a17547c091a11f06156c29784130786334c3658415278a1c343858cd1051a1a2c228924b22e94ece173849f0a7201d432583e502721c341de83bf01d21b0c2978cd30ada11d29d4c79f0b3a0d8c3b887c690c74e5c5ed819f0b021e7c2a882032766218c667809903ad4e5e2c0907d8f3e0d9483e85030a0247e2431c59d0a72126432585ab11da23c449f8935127a22dc3e3850b07ca01b48fe432b8aa2277c4f185d50fee218c1958cd70b42163480b85c3276a08445ed93a915ad218e3fb85510b4a1e843bb92b9272d0cae3fb85d519ba4f2456b832b17b64f442a8886327ab32f49e9c77b18a34db43ca48638a720d943cf85810b32066c3b8937f10b6217442f8863127e24ec49a88f711da238446d89470b5a31443e684770902104c2aa86c319a614442d183bd08d94f263fb93c927a3333c33493cfa79632aa9e6c77b0f314f2e3ad8792a79316042cc8539261a01d424d88f1126a22dc65587f70aa2277c4f1875b26be1e543c987750c8e2d4c9c683e6a6f74dec56b432b8aa2277c4f193c9097e080c0cf85a7021207e40ed81dd265607441958150a793277c4f18203033e169c084815903f201fc04581db08214f1e101819f0b4e042c25981f90aea1b8423853c58abe164c2978cd1077a105423053c38f06169436183770fc54b4e38484610d164b4a96fc5a7078612b496f53c188761a2c3dd4c518b0216642ad84d519aa314465553bf8a8a31429ded37111654eee3cf859d0b4e1f1c3e2835f0d964d140ff520b8b4e482a9dcc0d7004d482e08d920aa76f135427553b58b4e16342a582070b8d4ece0cf82032763169c1af810903fd13ce27992d707521aea9d7c5a10b8e170c2638216907722dc49a883aa75b0efc1f253a788ee167c90284a919a2334c36580f1082a4d9c9d38464a75722cc41c83e5027204ec1de83bf01d2032c669923319a14ea623b859f263e12bc25d8ccf19a6334403a80f1077e1054065813508c64e9e9b88838a6eb0b9c9ba53398b0e4ce29d2c211246949f693e81bd19fa4e8e0b793a18a864c1a12bc2570f6d4e7e2a88794a73b1d6c3ac8cb2a73708ac18953998f3218e429753978fb64e143c853958fca4e4e3bb8794a7230e641ef534d8fee4d329c7c06d01322b5c1738138a3d3167c9bf91e919ba0d7c9ac538d8b261644668839919a94e2e2498499090e3344667920f19a54de6189937906294d5623b93550e561aa43348cd1091a333a40cc00911d6206297dc5810b3e4bea628c76718a14e2630885f8a70f09c488b44f789b2164427b53858e221eda9c1cae7019633d29c0cad5019633029bfc59f06ce47a29bec4d502de13b29bdccd101c6032c24a909aa6f301341265377834632f29bac0cb214d4dce452883ea6e324fc462536f8c6a1bc20e0c07100ea2d920dcc1c10a0606e29b6c75b19554dae1058ad6a6d31ff498f53658b4a4d92983c4d9260d4b5e26c92d6a6cf032c23f81368c87136432153658fce1b7c3ef4921924624829b1c51b0a5a1e529b0c5930d521ed29afc7790ca61e429aec19725e94d6e1d484f2a6b316943f287770fb9223e0de81bf02de05cc03b8cab19aa333c26c85910ece223a9abc75b19754d363db934d0f294c1e3ac9306a6ab1fdc39453538bd2009a19ec33d244d4d4629b927c98a313642c88c50a693067c2d3820303f2075c0e980fd26914d3e021831aa403461414b9200a69b1a8c34b92eea6971fdc950534982ee4caa9a3c4ab245d4d1608d8cd2a687136462853418f3e0d948fcc59d23f14cfe3a087b8a67b060c0bd8026a67716443de53398196078a99bc7ff07054cd634587bca6670fc4297433d82fa009a19dc33b0a5a0cf28fcd1f903d14cc63c19310a65f068c2a281d2a62316943f49310a65b0264912532b811601fc01353298ffe0e2a450c93b11414c9e26a839909d14c963729320a64702dc01348d9927e236428853218efa1e042fc44f78a8a13da98fc5a10982151c2e1531d928a232e49188caa6231e843ee530b8ece4a6e2c887b8a4fb05cc0de4c5581c6) (ReplayFast.packedGroup 6 0x32aa90fc041008a13d290dc0630a5d484e1d692d0a3f70a1489e51f3851a445a82cc16f09f138862c485c29887103c20593db077a0e5c1d28cd319a2105423d843508c21a2c3618726927f069c013493d8a861e2c1fe92d0927710d42309371117d1f3e3e792129273166c96949378aa24f2249ac7eb260d079e2cd81e6926715149dd44f389b213ca498c5512635248e2a6893c901f06ac407491f8b324bd2003c22d000d24762d391f2922f135490f490d8b32486a484c7eb20b123fe2be927a91fb0d948fd48fb8b46310a47bc599261908e630782388153169c05448118bfa20422d9c2251c410bde141923683d7167c0f54255844a0952158c5990b6508a611482f684b3089412c4227844e0ac21cfc38d073d0e861c683a0873b0e341ce43a3871a0e8a11bc223046d08ee111823a88c7166c23144ed89aa13b2274c4d509d116c62cc85b08f8f16743e348eb8b3e079a0f6c59f03d91f262ce87c88f8b16743e247cd8b3a1f32233c59b08cd11862cd846088cb166c2324235844608d246dc8f711b5211647b8844902724c440948279262209a44cc931113122a649c88a890d324e443448c392722432460c923118520f6491883c8a2324d4288415f926a057a45dc93b1175206e49d881a917b24ec46048a3927e22f2420c93f1081210e451884291d3228c48f48e791462422458c8a3116120d64758834905323ac4144773923a1dca44dc91d1135238e49b88e2883724dc20d480d926e2032472c937122d1dce49987728bb323f42ec48e391f61762470c8ff0bb1156e474855a91bf23942ad48dd91c6156a46dc8e70ab522f646f855a917723842ad451191b61442422c8dd0a21106e45d841a908722f420d415f908a057a420c84102bd206e421815e8013206c0044813902600222d5c5990b554fce0cd81e98b3e07a29f8c53b0b5b16642d652d78a82163c96b53ef833e07ea3e5c59d0f954d6e2c8935aa0bf169482f52f98b424be29e6c5512799223e2a7888e90c712ac4314c538b42314a19ac641066924a601d892890ff089c43f524d8462493290ac5a3242909461158250849f08ac12743b387220eca1dcc39107711cfe26e873e82db137c0b6424b8456092a126c22b049909b6116826c8b9316842e445c78b42171a2e2c5a10b89170e2d085c289f7136427d44f589b213d227cc4d909f1109e1ca8426876b0e441da53ed8172477a1dbc391076d11be2d1846e8b9716842e543cd87260f32238c5a308e111b62d1846c88e7168c23944758b4611d23f1c5a50fc51f6e2d287da8fbf16943ef506781ce419a182c23106090c1e1188306860308c4180430384620c0a9f5c1a323f907fe2d381fe83f3169c0fc41fb8b4e07ea0fec5a703f91f762d287dc8fc316943f053858a8e4e129acc7a126b14cc61b69330a5cb1df497242b7845e0ada902c54724094e2e9c58cd8a7d3003408e53e7808a027a5a9c7950f264d7c3ba8b52a7cb15343348796a7c71ea43d386d920b24afc3c953e183560dd4100c5a704014f7e1af929aa7bb0f1429753db878612b4207538b890e4e2c0868cd2a3c7065c29d8599037e4bcc8f153d9883a115a9ebc6690f214f563f287b8a7a700fc04f53b18f3e4ea43e38cbd03564ec29adc4d90ec64d6a82fc78120bd4f462d183c30a5d4f260e981cf0a5a01b43cb93c58c8e0f9a9ddc1d303ae05e499552ad8b4e4ab29d9c06d072e10229d5c3f30a5d4e9e1a3819724b14e3e2738f90a70b16842c584b50b894d762cc834726b9312e1b08cbc9157312c455536b916a21240dd850d03260f945ed849d26d54dd63a08792957f168455f5283877e485c1f0928311814da61958cdaa6cb185c338535580da0b9c09d53458346075298dc777260f1e543cc874f20b14c0e94483dea5ef166498152bd81fa040e08180268b5f16642d7529b8b3e064c0f4505d89024eb280bc75925353e063d287a30bf122de49a88b698a31fdc9c28792927b19a43fb84c50e5a1cac35186970db624962fc90490eea1e42448c6a3112122963ad934c8fcf1f9c3d092a090b3229442c48f58b1a4da2468c56525ed231603b8ad891231a5c2fc488f833e080c04c81d090c71b84905485b8fce1e84275484b8f420dec9b247c3927e167449e87c689d7169495e433d92622242195c5d5067a335c2d0858d0ff215242e184eb19b20cac90284c319a2038c9ba8ad6865713ac19e8cd70b4215243fc858d06561e843bb87db26da1ed43c88611250d0cae2ea8ccf06560cf466b8cdd0a921fe43e193d4907f4bc40dc47c396c614f41a38197111e211c49f893d275113ae19e8cd70a921fe42c685a10b860cac5b185d5263e131c25d8ccf15ae029c66880e300ee032c80c433d86562d8c2ea85990b0214ec19e8cd909d6150c2a68cd5199e05cc03b84990c96478c4788935116e212c98d44eb8baa0cac19e8cd909d633743bb87e518a113ae5b1853b0b324c0c4788935116e212c27585430a9a3354667817300ee1264325931a89d72d8c2cc930311da24fc49e93a9197a1604655875b272e2f6c0d5877b11e224d442588b711ea23dc49288df0b4e1e7c29d85a90f2e191c2758ccf1f020d7c1a182650f864e2c24393448f870d7c32393a9197a06ac3cf8b63107e088456b93bb05ce1f0c386483f8c8e169c4ef89e3021208048f985710aea)))) (q (q (ReplayFast.packedGroup 6 0x1dce94b8cda87ab509418b90dd113e33545b18cd70a764da44ef89e327f623c497883d5207206ec040818f03262f6c956933d19550f565b18cd7062e505444f8cd5284a4fec47888b711da48f429d859926d201b40d9942317b6336c2c88cab0a861d843b98ccf1dd64b441cb83d511b20f7c3b586470f2d0f5666787610a860f5498691550cca5002a13c2f902d950960b7889f283f237c66a53d58c3e0eda44fccd7113e507c2be8b630a76166418b936913be278c81c85ad21ba020404688ed11e24a9497881bb031e143c0cb8193197a2f6c956802702c64ec40fd837919b9227ea0f8cd70afa13545b1853b0b32505418b936913be278c03681b30b5a23b4477922109da4edc3a083970c164c6c66783d307b623648aa87310cb6199466d938d1f021f643b893d519b91f669b4826f0e860d2c3ec889ea847243447580c501d2054aa10c3bf08cd507e0b98b62a83b1e7c1b091f8a4a3478492882f0a837105423154198c064782a0bc5ad244613b2a0ac3172275504e0d2816ca82313eca07d26306350d661ac88a29273161c0b99351073224e2a06c7830fb9502e30a83b6a80f1bd42305405a3ce06ea934c25b068509861309268a7ff222c17453c9a47a23b41584441882a118221fc30905360d0218bd36908820c5ca028317029e10fc2208b630b52160429d93fb11de23c445e88b725e24f242a1936902de1764655858f0ec2334427c839725fa333c93183e70c8e0aaa97ec4c525f94fee2c093f0862f11042a193fb08824ffc21f8b630a764fc447888b725e20c5c9e4c7cf03750c5e5b1844127fe4fc447888b70a7610fc2a1936902de176465585610b1e1d8427c83970ee6333c93183e1062e0ef41df80e719a6050c2374773813619bc9e4840e887f11049b48773087e501666b85890b8212f4261923723d3150c3c992d125b21994a044c43a3d24dfc3d08cdc887f11043b9806d0a864da421f8c430cd613141558cab0ec20914a02940098872d8c2c093f111de334445e85a90a864da491b92fd2806199466d93a10b22310aa00d2d125b2060c1db52fd93be278c256866f19a610542a187970f2614a43bb8779081a202c1cb83a90b2210d47c093348f9f4da45b1850d032e32f46558cdb0ec216445799401199d10fe220877316c614ec2c093f111e222dc2d4821b0b4e150c26c89df13c6163c25c84a7097e333c66983bf19561d849688397088e0eb421f83df0c8e1e5c3c9852d0a521ddc3e792fd101550062a1877b19561d8496893bb8f2e0e5c32383de8ee72d8c9dd8cd70a761dca9ddc4410a864eea621d40925a11dce9b494010cd611043b98b6327fe4fc4476937111de22f403682ab1886498c2a18cab0ec2501aa04c04f076d50069b4844100da4ffc5b193f111de22f4a008ccf0ee616a410d8cd128120ef41e983bf19a6042c23781550826031421b5409a6d211049ff8b6327e2500466788f1116e16a42a18cab0ec2500c32383df072e501e96894058b22336aa01c54305561e4c3cb92630eee4b442c8880aa803150c337840f0a52336c3ac879691bf4e8466d4773888201b49b48b630ee6333c29e88dea7ff150c2c093fa91bf11042a188df27f7335c9ddd3f91c41237e03688dea5eb4bd406648df888216a410d858f0bb2237a986c3bd077e334c085841d08dd237e9fa93ba8ee70e9498d45d98a8605bc91b92d888832d8c66a85370b0a05cc22085d9029e237c66887730b5a335c10584c317b6333c0c98399037624e68f393b691bf17640a7844116c633540b985850a6e4da425e84b9094e335c6678cd327e20efc47888b725e20f940dd8647032e4c341544735901a22522ecc44116c633540b985850a6e4da42ec8cd11272026c6678399276e235446b88b910424c541f045d98bb24fea324c25b067517662208b6319aa05cc2c2853709aa4da42cc93f111de23c491088b725e24edc27681bb072e1d042868197197a2bcc66783e50c8e1e4c4868cdb018a164c3fb87e508a6336466e879f11bd11065b18cd502e6161429b84d513c22774036844119a224e43b985ad19ae082c26184c709622f6c6678cd919a6167c0c98399077e10549db88cf11aa235c91e93711146236445c882108c21cd41ef93510c9217623b9ccd116c633540b985850a6e4da44779221276e13b43b983990e82333c9fec54d0cde10349e4c5290f2d24e65b181730b0a14dc9b48939276e233c46b9221247a216447785ad19ae082c5ed819311d6078c07480c502a924e61cb83992636333a220cb6319aa05cc2c285372792053425e84b9094e12fc66b821b199e334c66c93f1077e23b447788f326e2488449093b709da0e5c1ed87411272065c65e877b088124e60b985850a6e4fc4477922109da1d049db839711e6248447693710b32135446c876b0883336c2c9844119ba1b2c49c44418b26169c3f293590f421e540f987b50a2611042bc53c9a7924fee66b85490b16170c9fcc7f919b5237e209841d11be334c46593f78d9611829e4cb6319aa05cc29b93c927eb031448653c980da16a410d93bb8212055298dc66f08154c3612d8cbc8ee74da46558773055619bc983c61507651dce122824315811b1e1af93588bb31b2436586c70bb21dcc192929aa5eb204c4174c438a86310a969c77b0f2d49ee1e18406a3c70d1c8f152378ec2) (q (ReplayFast.packedGroup 6 0x517a4eeccd719b627745b181730b0206cc97e93690fee19aca2788f127f611dc9bd86a90e5927765b1817319ae14ec0d98ad719b2127c48680c9018e2d8c29d81730b0206cc56b93fb11de48849db839709da1d0447892f126d209bc4f089dd291e333c03981bb0372065c0c881950e6a0d2aa47cb6326d24ff4579806d197a065c0dd548d8ae61ef2a45c8cb128a1f2a945c3990b064a2c9db5489916e4bc4a2254878d861f12a42c3652535520e3a084ec908b16740cb8771108a251c3e2548188c24c743e25435832603c40dd92f1286951fe29681faa8fb06ac1ba81faa8c70efc078946328695016a0284eca8c722dc1f2544787ce0f9427393148d7f1534295852d081a1afc3cb52fd83662b5c5b1946308ee4bf4a238ccf00e614f466d82210b7216f425d84af19a2334c065858725060e5c1cc8cd528f71d64968547982de13d2a3bc57308b1511e97e946303661304110536b808a0282445c81911154b263d092c8a5fb4bf466d9463288e16f42e085b926d24dac66a93a10eb24b44027879328ab19bc33283b6a6d706cc56b92fd19a2511c065858728c617045b1817326d6513c42a81e2a89f2d8c29b88d326ea13b29b5d44716c605cc29b81b315ae4bf466880cb19b24da4323866f199e01cca2f936aa5fb336ca3194470b7a17042dc92fd19aa1d6496884470f6d4bf65b1944725fa518c25a8ccf0946334c1df859b0a7a06cc56b807309aa513c3b5877b197a065ca2a544fa88e16145b192fd28c612d466781b315ae01cc2de85c1289e3362a3ac0a128e7005c0c254718ec21e52a27c53d0f2a1e643a08647289e13b2a37c8cb10c150fe7c08578a62f169ca1f93a9197a1dec0d587970a5e191c98b543f8a4250faa32c79d0f42519466e537d8e824df2a36c4ed03761d0428694690f2551ae3cb94698c8e0f92a33c66f0f25519636587c4a8c7511c9818cdaa8c34a94459534f80824d3aa2fc58710a6078aa2ec37524d1516ea2c91f10f7951663bf82fb0e7d15662ac87c4812b02541d58408a8af48f49bf4e218a7e3882a2ad2ed0375514e33a85fd0ca21a44a28c8c31209513e910936aa89b0104050544b803a0612a24c03f08a5509e1f39289a51213a20d3c1a7284d50d642f81e6a53f0d9ca1a929ea88f06cc11054458a864e843ac816f25a206ec1cb94438a1a0f82070c03f01c200540505441878611baa1fd38b040150f69af8f810f711afe3a086bea87710842295439877e118aa16c04507694e2e1bd837519ba4ea465e46bf872e13a20d9c1b308ee4e2ca168cd10d7e336c2c692350b92333c3fe848f19b150c62a488030b951afe9c581b308ee1afc981c58d28511afe9c59303286216ec9b4942d036611dc335872b0e5a1e4c30c867b0d7d4c0ea168cd1271606cc9b48cd9091e11f46678cd30a8e026c981493f835a24faa1bc54925f150d64a3901d03d950ce7c092a0a86306cc23b938b285f152440185c2a85b4e2c2c581b308ee336ca14c5490ff2170a9edc10d08e14e2e0d9847726d2335c9ed8cd1091a11ec6678cd301364e2ca11c10d02b14e2e0d98cd727b633442468ccf08ee4da404d938b0cda102c23d8cd304364b7c085842502aa012c07253dba716335c0d9847716c6508c667848119a61074a1493db19b61aa42c98457027a5092a15c19311d54f6e2c0853b02b203a40858bdb03264f6aa14c1b319ae508c667848119a610749c584770436042ca12c6e108e1508e9b4938b19ae06cc23b8b63013619b42058397074a33542be853b23d623bc910941582e64eda911d22309d1500e2c093db8b5e4ec6476923d11d54e2e66b938b036521ce43988eaa613026c984530da54e16ba984c54d260719bc9ed52fd82e633542c785d8a46f4edc8f4d22111de16ba46fc399276e10d444fc8c111a91f66365941f19b91f3e9db922111de16b221fc58307324c0c9db431791b6251a0d9c1b3062e1dca1eac1a5004d06ce5b18cd70a760f5418b936913be278c44f93fb11e24bc40d9806d010202340a281bb031e064c5ed92ad261207e20d9ccd7113e2d8c29d93fb11e222dc0d98cd50f9e335c44f81b319aa2d8c1ea93fb11de22f418b9369087e2f6c3ec8cd111be4bf491b854319b6164496891e9009e0edc3fb866528054bf666b8581246e4bf23ecd2370b1e150c96884490e6304240a8443f96c64fec476923d0a760c5c475890d01d203140a841b38b022d8c29d83d527f623c497888b711de488447692a50b320c5c9b484ed276e1d041cb93fd199e0e6466884a719a60efc0d981bb07ca143c0c9864717b61e4c9d88cdd0fca336a0d9cb6327f623bc910853b0b024edc9b484ed0e820e5c9fe8ccf0732334418b89df13c60f6ca0a8731031e06cc0cb913d197a196c332877b19b632ac9c68f81087e0c4c3de82fb23e11cc69b48b630a760f549fd88f125e223bc910858109da1d049db839727fa333c1cc8cd1094e334c1df860b09aa23b491e8599062e06f446c930d0e622f6ca118cdd0ee21f62a11ccdb283f0dec9ac5415a6d22d8c29d83d527f623bc910858109da1d049db839727fa333c1cc8cd1094e334c1df860b09aa23b491e8599062e43640d988d90e624c345ed9415063a1f62a0accbd064a1dc486d837b19b94c369fa81e701d20542775c0c3004d227e0b78b6302e6507a1eac31707aa) (ReplayFast.packedGroup 6 0x1e643d487a7298f18d430985f8a95306ec0398ce8a92347aca34c36111da48f49f95311a6fe2dcc988835f27e5199e12d82a28cbb197433385f8a8bf097415054398ff61e4ca2f87b6a7f318649f4c67b0bf14f0e1b887dca6ef1fbc9c953678cde1e628e3c0f1026942d60788cfaa12303c44754cdd80da06d4a2793fc99b70db41c14cd986d20e0a66ac287234d334e0cb819315aa08245ec4cd199a22dac29d8cfc99a314dc2998b6c999f01c48f146e98dd21b8c2fc4bdb8c360eda3b9c7db0fba1b0c1af8bdb08cd1afe01381dd022207e20d9c1b30ee61afa65ec3cd0a5d32ae0cd941c988703c4a1c489f89d2227c21e4bdb919a21940f548c98ee214444a141b3836653244644ad7a92223aa4f1c3cb023248ca464c6bf19b616340d9820717b6084456b854b19aa232447a87fd199e2afc2e18cd101c612bc065839919a642b407883b52116002c9f449dfa6ce1be421d48c9919205bc0d986bf19aa16141038bdb04222b5c66c93f913be334406581e310a248f40718cdb0656152c6218cbd0ef64f343ca866f29ad277e35f8cdb0b1a06cc2a585c308ee16144ef89e3240a128c6678cd30a6a4ddc46784ed0e821edc357c6af298d23269fc8cd919aa06cc35f821115ae232466880e3019642440d986bf19b60cac66a8cab04222b5c66880cb01c6081c5ed854b0eb64f2c38594d1216a19bc332837d19ba139c1d98365238d232635f8cdb0b1a06cc2a585c3040e2f6c1088ad7240a128c6678cd30a6a03c4464537799b606cc35f820717b6084456b923d26e24a949e148c9877e1afc2c681b30a96170c23b94a908ce232446688b710ca310c9bb8cbd00da51a49e653f9a7f21afaa6cc50f0f89535e6688cd5199e0e6485694d58c3e0ecaa69c66d0982103aa68c7ed2725486690c85aea99f02dc06e54cd8346075aa65c3c308d91afe0d986bf2993336c9df8caaa98f1e543ba877923e253167c087b4a9874b3c2d854c1882a228aa5fc6a9097e1cb2a5ec04b076952ee29681d2a97315d422b54b78cd64f2aa5ac61f07714da607881eaa5bb0efc2204cd78aa224de33587988fb34b741f246bf8fb21afc66b893726d2336aa59c57d0a6612341cc87cea963041c013536982de333c66a857d0a664da43a0875709da488447785ad090212346698cd10d52164c901804f07714da63fb9369295b19ac3c951e9a3d213b29c5c3b90c36115a5a9c7f716a54db6100810f821e0454013493799aa1afc667936d19a20e6466b857d0a6612342d688ef244213a43a088f1116e4e2c49b81b2a6db336c9c587d90d7e333c66b81b30d52164c9b684770936120456b8cd3083a480c22b804b077218543119369012e0a9439382d902b14db666d87d92716335c66a857d0a6616b447692a526da164c35481b30fee4aac3da8cbd0f424ea466e538d894a1074a12538b8fb21afc6678cd719aa14cc8f588f1116e4e2c56b849b271a336a9e7d4770f794e360d985510fee52b49e7839707324e3466886a92406334c1df83e500da01d42ea866b295f52742968798a407129490153cf8fee0f9c9e780750cd61752a56c7f70c8e4f3aa55c7eb0eee1e6249ac77712694e2e66a91eb11da48f40d9820317b64e2c66d54a38dc223eaa50c25d00d541a604b81ce8fb306cc2a88cdb0fb2335c35f8ccf19b233542be853313be278c2d588ef244241a40b784ed0e824da4a518bdb033e075c04280412942046c0fc81dd02c6009aa54c6c30d963374a53c7e50f4252963bb87daa0d3336466a857d0b5623b491e81b30aa252948348bdaa94b06cc9558c4319794e2e0d99369012e4dda98bc19f1897025c0eb47d999aa1afc6678cd70a66336424c857d0b5a23bc9108c4b02de4edc1cc8cd109da1d040d981c3039607249b488f3124223c445b88ed254a4dc44ef89e319b64e5466e94a317b6080c56b87d9083a4e2ca52811b262e07cc3cf93a90f8a32f4655876b04c205f448e54a589320f6c386812d12194e2e0d989df13c61b0c9c5811b08ea0f2c48e817d19551f6656b8cd7199e336424c84d119a606dc1df87d907b6119c093870ca9474e549cb8cdc989706cc9b48c4b012e08740428091038e336c66b86bf199e336424c8cd50a6615f42d688ed254a277c4f194a32943335c35f8ccf19b2126466a85330afa16b447692a526e2277c4f18cd3077e1f6423380e929414dde0d9949d18864ddaa51c11b29434e2c48e549f90860022625c1b3293a312c0cf811f0439312e0d98cd519ae14cc56b820317b6336435f8ccf093215f42d688ed247a52740c781a3189607a2a32c6650bf14f0e1df80f103ce4f0c2879464a93b15440ea549b8c462b02a4cd15521f209dc87754978a5a075aa4ac8cb11e5524e0cf81d6a9231434231548f88f6110235fccd719aa4da40d9809d0afa14cc33785af11de488435f816f09da4edc3a0839727f952261b093f2a787522466e846703ce4f0c0cd8cbca8bf1a2ca2f54898d96119c28688eaa8bf191c337870f05ce1752a27c397276d1afe35f92268dcb1bac3729048a6f719ec35d52fd81960e6494149dd80c20a8a0d9c1b325fa1dca0d9c9dd19aa336c0d993690fee19ac5b1c7590f25176629484748367277466a8cdb0b222d8c0d98ad719ae336424f93fb11e223bc29d87590bb2278466892d7199e01cca4449e18196))) (q (ReplayFast.packedGroup 6 0x19aca72546d80e623dc24d946ca9cb1754978807703752166683859d0ee2065c0b9858529ca06ec9a883470baa19ac3c9874109da4f7c46b922117d2216447782090b5a2b9409781e2a9cb1354423884925e2236491088f1077a4edc2d6839708ee0f4467494a98a9a19a42035439a8722dc29f1c7770fba4f8c3f05439a0f600240d9951702e633442c2877b1a1653bc68389fb13fa343c674836d0fba1f843d386dd121233e43c984810e82505a9efc1730b0a13b4467923d27074f7c1c1507b83661fec0d98009100a342a004c1b3001241ec5b58d0127063314400939d27014e0e1068be3032627b44f78cc3283a340a83dc1b30012083410a907b28724e0c40085490e162d7a9c1c801270615243858bd6a70720049c188010a921c2c5695439a8722dc295dc7f50f060db43ee87a70a924aeaa1cc1b3001208345f4907b042a2b944039383a5461d049c0c54917814a8e0c9853702e61614a0284ed119e235c91e8859254623aa85ac807032614dc0b985850a921dec3ca87990e82184ca0284ed119e235c91e8859253623ac68781e306be04843ee87e112a62554a6e507b841a52a483d8b61168242d45b98cab8ee232aa99fc53511bd42d6a54907b12f225dc661507b841a0854379832510e62f6455681970a6e05cc2c68585285211dc9d489411286251491092f1124213b40dd874100e650e45ee48738a6e05cc400858d0b0a064c83d90b510e632fc03981bb25e2217ca4250b5832614dc0b985850ee24dfc1b3885d23f248843ce933f09d941eea0e8ad4864b0834192899913362fac661c8010b1a5392439c1930a8e170c9c084a903c621cc6614325864a5482439c0f110e50c960c9853702e620042c68585042a1524a14907b064a4e0c67a81e3122e0e644288ceb247a12a485a88eaa0f74d6440c835f0e8207a483d84ecaa4320042c6821512a6255457394e58a925392a54d4a916e1520e29b81730b0a1ddca9194830f2952a610682152a4a201c5f481bd8a9214dc0b9858503262b94a5481e310a2215491e92f111a64dfc0de81bb09da01c403987412a4152a6572819301964e049bf8cf310be481497894a8a7034e042c592050b8632fc2518073286a330aa92cd0f0a9214dc0b98585041a548c276874129a1548e467923d2a3f2fa4a448cca864b162c90285c319d6128c039943519f500260d98009064a1fec67e858119a21bcc2d788ed254a547c6819523272e53ec5f155239a064ea4662551fa73a2062a8ec04901b9527e1c692a50b0a13543cf81e311461f1401b80b10856527aa8dc0c1004d527e36586c5293d4dee30887b690331fec3c987b70c221edc3d087770f721f6c2c9937a864b06cc0048cd1064a2064988c36b253920660d9832504324c445b68be5103249f63ad8cb49033064c0b993311a121dec3fd85850f2a1534672948510ba217c91092f1276e49f40dd88192a3d4c460d993310b0a47ac4779221262213b40b9951b16814c4608f877b03664cc43fd87410f261e54323854d26222d049cb8b72a62347ac47792210b0a05cc9db838d0e8223cc49088f125e222dc476859909aa06cc3db868b18922fac5ee84992966511c3cf870f0e12243403b88a305d21b2c36280b110862232192c9f906493376308879293f31fec458c36f070522761b99358864b1fec2c28219064a2db45f28cc702e6064ca44885d10be488497893b7037a06ec1a385d5290620664f889f30f6e1e4c308865b19ba3e0467287b90732164c6774325823e1fec2c291eb11de23c491092f1064a2d044cc899b17b205cc669935d09da247c0dd85d50e8233743c98bdd0cca196ca598f8125022f7a192d1eb11da0c9491e8b6126fe4c443bb8b72864b1fec62440c7823611d2004cd0116e20c9466895171a0e06cc18e81730b0a4bdc47788f110a6488445b92f109da4edc3a0838d0c162fa410489f915ca127ca8e81b9037606440ca81e30192032c0638009103222c444e839f0696192ca23551d80e201cc2ea8af319d1545e1928cd11a0e05cc2c281b325ee23bc478922125e213b43a0951d19962b940cb935d123e06ec2ea80732a2d54862ea8cdd197d54761048be8864b3404668832516e1546e83e8b72864b06cc192951d19b6546aa8fc0770ba954760d987ef2a37341c2c29519a0fa343a192c1b3064a5462624cc4925f554666658d072a3231249f95519a47a23b497b432583661fbc1928ccb06ce0f4e97d8d06864b064c0b9858509aa167c6848ccd25f64bdc48f935d064a23b447788f10baa236491092f109da4edc0dd874107a6545e66e8ce8aa2b12bc370872aaa271e0ca7c5511a8de119aa87c6df0fbd54362b085c2aa170dac99b55098ffe1e8495c877718a21f6aa36c8ef11e2488445b92f128d9541e1b49336aa0b488497888ed03764edc1ec94ecaa0747aca2b88ecaa03129423854ff808a2b02a7ec3950af153ee1b58382a9f31b7c3f054f791ce0022a7ad4690b5d53ce4028cd8a9e323e49b98138a9df201495454ed8afa16b2a75c6dd08d953a695991eaa9cf07643e5541d8ee25072a72c7a10eee1f6c9ca87990f761d5c3a5863527d14e4e3328792a5771fbc3c194df25764e4aa71c7ef19b553863f783730705537e3bd87ef26ee0db43cc87dd0fc21d7ca6ec63525cd536e1328026a9af1f743f093772993) (q (ReplayFast.packedGroup 6 0x162c50049e982e614dc4f44ae38fea2b8a5b3c36f16cb04240ff4ae395c6171c28c851b25d12b8e2b2856306e651fc1b987dc95bf0dbc0ff4adb8dbe1c9242cc58b10b12a862a384c30b95280625e85c893ef151c26085ca93eb0ef49d949ef884e15e24f6d51103d9227e2c18399113d0e1e1b8838693d3066c8ff93f293cf146c2e349e58d560b1a4edc6ab058527660c991ff253525de0278ac087ff01cca1a43ef87fe0fbc29749558c7218dc2974923924611ba4a9c48f251524e629985370a6a2e92491c2db08d9235e309937a8d471a8c2d642518c3a0afc12848c587324eda439c4af0b91216625d85c8904319d437c9274903349944434697a112406c09690b887a30f0c255840e8383127c2d841bd813a068c9124009836600240de8cff038234042c689ed13de32cc3ad854916a5070667f8b6b19fa0f445f186971a02542c1048adf0b0232cc662875b12a607043c980730cd6478c2ea4697900a33fa1e8ccd119fa20141e88cc50b02336c83e8d0287a316044f689ef1a025424681937f247a23b42d6939d038327b44f787b7269a1aa42a68ced091a338a0dec009036616141e88215041a06f45b78aa116822dc440c8b73038223d45b285350b1a167c26a819b26fe1dc442f8511077e2da42579428864b1aa490141c196c220242a493810ef62afc3a092a90f322d9c5b286470cd60e6424885350baa0704a1341bd83660f44106821500120c940de882111ea16344048537041a08542c28549285e2afc23b84af0d2e2ab45ee8bdf17c201cc97e46978d2e085443946978b1a20241068549285e3434a9092a30e824d7c3c994d10cbe1c7c5008a05298906f60d98697037a2086404853702e615249c0877b157e1d0495487990c8e19ac2ea8821155a2f7c5ee807109224a2a410c53702e616140c992a3118a50120dec59d0a6e05cc2c284d50a9206f43a084ed119e20845ec8aad032e1dc49d3940511b217540368073077a534c5ee482182e6161429b84ed119e48f4951937f15a906f64048549157e038c0de8bd9155a2f7c06587930cd619a42ea80a7068e01c480a41bd901206f234bc697216a2fac4cc899b25751a5e40485492906343a192c53702e6083410a858515c62f9c0c98d0b10020c94a42885d10be214c97881e30376032c0398cf1240a339a192c3251a150f4600481b320f621641e8869716dd1f0e3bd94ee8d471f0c476469791ae16146688b6d10422d849988b730f6e1a8c34b86a916ce47ac477922110a623b42cc84d512464edc0f1842b0f3e228a491c97912ee05bc5af831505f617e432987929043208446bc75b16bd208640c8b730b0a1edc34586a916ce47ac47688ef247a214c45e937f1682082455080e3092a032c21e843b073210545b281e316d2139c25590b0903325dc4bc950887c74acca7643d190b241ec66881b3103227d41e8892302e633442c2877b29de339493e89f113e61e4c323866b0ca6197c2ea8f8100ee4d846778399276e235446b88b910424c541f1492399a2248a0c6c5930d5211420c4c18d001e0622491c939032653ec3bd94ef02e62f74491875b17ad248e4cd89990f26191c33586530cbe17547c0807726c2248c5ef4939a9f61deca7781730b0a086449c874109da4f7ca02922117ba23bc03b85ad0baa123433594bf17bd24e63c9866b0baa197c329877b29de1edc354869712aa01dc0dd884725e248f447892e1127125564f389e5195a3e04a2c85f8927352145ef43d187a2331c0cb8939068e32d4a5b85d4927327c44f981730b0a49643a087930cd2194c32f8ce51f0224e49b08cee87a30f440d9491f892a032c486486382e6247a1e8c1730b0a0f441048863032e334c4ec89db28da254c65f87410eae53bc276877924423e0447785ad092a4a84660486382e61614431946d12a61d042769405244201b403888ef0baa16b43358477092a0a9c395872d055218fc33d86a913d241224a9c7930cd619a4329865f0baa32fc4f389e51f0201c49b091e3092a337a431c8630eb62b4a431cad512aa254c3c9866b0ca6197c2ea8f81068e4d8443143d18432047c66983d10e821d6c9ef8bd687a305cc3c986470cd619a4329865f0baa0f441a389d913b632fc7c0807726c23304491c48d25150f460b9858509aa4d44423884925e2488447893b70b5a0f444ec89db197e3e041cc93611981218e2c2935125e223c42d68adb127211ec56c886315b90f4691e859d0ee24dfc46c899913360f444918bdc93eb206442c907b19a200240d98d0513ea332498889f69893046c90749f79a0a27d466481730b0a2f9ca1c81930ef61e542a68ce7290a217442f923d2a0927d60b9858518924dfc5f3820915c651b467389f50eb632da4fac9f713ea1e4c33186590cde3e042ea807123c612549408cf09893065c0b9858510ba217c91e922125e223b49db84ed26a206ec2d68741068e0f643c985d50cde339a40cc1b30012334483d8859103231244f989f12a123422624c1b30012334483d8859103205cc2c28c4904122274573946d19d619a49ab8792989306cc668907b10b2002440c8c491a1b2fac4cc899b2a112066686889d10322f9ca1cc74127bd216683d8009036650e45b88cd11a1621646658d0702e616143bd94ef19d251b4572820917d20e0c0c993df06be1d040f4879310be) (ReplayFast.packedGroup 6 0x323c64e82b10a762d74792c7612a713a062d285a11946168c64b84890a4e14541b0948910c248f441e88ed026a01b46478c9d1d0214ec9088b5c9d0316942d08ca30b464f2464b4c8f8a6653b24cac50109120ac2445c0eb0b4e168408f84e3043a169c11e85a1179e168c5e58489057e3a02077c0eb057e138c11e80ef0292222c0958995191e3a062d385a1179e16945ea85690aba16042d888ed254a4ea45e28bd306a60d5c1b487bd06163e72647c5a30b4a16840788c97272e32424cac4e312a316842d3821c91170afc44540ef81d602cc15f8951023e03ba4a8c4e301d602cc15f85a10b4e222c0938e191c5619dc11388811132491410c488b816603be77e82e90ba219dc33c888924e60d4c92095651f9d03b61ab8f9a81d70afc271823d0b4616842d395812b0603ac70880ed1d02049c077821d029a03647ae8c7718e611ec63840ef8ad2149c2ae8515041e075418787bd159d03b62d185690a4a149c2d3855d0a2a04fc05b811d00ca3c947a881d5061e0c243de8f4d06820c8463540ebab0606c415f8f65047a091c2d185a7029207247a8899501a603acac48e8081d7168c2d380ef01d62aac0798ac681d7168c2d380eb01da2f2a077cea70b4616842d3855d0a2a222c051805500c23c94112894f02563d7426884490de63d6427a82eb071a00ec44480ef102605c4647494f85d2222444c834e91173a9c2d185a70a2a190cac28aab12a22b1c4a78ac901ea05c40ba888b05d156162d185a702563d7425b840307ee3d847ac8703071a00ec0778c92932b052406f93a7002a3a0405189951eba04acac349958b42169c10e85a30a4a53bc26740ef81e203bc4ca8bcd05d605c44455583ab065614753558980ba0472ac3c5a30b422b2c563847b1589561615f8f650b42169c10c811f0292053406c813f1c223d747408057005a1c141788889104e01ec1e783d924c63d62ac1c2bf047a168c2b485a10b4e157418782190f7a053406c8f5d1942325423d8c8aab033d24abfc2b91c9955f65e887ff17a555ee2168928aacb401416b8f3e9e0302cc77ed56505d1138e11e82490ad216942d085a70aba145472082b9057e3b5477b8ed92afa3be4abd86f30e061c147798eef1e0218d4338878b07ea3bf43de8ee925a232846538bd31936138c83e557b9db219dcabd557d8cee1be4175888711860d5c76e830b1dfa1814347557b85d6221492b822701660d4c73c82db1dc955e601a8234aae755cc7da8f7905123c3aabbc54b0b8d55d62a88798aae755cc7c4828d1e1555ce14282931e3155c6144828f20b555ae2a6855101494926304956b24921a42ab7c6292adb180c83d956b806a4782ab4c3f724c5559e33c82ed2acb2064113528585da4a14066556385da49ac12c55618b9a1744348555f815e089aaaec7fb07e1556e2a5821125f14f260788489279207aaaacc3bf0902118aaabca6b14d2009aaaac54b0426074aaa9c20f07014e9e01f813d274d36e66dc8db5090237326d8c4931b61554623e84831b6536c624384991b6136e623d848d1b71553e33d86b6a8f7150c2c8947aa87f164ca1f554d87fa185402283b8aa7315440c092db2a7213e28e3c47f238d4876276921d2671227e29a889eaa97184430c8790aa9314e424085ac817f058c05f8026aa8f14e4158554597264b5c5ca554389fe1434aa0c5ad256607a2a4ac4870d9654fc3e285010a1616b4a4a8460aa7f25144a388cb259e118427f85acaa7b1b2c5b48771291554ee29c84990d4554e63bd81a32a6f1e5c0ea9535808a18541fe83b6aa67458c891870322c154c615c804901c954bea97917b22da09fc825552faa5e09cc1459054aa5f41ac13a9188aa5b2484479552b8b22164c56055298022007c06e504f8a521464827547f8c36187c3db504f881a101c0a784cea087413c144827d052a410a827d47f051e09dc827547fa8fe4112a93c00f01bd549602080a4aa470c6ca90c165060d545e006801d030d542e0058017030d542622584ceaa0b072404f54fb8c3a0932a0bc533282d53a69b988f8a9cf08140fd43e38a660f8aa72c0cb0275534e25185c2a98b084c6295483813a1342a3fc28322d151b600e818aa873011c0c554358b1214fc2e3542988ca504e2a985aca80f15fc2d653f786e649629efc57f092616b29d9c04b274f02dc06f539d8176037a9bdc04d00a213d29b0c8611196217c2cf80f1077e14442aa8462a6bf278442e5325a5a24c9496c5357a3de1eea992c04f03094c561b394e726fd4bf612f8644a5c3109401352bd88e611c4295857504014aee2a08642a503011c02584f4a4fb02040828150a4b3338c92c52659f021eea92cd2bd0823338c0ff81fd03521042901d3210fc147fe07f8105004d47a60468081004d094602482508fbf1f7499287dea16b14ec2d750b1a752351283dc65111ce21c280ac4870d452d9e1048b669a1b1e7c3514d05a22a0d5c8814cef8ae61142676d4e927e5041e1e5810708dd33ae9d48c3699cf4acc9f84ce383b606940fd4cdf8afa47a2669c1db28253346299858110ba48f4429922111da078c9db842f0b5933062c98cbf8d6a1eea65bc533123d32ce0ed857897bb11ac2674ba5807e037a5b7c41508c92db635587ba96d715cc3ef43d583520f525b4c48f082a0efc9fb48df891e1054a0388de9403))))) (q (q (q (ReplayFast.packedGroup 6 0x189c31d8f890dea1b341b18bc986ca2f125accf8d0cea168c2b485a50aba005c132825d06a23dd418387390f7a1a3c65386cb19292cfe1a98f48959f088c29185250a4e145411c8235103a48b401c8f93089a0c9c7554acd9c563b0c8048fdf09c713c4aa6445b80b6096210fc0eb043e138c22d8f1d058621ee31a85a30b4a19ec38886f088b73c1c43d845a8b9b49cc12c445b9e0e173478385a50b4e116c1ab837d06623c3222dcf030c5e16942d3837d063a497422d8f0e939f18bc12c491b8cf23c02271c0eb043e3c1c43d84e291fb1a842fc487b9d9a3c841bf85cc89c703ac72184e3055621ec04b85a10b4e087476644e38b4616842d38c7718e63b3410e80d9029a138c638487b8b42169c10d8ecc8b9b0d4c788421f81d6390c15e8f1b1e16087c15a85cd057a3c6c78c8f0b0e060bac444888724e6230c43d88111e3921ee16982cd1cf63c0c410c05b0c5609622e6c5a710423c0c16682c905963c747888e7b0cea1be41758f21110a23942e686cf08be3c5c391836506c62f4412d8c048b9b173493a48218b46169443d8e7b10423c7431a86f10e2e3c82410c6f90c5e208243dc0bb0b46169c1698f1d0df218bc175888924e6096402a8059023a04f470548218b46168402d9563023e049c0958e0b1e2e100c26887231e41138e23d8f16843f03ac7218f0b057a3c6c05d85250b4a149c2d3821f09c63c7416882cd1e223c0c1a18f0f06463022271c5a50b4e168c61786750df2138c61f8f0305920b2c73d845f05d6306478b888507061c8c4728f190c521b3210fc21f1e15138e2d185a71041087e78d8e430b4614942d28527043e138c78e82d105a60b347888e7b1e060d8402d825524f2221417480f10686359a271c0bb0b46169c33a86f909c63c0c410c62f0d9a246c4729273110a0964176805500b6047c08e8e7a89c7168c2d282c90596096c7888e7b06c2359c76680f108be2c040a68f16843f3c6c72185a30b4a325c10f8f1d0cea1be44108f03059639ec078845f15a23c5c0a68ecc843f14942d2852705a20b3447e8f1081d714942d285270b4e08f427180eb05760ae4abf821f17aa21ec73682d1059a396447ec361068631b243dc5a50b46325c2d38bd51cd219d437c88211c8a0b241658e591c720d44078845f1ca22b44730814f11f920862d285a3192e169c5ea862f0d9a246c4729273110a096492e82ed01ea3a0210fc23d01d60ae4abf82bb1cd2273c2d382b510f639cc10f8acd1cca2084381871b17a12b362d185a50b4e1c8c5e886f926de39b210fc5a30b4e2f2c2b3855d043d20867368e650bfa208243dc5230a4a149c28a83651cae0b3c16482d11c723914736805b0c5e096433a86f910f6558c47480f10d9d273e2d185230a4a16942d085270b4e14546518c91179e0d9472b82cf05920b4471c8e451cda03c407a80ee843f398422b847b179103be31786f92ac503ae075821f01dd190e2c081e281df03ac0778e4909c6148c29285a10a4e169c28a86430432047c0a18e4d1c7202cc77e82e90ba219e44448e6d24e64904722835305ae395a321c23d09c603ac07789cf1c7a091c0d8820f1caa190c73082c51caa2b343908e72959b168c2d084cf09a210a422383cf08063974732803b0c020e7c456894f91360d3a321c5a3129e39341628ac70c862b2c2448495190d2b2e2d185a1192211fc644464388ee168c2b385a10aba1454356864308a655347328707193e12246494ac78b4616845638acb2b0e121c3568acc929f028c02e8e391c9a04ac4a749cf8b4616842d3821b043a02640a78e6118ee31cc2408c6e81df03ac724823d139e0c2407749cf9caa37fc2d085270a2a38f40ea81b516b2160472a89cf043f0c2410f49cf8b4a16842d38e3d036a2cfc5ae907d16b123f66ff85690a4e157428a8309061638f43de81d5139e395210fce4901df0d5c72840eb89c608f415f80eb01de087c56788fd19012b3e2d385a1179e168c6488149159603c474180b72b11087e15f80ef01d6138c11e85a30ad2169c2ae821f19020c2c47e87bd02922f4c56780f1192932061ab8f7491fb38542b485270aba1454184830b1d561ef47bc81d5139d087e15f80ef01d6138c11e85a30b42149c2d385151d0604fc05b811d00ba23f46428f4d043e3202642c5a30b4e2f2c2448137107220f49b888f30b620ac42a98c8499030d4c70a85690b4a149c2d3855d0a2a3dec1ab837d1eea0dfc1848f7903aa1eec75589cf836a2d6a47ece83016e04fc11e82471f36037a445c8ed191d087e1b283571ef63dd41b4830903aa087a077c4e301de222c47e823d139e4e5c6404f9b8a4a16842d3851501b20874aae8ace990b13fc23149cf8b46169464b8ad1029a036409f89cf191932062d185a717962aac0a680d9027e2f244e7c47b1d1d23f644580ef09c608f42d185230b4214546488acb0292053406c813f19123a3c23c847d190a327c334840e911703bc07582bf09c608f411585a30ad2159c2d085a7023e222c7a683650f3e07ac432894911fa273c64887c90d861b2c3448c9f1902201410e4c818a4a14544cac7990f2a194c95f48fd86ca07ac91e88ed023e168c29285a10b4e23f428089950562127c24d8c93190253bc10e4f4d8b4616942d08ca3192e12247408c6d1e9a23b491e835303d53d362d285a11946) (q (ReplayFast.packedGroup 6 0x1c1c79b844b1da20534267471590f601b42d185230b42145440e82ed0de61c5406c813f0282103c7778db12aa2324238acac70e29207608f813325321c562d385a3016e047402a867b0b4a1684378862704b23cdc2258bdc8c1b168c2d082e905d6047c09986f31595173e2d185a70b9e02dc032860d0239173e38a85cf1d291c562d185a50cf618fc37886f30e2a0bb409381331d1d173e09382e88b2f01f432e821f01d6165c16182c10d9a3da471685cf07423a5443a8f41007e168c2d0881d1ff6180c11b8869110e0bac3798707159754247f6481d80c20a7405184031fda04ac56343a18b46169c1d046cd8b46169c43d86cd1ec2389c40e83a11d21207643d88751e760b5c1a98fcc8d9b180c11b8869110e1b34708881d1c0221d4706835305ae386a40ec5a105d61bcc38381b7089605045ee46cd8c0608dc43488870b46169c3668acb103a0e8605b83a0903b180c11b8869110e20741754acb8b46168422587150296133a40ec7071eba3a3c43a8f368d9b19ec2d185a50c7e4a64378459780fa087c2cb82bd1cda21ec7328603046e219c93c862d8c5a0b34722462d8c56096402d82d31c71165e03e865d043e03ac16386cd10d2221c2cb811f05da1b34433927908b638b42e7c1491df1165e2d185a105d61bcc366886724f2116c71690050e061c147fd8fed0806134222dc6f30b46169434382cd0de20b4c313863506b61c0c749845b1e7d0d6e79d845b1d2101f632e821f159e173c1ad82bd00fa165c17586f90c5a38aa2cbc11f0b2e0bb437c8e2a8d9b088c11c8235046e207401c86030c122b322cbc11f0296165c176462d8b46168437986f90dfa165c26884031fed01f615e85cf00fa0bac2cbc6ff0df23faa03ec02f046a21bc41488af01760af42e78597079e01f4316811f02820bb403d86f900ae3a4a316c5a30b424a64267407d805e168c2d3842901b2112403e82ed00f61be402a80570d9901f601785a30b42169c093862d043206c4175807d0df20154366c11d1d2518b677b8ee90c120e7a2cbc5a30b42165c06c85fba53213422cbc5a30b42132c31684c886b7087c32e8acf0b9e03ac16185fb10ce21bc93c925711ca22bc4148c2f187e183c01e835b0b2e2b2c1ec8c8508961b32642cf5d0cf221fc1a982271d1e3f2400289cf05aa3cda565c5a30b4e0e7c21486cd1596047c09381331d1e02dc08e805500ca273c79b4acb85da01ec37f80051eba1b4633c82268d9b168c2d084c90da218b6379811f05d9165e03685a30a46168428a83cf08121034225871f099e047c0a6814100f6015c73c435b987e00f4307868b0b9e165c1e78c9506b5165e316839f15961bfc2cb844b01b21b32565c62d0b461684176811f0da21b34242849b1bc61ab46e546d18b46168422584ca8d9b168c2d386cc8c5b168c2d085a70852165c176811f099618b4366cf5d1c4a19e443f82271d1e02acac4462d8b46168424a847f092236da2cbc5a30b42169c37986ff09923d74712867910fe089c74780ab074304f4ac4435b987e0f3c1d0839f09aa160c2148597190a19e443f8227016a18b437f843b117e0d6c451462d8b2e148c28a82ed0c5a11dc56584068c5b10ec45f937111461e7c36886cd0c5a118a565c5a30b42125423f8acb0cda378a642ce111ec2100c7ae86ff05d530fe64286791eb130be2fd804b089a186c1db83cf192a30ba2fdc2350bf608da617c61b009611341db8c3f0cf2219c92b8c2e987f3d846498c3e992b180c37e862920f608da649c3f51eba1bfc09982ec990f047c06f4c859eb221fc11383531d1600147e289cf05aa3cd261fce1107fa3d82617c2270156037c306c11f05d117ee30686030c1e17ec014802f007230bc61f8eb91fc60c341ab8fa0987f11341db8c3f064e3ffca9a8e30987f38141fe8ebe8b9f088c4448885248e495c11c8235046e000c01780390bf6173c301860d0c122b3415e8227185f3d647538f6d089a13c44bb4acd959a3fda567c65d043e03ac1638acf0de60bac444924709c708d42718236959f2b3c11b886f10d222bc44385a30b420bac17486ff023e398426884cf088e0f3c2148e5d007a0e7a567c6030c1a3994738878b1ce5138e3068e710c0639943078e5d005e00e46ff84e31c79197632e821f01d639347bd8c2f05863d24567886724f2495c61f8f8f05ae0b6c79388751d0530fe33c887f044e3a0c00282d5139e3c9a617c65d1ef6393410f82bd1f1a182411b8c0990ce49e416782c905a23a0c7938f8f17a3016c4e74b5980c2009a4e1c37f1db1238e1bf8f968cbb2cfc10f8e4d057a3e34304823710ce49e432e8f2711c60c8c7bc48e3a4ba0954317805b1f1e0b4c74146c98b4616942d386c88cbb0af47c68609046e219c436889b056a21c448a88e5017608bc11185a30b4a169c16682cb1f1e3a0c5ac8bd104b61974364c6c9185e0d8c5ff46c98b4616941b283611acd19762d2845f1f0a19741b2836101e23b640a68b008cbb19d4472835f0b4616942d085a71812270c4e28c1907060e040a68c3f0de61bd436484d11f12238c397865c987f16942d38c3f0d9a1c8c3148f88981319d4365868e97a32f4418e835f0b4616941a88f7505f23de41a481b118120d9464b89d301e2009c06a8ad0981316842d38bc7132e0e0401380d504312f4633a85a704da) (ReplayFast.packedGroup 6 0x1832646c5a50b4e295c1b289a6990b159c2ae80d908a6116420184bf25c5319e6338c85050a3e142178e4c990b39542178fb298cf390c2178f16987f148c29285270a2a3c4c91682851f6130be0788e7897ab16942d38bd506c630261b08c1897ab16942d38bf906ca35525e6cbcb1ef23c2c1398f2697972f2c78182851e592f2e13c82711e1d2d767988e1b167f18ec568c06104d92b3633b822695573ac413c8ea293a705dc0d349cf9da209e477049978a4a149c1a148199f7e09e47a1462d903218b47134819852a0a447da46c98cea1a42319c45f23e918b614982951c31165e2d085a704350bde02080a2857b206417740ef83b21f3203ec0ef05ee01f459f8f7a80fb01f406282bd01de0b04162823d05ee18cc1248247045614942938597132e18b407f81050d9217942f7867b004e0b7c13682f9067d265e29285151eaa02bc77e867906ae3f4c7ce887b06161e5a319c5a30b4a0b74171867b0c7e1bc438983828b2f0bdc03e80c501de0b0411e8249048e08ac162856b0ace048c2cb80c31d0e0b8c33d86c88b2f0af417b807d018a03bc160823d023e0e0409682470b2e384402e950503c23a9a2cbc07d025a047c17b80c5057a03bc160823d048e0e041a98e1b00ba54144e942f780fa0af407780c5058208f41b4835f058a16942d085a703c20bdc6518bd518da329c97d94890d6a2d7464693bf19a22aaa17bc5250b42169c28a89972aba2f4a077c2bd00fa0acc17b80ef047a165a077c2f705660af403e80ef0b2f165c7858f7b181255e22cbc9cf0c66165a4e7c5a30b4e3c44abc8869110e4a4c1748e87023e04b408e805d1c3518ce16782c905a20dfc4e7459787023b3416782c905a255e473c8ed10b2e3be2077c2f705660ad415e807d048e092415d8633059e0b241688acd06fe3b6473c8ef71da23be4091805b01dd2b367cb89cfa01e3a647a28bd124d64a4a319c3830c66273c18489d383c23ad24e7c5250b4a1684293833f13a62aac4e78ca3292231b2555cc65195632724e9c5a50b42273c65192fb03c22d740c08eb4939f1494293833f0b42265e655939718cd18ce7d6822f0b4616942d085a7179e2f2c5ea89970c662f149d48947259e47ac5e688271f3a0c8479882cd1fa61b2cabe48278aba1454184830b25b118ce29285270c650bde15982b500fa031417b89cf104e0b1a4e7c35f05ee0ad411785250b4a149c2d3851513a62f544cb8363139e2f124e9c35f05ee0ad411785250b4a149c28a836106ca274c63689cf867e0d0c17d82670bf218643088796904f08bc12382490d930d7c29285a50a4e169c3648bd5132e0d8c3198bc48d930d7c29285a50a4e0d841b289d318da18ce19f82f905f609aa316c5a50b4e2aac1b28ad085ef0d7c15982bd00fa03142d085a7047a0b1c1c18381139e18b417b82cd1e163c7473d92931112221c44c88270c662b3412d82191cf602b47858123018a168c2d086c90556382c0aa871d0056015c03d80cd079e10a426446c9829e3c5c22f86c8959b491478749cf8b46169c16582a10286562217bc07d2af221a4443886f106221b444d8035057a0e041c1823d018a0b1c159862d059a0bdc1558acd25263de47c78f89139e491461749cf9f1218a437986ad0d4e1c84ab689cf079e01141db4c2f815a168c2d085a717ba033421482190136053c7c286fb1b72117c6f14bdd8b42169c567c11f04312b367418e911d2a24be37e82ea85ef55e4434888710de20a44188035053a1c7417b881d903a3a0c700812d05d120762d085a7103a086217bc29d0a4e14540ea817702fa0bdc3c58312903b02b406285a30b42047c0aa82e9019a3854214805700f619761e784c88c5b0a8c43d82e48b2f24bc5e842bd8c5a165c32e807d018a16842d382c105660af44a8881d04350bde118825b04ba0bdca90481d8462149c28a809703aa0a840b2817d04b6097418382f78be6009a15ec5a30b4e3b3476c957910d2221c174811f025a0af4ac482f68b2f18b432e807d018a0b1c1608681045e165c2d08a4b06264afc32d825f0545165e03e80c50cba165c4a882c1045e0b1c34085a30b4a20746cd8daf0d6a364c2bf8a5706220c4c0b787410ec24afc6d1865b282e0aac240809b1b112b2e29c8d80958f499cabc481d903a41f432e857d06261d6c3b08da0903b01f4062865d0b2e2544163868b0b46148c2d285a10b4e145460c8c13181e305c4f286b5182a303436584870afe10542d888ed11de23cc9b888bd12422da421a870918160e5c323809b0819165e76e85250a4e0d447728357103a165c76a49cf9e163e147c48f7f07ae55ba40ec5a50b4e0df238ac01b0bf1197611e862d8b4231dc2d28c7d0b4e4e5c5e3460d82864cac15980c28b9f15f483e459785920d0222dcbc706ca31f21adc059139d0bde2d085a7023e087470442bd8b42169c08f8123043a39e210fc32324b903ae059822680fb087c075865d00fa165c017823510ce21a493c888705ee0af41638e6d10f618b473242bd81d6087c32e807d0b2e00bc11a886724f221a444382f7057a02ec17485a30b4e047c093835b023a0b4c16582cf00aa3d047e9825506463eea1adce9508b60baa17bc06d04460b0c16085cf0c1a21ec152871506b6049c74882f71cf90d6e33d887b0b4616942d082ed0de61bc4313835b05ee))) (q (ReplayFast.packedGroup 6 0x3fc150804704b60aac31d83830b46169406e94cf01760b8c38b86f10bda1e2ca90831298cf24a41c1838100fa18342ea831b18ce05243c582aa990b33341b28bd898cf0c6c188873912520e0403e860d0baa168429385a70a2a08640ea803f01ba0074183899784b6265a61fc5250a2a557207fc1c901fd2f3637f9566934b20141c146bd8c320c6a306cbcd17960184137892900fa16942d395730c5a0da41c08383190a1af44d29535187e324c2018c6719ea2f7c1b2860c99271e2c18d81c92a4926962b3855d08b2115c4d28045029e028a35ec63b0c221c743fd8671134a1af2642c03f02925414640c78b063524b6025861b12592cfe040945e95571b6c36b85f89387096c1a049a58ace157420183fd08a525461b08b00927b01b409d492980fa06ca454c5270a2a312a44bc6890bf1209e4bc899b25f627ca291c5230a4e528240cc04929f518363068f7a8e2b185c14f8043049918b614e8b3e8b2f05545e58723055617520b6c2b5056609a438a826c81ff16842d38149043103b631f826c80fb15ac2cb807d04de14942938515127a08ac12380ff0f2e1e64185830f02da03b47bc8f891eea0a0414b8f271c2a20641a88f7a81db149c2b5816d0a2a14943cc826f1b6e18b403088191b620cfc1368269056603b414983531ec12066030856b0ace149c1b4837f05920b5413692b504d2359c06140ff904e206403e826f0b2e03fc1b4863b04da0184164893d0a4a14544a8837f0f2a0c2c55580ec904f206403e826f0b2e03fc1b4863b04da006c16a82d7059224f4124822b0a4a14547a48f8f1d0621fc440892b104e0afc72681e11db23aac1bf887b861e1e52413c5690ace3e3434492bf0bf23e4c39786050e85206640c859701fe270c7cb881980fa165c4d280ff8b2e149428a955d00fa149c07f8343104e20647d682791e61209e40c8f7a81ff165c29285152aba01f444b80ff10323dec7d682911c3509ae5a78cab177d03fe44b807d04de165c1c18805127a092431d86710f160e04123822b0ad2148c29285a10a4e169c28a8265067e516417c88270612075413588a9058a21ec10c82e301fe051c0138391081122a62918515115210241c88ac101a6009a454c5a10b4e053410c489780fa09bc2cb8383100a24f4124863b0ce21e2c1c082470456149428a955d0ad2159c293855d00c2100c1fe826d063a0cfca2c82f9061209ac640809f036224a422882c501be008405585f90ce632141a68895112e495c45482271eca3db47ae8f592af63a9a494c5a30ace169c2ae82bf10f6114c17186b7023a19cc0558929069a32167a883531f5924a644a889724ae22a41138e491eda3d747ac8ea7085e24a2640c67107fa05240a18c85058a2f56aa782e2927b165c03e826f0a4a149c2ae9573179a2f2c31d806104da0da419f838307020be43c5831b03920104052893d030d2f2e5e58bd51e160a2c70a4bd585220a147054bcb9ef23c3c1438e1896bb100c0514aab852238da4d2c9cf06fe3f0c13c8f4492a33b844e7829100c2382240cc5a50b4e20646bd8361188120661b28363180d09ae11585690b4a16842d3855d056a0acc15d826b0f7a270454f93971521165e2d385a517aa20647bd837d00fa165cab98bcd06620c4c3c58f9690332f5403e88190b2e254240cc5a50b4e0df45558db08b2f165c5ea89a510323b924d2c597139e01f240cc249045615a4292855d0a2a099c13282c905aa0b5c4d2879528b22d741c892d110312d762b485670b4a16842fc86890d3647bc40549a5848e08ac2b585690ace0c3c3b081a710324afc0138689057e030a4a8cbd500fa55cc5e68aab0c1a0b2419883130f163c8414280ec8c1b3eb41428f108b2f18342cb48198b4a16842d38a571496269c2e78a468c1b01f45ea8db91556148c29385a70a2a20644d289a70c1a07544a8817719260994082806a8c1b169c4d389a50ad607240d3860c955709bc2d285a706fa2aac7bd481980fa2f546dc826f0b4a169c640881906fa2aae7d6827905222d7240cc07d0a4a149c555823105f220647d68343050a0a441328f111c36209c1858309192655345238fd51d6a139c7e24aab8a4a16942d085270a2a0d041168265155607540bb8c9314ae4e5c5254aab8a4e14941a08265045a15ac2d285a10aba14540e481a71926295c525907d072215f427a8a46903301f4293851504620cc417c8bcb104e0c2c184881903aa2aacaa68e011f6209e479a4c8180fa2f546dc85a50a4e169c28a8f7b06fa3204118833105f22f34413830b06123e4c0ea8eab2a9a3dfc700c4e7148e1832640c5a70b4a3dec1be85250a4e32041a04db98b4a169c6dc8f7b1ef23e241be82811e4e3206164833119023d226dcc5a50b4e36c41be8db705920cc407682931f4e0d5c7b040ed81da3d426dbcdb71e5a09f47da4db784f20a4c79d4db19f5a0a4c7e6460d8c1a25424f4c34713d1273e4e78ed884d317a413480269acf00fc030809f04da033c9a94c978c7609b2648c06100ba0b82646c80b0f292f565ea835f191a325c6484c9f8566536a64bc5690a4a149c2ae8343067e08b413382fb23de1ef4185876506520b0a648c5a7182e0d946484c938ad6159c2d085270b4e145410d821d0c1a07540be8027056603fc06780c28c1b15ac2b3860c992316946d7460d8292) (q (ReplayFast.packedGroup 6 0x17c437882de992b0a2464a49538a6a254a720c19b253d38f629a928a887f14d421f49318fd624c2134c22d04d138e61469570908315f4a0b40958a82025226bc7f7296d057e26b815e9037135c40d441b89ae21021c7c38f0835210e1c788429c17169470545678c3e159a71bc58b29a538c60cf94e69c5b02eca984e2b900e4e0211cc54929a1088e11182388f9f14cc2be87ce8b2f14fc2cb4e278a965312571c20d15c538962a0935a9c37068caaa4e1988e611c41e592e09c2b084ca1a493b882a24ea708c203033e075c956932a9c1b1054aac4e0b89b60e4c2a887770a5d38263cf94949c0b0dc49ac4e018ff637ee3ad87b69b7320141c54db7821a11d26d8c0970ce1359e29f858925a133ee1ca8393096204342374cf7900e15242c585c695ab12e456a4ce5872a17bc2f984db004a00840ef8ce18f5615e2649c55126ed30fe8e791ab0df247425f3c4c515a92f86821952e97bb0e441c9854f08192f361b287c70a1e07a2072c0130042037407284bf03192dce2a78391072619b48f64ae78b4a136c1c9894f8f06253a570c36526d12b76252818c95b311dc556818d15b211ec2468a5a95b3299c2408a58831b0e441ca818c95ab0e441c980990a9e1022563c395072653aa556c391072652a2501c5510e1527fe2a184f4932f154426d83930ef6253e0d1852e87c70f8c0f4491b83560d0a471c23d0555237e3ad8551272922a65208399148d207611e8312884b0404212846e8d9b1faca524683aa9e1adc33e87da8ccf0efc2c3853d073205cc9db843f119e4dc446f460d895649ea2fdc6c30c8e1c922cbc58909e9159e27883b88a47196ca3245158c6a1a0c2fc43d38a921fb43bb94d10fc253243ee43a1a5ee4a9c9d440ff84320e02079c07d0b4616942d085a70c1a175407983a101fe2fac5f28be10b0212242d888ed254a4ea44cb8bd881ff0e84079811f01fe01f430685d50b4a0f4c2fd85150b0216c4476923d0a46159c07888eb0336265c1b28ccc8acf145403e85a30b4a4e5c67d45239ef6396409181ea8a2b0f4c49483a1070603cc08f807d0c1a17542d08515132e331a28ac5a10b4a34242fd85a306ce3f2468387ff09a10f4e49483a107020f4c03e860d0baa138e04e866f05550e86079811f01fe01f430685d51252149c28a83a106fe2f340eb809d0bf6390476c8eef024630fc73c872305aa0a8a1e9cbdd01e50e86494838b01e6047c07f85a10b4e08647cb8e73025a078471b81c91d9503ce1e9807d0b4a169c2918beb01fe0e845b985a11a1214ec2c081931406168c67d89ff0c1a17542d792fb11da23c491e92f105d223ac44480f301ea491c2718dfb1c863c3c0f081bb00da00ac150881304b6057c18f8ccc87a701f42d285a70a462fac07f83a107a62dcc2d08d090a7616040c982190c1a24a47268f0b0cce00d40f09579070621bc43488311052221c2d788ed11e248f497888eb037603a403685971039148e07f860d0a46159c7268f0b1ef255e4436889b0cce1b341b3834a8ccf0f4c47189288acf03fc1e9860d1252159c1bf82e91112491c2718f208acf148c07f860d0d9a0d9c1748889248e2264271834b1e1d148e2d383d30742168407f807d0012086430685d50b4615ac2b3899916822f944cd8be10cce4bdc47989211236121c36588a9129e0ba4444924709c6390c78b81e1029e051c74f82a10a4605ec0c182cd1dd5253e3868f850c8e053c155491b92520e0c03e85a7100a2f9a271d57909c522a67368f1d158e3e3a366cf7b1e222b1c72c466780fa0e841e980091252149428a837f28e10f4e07f860d1c823b345638ed8874301f430685d5125216841d08ae1041e22a21d0c07d1252149429385150742075c107955d15c90e8603e860d0baa168c2d285a700da027404b85fb15b22b9c56e8aad077e14e42c085ad11da23c491e88b726fe0f9456a86470ccd03fe03e860d0baa149c28a83d30d9a03fc45481d707422b942d18cf90b4e30bc5f445fb8b4616842fd891b19ee1214672491b8912126c67045fb8b4616845708add09022b6207fc6cd07a603fc306892900fa0dfc1078f971e42038c2fd8ff315ca04ac0998e99074238da2fdc4290446168c2d0844b089240347f38609007a08e44378869115e221c1cf83cf0bf51b362b4807d12520f4c64993bf01fe18342ea85670a4e157428a894f06fe22a40e981d7187e011c04e80e30d9a1144a5a87bc8d9b0f4c03e860d0baa24a407f894f06fe15a46498c3f1dde0f4c03e860d0baa22a428a852703a6011c06e80bb03ae0e840368ecd1db239e4366812b1235253e2b4807d12520f4c0d8860d0aba0e2c7908fc30f76083c11180e3089a3f9c11c894f10d9324e3ff92a10716083c0714c3f8b46168429385151152520c0eb43d381fe24a41e98bcd979a01f42d185a1187e341c5b8835f0a7633e49e48ae4979b01f429285a70a2a55745f443d3925201f42d38bcd07161fec5f4807d01fe0d7c4948bcd07161fec5b885a107a5319e4a487c892373b6473c8ed512363be25e6c11f01fe01f430685d512520dfc0a4813f029a0a8416482d71f2e3dc474c900f1fe602cc5e640ff80fa18342ea892907020e0c63380ff05560a84116825d1926083c00480470aba14543c586650cde4b441db839101a24cf2649c07d0c1a1754494838118ce) (ReplayFast.packedGroup 6 0x1e4a7cdd23d26d13e5e3d08fbf1f2e1bac7cd4e45895a3912761c4ad1d85223644682ecaac710840615555a8b61d4c2fc876528b553f626d94fcaaa3127c1585531aa622c0c24f8d84aa73116422a841d09a1270e0d189c2aa63126c24c8b0c9d4708c4751552f961e4efc5845525810e489aa91c10d094e107423855138d6a1ef2274c57d09d1542626f84dd060d541624f84891ac9540625b8726a9f71074a8043af875e13d25b7c41d16dd3bae0898eeaa9db03c4a75d0910a1a119aa73c6b308b1536e37794d0a9a701d41f254d1883a1284a6554cf80e604e26e3c0731b8d504e430923d119623b4a098462a8531f6c3ee86c306be50a40f554c9891215fc2d688ed15af48f49b88ad6a98b1e0c1b687e095af10540788ad6a853218491e88cb11da50a2a5dc41d094a53aaa5bc14d0e59365e24c8d96a433160490c8642a9631e847df4e7984ca39e2a54c4871afd254ea66905300da05bc4a94c478a420684623548b8d96522c22054a38a5639b40278408a9371e7c7324ecb89263b2aa4bc519292d52461ab910ca91f06740bb81d0a9074fcc631547182e613b2a32c6ef1b29517e0b98d22a88300440118184a86b05bc0f1542382e652caa0bc42b1cc9504696c84fb0a82498a6bec499092635f26cbc4811b2d503630d8ac0a81701340c553c98c1208da9c5ce8102a1159e0278566a7031264158536f83460df29adc4f527aa4b629a9c3bf2a8e23b49b8948ea3eb164c06c86b523e9014e2a7817f00a50d16118822d06894d063b38e1ea6771bfc89d531d848e0b02738c27b06b539161e18e44835b020c0d68e70a5c71d9c99d4eab8b223aaa970c10d29454b762b187dca583078485052a7877e11e41f0529f80ca09b294cc61b0c324b4294ac047030d2336466886511d54a4e159933c89d7158c275528b9d020b02944c05d004d49f60658399122d49ee9c58452a48b02440be81cea47f1124a5e5223897a1b02439c87303d5485603f8e8102ad484625f8156a3eb10742538456a3db12a46b251d18c1e08ea213c0bd084d473e94080de80a70eac90f928126f6014a2dfc5bf0dba12bc2b0856308da14a43ed513788f24b72879d2c31f7d429e12d878306ee0d0a83dc06d03a134e63778d38a087128c2e2500f89861b02806c54b0b8940260eb81d30686099417b50058dbe3efa234c4690a5d400e8939041050e43ca7ffc47b28353fee85390650242433a7fbc61b07653fd60d18ff3813a489a7f6c7650ea617e27f5c48f27213f9e0b7831a9fc7151c25485c29fbf11fc90b4fd588fe118a621c491082a310a70fc53f1c3d3f4e2a383c30952102243bc39310ed3f3e41c81389f9b39b402584089f9312449604fc58a7e4a047a44fc38d8611027dfc78306ee1f8a7ddc25b05413ed63f894f89f671b843934873a47e04da2dfc7f10dba12bc43985bf0b851ba637487da9f63167c20a80f108fe3a5447585051f5b22ec42e4fa789621b027d0c78306ee1f827cec4151cc93e6e3de945923dd3a1e12d8e86820b041412e927d056e0b827cbc7650ea64b0a7c9c7630d621ef27c7c4ad245d3e3620a9371114614142204f8986ca36a27c2c077037d3dfe0248f0a9ef70fac1364f378bb63cda670c5f30bde0e546704f7988ea1c6c2374f7583460d0a7b8c34306761dfc1824b5796ae01d45534f6d80a2526a7b4d47f07653d96026824e9ec312b4a114f5d847a0c6a7acd52306253d560b283049ea31e143bf91ee93bb277404482aa9e9b04640354f498a7e387c9ea8596887b08ac11782c0887310e42a9843c9e8b041412e82e09dfb08f416047e98fd23bf2755c7671d553d0e11e82c69e830fd4a054c9d993a0b9c5984f3f8c3a093a79dc6810d6d3cde2f286b69e6b20241c54f31878e02242064f2d84ba0a92793c0f108c525461b289509e43017404f4f1d8fea0db4a064c9985ce326278dc61f00962b0278cc19321213c5e12d82dc9e27177c2f686b69e230f1c2074f0f8fe60e1a786c47b280d040608094b09e1718841274f0790be4dfa781c3cb08e93bf63d087ba9df312cc37093da9def0efc74a4eef8dc211ca775c119004d27764ee82aa9dd3091c1634edd8d3617e24eec9dd01413b563f9837129f13b461b48380993f0b9464f82e29d9b0db43f9951296df12ac5b74ecb88f6365a761c3c308493afe03080a29d7312341cc92230b593ad637787e30ae63ac623884750786134a755d2d90a825042753c495280d3a8e11583109637123458d44f38a8213ca74fc19326813a662a384a925293a5620a80f111d651bc2314e93a26e0d4c8834e918cae19849734e8f84b624fc15982dc9d173e2c7fa86fd20053a1e11e82a09d070e4c26d852e9d03033c06a80269ce304141328e709cfb144c29081d29cf71464a5d426984d209b273cc1a100d539ce118822d068139c61e3806a9cdb103c2048615158139a68ce835723792c9e24b849308fa2c9a732c4d50b0622ea730d28907bd2dbe37094ca8f971b2c3e5931d16dd39760d18c4a9cb30ddc3c181a324d1395e18d83110e720c1a4d1c113242926864d089a3004d39564de89c1004d279e0d0808703a107f60fe81ff0aca279a728c10d095a5102726c54709521712724c1ab06ea07fa722c10d0dde11ca721c4b10b8a145c28d846f0aea07e2462c583118917ae2f5822d045e)))) (q (q (ReplayFast.packedGroup 6 0x26665eb899b13324ea44a392cf25ee2a9c5f25629824206eab13c4cf25ae134205cc0b901bd589626e8304886b10d437a83dea013068c8045623833e07e2b10d095024240c24a7c5a5129d50160d0921a884f109c2bc4c47845a08bc17048d9833a311a426c3bf0b3614f426a81730b0a50140dd8741108e213446c88b90ed64eb43238790a55f191c95746378c6e25541fc85430771207e338877b103d58262a185912c194d9e0ee81f8a087003c1834b3186d60c1a4f6c3bf090a03c44f64b2f8fca5292596c2072c092c962a89366962f4dc495284411613142c3e24afb8ef60cfa577c1a3067d2ade2c5904292d3124c2d84967900e0e2a298c531165a2bbc584896912ce2cbc553c549100e1634700875b2c12583242cc80910b114c6553853116620dc45844aa78a622cc49ac8b2e817f146405f4531ac422bec9d48947259e1dc41b1879f161225a44b393970b024bdc55b8aa706de08140cf8e3103fe02fc08d85310a9e2c943518481162d58865978b092c3f0da494e561d86d2586e1028380abc357840ff56198aa2068c3bd85a11c56201c1098e1b28765814aba93eb1c46157c1f7861312aa0d0414e8670a9af1fbca6b56178ff60e2a452c5511149585635587f71bf5584e4a087c6ab6b08f429182a283f7081c2a581fb2b694b263bb92c8921324243d386cc83f702fc0fd561186ee4d62b07d5cf11d958363dc87930f2a18dc7c0535b8342021c912469d8d3a1eea352c6a50bf1487e90f935aac17162490f8f48ac131d7c66e560781a6036c01355bb83564c02a03c47b280e56ec476530183f64c041005291a52216ca93fc7770fc1225e26d84dd0ada15bc44b4b578c1649fa564cb57159201dc0388b1696af2d5c5d140eb8cee03aa1d9c3f5076558162a585caa4ff139c416927f0e911d16273874510593b967728ee30a5d580e2f28670a2130d441ab9108ac0318ecafe55ff8d5a1152afec3bb04da019c29755fb802a003405155f985761c52afbc125212957d600a800d013d1b2637c86c8abe70034159824cabe309cc8f0400584b2001411355efa7664e9c20455ed8986151c2e155eb842255daaf4c3672a79579e0ed81f8abcb046c1108e48a877084cabb4e438962390a43bc0990a9e163c1d292bb0972014c204817910ee0344a1d47cb88fa1f2a211c42308e9522e23e948aabc71b2cae753b1a76216c2a74c22b045a0a8291ac5871bad190e2c0864310a623bc2d851fba4ee093c30b840ca3e7082c91a4137a9d204da2e9d1f323f508a62e98228a5d308140cf87ef0eee4ba2af0c551017f075c0e9805d008202faaefc0432bbb185c12755db89be13640c551b7abb646dc37d91b0abb71bfc37e91d295bf067c1028adeabb31ce418155d7833e2d9a0f6c19b06c207b27b2c30f1ec9575699e8e1eaba7140c28683e4a68715149a1421f84f2087aae8c19b07c5573e9b892a508c957361b687830fde150ca6b55658ef21dd42fc90492ac9572e8d891c1050a45faae4c9ff0ed1571e0308299014957168b9917b04fa45aa8fdd0e921da0a4c87851f3a3e60a248fd51f3a3e6447aae1c3eb19790cbe3b8832eab832aac39255bf833e081491255bd8afe12542d855bb8b3615fca6055b982c60612adbc4d909ba1da274cc66f013a3a62a67c49b299d15663c187e288cb119c232850b0ab1390e0858e43041615842b2846f2b2314ac0fc54f98fe653e2a76c48929da23b4ac849df882a11fc0788587019623ac466885d10c222f441e89deab6b067c10381fea693131ca184e11a692076c70855b38a921fb42e355b18eee1fac66b49d982e62762ad7c20f1cb956960d1877b2b4956b63d087e50dde5292ad5ca212b53068cad3c77b1ce5569690794d105b20b6c1a150f3a5ce43caad1c6630cb24b9aad0c7f7255153b69b8923d29d956462d882b10aa65642793cf9b11da3c9a909c75d0a86484a721c20b1c85543e1b8950e89d314cc27448c58a6a23124f3c54f13cd527e2ce949ea88b1644a22416d845a05b2a23c53d288d48762c2921ca6c312149b053e38fd64f8aa13c535284d501629b9404a50711e4941466788fa199a76ac7771da953e61b8950f0dbe53e43d487290d4a4c822ecc5d90fc1504e1b280f10912504aacfc6590f21504e57095432825563e29c958eab3b142c3e6558f893603c4ac7559b883e1a22accc75925ad564e2a19592ab2f19bc206559586161ce43b45487877a142ca438474ab271fec3ac8bc0979b4a9491e879f179947e60cd91f89e4f03c4244958b0562154c27f81eb28de3c9aac8c503119b03c44668464a9d703c4244958b0b620d7c47687e3247a4dc436194eaa8531f741af80f1091250a428184ff13d955f6a2b957cab1f0efca09558daa9a01141dc861f0f2d551e24d9546ab1712242d88f9b11d9562635684b708ad1bb6376847483cf12240788539077e504c0f35587890e16c2ac2c6df0d99548e3619522ab0718843b45581858a3cfc160557f8ef21e62abec8ed0b614ace95985b09907148c1554ac9959201cc641557b84be0aa2ab8c6590f314bce97981baaadf18643b4556d8dde548aa54c06d27f9365e20e8f029b0b52a46cb8d84a9531264a5441bf80e206fa667c49f199d543e3f9950ea3f31dc48fc55678a864b6aa61d4c3128d478e03b91e2837f0d1c0df55658cbe) (q (ReplayFast.packedGroup 6 0x35c42c0853b0936125497b8d571abe23bc91094711ad656646bb41b9812a11dc9818d76812b35440dc8a31171a2bf404a858b107227846b285d9240a0f846ab80732caa08342de8c05032642449b092af28c527862c584a307c217664008d7687c3048457e8a31171a38842e48d6b041a4a8c6024095837204845188b8d15fa357c06589e11ad6025429f83e110a2215c91e883d026a595c0748c05086e4a6ca428d6506be35e43fa86ef16d617621f0c3e1267102565188b8d15fa04846af89e11ad606e404a83e182de345c9a08d76812b06e457e8a31171a01cc6ab85472cae30141f0809493c305cc29b921c907328c45c6853d1aae13c64039204886f032c56b8839238d02565188b8d15fa01c4634806d1abe04849518d6b037210dc065933910a22b5c6b284a909ca3f4c1e1809501be13c484743e195fa357c065858714622e3409092a31ad6064c0dc80e911d621744308853117a20f499c813502de06d42cb83972766485c8f690a88373345c0908a31171a35c42c0853b27f623bc91094711ad606e46af89e107c205bc40a49e1824228c45c68d710b0214ec9fd88ef244251c43b08d6a87c304845188b8d1ae2160429d93fb11de4884a388d6b0372357c2c788f125e222dc57e92d71aae01cc0dd850d07c20e5c423c54325a120563b0956683732bf45188b8d1ae24fec09085810a7623bc91094712ca235aa092c01501bd04865188b8d15fa1d040dc8c050326049442380731aae20546b8858127f623b4477923d10a623ac0908a3303c635ac0b7854125b216446bb481595fa28c45c6884700e6355c0368125037230143a088151abe4e147069204902b28c45c680cb086e35ac0b98537122e28cc1cb88511fa62b5c6b244378196161c5188b8d0326359c70f839702de278499c885d10ae205447588c11aca03a421b84132411211e09281b9180a28c45c681930e822bf46648d6b108e357c2c380cb1faa359c70f839702de278499c885d116a212442b881511d606ec4608d6501d214f421b8fc91aae104c9034fd5824a06e46028a31171a35c410c93fb11da48f494d835f07023542423cafd037230140928cc91ad628c45c681930e824b5c6ab853d108e06ec0b7965c908f2bf40dc8c05024a33246b5874125ae28c45c68193108e4bc491e88f1212223ac9fd8d6501d235c491984a31c3e0f2ca2681b6999328c45c681930b0a05cc29b81bb108e2124978923d10a64884478909114664ce49db93fb1aca03146af83971ae210742ffc58b0946114a092c1b9180a28c45c681930e822bf466485ff1ad605cc29b81bb108e212491e885311d6049451945ff95fa1d040dc8477146217fc6b8853f0b1217142e18e0d900e085a664ca31171a064c039812f0252355c475885d10a628cc6b585ff25ae35c46af96431c3d28ce2c2817303c506e60dc847719922bf46a88d77146635c42c6820d10021722519c11b2a0928be3bb8aec837306e46b58a2f1ae228cc6a8820d1c1a355c5188b8d02e61d0440396550f26162c3238e3d1abd38362a39656946728bc6b8874115fa28c45c6807300e2355c6348d51100e519a517d49b03733324074965b023606e22ffc49b092a593a0dcca31171a35c429d874115fa28cc5178d652a0a589c9fd88ed11e223e49b888b725e24dccb2f816f1c1a357c96b8d5700e655641df93ad299e04d40dc81bb0832119c14985ff0c52193c0648191032a53da706ca31171a4fec47c937311de22f4476937101961054b228fd51c1a04d41cb83bd1aae01b42a08408acbf28c45c6950527f623bc45e88ed26e235943a0965d1abe591470683971aae150427c565d8e82559ab2dc53f2cae3542b2cc20d18a5595e1068c531aed3f265188b8d077a0f0c6ab853d1f91205642b88c110aa22dc5188b8d2c8a357c96b8d570a7a01cc2428814ac8b161c0658fde999333246a8820d2c8a595640396538a92171ab22c20d0e8215940fc880726c53326b298d6b15fa35c4b228cc8a93735ac664ca31171a05cc2c0853b0b5a23bc2cc8d5129363322b29cd7115fa59145188b8d0b0214ec2d688f125e222dc3a096511abe4b5c6ab8073288a35dab28ca31171a160429d85ad11de214c99c93a31aed593e6af92d71aad593699e92d89067084494b4813a3de37ea07cc813106603e2b22d6450936355ab25c5511c2128d61e783990922426ca5e914e946335445188a351aee345c66485512aba3804b24c7790eea47bab23c09103a94d0e3b09342ac8b1254a82920f1abd526e91084ed276e1d04a4d564382de4ce2b20c35f2aa558fe4aa8670ac7b01b4a4e4137826e16c2b1dcad710a1535e1b8855129ad1b9637294a68dd315343bb93770f321d7c3a795a30dd10e9e2ba856509720e9c06b8452a937214c1cb81e31aee03149e7889d1abe35e4215949aa79f164c35a93cea5bb153420741fb833e07ea7b2c6211ec9490629783f303ad17463bb92dd2b650cee118822d067500163178679000916ce93c9257248217442d956398c221adab1bc58f074a1142b1ac5490b9558ce1bd811b0fc615cc2bb84750a560802912c09d244958c60ce8177256958be16081b2ac5b043c1678ce297b3382c52b499996822f5c3fd930b0f422fac4cc959317b158ae3b3859110024d047108d670f6e1ee40c1861b088e1e941db931f0d75) (ReplayFast.packedGroup 6 0x22398c5bf199606ac5b38ae507522dc497b8cb926c21754038877b06d60d0c13288f926e627f44fd873105ce539409c8cf301d2392448e8009001a4cf440a45bf93ee341c2df8be907522dc4674c36125f51fc64fb8d068b7f16fc65c4731893e124c243849915ca33cc67c8c4f19d116fe2df8731041206ca398c5bf07522dc439889f71a0e4bdc47692a523fa06ca398c73103061fc46748541075634063b084f88fe30f3c2a187610fe11cc62df83a916e2065c68085370b0a05cc4fb8d0725ee4d7466f88ed11de23c42ea8741254a488497881b3214250540dd8ce900da0e648fe8cf301ae1cc28fec9fd13f64fdc94650a19a0e34048f588ed254a2bb43bb928c8b7f0ea45b889f71a0e14ec57281970b024bdc47788f124424bc40df85d50b7e34040b9941528e24c640dd83970e8252a467445bf8b7e06ca3f8d2db281e13e22dfc3a916e227dc68392f711da4a943b0854326ee4a32211c7f10b7d0ea62118be90366428466589f71a0e0ea48f588ed254a4ea49748d0ea14306cc211961d17d1108e0d989f71a0e0ea42be907d1a1e27f44fd928287a349043cb43a987a22b944fb8d072a3e2fa48508cf3092a56f447683a915ae33e21d4c9f71a0e0f44572951f17d2428467995bd11da34048fe8ce90a8a13641d48d0f28ae332c0d1966687530f44572951f17d227dc68390a119e656f4476923d1a0215148fe8ce9078613644a78ccb0dde066ca5193d111de214c4fe89fb11d603a423a84230ac24c8499c83a928f1428668091fd214233a2a8fd51f1a01428685092baa3fb0f4457289f71a0e551c8fe8be92a3f06cc0cf8545040a42840e95519830213e2946d3a91a1d47f64fb8d0707a216044fe89fb03ca47f410e928d2b9a5462946c8ed247a27f44fd8ccb26fe4a0c68751fd91da48f485085452946074a850c18119710f460d983d1199627dc68390a117d24e5c687836d2aa606ca1e8d0a117d227dc683858128d20f42850d5d703650f462a889f71a0e27ec8f585af0b62340429c8ce9013221dc679849308f6342c1e88cf898ab060440a4b418a92200c49b49f783663154403820d042a084c5f4800915ca2dc45a08e212cc2428467489f72a3d428629e931907fe212467c88530946597a62ac5492142315440381b2a14342849a4854925f233cc1e781b3100e598c94685cb09620e64b2891fd22a5315657285c70b163154679566182de05cc65c8d012cbb1d8470f551fa40a342c254966919e5528e0d1819f2a3d4286b30965d0366528c7138ae5270a528c0718e27214233ca21bc47f086d528e80793850a96130c04c81d72946073a9b4c19f021207e2232c46526d1174640385d0acc359840d956678ef64f42b30d6612cb94286065880721415986b308807262527de40489f6acc3151c6298b710a8e314cb308be90326151c62993851a1e33cc3fa85cb13ee599c2548d0b2cd3277c67c56618a8e314cb3088072ccf2a845725665900e2a82b30c54718a64e145f4966102e6598e9468d00acc32f34428965fa67233cab2ed29719d1596e99c92cd26312666106899917d1595e1059348a6c306ac3bd945ca55f4abc9b04b4183262d04ac98b70aca32dc46858d0119d2199c67c564fa52e4e84004563bac764ce296ec549263e130433492a90b121e4c29492dca63314f498c51fda3fa50b40e754638a7a01cca315627845a08ac15154ff8032007c08e8c46a5bb101c96e861f29fd570e40b95c29cc314d41cc8479077e39822e8c21306e217427a0ce211c3e359c30a804f1e820fd425d8670ac1f100c2694325872e164c1925605a1f60a34872558f86d20e220f5c0f12b1e07aaaacc7790ca61e62a82c7790eea1cb49fc872a9fab164426c947b0eb24e843c988230722185402794410a4a1de43ba95b90bf23e047ea54fd84120e22a3ac04128e953de05b91dea9bb16442a1875916a5535e1079328a99f184c96c4c4b841e312aa4dc0970439519e00d8025035e3a0aa1ec7770a9a568c3cc53b3a3120a248c153418972115a96cc77724fe53743ee49098eee2424aba52838eee535a922c009071148ae1cc9282a40f0a1c87251fd809e0ed28f6c44717b5471e26c947b0eb24e841d587b72b7249bc27949f793ee4c7c2c4800893b314dc4ec43d18cd20f420dfc53b032e06fa89bd47b0eb21644a3f943c96c3008401281df29f92d065b0819b168138f603b81731c792666004820d13313fe61089604909b01cc4264fd5a4de1ed27e4c4491e8138362bc87a1245535e62a292d09aef0594013482d807620b2493d279124d35c618e83068d1b22ac3464d6b808a2f6a6b2c3cf0141357e04b91fc9aaf012c7e94d51821e247235fc19f248a48940eb81d3099a02140bb86be9a2f1dec9344cc98302387a232c8651292218446580f10d961192634c54709525434a654c0590ba07aa2ecc5d9118922b63ff8b6c9037042472446318ef615449e686310f2920363cf87c88baf0e34305839f114e22b492d87430bae1ccc40d880c971b583c6474b6b8df21c0c7fc49e18f46516204acd77012a27846b8858d0b7a354257ec75b047127866a889e106de0dc460293971af127861c187fb1aed20e602b8195037517664679371226d16f610a965487c308241c041b98a861d849bb41218b0a51c204ac09502422bf45188b8d0372))) (q (ReplayFast.packedGroup 6 0xd640c68419082a10a40098597004a061c2d0859b004213542c187cd041a085406f894d02e611fc0659339211e21442dc88a30f3a2d823e6c4bb00de0d642a48013004a008400d8c531caa12ec0378359031a10642a48c5315c64b2c922858309aa10542cd81731cca23744a088d3118a213454a8a9f14721b2c1b187710f9921367158a62883310542cb85490b36262c4b98ae32cb24914965899312fe39941b187712c25063625d806f06b2165c426818d130a10644b9484d936629ac20cc20d19ed063625d806f06b2165c20c8013004a061c40385a1072a136c01085e9003621342c58d01240a5954050820d03be25345b089b9135605cc0c687a100e638344e286cb204d21362a489ad2cb229ba20cc8070a92166c00980250042006c10a85bd25f22a842b289ad2aae29649588ae309aa14dc1df8a27119229c21acc549134e260492285971446291c1ac8a410832257c2bdc20b25f110660cb8a531a02293c245854926061fe425a884d147d0d662cb8a4709aa26040b985850a92491401285f3060e004c0c3859b004210a420a841912be037c0659339211a0d64428441984160ffe94b8a5280df12ec1c8806f083251ec2c693030ff211dc2bd8981148e0ffc4af95ed098e28fc3338a4e87ff0e44a3d8a470b06064c20a83ff119a1e743cf86c3165e295a2bdd2970b1a0e44a3d81e50b4208545b0879d0f4215ec39885310b0e0ffa398c4150b36160c73283ff10ba52144b8457b882a166c4c5894b1326399442e8ae08833294c4c88419082a16842bd8193100e07942a485a10eee2564a338563298a170c3618477119a25ba2bdc021004a07940ef84db259633842bd83ff12dd10662cb880703ca08542de93491542158c4ac92cb1322106439849598a9216843bb8f1d28cd1cc65438a970cce299220cc4150b36521442e88611cca232c53f8b6914b90ffe0c98fb080df07940378a6f14a606362c585490b42136c0128021100e077c670877719b6519a037c1e50a92168425d859b072251ec94b858d26061fe4037818d097a48144a5895f12c214c40c9853d077e13545b087a112e2521442f851112b21dacaae418d948208544b1406f8b1a0e44a3d81e50b4212ec2cd8013004a008400d818d130a555c0c984d50a6e42445b0885d10be1e742c292a302e6488497888bb282a0ffc0dd8419006201ba0c6c7f9031a48149bb81932122217c9788a7914c21cc48fe4a79a60611dc2c685a10326424442f92f101e207945b0879d0f42119c53c873114c9119e432894910c2232c36583652b3a119a9bbc7f9240a0634078930308ee16340f285a1131e260c1df8b610f42264c365951115c14b2e3cf8a9e95a7080c569528d8976121c4c78ad98976120423b8ad9155a298a8fec39114fe51ec54a4e2b89822ab2530cd01240a2982680c54910062afa668c4c5155923260cb88c9275129ee3cf86cb0f9129e61c88a8728f62a7a53ac39114e929de2d281b10722004c01287a128f61f945b089b3030e16340b9821b21c129d6548947b14f529ce1bc935894cf1ddc3f592ca94871d0411c45978722004c01285971ace28a63b081849423150c3bd8e8292cb150c68044bb92ca290a0c6c4bb031927ae3b085452a3125964b28a10935f0a7caef496594ee27ac4b289af251a29cc2c2875b266238ac53c907d14e927ae4b289af251a29cc2c28391002617cc0128a29060e0d840cd8a770eb60c540f4816f030e217446f8e2710a629e453a81e319a2031453393cf13d52596946937912ca29dc52dc0250be60c1c009875b062a061c4c3c205071525969bb89650b4e004c00d877b132e06ac1b591fd130e0cfc2a4854d05e629d452d80a100e6126c83384d1266e29da9bcc7fb14ed4dde9538a76a6bf0dbca7e52db8412206a953c2092c2d3346668937ea51b0e44a3d8a76a48b1dec8fec5a703563a0a8f6c16f2555471e9af81e8a26f15bc2b4852ea0bb15742af895481af14e482e408f81ae023c0ad50a18b16170a77bc19328c53b763538edc91d316342e1483591d2220a07bc831106a033400080f699f31884aca4cf38e0a04c417845d78cee557a037c06f0bad332e0919010997309c443a4cb1a05e0d5c8194463877e0e6420a92a7277a118a657c53d0732032c0b98916995332a41c8947a9953150c89b4901a7364de2112c2250c5e24025c6c22f045a04241b782dc96cf0a148c34ad3833e357a4fec6cb162d27de24386cb17192786335872c933307e42ba92de82d706cc0b581e50752266494b416b82d60ea44fe8b670366389c10a89e11952389c10a89e115a632e4713858d042a20044fb89e1033611dc004853f11ea2afc2578cad195e3bdc6584cb9842a389c4f0858d100227dc00485a12c9e51ec3ac804f238e47b43db4b6793fa06cc4ccc3a91c4e26624fed297075105ae0b583a88e171fe42a4870a93f7046c9c649e1842e58ac004416b836605ac4f049f78b92388400449e1a52e564c00449c384e6468a0b5c1a31c4e16342d0832b0ff2569c4cb877b14064f349cf89c30cca196c824924d1f0205ac26f926f0f7524de3a989e08fe31fe49da473182e64c622dfc77b126d0ea63f889fb13fa0ea42df8ccb16e21cc45f492fb06be06cc2c0907d1a1e1fbcae692448e6306cc2df8ccb06d60ea465c877b0e62342c402838910d6) (q (ReplayFast.packedGroup 6 0x4ce406289d70e824f3c50743e393262a4c244853b07224fec4778a1f10a6252c99c890d14e22a7c0628a050eb64f3a0f5c0f300de12ec0f583e31082264c4b88a9309024fec476923d153e1fec95393831389252e1c8816f02e6259454344818902121c5328cd1152d237626d83930bd217849b1881f0f25210635183e383d6295c079898100de292c529935906be4bec1bd8a7687c30e4424083e328f6294a0f5c0f300de12ec1c8879f03d6292c4c0895f0a760f844d3884114461dc41b187cd202a293c5298ad919a251ec1f18a3e9083169c52581ab248a28442a68a3f09020f8e523853b072205cc48687cf10820314454874114a64f3c0d943e181e607ac4c0806f11ba292a0f5c94f12960f8c0f587c101e601bc25d80130bde00942f489610de20f844ad894d12da06ac92285a7090e1b2c508854d0a62061c268817321c50f864ac83e112b2004c012802100360e0c3fd8e5492b3004c0128021003625624b0c013004a008400d89a512b30dbc1b489a0929f07ac1d0894b87c601bc4b588d313690f8e0f5819307c650740378a2d11bb0d9429d929b247a21944768949097629ec8f582b115b247f21f1c1eb290a21944a4806f09761f3466c8365100a41f453d8a8883d703cc4a580f303d625fc1f1897311a708241ff43e386c603cc037898d03360e444c8928d28f60f8c4c541eb81e64b6c4b9806f272e2632079c1eb01e6233610283ff86de0e020c6c805130d03ce03787cd01e6063425d88cd11a603cc46683ff00de06343e684bb11ba25ac9cb897091bb522443289492752562c54948d3936a25344e28489061923360f586a38fde17461b8838287ff0d841b189c483d712ec03780f3031a257c0f589a7033e2f6452584890f9a0c36a6193a883d7292c1b08f2681e706342a8806f0976008400d80f312be288c4cb9245134e047410e8c2e81e7063403780f306d20d7c25d8013004a008400d85d1145903ce079818d00de12ec00980250042006c1868a2d12b60ffc40295b116e6261c51d8a2513420d940f543ff897601bc0c680f3061a28b44ad8489002617bc01280210bd2006c51888cd13424ba4102819f14761bc491286cb09a24562186c1a31a2d03ce0c68551002617cc012801b01e620141ff89870d46068c3bd87c317820cfc0518305061a0752351c5e900362724136895b00de28b425d8013004a008400d811d13421a8c1b28ed514751a8e078848921a2432c7cd827f04f23f3a1ffc0f3100a063403784bb00260094010801b06be0da4516895b07fe14b40cf92a9134207ac51243ff831a03cc1b4895b00de28b41af84bb00260094010801b1c1628ec3cf86a301462ab425b8a2707fe15fc20a859b01e23014a6484fd11751a8e2a88013004a008400d81d7040a26840f58a250cd22f72079c18d0aa201bc25d84db07261a8c544896b145a122c4a7924501e62a4c4da835f08c91a8e0c685510976004c012802100361a8c0798a311392256c24582e7119a26849748205033e524c0ff8a3b00da03a436595cf1f9d233679394ed06ca1b0c51d884d8fde49fa079c0130be600942f081a3132e1dec19f830500fa093407946a386be12ec00980250042006c1b485d192b63c9c1ffc36f1341063603784bb031a17441ff86a3109a23241b48094919320141ac484d841e21344028388909b15442f980250bd2178404a81a30ef64aac19f932d060a0c3433887968d471544ad7884d14610ffe25d806f031a083c1c085d1097601bc0c6820f07fe36e41b88a9687ff0ffc2e886a3119a2f9c8fe46a3897601bc3e688c906be1dc43cf85390d4523361c88a5d13d628321ffc8c90a660d7c03784bb031a1f341ff879f0ee2234c04c950306de2332469c7710f8214cc27087cd041e154425d84db004a0084a4981d703be149cb0b8ce10b2a2b54a8188cd93561a8e24086a2919301bc25d818d0ba2083c6dc8a8891172014ac7484d900a154466b852d18951f362c0858514e917463e685810ba11f36426806f0f9a2a4a2e8c5d111da561c25d484d8ba223b403784bb031a083c2a8884d0b0216ac704888b082a23240d19245265a4e5c4d548c9944a2b54513488ba752121c64786cb0b5654fc20a93971116026456a95bf03da30a2445c39114ba51ec531484d841e585c54847cd897601bc20c818c8ba301bc25d818d07fe4a942add64114f51066107838687ff01bc25d818d041e07b454f83878fde0e1a1acc20f071507b61079616831b0e445258a5328f6291c2be818d147e2b545f38a41149e10547048a5711be282a0c6ca4b0722294ca3d8a470afa07b491e92a506b206344d343598aa249140cf8a2327522f620f6ca4b0902222c523418da91241f451181a317b101be25d806f031a07b44af883314a507b60f689a7040e0ffa0f6c5a1132e288c2cd839103ca03c40f6886514a651ec2c6930316c2291c23b879d0f4213542c28a570ab6119c20a8a4f1a0229020c6c06f100e50ec2b2858b031a0d644d688072876162c2d08997144e17446558a7086b301bc403943b0aca063471385a1132e12ec2cd841506b217449658e6510ba250420c94891471106600980250042006c4d093a913890d664038e151366201c70a85a1132e28ac2e88cab150d06361b78e3080df152425d806f06b2165c0c689b32cb22a0a0c6c4bb00de) (ReplayFast.packedGroup 6 0x3d1c1428f5f0c0608dc43888e7122a21bc418822d09b6136426f882d008a0ee41fb940d125a009c7ad84291c8e02ac09880cc905b00bc7078f5f046613647ab882d1c8e0b0400481c917b30784752482d80723c8c1168bdd007e05245ec8ea5105a0f3c1eb8f5b0896132c7b7482d9e8e0a14301823710de22bc01c8f23045a137426d8c95105a3d9c7b5863f27f100be7af8f47050a08cc26c806d0556175401782c107b624b47ab464f97ce3d4a02bc3cf07b60f747ab923f1eb500be0178285046a21bc41480391e46325402b8f6705b239fa02bc057024e01ea1dcc04509b250b41dc84290c363d8c38195610c9d132e2b6851d0b82132c7bc84d2988f147c2898796807300e41908f4b09ba0c7426f8306807309cc01c886d11360d2a01cc03904e6136430786091eae3d8c49695791c8d00e6af88029005e00e47078ea5185f2f647694c05aa9a383a5f3c3511e952f7601f84db09be02dc9444bd989b2137c0e4818696e7136426f929496d33aa40da8e1296cb498c7b292d096af09241894b3188663f62597c4311fb92ca624d849f1b692b7629a932695b32b6424b849316312b66589849f1b652b562b0846c959f124483a4ac79b0e0e646d04aad89460872550c58b0b1a553a483c77f120d20460b281868ca317f4314881128a2194254bc03b16ad297652e94f8951316049d8497d8a6625f253cc7f71951023e25c808e94ef160c7304a7590064b72537c537282929b629f960a916315fc45841218a6e0482416c60b1059299602195c694c7160491a4a6199f601ba40cc2bf1031297e2c7921294bb2b1c0374a5b95ba01ba52cc5932aa9290e2c9945a9477311c64f4a318a7a5112515c59b1f19277600589dc945311fc74a4a2789b63382512c583267d286e29c9380943316247e24a158ef218ecaba4a0fa286449c1488a0d0c5a4102506d127228609e48804389840a0e22502c5812a812806373868893e747bc7a889ed84ce0d0a4ebc60923c10ebe2c783ae8e8b182c3a249c99392275c9008293052241524ebc9c920a2460c14a9188939327244eb827b04fa41aa4ebc9c920b60a0c8d149c984f20a0413f906093871e2c4d6c9c3135a571413c828122ed270e4e193b3050a0a348c249c3a2d645a4149916c935b09c413b89c28d1b11ec59443a38c0e1a341d149abaa6626ac37c86fd22bd26ae89086f5223d2686175926b24b9266e11e86709327459c8ae86f722c9263e3779632812f025ca4e498581b21ab425f83e10e4e55340aa40f5815a03d497a49838aa20814a4941758316009c0d0893281931614064817503c523a62c685c911d225fe2a5821689eb4b4418784f492fb05cc66f46f1833e1bc24bcc215269125d629b858510ba4884521947092e7122c23240ef86ce1dc4077937e8af715242bd497185260a34822496d86be26924b5c35f03d1258e32593ac92c30e4400980250a86163c9688a290b1e27fa240c5a50901253e0628a328903227424044bb8b220e440098025097613d228cc51911bb0dc47da47318406067c39847ab8406067c99644bb89764b42398c37b16c91bc61018b64886b121c64788f1116e23bc45e857d0a720efc20a8399086a4d4a25dc767030912063d08b6087c7082c50043e1897e0364aff42b1896e1ab4b1b41eb8406206a079c20b2445039e03980f30a9a28fa037c0e700de294a079c391072601b40399597147d039e35180e680df039c3bb85a503d603cc03784bb26b2529c1af86c30562292c4c69331113a28b44da9467032e15344f68a5e8563039c0f584bb294e1b0c3f287a10eee3814a1492c9134d039e24083e10f5603cc0738991130a380435a897881cf12ec03780f303d60f8c37884890a760ac447692a527522f3424083e10f560e44009802512c2169c073947b0eb61fec3988a5b030e4d8c18d88dd0f261dec1b5829b0685039e08f8013004a006c51c924506d606ac2a1854d15f62a0c0c380a1129e05cc0739029100a13424b0c9c1135a266c4acc6b51c010f8652986f101e6260429d81eb0976122403783e3072251ec523857d191e504c47689a7254a4ea451192450a9a0f8451f47ab8de212ec0f584890afe03cc3d5898127e223b4952806f07c614eca0989a70852047c009801b2752288c3bd924503560dd419f93610a9a0bcc04f89cd099601c483347ab8de212ec03780f303d60f8c2bf84151c1212243cf859b0f56263c9f888ef1cca47f23d5c429097607ac378848900de03cc1f1811f0026006c40287ab295a1e4c04f8669099625644ba898300ea42024acc79f12c11eae07981eb023e120425d86f1100a10a403783e30f3e1d043b087ab099625644b0c53b09123fc4a0349598afe262c4c188b18a663ae23d5c4810ec201bc07981eb0e6217cc2f787ab100a10a4954852511624c4c2ca8b60916322c4567494f932201cc5314731872251ecb0a80091b711bc624084bb00de03cc0f583e3023e17cc01285e11496263453a8a911c021d6c3fd8731136a253c536847f0de22a2499b9615295a2cc448046f1897617bc2f486f30d961bc426791d8929f1ad44f947318f3e047c570873108ce29b43548a8892971d8496b4841a21244aa233c0f10f3e122c233448180de286450d80f312fa12ec0f5806f0f9a12241c8947b142a4fc4477922110a614ec519812102e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba4632834925462f122ebc1e11d650d2e000800709be395c28f85210695173676084331d6d0dfe26e84db298d0d2e16682d1068500061a580010b9a0dfc38d835305ae3f5a2e6c8210696175c18582310a3e144c35c82ad018a17322ebc0c50f362084118834b055a0c6c160882900ae1e2c2eb4829854626b42ea45d79e3e402c07089570bad0dfe410823106960ab4062851f0a2607841bf830b0b9a1ae602b87968b9b15bc2af87bd058a0ea21bfc79b06960ab40628e9d06360b0407088671d92495c1bf8ec101d60d4c73a82db1d650dfe33d86190f5e1ae201ac51f0f2d00ce01a80331d3900064108231069602bc062856d09ba136c2af81e11d7604c41bf867b00ae3af438388290852114c30d85f90c4e18fc750827d05da4a1444480010b9920a64108231069607841bf80571d760ab406284d90a3a144c414842f1d6e50347fb8045081d20a675d823100ae3af438384d90a3a144c41482c1047a3db47578eb7080e0a4c1eb8c7e905333c43898ec886ff031415682c51d923a6c1a9837f036520962178b2e90430d5c410434b86ae0d2c410c1e11d590d2e1a5879b83c23aba1a5c34b0c9f0784762434b8696193c3a4c1e11d41193e05786d1110249cc26e84df0c5e09e4327437f86fe3aca34acfbd09ce3eba328c1e11d39193e6b8925c869707841ab84dd09be3ab4183833106a63aca070c035050a08d2069c293125d01ee1ab8f9880f30d5c70b4059861201561ab8f728073047c09180a300ba39d2017c1c91db500ae1ab8fa8800f00bc782856f09b2137c290855f0a2622b4003804900560c3c1848f4f00720afc11e87bd0c9e016402a8f6f06fe075c0c34055800e00bc782802b009230ba01cc02f1e0a22b401583091e960d446258f52805700ac00388ad1e8e00bc782856f0abe01547b18f4f036608f402c87bd0f760c2c656878b1ebe0a4c3818c7900f23344707803918dd01e67a38f5f0e0600bc78280490456136c26c84df0a3a144c03080271d02028c06983cf1e36101c328871b1ecd01667a3802f1e0a08ac26d84df18f60a4c13c82911ebe3c8c707806117ba3a0473f879b161d0156003802f1e0a206401588ad0a3e14847a7805506163d2c03c82991e460d0419080591aa501e6752805500563d3c29085131c1e07540da8b9f00b31ebc7b74055800e13644968f57005e3c1440c82bf00563a9429085131ed60154273860b173201ec0ea402b9d4a00bc7828007115a136428f85210a263d3c015830b1ed6015402c8f5709ce182c03c82bf103201ec0ea955d176501ee1378007005e3c141158bdd0e2a0a6473f8f5f1e462084493874880f33a940178f05115a00ac1858f6b1e9e015402c8f5709ce001c7a3822b0ade15b426e84db09b21474290855f0a261ef45d983a903aa39f4102820f047a09245ee8c350a62326c73f80f105ce377c6f78aab08e901660178f05115a0c2c7b580071e8e137426c84df1eda24b421484491ec63d6c30287050d2a243c44c8307063a0d241498291180a3d7a02acf4f09b2147c28981b51c1e01547ab954d0f2d01567698007036a383c0a481b11ed600bc7828049115a3d1c2b784d90abe139c02a87bd075208f404f8c9b00c209e479140559e8e00bc782822b000e06d47078bdd1cfe3b4c0a484d909ce14c40958f5b03620afc22580e1079e2a5a015c82d0c9d001e7238bd9005e3c140038043185d001e456802f1e0a14842898007047a090c64f83091e9600ac0eb8b7318a500ae26c84df030d001e7238e0f00563d1c09688ad005e3c1428f851319b60b147a78c9f061e0c247b58f4b0f2e00bc78282490456015c7b380591e4618ec0178f0504563d1c148873309ba136c76e8671079e001c412889500f60d2c02a831d192d001e427800700f620a49ff40599e8e016493c8e7080b301647a38291005e3c14412889500f20d2c0da832117ce3a9266fce7104f64a3a66dcf470baa0a447a74cad9e9e3d2c7a3851f0a423c8c1a08ca984f20c846314c9f97b2391a456c4dd09be0c147a588ad18a70d447a948ad89ba137c1828c53115a327c72348ad9e9600bc782851f0a4201246548341115a0a6caee4c5389ba137c1828f4b193e391c7a78ca91c1e00bc78280491e8e0a4465695dd18a532b6654802f1e0a22b414d8f2306423444416c82d1da522b67078f47005e3c141288f630ade157c7af87030072334468e8d2f195a22b46984cd189b21474289840d081e11247b64ca99e8e00bc78282511ec601244d78f5f0e063d3c1498ca905323c8c3158321134132a60178f051e16311a64fc02f1e0a2f6462dc4d909be502a629cf5f00da00bc782851d0a2649dc7ab840d07b6316a5f3c3091e950ee63108796863f0114a064233879e029a02bc63517cd00e626c8056805f3d3c11980391e463d1c142802f077221b4434889b110e0c7c1744c4b96e63b4a5f3c4dd09b618449f44b73836620b61bf8f6e863f3b4c7a3879b063e39fa3cdc11f0246049c0958e471c1e3d6c01f8061053a2d7218fc2d5045a137426f8f530f3606c41a4831d063e0c1c7a5479b89b200241608bdd16e6383c75281b5069d0ee67a38285046a08dc1dc86091ec500be7a382851ebe180c11b8869110e00bc3cd8f62805f0ee40178ed28773136401e80351eae24b4723402f80723c8c0178e0f00c2) (q (ReplayFast.packedGroup 6 0x466c8d390d32316335617885b311092d9e6b88cd50c5a2d9c8d3827123152d9e1398b669ae345f48bc829104f24134316916e81cb1ffc1c580e5029200242c88cf51a5e1754698ccd522fa45e4148904c99ab3354836828520c933561458cd49a5f235c32b82a1045a22449324d1787260e54236806e997708ac65d824a98a74ca46298009045e29e24b5c1930242233c1c1923d12d52b762c18adc98a71ffc35587b7045e0e0c16882b50e521c94259806f18a533ee0a694b70c6a1ca267ac5910f461d443dc4ce18726338403745158ffe4a8425f94bf0d521452555c6e100de2aaa679c0110046061c75145158a2a1ca2678c59b1f3928162468a049977195c7c04bd7996a32ec9cb8bd699c312cc2374cdb8aa255648249565273d334600b800b031532fe0878410995b068c324825b1ee20d0c0b28e7a993f4bbc3ca4439891e0e6421c4c858742344a1c4c36f0ff60e22484c36f121113ee2c884fa99031dec1a14c7f883e50fa636c00d28d931960e480410309314e32990489897148428f833e978315445e04c2f882a28920b3c01702ce32f24f7c6372b7227ba1c2c7ef07093016602960521ed3016602913d04e643c2602c277050243b25f3c1930a7628125efc49f29e247925ecd48707c92f260cd8a88978b0074a934b738aee159465f4b6b8b26544a598c04d1eaa177c1274841908244241a991048fbb1ddc3ee4b2f8eee0ecc3ee408b841e022c0e74adb83425492423c58f108d2b1625c86b508a9255e35a85932a7124be497828b052245da497d1a3050e45ea493c5490b892426102819f2bc24fba473c7ef0eee0ecc9e1486fa57221ba456c7a10fca1eea44dd49d039e067c10e488d91de56f2414c549100e38da349c607105222ac34948798dee1bfc890487183122044189486f8a9a1ddc3f593d6909f147c34292ee909b359ca048e1e9063081c0cf92b487e315441f8482d86163c2a414c607006e0e7a094c129025604cc80d4129a06204a485c4825a23a40e4096909a90431d2c39f47d18b26115a3cdc5430a5d1d262c793d88e3712c49ed46bd8f4e1ea496192028c5718ac94846b9845a08bc16f4651801651ca327c6ad0c8b036422b463d838214c212ccf6504b118de006944a8c1f18dc33845cd8fe62b6a265c7f5287510c630a861325a10ece3d08d29076621343e88382879b083c0d1932c87671e841b88d288703081cabb42358b4a56a44cb823485db4cac0e842af8c7a0f3212cd2770c42572211dc2c1075108d63d387a90ade16940d18551279a50f4484852312aa18c20fdc1ab021208020fbc4df2c4903061ba81fa807320945988fe8806707dc0a3821c800300e412c8001000e08bc26e84db0a3a147c060868105da00cc1648645070100ce176823b007200cc157823510e2239c12c83b31fa23f2c30192528767096428f856f0fc610c411d80390002001c26f83b309960c7472b44cb84be099c2b88521059631b41008bc888630bb412c851d0a3e19141d9c039018200040038681045e136c26e83818d7a17e2176c0391902183a060c23b00720abc12c8001000e08bc06282c70baa030417683810766173426543b38baa1364265842908620ecc0f08eba8997137426d92490ce6148a1c0c6f90c9d030606082ed83c23b02060c23b0072031416385d50abe183c01982af046a21a444382590002001c117856d09b6136426f85210c122dac17681b319e6494408f882906360aac03082c9070200240488ff3004e52d4060845909963a32307c1e11d910ece30a83b28baf0fdca1642ed82460bb2157c6510073175c01c82590002001c28e851f055e00e412c860f16d63a2a307c23b04b2183c01c86b88baf00e42eb86b983c23af22ebc259047600e400080070baa0aec2eb860f83c23b14760860f0c5217f41a494512485183e26c8ec51d823adc3148f6d24c210a41e794528baf1c0c745434b9d82401c2738fdc855f4bf41574039818a0d2c17485cd04b20d2c01c81e11d8a380c76086f90bad17360f085cc80730a7c02180c50abe0d2c2b682e908b208ec12c81e11d8a3b0475b8e9b0c0e0d2401b890f1226493c418839f079e00e456280cd028602b473a45d7818a0d2c174823b04b207847628ec10bae3adc30383488baf04b448a888c8697000400382bb0d0208ec11784dd09b6148c2ea423b847609e43cd423b84761d221a4c6f90cea10cc348423b83c208ea174c56d09b2157c7b6926107ea115a157c22f09ba136c340861d0bf108ee00080070476096413782af1c060a4475742af845e03142b8856f0ada136c26f851f0a42157c0218061004e0b2c16482b32be61f8c1008eb3249618742e6845917be0d9467a423b845e137426d84d900663a7414482871d7a380c165863b2a9a39d475b80ad0246183c11d886f106203342e68681271109663cd8001000e0b341a58001000e1a1c11784dd09b609642fc82450492185c17485d484b3000400382d10002001c16986350c4e176c1a5822f0ae2137426d84df0a3e14841a18201060e096411e92c30692175c1918c8484b3137426f851f0a420d0c18383150e820ba400080070baa091c35c85d5045e136c26f825905660aba35cc4dd09be147c2908343060e0d2679483511e5d0ba613c82931e71096629085710402136412c887924f2226c44285d70646) (ReplayFast.packedGroup 6 0x378477b8c368f6b1ed45a48bad06ca11923dacc351b7e3bdc6ef46e9820610a401189591bd5040e0818429004634ec31ec58b0b79040e08185308713201c66c41038852008c69d8d3f16fa162c0818bf1041a5952081c3652536119c4148d36811f51a4aa840239392023c01183890c7a040a352c5a72b52265cb25463d9b4206cc1ba8a47148a067c2a8877b0686099c6ad8d2288330ad4acd434599c6043c0ff4103804606cc20c80230712023c4e48da11b3e3534a0f8a47148a067c2c083451b461e7c9d487711a46251ca9d92cf1b02070429880d904064ab44478099097205f40bb810302a507062c081c08833008c6d081b32c2a348a1c4c9c9004636841c485a50b261e845b081b30b261ad43d087e50f6a291437243898c7a30421a2c3631b45008e047802325d2023c01183711daa16043f78e05068a16bc2d8853911ce1064298849f0d4a29f453f86e91b790d16476923d0761008e4e4808f0aa2008c1a283890a62261cad48dcf040a41e44c192450082203a4c3cdf31ada1604186849f1bdd1fce6198c3718021b7e24f830c8b9b16049cb8df11ade127c959948887130d14aeb8dce868b008c0f6853107120d143fd85930aa216046198c37136226cc24f830d17c6300435a81a3279a1dec3dd913711ae18e47c043458b024e5c6f8849f0b6223b491e94892c3e35ba011c805004617344c38c34804720142a895590b26296c01186df272e26c45a9875706891b7e52d8805150a34ca354c0991b610dc62a895a915ce34ba011d079130601042a895590b4e164c52d86a92bb6062c01181db16a6336c3ab8c7e868b296ca19408f868a023c1b886df1a9a0ddc9ac8da08dbf4bdc476923d29123044a0f8da0868b0dc404785a9139218f435c8d4d18220dd4add85770d72353431e8c1103560dd43bd83451a460d0c1338da10eb6291c52146b98742368a31ed3971b45175669f939717e10dc65cc808f93920dc404743b19ada522461a43a3812a5224619408f8d46023c1d1863d2c3e14c41b4833b0ef616a407f81ab26c22bec1a1826504ce34f417d83b10baa002467f807105ce2d9472443b1a5ee23e49b98a831bde326c24f807105ce04ec5ef80c501d2308c100891d0bf215942ba83b129cd18f696d961f1b9d17369cb8df2874732141d18d031be50e8e1d08cc512b235b2047cbb1176a4e5c5a48581011e2e24b0f8bb2811f1e7c4c5898927520d8c3b889472a764b3c5d1863d06de023a1b8c9c90de636d436f87f32a1e0dc43f087a70a521e04a5d806f0d72297435e8699097e12dc2e686151d22185c56480a7209a421c83b90850cea00f41d14dcf9be64e5c61a4db5939236d4a798bb30a76373c4d24ceb99d630049cb8d6e9b9f0d7c1b792fb19d630026dac7ff0d5233646424db381d224726c6c219071535c62c094f51691340e4ac8d028fd3164c35a87e8990b321469f4ceb8b0216bc476923d254a52246754c85990a2df26adc5930d6a1d6c3de85771f0208041dc82cb058534ce66d87a526952d9e1d986cc935b2d9c4d64d2f86da15443f794df165d1a9624f84891bb91a6634c86a499f7036c7744ce18b261d6c5a943b98c2e0ee266ac47500dd32ee06d931c98cb54143c94c53890e573a611c6a1056a0b125d3c7770fc52d960748bde94d703449dc4a6986de2692047c209011e49624ffc449058d1aa63548e00939336346e88a69184627249888d5a939327246e78a69184629ac10289ff174d29aeb0b8dd093ff27fc1d08dd294d327246e789ff272e374a4ffcdd11c0a36324eac7eb27c62cba4e4cdd11b1a29ac5348aa71a651b1e36392fa8e5713d43954963858e0b0494c8f3a89eb498c27a4555a902155442248fb86ca29ea448c53d00ee258a395d37b16ca3c2ca0841d18a96081c0cf81d08b67201c2a485c285e312cc08582f111221cac4e485b311f627540a4866b054d275611782c113a923ee259810b05e21cac9e385b311f6082472191e902aa4c2437094fb08e238642b0804b13fe27824e4c22b04a247a40aa48fb830a319402381548e5716cc4488209021612cc395871d0e264af447d83cb07920dd413689c918b11cae2d988910412042c25981b30d561b8495e88fb0e560f2c1e4837504da042c63d82e105762d9a4e4c9ad1392010c79f48918b664f1c4488209021612cc72186e129f611c49a388fb0e52158428b878b264a27825b1c0492bb927865bb8d1f1a4a3474a118d22912312cc7d94875a8be2dda413d0490f6d195e0ac803f02ad16ce370810b096611c447d85752b210386a6b80e081db03b416e40e181c2314c4ed822b0d560b1406a87ff0f6e4ca40a68cfb027e1ca417885b31e161b5c7f645b381c2314c3ff86ab058a4ca40a689e08a2b01bc17885a302162d82070c0e10ffe14543ff8b628a2b00241c542f1872a3382125c29b05e103863ff80e10716082411588d702d600242c88cf507060d7c41385150b66092c65d865711221eea2d9c22b11ae4c2c75581831f02195c12642f18c764a7a072caab05bd038662980e502d6541c3ff86f3023e0e2c1c1820900120d7c413859119ea2d9c2ea8d2f028618b46b880e122e245e48648cd522dd03860709199219e21d48c340e18de60bc44448885248e495c6d980e110fe03ac2d991950e22464a070c0e1214936ce070908a9ae3))) (q (ReplayFast.packedGroup 6 0x2e263b8931496fb03649e74ae985920a82557cae919562aba5b2c19f067f0dd419f834305f22d4e1328d50969305f45a4407f834201fc0eb4b49848e0c6a573c59325a904be0dd812f14652b869b38026959302dc170483b892e14d403a864b0732539441d83e6957f4df41884a87a5de1e5a542d46127592a0e6558d7295030dd4add426384c60a8a53fc7710b3a4dfc0cd923894fb0efc23c93712835297636e93469367192c1f348fd8a6a49f2359c6b311f910fe1df8479087d26c60be964693171d040904989a44223124c3c58526a2479c537491b8f060de448d493d86f624f4671806f197d24f61bd898f023614b40ff48cd86f60b8a452c03f2bf6037a190c32118ad22461618b630589223e00b819d197922361618f7f058921661d9958490530fbcae1480f8dde01bc9614235846a5292404d2e7294920060b781e1127a52723ffc57103f11fce2b281f88fd316949e695a9132e0ddca678bc085cb1ddc3af874f25861f8c172825f25cd090e1218c828f6b120c44847738fda1dca3bfc4bd21411dce3bb83770fc21bbc037833b07a51aa63f686ef0e3615cca5243a78d5a1c9a0fdc1ab03f604240d683a71239190e0818da08b9b15443ff875b1c024f2c7518c51269a1c7c68b45c78efe0cfa264c6a9292d0f3611e8f4307634e74161418d8342075a081c103031a0f321d1c853111906360c683a2811705f4045410387460ec41e68103136226cc4528bf082070e8c1d88e27079a038429881031392161c26495070b8e4e5c24a880e8b8f35a46558dec899338141d84481988651bc57043b1879a0e8c1d882131e690ec61d887c11b9e37aa1d8c3cd07460ec42a582131012171c2b1950f1be50ec624085311be60f346f58103139256f4476923d1d9a0ec2240cdf30746083c78783cd8746233408189c9090214c41e687c10b0e0e8c2648c351c4e30c4b0f87f289930f341d184c91c4e4e5c65587b51ad1132608189c9079a12042989397074637ac5e68cab10a213246b64481874607b46f78c35079a0e8c107810313921734b3284812c3212c46b68dbf2bd2377a2e6d3971bd51326b218e1a879b2004702810313920e8c6f883cd0992370429880cb1c4e37b461b84932b7a173432188f9034605bc9b992271fea01b464e813a899314c47138e051bda551c476923d2c3e1dca1e6ce271c0a37b46f889c90926161c10783cd0fd2370429c85ad11da48f47688772879b083c7138e051bda37c44e484930b0e13241e6880fa5661dca264ce051be227246f6849309921fec8ae480187462a0c54092831be51fa604c8f60824b002c09247e7a23a455c357c70322a91206403963488cb218441e813487471abc23283a3100208341c544658d5e0e8c40084811c0a2ed466c846489030e8c400854909021fa440789b113661f9a407ce9f19561dacaae8cd91a251fa61d18a87150a2a9c69f44818a92163424087771986557450947e7954e2fc22dec58d0b791abe1d186af041a259a3b9cc37291235ba357c6af0746201c61a8d6d195617446f946838eee552c34146af87120e8a324ceb1099d18f639082c68bab08f459f928a87470e8c3578bb3020627242ea889d176a161c95393110a622e2424a830c8bab262c4c4858716924e5c5da9331171252246b8923d0a7223b45d185b110de124c5d843a38d5e0e8c4fc85d529c219222eac10313924bdc47c937306d64b6c4d285311bde12549b0863d19350e8e08189c925ee23b491e8773074638142ea43a38ff64bdc479892111da48f429d875b1c021e4c34586472c3e33aca5386c318a20e8c24987088ee70ec4a718dce8dd315842b987b88d5f37ac3fd81031392161c3578c31113a37b43748d69275234ec4a089450eb63804953885312421e4c34585310c8e032c67e81e32c2a05bc6f48f5d092e326438746e9a62230c2357c7fb2c3e35a4a448cab10c237b44908777294e1b0c67e8d3b1bf61d6caae96150d161e4c2a68de90c8e36ec24787088c932ecc6b683a11be518f6173807129c916ce78b86491d0e0acc17c91e88a33164c3ad86af1c01132e07883bf090a1dca081c5190b1618f428c8103099621641c588011bdd132e28c8103042a083429884cb1a02162c5d88c331d3e1dac403854909e220a42d987991b7a377423b86471ded132e28c84cb020634046f845198852008c67e86e912b234ea265c1030fce2b8c3fa858b099633dc10a8531240a14645d88c331b7a152441485b30eee377423b92c51ded14663fa8519157d1f9e0818429004637a43f38dea8207040c0b581030852008c67e43ff86d22bea081c10307fe162c31ec80728750ffe21480230206203c31e8d690fd237b49d48947203a37b46b4937f07fe30c23f4c205186232ac3f4480f8852008c3da47e98c7a37b23dad61f1bd5040e35181028dd310a40118dea8c7b1fa46f54465969232ac5c44103820610a4011895908ca33dc6f5446582062564214802308ca14c410a8dea88cb18f4214802308ca2ed46b78ded032e162c403854909e220a42d9820d1b82378423b8c370a7a3c649578ef688cb040c4ac863d0852008c6f5858b105216cc1068477186a0d9465584651ac518f6081842900462564374863d1bd51ba608189590ef614c4374858b100e152427888290b6659543cc8477041a191c3da8bb51b82) (q (ReplayFast.packedGroup 6 0x32f2627cb95189e2e4a7a5c75f27253d1e8f58022959714cc5654f3b8a9a4b4c67bc3770676198cad18cf69e7316c424995449e6b01dc24c864b288d3cbe96f8f279d863c8e2b08cbc9e2f153426c876101523c5c0764c4f838216b45528487189e2e5a790c7610a864b4a67bccf71e3f1d3ca2c4f1d8a864eec4234c3587ce30d40dd4f1b852609e487d4f1783060eae2a083aa9e1f192c53b493b968a30546088c0f0cce302a2c1c3990b0624ea782c1a302fa024c0ea4a7d94fa22fa780c66f26e93bdea6a93070f253b6e2618ff89da70d1c7c24ecd98f60d1c6a94e7d8a6a39f26adcd5b203109de13b90569d9305cc5bb493b877e24ea762c1c9243d3b062cd88bf2c8922d63bd81a3068113b6318834288c322cc45a9371244213b42304eb98356517275bc19326313ace9b59448961336bc6c88dab1b4236645848c168aa7018c91944ed8aa613b2707cd93275235225acce7316b2383a758c53702e606ea755cdaf182e32ac6a940ed85ba03b40134ea58b124d0a74eca6b08a93a569d48b8688cf119c9bf4dc7a062447c14790e89813371c6048d549d1b36bc1b28c169b8f0d946e34cbf99c632fa0ecc1d92909371e1b18bf896772cec6e38bbc9d1703a424595e29cff04240a94e7d8b0648aa73dc36f043135fe0c9853b2805038e8f780e2906b1a34599447b906a123423d8d7e99bb18644044c9f88fe12546ca4c5fa092327a39fcf810e7e47ba628c1a52bcd29961c9839518a120d66c184791b29038ea9491f101c5186630c8cdc8693181c37c81230692317c177429b906a100c31689af029e2994955830f1781093630b829b049a002c0269345192d20d614d840300863afa319c8350c6539c60a48ba49ccb02ec15c951c940b14e45024691885a1a42730c1271e0137ce37c8df29cab017c90d4e4780863c2a6f6cb0f00ea361a6cbc0431636100c26880a31bda365a718c5430a9a49823dfc5630f7d38ae2b194769c371594a5c4e198c2e4a1a66ac5f3072a203c66a4ad9893a2b623cdc4d90f35385630b8e148e5714fc39541cd839a071c2974e158dde01bc11782d125b1208e00a800d01491d26931874924c11d363a688229c270f541004e0f927e0d023edc51f0ade1f6a3f9c2070fe5383605180a70aa25012002d257000937ce9368e7099ab0e4c66a4df1879e0eda6f6c05d1bd92c6e2018b1a9bdf018414e8b2896371c6458d4b5d8e3e583a594c03f02962d72589cb1316431254594468d8d1a2c826f6c14501452c6e31a829f26c92c4e589849316352c4e5908499162530de01f8f2083fb082c084837b03f91fce0cf87f29857123c58f4c21985630dc1cc8c209bd74ea46034d818b0e3642463c4150d9611f44634b098f3e33c44a088fa93db01cc29e88b725e23602463c59d1176231c4a08b0908c118c650a86308f0b1e144f64de99a3e0e6468e4de1a742348a076c2b301da0b8a6efc0d9242137761b391f89ac713646b14917818a0e5c48b4ba385ce2e8a6e9c2e7233d3746039807118dd16fe40285be9b03510c98c46379b0218dc80c4555890614f43b886cb077e15526ddc0cb18e134f60d281db2601129e11e8dba820f107425381071a792ed62a28bb5265d276e11789da99a705dc17c8cd2883310647f64dcf8d5a54026e0cbdb058d30160e48c0498a71b2c62942a385ae0a8a6dfc2f9062127262c28587139123a63fe84af11d136f68e694bd216536ee4388f5c9b6b48540ac4db18d3211423f9c7f307010d160cf837506893606a3a8a6c8c6f14fc2c4928101be18dc50c4d7188fe58ea3a2c03b0e8934de0688d36958b036456246338df618ca56bc47f15ad031e1c980c696630c2459848218eea2082537c58514dd33f62a28cfc9adf012c7e446d58db21b5436e806f0bf11afe98b86be946b138451a4d6d8a9e4902641c7592c112366a748c828a4f149c46c4ccb845e58b234bc6972c42049c6654d698b1214fc16382c30176473a6b1c0bd239d356e091901e9a7f0ecc80243af83060eba69eca6b02a907660ec88fa9a771e0c4c74d3986ea067c0bf81791aa209947b84d37897e4952176c19f04064ab417640c78bc217cc0634d33a5ce1f8a3efc393072a335235ec6bd0fbd34be3f587770eba1d843a692b716cd344e1088fa695431fb43bb85492a962a82307c3f90c1d340e40e8b6b04623e02521cf81148533fea758d388f23202c61844f98aa21d840c08c5513d6073c73d84f88ebb150c3ae865f0f21284603785a31421193e25f864e993b1d8464e4cfd82fe0eba180c30125c933de1bb8fbf0676203a64ed363193933ae118939a998b12bc08d950d2849330e3bb898e96a756a40cf877b06ea2d4c1a14cbd8a861d84b264c9d8ec206044f58c55293a54d43c944318a861d840c0843113d513e6a9a879688633154a9b43ab875613e2212c761280210c496942f1884a0bc264dc20326d1326626c929924e1321632c879698ff1f943d0901698a311bc0374c35872e4162619c6b51bf50b76116822f05b930c63bd886a98031fcc2e244638a6a11e42314bf180de47fa2cdc59b29812f8eaf382f0957f2afc1894b578eca2d5a5dad49b26892ece3fb83f0976312349c84995a5de26525d6c7790eea3b72063caab072a031c0374ba3892201d4a724a759a0229d2306c6690a9a1832577c77b15dd) (ReplayFast.packedGroup 6 0x5c40af425fa672383a09bca69026e097c1d685d525ee23bc429875b0b02507c30793a128f6150c0b781830722078c062865714aa35549ae86b918f9195e2c092f711de214c3ad941f0c1e4e840b781e3018a51ec1c881830a860e84510865718c61ae611e8245058e2dac5ed823d0eb620747ac873b15d9195e3ad941f0c1e4e840bd8183074228840879615012a1e7c2c092f711de214c0b781e3018a51ec1c885430b22136447888b711da4a940f280fb15f2195c70789fd1a9619947128e511e5e3e3c2ba86c5015119969318dc08caf47d496b8d4b0f6a351a307d2f711de488442988ed0b021664332860f09aa28cc537879f0742228c062839708564f3c6a4460fa5ee23c497888ef2442214c47692a50a7619946aa8173146629bc0cb935d037603141cb8c7d00da4f3c9fe8e0f296636222eac3ad04be1d6c5349615026e16045ce85d5142216ac2998f391731175647692a51d2a507c5d043ad84be29a4b0a85a7035617543bd84d9274251ec79083ad0306185430745d594d258543ad865725ee23c497888b7126e04dc2d49361150217542ba806f149e273452395e525be25f479a8a3e8caf24dc53481370b5226042eac1ab06ea2a044f992fe84bf290c12f85d5026e299c32b46658d7235322eac25f148606ac3bd8e7325ee23bc4298a69026e16a4529837515021e144b785c70aca077476e800b048e32f4163894f1b41097e5438a4314d204dc2c085a91b5629445298d53074236bc3bb837b131e34f46cc848704be36843b085d5044232fc12389908bab1d845298a510cca08f42ea8b3f25260c6a332c1091aa6294c63d8f1723c6361a12fc7771aa6065c5298a5125ee23c497888ef10a614ec0b98a3310c606ec0628ecd00da08f477e82a10556199412f4a87948604dc2d481ab0ef64d841ba8a81068615940ee82651e9e1dec97b88f125e222dc2d48dab14a631ec6d0897d0e823cd46c38f3b0a9a3232521c137173d28462d58c4e848b1d6c3d187a51eb2148c1228a8684af1e843f294a70f72095c3c943ad8eb62bcc3bd8e730b2251ec5088f21084a0eb432d8a4294d304dc0d946579aa60e846d7463d971a18f20d3c0c71dba17e455582b505860b141718247018a07c408781e302de069a2e3c2fb0b8d18f6063836f041218f49af413794d204da31eccbf02120354123863d0cad097e12f82cd1a6504de35181368477031411d41bf8e823f9a09bc9f9026d06463cf87c4826f04dc97b88f125e223b49528ae5023e064429d8f67152a02540cb81bf1656329411e8f6f1eb20c4c0dd873b15da4ea459d4b2b8322342a54ad2f711de214c1b781ab15f60cec3c282fb1a162cac3bd81ab0b024ce40f18a951bb2031419f86b31dd12cae1b7833b0ef606ac0b98f6f0206091c508833e95cb06444fc88d3167106464fc819093fb11f44fe4ad98a8a3b12556c27b1be515ae29a8fea82cf15ac0b34a3b8fee3d8a2c1c4790b0528de08f8ad8849b1c54126472b8b121caa51ac103182127be3fd93ca904304f461b474d8eea1d32063c5f7018d0b963d18820830b576c4f7417582ea0612121c011048503d607880f485bb0b7417249f3867627ca4e8c1811a7125be739833e8a331fec28c488f8fbe28ea41dc2e71075213e26f888e83f70dd40fd48438fee336a41bca5b19c1059e26f81668d8b14944274693829a2ab2287c779273103de05680f68a1310a451a44258a8610920cac4330d2506464b781370322343c24f92f711f24dcc47892f10b023d9c0ca8d7b199e065c653823d1ede3d6498c877515da37220caca9f15360dbc0d5878526c22bec3bd8ca705f60cfc1738071048e539409d8f791bb506464b78137075207942848f67093e4bdc47892f1116e23bc42988ed0a760e8451b86c518d608f47b78f5926721dd46b08aed1ab24c644f6850d0a1e06540c8949f1e3a040a362c79f01f514261b781ab0ef62bec17d93610f0a0cec7b392f711de214c0f2879f01f6274419f82471ede0c6c99c80471ee2322a07dc49f25ee23e49b988f125e223b4952853b0b021664173807117be539409d80ad03c206ec41c85090a1e228c3e286c50d9603ec421883692df234c59e813712de2b92087c11b00de043a591c2470636011c160496f91a625bc1d08afe92df4bdc47688ef10a6234c1b792210b0216640d5833b0f0a3d9c57d877b05f60d0c132896f16560cfc3cf8201001a091c2b28f6f06363d3c0f1804702060b1c26a8a6f0d66228c2158b2295cb234c5724b2b81d2314c595413793f22eec4fc81368caf299432b9258826f234c5b881371552127c5df8581061a2e3a09bc8d3026e2aa24c8c183063504de1b781ab15f61e1417d833b038223bc429849f0ef64d840d5858113222d6c19f82e7048e04dc99c81e317563de60628f718d660b1a09bc2470b0205bc0f0831b026e1d7c95f80e9056a0b8c65d954f05853dbe0b7817306363dae3b081029ecf1d043b0897d02052ece3bd8bb29e0b153c7824f638cd24f2a7b0c10f15c13d6e3cf8f5a9ebf293c526964a9eb712642d5953b11e21dac28588b728d5313e9ef8c4e9eaf4c349d44e1b8d5a036425f8e1a95c3067cb188ae09e133e1c784828d1eed3d4e4028c309ea312246c542f5935a2b44698415f85ea057a05fc33b017e0d0a595c11b16553d3e3bd8e731422)))) (q (q (ReplayFast.packedGroup 6 0x2a41d6941f1a5102a607d819f0eee15441d688df086202a41e7813502de190c6d58b0f0a6647ac47f849f11e61d0448687cf124228bc3cb8c7b0c8e0b9c386870f0cea065209ac0fb033e382c46f80a90eee10c41d6949d1d463fcc56d806d0126190c63d8dab161e47ac173849f11f24dcc09c80e906f62472054c0fb033e1ddc21888df1c160eb42d49531159602a40b7817d02ee24345288643161e031406587cf1b220e5c1bd898f26da13442b2923a815316041d6953101f6067c3bb8431159616b447c937311be02a470585a7293a01b410087411b562c3c6d088ff03c204d409d80e905ce31ec1bd82dc840352742a8831b0f2e0a7c1e840a9875a29cc69480fb0aa256a40cf83790eee334c1008f050151080607d95a9033e382c1d687770b5254c4100817d16c9080648d95a9033e382c3bb85510b4e4d1469d8b6509a2570c01f8ebb03c2397a00cc10b075a160400c820115d6349c69586df1a210ec62c08acb04bf34ac7ab8d108403045407d8551075a067c2d3877b0402097c0b783b103662bac6938d23093e14cc47f87cf121a247c3a08397018a4f3c68f43b189b21d64a3d83f90f2d097e10080fb2b52169c4cb83ad033e489c56d8ff500da024c62c8aeb1a4e0b9c0e0849f11f24dcc09c83751b65080607d95a90b4e265c08a83ad0b0216a4a9885b111de214c100816f03c62bac0d980c50196347c1ba89d112ae2bbc6368cd1009e35da100c581075a54c42d888f1116e1dec07d81150aa2067c2d393a103aa2b2c0368d271a3a0dd49b08aef18b207dc32587d8822b0eb4694401981f6154408583ad033e169c08a83b109da4efc3ad8ceb003205bc0be8177021e06cc100920f16d601bc2b785730aee1e8c158943f2a422d5a100c3ad01f6080412f8947259e47aca9793390045097e12f84b28403214442992a511de12ccade8e0e8153169c741810f1aa208042b880a8803303ec3ad8ceb277e0ec408a80190aa20eb40cf85a7293a0c6c18a80932a120ac427e83f30e2a13e40e687b70eea47bc012830689fb1d6c67585a90f2e1dd41838025036609248f792ef1f020ad45b587bd15821584500904e89f31e249d544ed82160ec407d83ad0b52202c27e8c9d06e716046a983730c850ec608a80fb0b4e265c3bd95a91e0a2d92126c3b1058d045607d83ad033e169c2c095310b6223b447792a510a6488408a824d277e1d6c56584b309da05bc0d9831b047a0f42276c58103c606cc06293391c1e008ca2793ce89672c449d48af887a31544a4e831b062a010c0518017060e13743ba9404849b04541d680fb0b52202c27e8c9d0ba904561d680fb0aa2067c2d385a9132e1decad481150eb64b4c1ba8b65068605f45a4824d063504563bd819f10160dd49b084ec803303ec2a883ad033e169c2c092b52c62075c02084b30eb60064912935b026e0f447ac822b0c1e195c0878ae114ae1b7c52740198aa2067c0eb92b5008258c427c9531159616b447692a507a20064042860f2752295452b8f6080331d6c2a8819f03ae4ad402085a7026e0bdc35295210032006c08a877903f24bfc8f7817087a315440cf81d7256a0104b1883d08d4b01042d382f71c1a01743ff44b381f6067c95a816f2c6213e41d684b309fa17549ad860f275225044a38853259e195c99c8f468caf15440cf81d7256a0104b18895f12ba3d82307c551033e075c95a80412c6256ac5118f608bab0eb42c09531159616b447692a52752354a27ec3ad1b5d12ce2a8819f03ae01041e8c5a7132e2d4a085c0fb0e620f441d680fb021608ac2fa95a914121d6c7ac41eb83d603ea085c3d101f6067c10183ad0b0212cc0f58d111a4e34ac9d4877106c61e7c4a3953b259e347427e8d210216266227ece09090e10546478d1f2b32348a0c5c025072251ec0c544b38aa2080c27c86a50eb63d7cb258a470f56524c5118a57147e14cc03683631eb50f4607d83ad14a215446948a531c210eb61b7961b01f50dce2998f5686571bd48d742f1a582438209bc4dd0eea04dc70642b18ef24f720b8cf590c3a240209bc5510e9e1dd41e840fb82e203ec09b84b316ed05c609b80fb1a560bc407d813716ee4bdc47681710b5208841588d2716ee282469487f70656438453c818885632bacaf28e491d16348207dc13706e627e41588171026e2bd407d853b0b0235147ab94f31a3103ee6a18d450b0214ec7ab8d190f3e07949b080fb18c10ac609b85d50c1e040c0b8813715460eb45c28b750f3e16042cc93a91eae0c344a384fd0a72127c24a88db16f22e045bd8b5f08260ac2307c137075a2dd42ea85330b023d5c5c245d5913a2e0a1d6c1372c3e2e0a0b8c3ad026e2ddc0b884b39a524bdc47792210eee0ecc53987e5065631fc68881b31a464d7462c897d14de33043a08aed1bd10eb609b817106e70dcc3f78b2e82e304dc469817105e32ddc1d68d2a82e30bc446981710b522a042b285770fee2db40d942f191a604dc69441fb896607ec29581a505e107ee08592ad17c505c60b888d3026e07ec6958137075b0e84688432b82de05cc6f041fb91a604dc6958d2711a605c409b8d29026e16a4540857525ee23c497888b711da4d841958c5903f6348472891f513c234746be8077146107ee3cf8a091416121c3658b170f6a347c0fd8d1c82e3234c09b8b7682bf) (q (ReplayFast.packedGroup 6 0x42c55e4139803216a409a801923d623b495281392752310209cc019180d04d607082191b7101fe351807e822b0d7c1b692fb171d042e7ab8ab080ff01fc080c103020247ac9cb88ed247a52246a2961f1a350406080801917ed040608180f50a6600642c080f79eae587c5f640f580322fd2058c17d048e527418d803f015b4afc15a82c080ff02b42a881030a66006403f87fb13de0fc450188d70ed61de405880f5157a2c044a88cec81eb1d6c67580190b024e5c4a68ab1157214641b18ab509263432058c20f099101fe056807f167a040c107808b23d623b491e94891da235ea045c019188101fe056810300324e5c8f588ed254a2aec10780b100fe23b4952939700323b446f5407f8aa201fc0459631272e040c29980190b0216b423b80f5136e26e408080271d8630742468c2714d6055a07ac5810a6616b423b855100fe58c43cf939709aa00642cc93df093203d44a088bb082604347288a6502ae306c4d48a6a81eb4ea47688bfd260a2fea058d3a901623b4404a40b1a7524e5c00c855b1da22ffa056c0ad0ff633cc081801901ea117405891eb11da23bc91e922101ee29bc9c180f9938a03e2058c4d50b0216643cf810b12fa4bdc47688ef1146214c9108a3314de00dc058842b0c160334417882b125624441c7410ba72e14cc00c85811eae587c5a140f58ff633cc081801900de03d48f588ed11de48f491080f714de4e0c07cc7fb13de235c7008beb18661a7c61092ef0a9a557207bcb512912587c5c840f59c021a2c4f7864709aa00642c08599272e1e7c07a897d25ee23b447792a51146214c9108a3314de00dc058842b0c160334417892b0e861db43e3835f253903d65a38b4d090e1b2c647952d0e1102b6679810301ea117407b8533003247ac47688ef11e248f4429922125e2042c6208bbf15322a7497d819302e629bc519942b06a200dc41c80ad083603e2085c01923d623c497888b711da4a9426a85810b324e5c3cf8b4f187a27046f588a312fa0ea42098e51021a0da460f85b31e6a2f4a07ac1030a66135400c810b01ea47aca0388ed0f3e48f46208bbf06aa4a6a07bc01915522aec59e836525f503d6081801923d623b4477923d10a6488407b8c41177e2a6454e92fb2856064c0b98a6f14660d4401b841b01e903de8f588ef2442214c47692a5003216049cb879f169e30f44dd89bf292a25f45378a330d9627dc20b860b0f8a03dc3b7876d11c1042e8f588ed003203ee6168bcd1bcd035e03a89b2817f1cd41a740538bb217ec21f4019875a03ec09a8019141206047514019826a03ec05f854f0032067c2d380d7021616440298e250b22136433493a10eb20ac43fb818b261e2492085c11501af04d406b80bf021600641d680fb033e4efc0c08ff3257619a479084310ec227aca4e877507560c541fb8307066a007406f8d910196125485490af21460a0463d413581f602fc2a78019075a160409a8a450cd256ac2998f572956295209ac0bf00320eb409c8135032234a4505886e83231604691853304bd04d605f8019147604e400c80fb033e04d41d683731b5d04e605f8019027204543bd95a0827303ec05f85a7132e3c14669819f06ea2d940878d510a52021c73c40d782160eb407d80d72a5e2baa06bc10b075a257400c80fb0b0214cc06b8af91eae2bac0c88b1081af006405f810b075a1decad08b0e817f0eb405f8a090b4e03ec0cf83ad003202fc06b81390a8a06543f58b670eee382c3ae86d90dba1b54697884f060106562c08d1d0a72097a09cc0fb01ae169c4cb80bf00320eb4a6e8d2881af02fc00c83ad01ae21641d840d7817e0eb469181390b4e03ec1d68997017e006468e855101ae347c4588d290e824d3206bc3ad017e347424d877b01f62b2c2c085af11e222dc00c81950fee335caba8bc118b2191c3a0807501ae509c1928d20832b02fc08a4139875a02fc0858aea817f042c1d680fb0b0202fc4ae8a3d0a72551c4779221045608c409b8abf148902fe07d80bf026f06043b089eb18aa503a05fc01901f6067c09a83ad003202fc0d99615027102fe00c80fb032a0eb456585810b5e23bc09b88f1116e488405f8019075a2b2c07d819f0aa22ecc0d3891f158e361c0b784e9092a52743a0806d278a4b4a0d3c0fb17660eb46c84137803203ec5d98136832b2ecc32140bf817e00644fd80fb003201bc498419192be24c205fc3ad017e006407d8551106e04e66d783ad06e502fe1d68acb017e16041d68019018e03ec66985af11de214c47692a5033e0dd43c285c70d3206cc67d81a712de043c9b685dd0ed6223c2bb86c314b206446d7413782160eb458740bf803203ec0cf80bf026b382c49840bf875a2b2c2c080bf026a288c7ab8a56826b03ec0cf92b502fa05bc2a894932c620eb4565810b0032169c0878ae103f202142b285750d4a04dc3bc95210d3204d46d8845908ee4fd209ad2610ace0c4a05fc3ad01f602fc4fd8018817f067c0378375068a3924a3e817d017e073c165803f008658ba085c0fb0f5603ec1018019026a07ec0f583ad0b02344468e8d212a92042c476413583d603ec00c83ad1936080c0cf8d5f256a05f4b1892ad0aa201fc13485650aee1454b25822b139633ac4e189ac82174a949d487311a5502a63c0877d23de1e846608b6b0fa6106200cc10b0032) (ReplayFast.packedGroup 6 0x36e407a8345176e0d1c88b8b3506ab0b9c6fa434592ce3b4407a8d73151a2a441a28df712120d366558c38868b2a445469282865341e44c18adf19c6010408d85eb021d0c9627c963e860303d465042dd850243d212fc4e5174908ee03f8c3884631a7c8f792ef2b3d089e5578af6835b203c3f141a789b2150c2c8875928f64e8467a84bb0f721edc9929441009e47bc2b486b517b605841584139803e0044115822f087a037c35682c2825f371c097902b052a43c209ac44713fd04be6e38289050e40ea085d1cf12c502e605c8c98820f14ec0c992f3216903ee037810d02e103d603f81070117022c2c080f5272e376c54d8a9f01f635ec1b09489033648f450288ed1b9216c423b8493027237e207dc0f5272e01fc00c85a901f6042c6a240fb81ea4e5c045807f01f62efc1078f25111604ba07dd397153e2a6c6ed807f0a8600642c0853b25ee4bec0c988ed11e235141af9403116e4bc43b08f531e4203a46fc86470752124c2d98355194e069c6e48663035a196407d8a2b0d860b8c15982b5197a17e42b18f1e81f7372454f8a9b01f604d47918e50834f01dc61a40f5811601fc00c85810b5230a462080f5157612541868bf5180e042e79281a681eb0064620808b1852160407a8c0707420c345a784931192042a07ac07f044e3d4c07a42278f3e00640458c2900fe160461e84930b6223b447892a513fa22dc61683a906d2089c1078f25025d089e086879f003227044de8b4f01ea14ec2d98bd3044e39440d68f26844f3c843238425183e158403b8bd8825f068c2a194cd265e1dec26c83690f0a06646568e231eaa1e5c2ef95350ce235b42ae8d78811704bc9cb808b032a3512097c0f5011716a400c807f0116047c097858f100a4d0c6c641919862089a097c07f18aa022c03f80190b0206543b0881525ae211c0b78397032204bc9cb88f7093608c45df4191969e307c0c8849b046327b4478422780fa13642a18a5f0ec24b5c3c9874d26c625544cd8f5883731e14879408b8116065603f81078372239a045c107032a022c4648b3c811706540458bbf12da4bea0cac195119200649cb8aba832b4e5c03f8019169e03d41d08f53180d041e03f8107032a163c9a18d44832b041c0ca808b00fe258459e8a9b177e14ec97d819306be0d84a018d451af603a41134107a72e041a113ca5f0a861d8440a83af1e4216cc96b817b250e223a083c07f0b1e0064083934317e9041e03f85430032258455d8b4f187a26f407a853b1ece0e8497b8815075e4b5c4238c0711e205ec60f83971e421dec45b84990c8e3c741f383bf00da47fc0838c2c832b0654687419983460ffa0cad3970329057e0cc815e83db0b1c1628249065103e607c822b13b503e635587b70eae2aac392866b11220b3c15a87df108503de9cf96490f6d01fe07b807f011e38143fd810301f20e0c1af8ced272e346a07cd61f011d03de03f808f1c0a040c29980190b0203dc5fb407f81f2023c3fd810300fe07b44f7820102de32dc50183f10eea1de43ad8ceb1c0a089c4ac8813272e29c2113c08f1c0a040c1c1835f19da4e5c66640f9811e1fec0f689ef040205bc1f8876b0eb633ac702929d06be023c0818533003216042d788ed11de4a9491093b701f21e7c3e3420194061d6c1f887751eb21de49b18ceb062a52741838715004a204a0f6c08f00fe047c00c85a90432585a097d3971b91023e03f81030a6600642c085af11da48f40478bf5272e52246a28d1907660db43c18cff0ab1023e08185330b0216bc477808f025e23b491e9489272e488408081ed14724a0c6bd41ed811e0dc41b4808f03461e141d48cd90b02040c299807f0b5e23bc9108101023e2a7c3bd83ff01620d0c17c81eb04ca05bc184802724320acc11d40e59dba09241238aab0bf2223c15a80e5058a099499141eb80fa265c0d1878501620be43bd834304ca009c15980ab0b8e49a42a881b1293a3afc0f5831b05860b0495f867b016e0b8a0f5c77b063a0ee418585f925a619ccaa684f9000e089c4408899069a1a54757412f8b02040c299807f0b5e23bc910808f020223c445b88ed254a006409789c10aa224c44d2880518820d7c6f5879f0b7e1f0c9e687c717a6307c323850b0936534a097c019011e30f400c89c10b02040c29985af11de488408088ed254a04bc6f59283188104be03f849f020614cc2c085af11de214c1d480191382488408088f926e61dec0d1836924d20ffc3c285c706862f4c17c80b104ca0b9c01388010566247c0f18c29018a1acc162411582e6217442f885325e204ba047c1030a6601fc0f691eb03f616a400c811f043236e40f59397011e04541c2408f977a023c5c841fb91e24bc4477885311da48f40b98193285658a451941ed80fe16a400c811f043207b41c3808a83db040c29985810b5e07b447692a5003237aa0f6c07f03d716a400c811f034f0864768419580322fa20c8cc3d0b56307a0b8c5e119a904e640294ef0cd2319209acde71d863722085c1ed18790406118822b157d01fe03f8ed50202042c03f813502e23b5409c4171900a17343ad8a031c020fc4b0a84d702ee1dd41838170827323249cb8b3c826b01fc76a8134822b0d7c6768114826b01fc08585a9003204d44d2835f272e4bec5df410b80fe040c76a853300321604a7981391192))) (q (ReplayFast.packedGroup 6 0x664005818b042a298c1078a8d18722a446eb8df5176e167c351810b1bee1e7c74f8bcd290a32ac280850b0a0e22cc42e8d73118e22ec1b48de50826043472885b31b8a3284247864b00ee0f920dfc48f0c9638f20ccc00b0316085410780f50d4630e46fb8bb7290a21944a48df70f3e30e41b28df511f61f24a918de483173b441c587ef12ce0662085c08b1a8103ee0868bf081f32ee46ba89e9194503de1b8929a819317dc07d40b5816a2c4c58c8c2b166502fe32d82a880fb196cabd4011abb23114181400d80fa08f47ae881d1eb2072c0e195092451002e006961f0016004470086b10eb633ac4f796150ff61634553810b0bd201bc11e8fe30ce10046005800d0eb633ac4f789590ff60e0c1b7835f2c3e3814064821907e208049df80f70ed60724081802123be004404780e9017e1e7c3e38947259e47ac4da8e41145902fe03f8a92802302fc4ad8cab1299002e00687fb07060dbcb0f8e0503161d043a587590eae040c11d80110b42389c2c68549044e08340df81910ef207ac1aa8799014e18ec07c89ad1e16002c00781af0a1e38d47ca82911f8103e662b8cab1785004600687fb0706062c3a580c906de086407c85510eb2587caec8757039a15742af85610ac6164c3d98011042609ac0e395750a5a4bbc0ea8673056a0b141618689111a4e9c14c86e704de02742678b1523a6463c8ce862b21a9071e3d985930ac615842a887870546209c0f58a1520ba18d426980b5038e463c8eb908123622ab48ec42a3856a1a2444886e7164a133c58a8e68842700442a88759038631b48ef850f058a0ad482441cd801a1fec1c1818b0e9603241b7821901f21544b0f95d90eae1d64702826b042606443bc81eb142a0d54aba8639039a134c05a91bd231e46c48e082790641073635a8cc1111a15bc2b4801f059e07340d0819d2c0e023a135c07f15e1062e00687fb07060dbcb0f8e0501921e4c3db88d70d6a00440c5858d0a92583411dca07133e32ac50f418b8f6e1ad49b186e90f2608642a8939f01ee14a4009806f0316248c5ae81d48427287450b8a130b9e2672106cbf725462e120dfc97b2546267200fc56f0ad225547c04011803e004406f843c83233e049ab415f8a8a49dc9bd8f0b1af104de9bd9281058d042e6228f588193585c00640bf80fe2cda05acb21146e370c2488dd4816301cc56740ad95ba06fca59408f9ff6356c093812d211500360068389015a00343bd8eb9015a02c4006c0ad016a201c1c1800d168219ac151951500dd003605a8807015a084c11e800d016a02b44b3820d0426201c1c1808f1e9615241aa823d19e60bf4085950b2a2e1d3c1b9944d008213c40c3824d004a064435b40b5811e0ca407a80ad0426023c05a8df7047a2edc7b78b351ae6065c40293a912864bc498c8dc50cde238c4ee806d04d63ac47b540b5a9c21fbc6c6408f815a084c11e826f0362138c2a881370206023c26a858506f235cc6e28b3515162a3c29a830107160e0c7a58355040a0d7c11d859f03364fcc42e885f10a62284910889302be032455f82f3070a37dc3cf877114fe22ec1ae832d078202d405f438595222a343bb8c9325ce132c40492bf0dc63792180c0ad06f2084c11e84e3026e023c6b987ef100a37dc9d48947203a4dfc1808c3886530e2c73d838284270ca44b38807042608341c1838519b22fd41af8b8325363464432894921610e161b6832886f3084c4b3432981ea35020c8c681065100360c8800c86e71d3c2a4823d0b42238c15087870592519c77e82c30d66477a17ec54906aa3d2c11e83111cae0bf400e800f004a17e415a8efd05861acc06f436b847a21c4591804115d1042ea8580ad047a09ac4388ae9164502e62cf8fad253500362c4853f0172003408543558cb655fa05cc5890b4235a405c8962868b498422882bf24f506361c98391080d02260448f10810b02140c6426b815a08f418d8313269e5134135881085471dd43359627175a5704392824105450ca616086b317490c061b78205065109ae056823d1eb24b5c78983cc81ff0c6c0b283128163096c1b4877b0686068c07f40ad81620e240568300816302b41a28c6b01ea32841068bd306da32ac65340ad815a0e241a280ad041a02c41aa836b100e0e0c1af8c07100e01c40c9929b10be4bc4758810304d634621b5c0b106aa01c4056834504260d1c40391a720da0b9c05395f514ea48145d290ab019637621aacaff016202b41a2820d100e0e0c1af8af504d6040c4f48aba84d71d8443587930ef23d02058c0ad06da0d14106821304d62e3a056c0b1075a0dcc1b589a5015a0d541bc40ad81620eb454880b106e60de41a28205075a0dac4d2833b03561e146a085c7176e01c43bd834304ca2bec19f82471ede02b482d904520420a34711804720c22c8c0f682b50d6658e2056c24727a602b49a74379875a2cd21b9c0b1075a0d146b983ad0d460dbc4d28205176e0d1c59a8df71bea0d8c6e942b18a9a0ac20f5c7790a9a55c2058c345043203d40f58cd9100a02c46a041eb8d46066607a8df7150630e2058c36903461dec1a18265033215443c2833b19b201f479282f9132e040c05881eb004e2cc471182b305820b0c9699607016e18445ea43718326217c9788eb0868b3b444b3834486db1fd42e8434586020d1407a8d72868b) (q (ReplayFast.packedGroup 6 0x4e2a20bc00d0d651046006896e87ff003465e40c1801a0302121c00d04850fe600685b287e3003441343ed801a27521f2c00d25dd0f5e00686bc87ab00344834175801a05d21e9c00d13e50f460068edc879b00348f443c1801a50f21d8c00d0d7d0ebe00692d8875b00341ea43ab801a332a1d4c00d0a4d0e9e00695b4872b0034aea4393801a3e5a1c8c00d11b10e3e0068e90871700347474389801a3a021c3c00d127d0e160068522870700341e94379801a50fa1b9c00d08210dc600686e486df0034498436b801a24ca1b4c00d1f010d660068934869b003495f432d801a4122195c00d26790ca60069320864300349734303801a2472180c00d23dd0bf600685f8804f00340134215842a259a162c00d1d390b0e1e78670856336146c18d9509063692154c5510f2d0a8e7be938f1d5109ae165815084af09ac12b82a308fe12246ea42a3906a09ae593826b090e122c58f426b964e2c7424f8dca84af378c34684951b9908ee00682b12091081635580088403002c50441b396e600220c6c00b149105ae21e800881bb0b0c00440c981e2119478c40c78016349a058c56319dd022e006822f2a3501be7118f550e7a1ef2010d54b101d006e00687b70c3216342a4960c801b002c00d800d14961f3452b801920fa269a006c0c90019006e530800c8027062c42e400d818e00340058a4a801b05ac00680130036008406e80a10116002c03783911a0212bc4018e21147e290445480b082d7002c4af40e7ac2a002206ec06f07221832063c0dd0042002c06389a681bb022c29d802100160e444af8a5328f6296c5238a4103f63a9a045c00b001a2602010c00b001a00844c0402587ae41ca010c00b12be00840b7839102e6291c4b28a0a8043006c009800d004a027c0058a4f139a01c401040258016003403785a30026136c1c9801b004a01b4050854d0cde063423b84a914961f3429d85ad11e24bc40dd818f032e14bc3bd8a22804b002c52780e70043008452587cd0032041c4d34021801600340378391002600942cb8fd3030e28fc811849d1152128c812400d8016294c0069297072251ec03785a3132e292c04589a71446291c01095ad00dd022e006929702d500360068207040a05aa006c00d0017002c004400d801a0872010d50314ad003604580dd00de168c4cb80130bde17a42f0801b036612bc25485b90b82008435b86bb04020aec5b087a10f5a003413680a30ce22f849e589c6801b01bc2d189970726003411d420181160b04100823d1415080600985e90bc2560433893ca82e31544a574021811600843db875b141500860ca81b30bee00840b8806f0b463392010c06f0b460094010846b059e49fc0ef8a268367037403785ef0bc2299468b93030dc20b4c35b8195858a002206ec06f07220e542ff408b8aa201bc2d18013004a008406e80df0016022c0ca81df246208743498e3726061fb45134195840e05ae00c8a4a8117004c01080df01ba002c2a8806f156e292c00c801300420374005855101be01bc55b8a4b0116168c4cb85f30bee17840b581951c16203c0b8818f1a2e03a423b8a89134d06561be880b181245320b5c00b07220e54a3d86b50b2622b42288c0908ee292c4d38a232ba2291a045c06f094a1b8468b407f88964282004c07f02d627c412b81b300120ea41c887fb28fe320a004c16b00fe32d44f8825703660ea43fd947f01160024b0b408b93de1fec1c88551040214644bb407f8366065403f854309b2095c1c8808b0ff61d642c8826b2aba3804a3f88d119d6149493792ee84d706cc0ca801902d62f5a12bc26b05460ea43ad82568547239c0d9426b82d606cc135807f196a05ac0d9826b00fe34241548009040a2f941518551036605ac3bd955d1a0d0aa60d9961707510a8e6558cc684d751ec1d4422786a6440a0e3c1c7039508661f683fb0a5d084e2c88f92841f420c13a9190841b034421087d0841346dc8dd91dd0e0e47620e6c1cd235646cc37b91b4839b073438086fb2371073619591ac839730fc37f870523b5071e37e870723a9042e2c987570aa208b450a801f0d3a412207cc14f028629948f440f581f60b8a077d117052a40d2005c0ef134a0da400540e18a7a3b4a005c00b01de038407c80f51ae61a8c6fb810b0c7a0d320d3c4bf074d042e07c80f5001603bc0708d4081eb002c07780e101e903e60778979001503be005810b0ff60d641c180ef01f21d6c0e3836b1eb903e608587fb00160e2c10481cb034e2fcc08587fb00160d647ea8103034e072c5bf80ef12d63c040e640ef82161fecb0f8e0500160e0c1af838b04120d640e581a7041a1d6c4ac8e01038e33cc37486b10d3e040c07780f91876300c5e78c250b3a1e7c0cb8347031621249a840f98b3e03e494d879f10ba062c6ae89e9191103be7028b4b131a2ee45c58ba926fe4bbc3cf885d2aba33c40778517175e1b0c6db420d8ff63f545bf8103041e2fca0e6c10b0ff6002c1ac8fd502060e0c1af81cb034e25ac0e68741041907360b981cd2535083e4ec8c5d068e3452106c0d90d6a4f3c93082c6839b34b469a898910b9072e2de800a834f042c03f81a7038f1d9c67585910ff63804a3d85430d620e44b0641a78ff601fc0058359034d042e00588d3021506663258a8514f5062e91088531466505c537410b81ea) (ReplayFast.packedGroup 6 0x98e32d82628d1b11e461740e1832e0382080c10104011a1609f94f6807b00f48e84065845a0192234c22f08d11a0667582008ccb574c61a4175840205d217ac26f05e9195e2c38ec0890714b424145f3853e365a208c1ab082111fe7fb8f6d297a0b1a231c47f0732118c096812714fa485a2abc4af023617ca231c463024639f2288c5110aae3772288c59d0ee21444783464f87a207b22bdc1810af616242a584f515b23d241889345208518362c481371e9117de21881948be71b8427f423f81b608fa2f4c29118f5028620e858b014116fe6c884911b0d16e684f915b02624492045c05d011508ee11d85b9211204c485c45b9825657da2d1c129223a430409390388b27170c4bf85c8847f08fc163452798de124463844318dc212bc11782b510064c0c2a487290a4e10c42c7c00b1a5115ee3aa8cc88acf451486d84e72295154e816903104e240aa27fc47308e2145ca864065816e019401344e39bfa37fc2bc44d780fa0cb2234c63509ad11863ad831a88ab00646a7444780322c2a050c4471d660282223c05d0aa5108691e88ed10c2232c78684ff1ffd107e2d2868529490f8e1e780a487c355ac96941c9839208821e6c53116060e645824379850a4182157c92f055e0a3c8b942ed8016139c011c0231b390b162d1846885630b8c19882e0855f0a54497423ba23a426c09190c0841b00646c993971819072e3798ecb090e362a0bcc7e50fd103e60bc8026817f0dc49ca4053882a28943458052816302c41f180bf01e7002c31e40d18c0e246205fc5930162148c06c87b70ba215cc71593410ace4e8493040b1801602c40248043017e082c25e8e7e817f08ac058800f009a03e407980d1017e0144a3d804915ce064400c82b103962e6c6d48d831b2a24e40b983bf0d9608fc63b87b508c21d042f440f38aa20bb2068c0f9017e02c402885be816303e405f80b10972164c11585a70a46036430c820d0f7e15b420f83ad0476149205fc57b101502c6079822b0b4e164c29180d90162116422a8e2b0ada107c21083ad0f7a3c2c3c6832d07d602fc1e6814f028a3142058c5930eb61ef497f80b11c5605040a680d1039b0eb40fc41cb80323672079c0f301a203f40ee82b32ac503ce07c926101e6202c11583ad03960abc71887590b1e148c06c81cd0f7e4b8c93b42af8eb238c42c786230456111c0e6927725c614540068796839b005c11e8ad32649072e115926101f203cc40587592ace38c42c784d90c46169c1ff8027049e076c0b282e5034e138a0e3c1cd038e1c0c0e541a78bca107c1bc40f98456169c25f81090ab60f842fb85f301b2193c31181550b720b1407c808101360a7c1d684df0e9249840d3858f0d0a0abc32245b9821212fc06c81550be6080c1f086230c9e08ac2d385b91046498405283ad0b1e018c306841f0c8b0f943cd45b98ab603640ca82b3021212fc06c83e1074a16e42ad81950c9e17dc115844b85a2112a162c4bf0456005400e80d11a6e0b140aa858f0c89193e024804302a9191604d92608c7b00646d3462b80162e7228ac7750ef20da418087bc8323002c6d68191182a4e5c28a419180321452027c7f9009d00260c8800889e713cc00442138426002230cc645001104de09b8008834f069c004460fab1200221a2c345001104e609c800889a31344004460d8c9e0022126c24d001104d609a800881cb039400440a9815200222ffc665001117ee59180088bf33d0c00445f79c360022076c0ed0011120e24180088be7377c00444a7894e00222f7cdcf001110ae21580088837106c0044419883200222f5cefd0011105e20b80088bd32df400445e1969200222eac89100110fe61fc80088ba3330400445cf984600222e6ccbb001116fe56280088b7b3d7400445b9930a00221e9c3d300110f461e8800887c30f8400445b3a79e00221d3c3a700110e4e1c980088b5b3a1c00445ab911e00221c5c38b00110e261c4800882db05b400445a993ca0022180c3010011167e35080088b2f1a7c00442bf857e002211fc23f0011091e123800885730ae400440db81b6002215dc2bb00110ad615a800885670acc004423d847a00222b4c69b0011156e3568008858f0b1c004452d8d620022120c2410011149e35380088493092400442c185820022067c0cf0011035606a80088a4b2dac00445238d6a002228ac00b09e236ac0638a4d09fb1fe43ad801a83234f345e081eb0c261d2c0c844f38f461eb427e42318b3a1dc40cb92ed2631013e71085890a7e4e843ac947b19ea145496387b7009e1e942238bdb046213ca28cc19100111456a3f87631acd142e2098573278114064b1800881731e7c05c40d981b200220f6c1ed001113f6358823089e3002c6d244ed80163052087c19f1362074c0428177021e13a69b3802689c70e1426dc3e50f2d001693c800489af1a1c17e401f8ef60e1c1a1400d801a007a085c00d0215064600681908463003411841ed801a07b2269c00d1dd513460069606837300340dc44cb801a43ca072c00d01c902a600680a8867f003419f44c9801a33da122c00d048912ee0068f3a896700345ac448d801a32fa076c00d01d9120e006873e81c70034071446b801a3372232c00d18bd112e0068e12887b00344044431801a2652215c00d1b69106e0068d0285db00341764419801a))))) (q (q (q (ReplayFast.packedGroup 6 0x398202cc03100b200ea0ebcc47055a0654005805703ae394c7d78fbd1f323cac7dc80af071a182c3998679044a220c36841d780aa075c1ab8f2883af09e463d41b586ae393c7b98e171e523eac0968cde81a30aec03cc357000d00ee01d8079000e0bb475481e11c9501e601880d100760c2c02a403b80620344185822b09be01e401d8007036a2f7415f808303ae100c018800700160c2c01683571f3e3ea47428fa3085a04ac58241d7857e075c120c3571f49075e1ab8f9f1f523e6430086770e060a4c93a41b580620344185803b000e00040eb403b80f200c400080d10c420bb47298e3b00760aec733403b9cb600ec01883cf09ba14742898607047a06d42038e5f08d210b4735839f11561b220dac00b0806398c381829318f213142608c771c7e006410e4079806200042b8856f0ada14842af922700f20bb47298e3b09c60a440da800b047a2d5203cc03101a20c2c003800100f2075e1ab8e4e80f300c4003823d0016034418585130a3a1024206862104560afc0eb824100f201ec1488c790eb612da120c23d001605347038edf0eb617a2068c0d11f2200c411e800b1d8e14841208e2f244e3ef414881b516a909060688fe104820bb40038f91057e401c3038ec700760f3c1158bdd1d2e03ac4409257249e22141cf842d1fde100c7fe87031f7a093e14982ea81a3090406882a3049d034612082ed000e0124018822b0ade157c068800b057e08f43de8fdd0c0a09441dc84b723ee242c92b80eb06963a2225bcb0f05ce31ea1a5c4df17ba019470e84b71e650346305824105da001c0248031045615bc2af800b057e08f412887bd0696139c33b83b90a062f7473a80eb11062454068868f085a1c0c75d84031d79140e26f8e03161e049c73a80651d4212de13d8c7a8773137c28e8513010610240a6850285db00b471642518482093e2b7855f057e1ef4127408381060e22127c00b09b23682120c03109b2093c120864304a20aa611584dd0a3e144c642830084830a8c000824084a300c42b784d90abe1ef4005824f1b4209042b7855f0f7a13646d080010545090671d84e71cb500c612089af008600c411584df0a3e144c12886212b6e391c3cc8f310f5e009c159819484a309044d78c46849f3b1c0f08e6e8483002c289851d081a185c11584dd0abe093c62d824109b2140c69142418016144c28e840d0c2e08ac26e855f0482093eadb878b0cb21462120cc5b0a2614742048521244e093c2b7851f0abe09043de863d0b821e52120cc5b0a42489c15d8241000d093e10d84c3042d090626e84d909be0c145bb8d2302e60d5c75641d78e32195444b40318016012428e85130062103433791fa806309442b7851d0a3e157c28989af080e052c0188241013a311cadb88ad2b421eec0c887f904423bd476b87031de100c6024824f0a3e144c1dc402d83ae316c2b6855f005a116429184d909ba075cab780310d3a12d421484d91dce3bec1768e9a83af00c42b6855f005a116411584dd082e0aec005869d096a12dc25c83cf0a3a148428985cd03ae4ad432c86a10819075e26c84df0a3e14842898187061e075c2f982a880631a7425c800b096a08742b6855f005a1164291863c805b10a41e7822b09be1484268802d010e489c00582b9000e0afc2b784d909be147428f85210abe144ca1c830f061208f43de86a3006248b470e85e91f5d00c630380308d473e2c7db85e91c5100c6068890f249e0e7c0188078805b0ae400382bf00161a7425a84b7097210a41e784d909be088494a86a11dea3b9c74d8e070c0e00b41cf88af12260342350c2211dce10a411584d909be010c2f981871de23a6c300803b073e229c92b869f057e39945ee8ef5000e03ac73b469f83c238fa34ec56d0abe114415f84528207040c5cc469b81fe079a31bc31903cd15fe14b89708a1b0c6c0f3450b86123d52281cee71d36139c77d425788ee095c91780b482330f2c08c846e8843040c69143df807e011c0e741e78016079a1cdc71f058d079e0f38d1f1a021a6c69241e78736079c4018d2487370e6c00c8bee87371a74ade88ed247a15fc1ef94891a21079e34e86371a4a00645f7839b1a4203c40f38d1f29921084281909083cf18dc69280190d3a0e6c6908489023e08740f38d1d096e45720f3c6371a4a00645f7869d073634842c081e7033634441efcd3f20fa34aa1cdc69d023e18dc6928019043a0e6c68f84a516de4bac68e439b8d3a047c31b8d250032087424a839b095645721cdc69d019618dc69284950dc200645f785811a3a23dc47688ef247a22f4694839b077a143447580e908ea1584285439b8d3a18dc69280190b02347447b88f1116e14e424a811f043a1bcc8b3820522ca1c9489386750c8e534c1ef839b24e918de34e8d011a3e032c31b84af0dc238846348d231a3a37a42488dbc8c6f18dc47a8d288c6f34846808d1f1a3a18dc2a5869f17de4ed4694469f877e1a7421b8d71145201b40b7818f03a918de68e8d210d3a340468f80cb023e2ddc0398e7d0c6e348a009c01325351a7634c800b0d3a349426393031a511a76005869b80322fbc42c93971a551a660058aea8d2b1fb4a524227844e4462349c57f12d114460cd8510883f1ea420f433b8a722ec20d3c5dd034d007e19d801e89b71a0426d401b8ff2006a06bc49d01ad) (q (ReplayFast.packedGroup 6 0x8402b836d1a510006010823900721fb401880dd0002015403ac74f0ebe203a02ac2d1165d000601880012b661fb42a4836d00aa08e401c87770fc21a541bd87a90b4a0ecc1a680790a1d00c63f685490eee1e6411c8621000256cc3f685490b86008402a803900621ddc2d283af00ea196c337843d064238540ca8049017a01ec26684430af207cc0b381de80f738dc06f407580ea08e431087ed0072008402b82590baa179c70a843c80eb08e431087ed00720ebc00085490b8656cc010836d00aa00c43b0874f061e01d417e905f0c6a18e40f5857324c201ec1678475099a399422c407b84721fb401c86210e9e152402a836d004256cc2e18001061e01d417e83af0c6a0dec2d289550c760654024821703420674564802680eb0ebc2f287a9083e10f40f98b1b08d20654024821707520752000c02100ae08e401c80310fda1f6c03a861306fe56dc026823d0002386203ac7ed0eee01662a48798804308e401c80310fda1524010807f06e21a0a010c075058200843f6854900b256cc3bb836d00aa00e42d2879907060b4434a846b12aa07d403cc3b3042e08d40ce81c31cad01d601087ed0a9201643bb836d00aa08e401c80310b4a1e6403c87a10f4e1ea41e0838504b23d941238e0d1b5631ec58782e71b0e01d481081e1202501e602c85490eee1fb43cc85c30d2a2c6c01c85490eee1fb43cc905f04721a5433d834d0706552c23282db011e015457a40598062158c550869480431fb43ed8549007213743bb802080ab016410a805480b3152401887ed0efe016434182390b4a162471087612bda57ac03c84b1076618340ca8695026e1a1c0c240558fda07f42a480310fda1dfc02c868300aa0b1c06e80790ac61f74168869480f31fb42a495b3029a170a02ac7ed0d521524018877f00b208e43a080390b4a18841eb835f01060b4434a87db087a158caf695eb0a1e0d540c7807903d201ec02a4083847218843f687730a9200c43bf80590d0600e43bb85a5032a020c3a7880f0f321a543ed843d0cb658042b182e12b66051c2e1408380921aa402c87ed04721ddc2a485a52b063dfc2f380cf0106084476d9069109e05d2041c7ed007208e431083d706be0224261808281131fb401c82390c420f5c7bf835f0a921dfc7b6963502924c6c041c7ed0ee61aa42a4877f006201e4041819b03262e1a041c05903d22ddc4ba8da080f725d432140799276303202cc23900720dc202bc58d11590156315810316aa2e545c98f0f172d0136343867b01b900ee16880dc8073080457e803580162942018c8590076002c01a8039006100d601a8ae32cae257201dc54906b100e63f68777098e13aca17403594ce047c3bb885911ba00c621187ed0a9200c43668563275e53fc1b7403180621c64a18821702720dba018c549295500be0058aa4805b017401340098b1a0022015c6c318cd000626c802b1eda188c115856d09ba14842af8513005a0004aa683f5001600bc3b4878b061e1964a4e90a1082e186401a402f805613647b6856f0f161742000c02d005613647b6822b0ada137c289802f0002148c3e884d101121d6c7bf4001805a00ac31184dd09b233e428e8513005e103c7b6822b09be002c000892d010639940038031007636aa018c03104810006016802b0c46137426c8769061e3db4017800b19f215b42af84570c1e0aec6d5800700aa000401c8e62805f00b426c802b1eda188c26e852108920fdc25c84b5009a1da4187949d005d013626c802b1eda12d425c83f708921484026830f244e00be005802e809b13640158f6d07ee112411592770b9e135a01dcaab0bdd00e600087071cbd00c601887030e0e3fa2018cf830e023e2a017c2210d3e3a6a016c51f0a261e5c26c802b1eda08ac26e802f005615bc2af87bd0a26137c01684dd00620c1426c954d0a164d141fa80511eda15b428f800b047a186435193e51b5600e43828411042e3bb201ccf7716d22e7a01ac2211dfd00c6a84802c805f196420b402d8a2600b401a82bb000e13640158f6d0456137420b892d2a9a015c31d81b4805b00ac28f8513005a13640158f6d0ade1494005803100a2137c22482b901b2001c58783571a523e8c18a8133030e00bc70b403180623dcc0688f8a80631a2c015851f0a263dcc02c802d85d21e5a015c02d006200ec184800b009a00ac01c8f7d1ee636442198e4b00b30ae403c4039805a00c401d8309047a01340158059001600e415c800718f6002c14982911b220d5c7cf8fa51c2e10b42018fa280731a2c6c88c7b05260a4403d8e5b1fb63874201803880f710b42198e5f1cc6100c6fe405980163ebc7cc8357000e0ae472984331b2101362b7803100760c3c2af82a90f7900ae018803b0612147c290802b18960d0402682c9000d0136018803b0612015403d803100760c24015830f0a3e0134115851306ae3ea415f8797055a147c2908341189615c42b684df00ae3eac16a8679018612cc112402b806200ec18481d7000e016415f802a83af00c4124823d001600ec184804d05763e2c7db8fa903ae32a479e41d789ba137c0b64059806200ec184807b045600b4018803b061e0c2411e81d7055a0654124800b0a3a144c02c824b081a101c5688f3718f61c841499000849708ac26e863b049618b417e867306ae089670b8e850522) (ReplayFast.packedGroup 6 0x176437a843e8683102c05f432987964b82190c58b124d0c3e0658ad7073222fc7ef42af8002507c079424b832a0b0430e86b684631e2c7ca41c18eb6006e340801a817f002c68e800b017e28f427e8230835b039c17440bf801602fc6c481ad18164e5c0e040bf817e002c5c981ad181608c40e0800b25f64e5c1af93591b1108c60058d86817f002c51e8551017e361a110c23d055507060058d8283134d8401841719eea15440d195c280ab002c1104031801605c45aa805500622f1c63b89cb0312059c63c81c111da48f4187935906be0ddca4141c1801647ac34981c1143631d46388ac310ee31ba0c4c00b00aa00c45e38c770b0241f463e4171801601540188bc718ee4bec1af830f26b2116a099c1930912339c848410f832e135429b8a6f1d6227d44224055801631ec0058329158605c40d883211396043c6378dd1014e14f402a8c73077e04cc3fc804f1c6631d40b990290462062438582ae8267002c02a8c7302e2043c6378329158637444e58d0118e204cc73e8a7918e901560058329021e01540b881b1014e2b0c6e88c6f139606dc25784a318e232bc0278c7480ab002c6378ac3093a01546808c78821f043c2549302821f002c19489cb26061fe425a810f18b105c6005832915860c845aa854b02e231e46808c71049631bc63d858d0ffa170c1c084af178e1204639424b801605c463c88f518f505c60058b5502e2002c125800b06421f041948ac3095231cc1a08bc708b625ca1a0c00b0fe231ea0b8c1710016092e9818c7a82e3002c5aa83410696081c2e08bc718b2002c194813318e231bc5aa854b15860c843e08ea518ea3bdc1cc88fd215a46fc0b78125114a0d3c9a2817120ee22541258c9724f20d6c8c6434b80164a5c63d434180160d043fc8c7a8683002c19084a318e61b2c2c587c10de60ca45618381178e092c4b9877b0c620d7c7ba432980160c3c194883316a90ca6005830f0b1a0ca463c84c7285d0ca6005832918e20c3c2c689cb0de61fe4981804f2bda12c463a8c6f0cce31ca194c30f097a4c0a190c00b000231f2087c58d0a924c0c3ad80e7021e1332187c00b18f50c1601f8043058d06b600581ac85db1cf439b86368007180c9298903120a495c43486d100065062174c2e905da1c9436d82010dae0fc42c742ed80160ba4100866b0ca6175415a83f11a510ba600582051a5101660058059092a3d4215ec6c10a7e1cac263814b0a010abe0058c628553002c00c8d8e8343068440b42a3801635f2141c00b18fe3674a5386c31bf61a2c2c1946484b3002c6d38b9f17ce305a128c5dd2c0506b600c8d8281531e8429287530eca02a40d6424b98fa2e2463141998a6a0662120c0191a4908e629180dc80ff002c03f41398cc20e3c09c4235829655a41634225900a1fac3fb8eaa82eb0abc0ba4215892e1254278402d807e02dc01641ff8c6621fa0fec2bd01d507ee16982d103fd07d638291268163086c058822083d7179c2ef81e986d214920f3c34d05f60c4a0ebc7f900ae235c06841c386aa0cb20dece55004d06d69998e0c831f36bc1b38c16830b302400c845506c636a2012c02520e2470c1ed91c8804b009483783dd238900961ec802482ff1d443b182fc810b03e42a2808482eb41ac71c904682cf0dbc42c414785a6112a09dc019173503e60bf80f882730ca43f14137833e4dba063c1e7018d04ce6dd8ac28127369c6d5849f0032305c0498d9901e204e40498d991b56369c00c8c1729da1b2c6d785a50d86127c078811f043a29447df878306ee3e842b787a7038235fc54488ed173e063c56b8e5910fa154495593eb0f0a06e46c88e230a16402427c8219082e1892049cda71b56127c00c8c170b02047c0498d8711ee14e447688f1247a4bc409b8d5302662e7c0c98be703f650ac98c835f1b4203a4694816f0f221e0c40a8eb4826f369c2c080931b0e23dc476923d0032522460b41339b4e006410e81330f060ddc72c8551201104ce0998da68127369c6d5849f0032305c08f821d0b0204dc5cf854f012636bc405957d038245746a988ef11f212840d181bd10a64dcc6c88c7b2672032c047816f20f604ea09ccbc91aa5024ea6d8d91026e2e7c6d383a30786536c6c886ef1346047c99c816f1a52369c00c821d13ce2944b188093113504de6d38dab093e006460b811f17ce4fec1af88ed247a50ac074920f02661ddc75a41338032305c9cb8dae8127024c013410f8f6e13cc3dc40d18b1a15241aa801b0e961462047c2e7001101ee115822f01b900260048b0b0b02023c5884009961e2574004853114f201ea004c08315662c444ae87f9252e034410b8b07021e2c0c47a8b0d0d962e240048af8821f03445838083252e085c3fc854915662c444ae8535077e144457c8bc1279a068c3a087570c8e003453b85d11609034604188e900f616342d0895d0a921fe494b8fe31c6e085c7b483cd1fca034457c8bc1279a068c3a5875712aa1462068c083156632ac58840bd89a63c0c013408f810641f45594083888e020c1039297161d0226103854b021d020e2238b0f252e088403fcaeb12ba13f4587407b92ba013a03cc937060101d60f38201009e34a202ccc9f1b1d015e3bd805880ab149c56140398626079a018c01918ed00868c0916f05064132000c239007200042b1869500ea))) (q (ReplayFast.packedGroup 6 0x6441189573037a052c0da808f1e1106f62f685e50bba17c426581fb009a324406e82c1044a0b8412d82e3066e0cc419c823107a2064418084170062077c004808f037a125c1e041df8bda17942ee85f1099603740fd804d19220b0411282e105c6096c18083d1067200fcab58337066208c43cc838d082e077c0fa41bd837a46ac1469174846317942f885ed01ba0f441808191082e0b0401f956b0062089433f804d0bba37bc338847107e608c429785a1071a072cae542318bca17c42f680dd07a2064416084df071207d40478231062508962cf93a683f73eec0fd804d05820374112831301fe0c6c1588271808e17b42f885e5016e03ec20b91de844b07d406e41fb82ea00c43c58d3083eb17b42f885e50602163a0efc04d01ba00c42ee82c108b64e9c0a482e105c60cdc2b489270a9258d42af83250ba506f68cb90cd234646940ff91a082eb0aac01880a582ea15fc4978379209500f63c580fe803f0b1c06c80dd017639c40a5801f012a00f405280e7a2ae456437c911c807b007c04a82c701b2052c06e80bb1ce2047c052915721de447438191552a6a0b348a790f9007a09c493340a581ba0b1c05d80d91ce2052c00f809500c6035403d845b01ce448477a8707014a457a073c45b0e021c1476b911f014b1e2c3c4878f01fe06f2031d15d03ea459200fc01f061e0b1c06c814b01ba02ec73880d500f6116c335866901ce029402f806303be1ca43c587890a1a1e6c43841df802e197c05d845b009a11a40fd864509ba1654a85832903be0bb4213401f858e03640a580dd017639c406a807b0e5a1c9c0fd82cd05a2007c11241fb875a07ea187c2c701b24e9c0a580dd017639c403d963108550bde1e7847a804b00941a042f18afa48da157c3a3071e2f9c1bf41cb8396110c23e8410827704ec1be426b818e0b9c1df424382ae08ec004417d859e0b020a8c15102f907e613582cb02fb1a5c00441438a360e1cb004117a70a1b047e64111819e052c01f83ad03f2159449340d798a213a2048c0090782032c2c78481017e13ac06b83830222045c321817d061e0f6408984c5107600c411e85bd06221d0439c889f0d16037412682b50122090a08bc0090782163c05f80d707065974088c16f267223f442a864325e2060475b83b881af002405f83c10b1e0abc2738111022e035c0be86432cba05bc99c8851254a4ea4212844a81af044408b8009030a20c42a58207055e139c3cf80bf0b1e0f0401a816f0302190c25b84d50a6a231432b88d507b222e408984c50762035c0184117801202fc1e080cb0b6e16242dd85090c85044615784e70f3e02fc2c783c1006a00241ad85890c8612dc26a817d0cae081c3f98b2d0a960f6408b81110226050c1d88ba505ee0bc21adc009017e163c1ad8381089605f4212864286b70d6c0cd819707060e041dc435b817e0f04004835b07020ee40be80730c860f6c0b7965a87b700240658a1914da40621adc0bf078200241c183612912471c42e886102de4884465883d18860f6408984c5174600c4b2980bf0b1e0f0410b85bd0af61d0456e864281070f6c05f407f8f3a4cd2017c3c3017d002603f800909e610fc1ad802f01061b1c24a435b8d32237c279425f85a60b0204ac4c503224d641af825f09e2064426287a106f60ddc276809519da135c3f2901684bf00040c841d5907e250a0e8c547078657bc12f41138862044a0bec3c1195e0ee20a1c1d1291e05f401341138226050c06e41138226050c2fb41139a0212bc1ad85610092509408981d4830b081c806400b80160612058c00b0161090600582408127002c049447b801611ea0c7c00b031d04de00581368047002c011413b801604ea047c00b011d13e6005887489e7002c58740838016020a03ac00b00e91156005845489d7002c2df44e7801636ba0e4c00b0391138e0058c0c89b3002c60944d78016367a0e5c00b03950836005820c899b002c60c44c5801636aa260c00b161112e60058ec8896f002c56344a18016302224fc00b1d1912560058ab28913002c6f644818016360223ac00b176900ce005803288d7002c540446580163e2222dc00b12510876005821c8437002c10d42178016085a22cc00b1aa9112e0058d52888f002c68f44438016363a21fc00b161510b60058d208847002c6cd441f8016303a208c00b1b2910360058da287eb002c6a643f1801636721eec00b14890f660058d98879b002c6d343c1801636421dfc00b18b10ee60058b9e8767002c5cd43af80162e1a1d4c00b17410e8e0058d248733002c688438f80162dda1c6c00b10150e160058bf88707002c60b437f80162fba1bec00b16890dc6005837c86df002c695436d801636a21b3c00b1a9d0d6e257942e83ab043406f41438016050c257836d0e3a1c441b3836f0b6a15846628ef9042d050e1ad836f02860db438884af0ac211b4295871d06ce16d40ea435b86de0db438e82e906da3404257871d0e2213fc1b386850ac211b429485b5086221ec160414386da19ac257836d0e3a1c4427f8d01274e0d9c0a1856108da0f2c63480a300860d6a1b7c00b095e0db438e85c30a2e155c970859286db200ca8a43678b96172428b8ad4854b2f84152803086b710c41604009801600221acc3870b8d06b63fb81ac86ab002c00c8da8869f026405f434b8d1a) (q (ReplayFast.packedGroup 6 0xd404980092ada0f6406085590ade05c41dc8d7f0f6a03a41fc8030818302fc03b800101260024056844b098a55b41ec8001079a160429c85af11da4dc424c86c3284203a437588f3124223c445b803507f200c432587b50e120ee434581a301b2171c0f640ad80020f342c085390b5e23b491e808f81e652241c1407780020f3405f85810a7216bc476923d01e60e0c1e0807701135224225407780020f3405f84c50932160429c85af11de214c0798383006a1e0c0448077011e086c1dc825906be09843b085bd1afe03a42c0816f02f6041c99c806d08320022047c18108e901de05f80311e4a131432583cd0932160429c85af11e24bc445b83b900ee150c3b08664811300041e680bf098a12642c085390b5e23c445b88ef2442190c25b94b314de05bc1dc81a3015a08f4018864b2c7a0f9a038c0710b1e139c07180090896119c1c1848b006a1e7c9d483631282250c4a2922125e2232c047858b018231540c280890c8612d401880bf09120662060c4e70d960ee42aa80bf0a8e12d4087894b0c85023e36584810782110428288c680e3038c004808f00e2163a047c4e70706127c4b9407180e200d40d583750ef60cfc3c285fb048e01a41a64071806a03041dc80e30012139c15a8071011e0622038c1ab06ea1b2c9b0877b190200c419f8785059a01c41a6934f20c5038e27380e30422082c1dc81d90705038e27386f308ba03d4225881b0706038c0ec83b881c7206ca1b85491cba4fac04c80e3098103d627380f50772152caad83c101f6067c08486f118020d7c261953d017d03eeaad83c10a96139c3b88383031e57a43e5948b017e03a41de84c30132045c0a940f589ce1e7c9d48555128202fc9c2900f078233c432140e38b120af206bc25b047a01a41d3826303cd029625480be812f08440044069856a0072026c54f017d00f61e58f4c804b0db41b1832e803b0b042ee85e50be201340718069003a009417188cd007a10f40a5814d08ee0d7c00081750f16073c18d82ae807b0074026802505c2038c2f285f10bda03741e880950582105c0da867f27b600f40a4862d15a209bc00081cb000500f6026801d0be217942ee843d004a038c0ac804d01ba19fc9ed801d119a0b8c17085e50be217b41e880950582033c06a84170b4a01a40da87d5007a072c10d81b70aa2025c013825d034200c47c182871e29025e00b819d012e09b201ec0010039009606e801d0cfa01341608225004a0a9416a8ba6804b17942f882c101c6035407d810d027e050406e85ed07a2025420b803d2c6a009201ec0dd007a07d200ec0e3009a17c4160801d014a3d141c440a581c6044404a80a5003a037433f804d0bda17c42f285dd058200c406b80f50ce2394420b83010712072c1c68c91036e46c4143917e81eb01342f685f10bca037410483010719035e06b80e3003a01342f882c1071232440ba40d78222029400e806901c601342f685f10bca177416080dd0ce2152420b838901aa32441e38e6d1c3e1e2c71040a581ba15a42f685f10bca049c071804d05820504170814b029a00742f8838904ba00c405284c302490296018838d200500960e5915c803b037416085e50be217b4180856901c60254007801d036a01340828565089e03d406b837109420b8c0a0813f021a02942c4892d004a58d401e858e81af003c00b81a501ae03ca082c4df036a037433e867f020a0dc42d38cb2820b037416085690bca17c42f6830101c606d402682e3028204fc0868109094202544938105014b0e340e591ca80d3038c0da80dd009a0b040238069003a137c0b1818701ea0294937845b03e903d62f8822502920b8c0e68370814b17c42f680dd0bca0b04034844f060203d42ae8187002e011c0b084df01c606d433f804d014a1c6c2a480d706e2128416f82e3253e050409f931b004a58d43c495c281af042410580d6830f17942f885ed01ba0b04034816309be19f42d28445060219fc2bc8001014b02942ca40f589de24b2052c17b03e901a62f885ed009a037433e81b50582011c07180fb05c203d41c48c9100d2019c12e80310b4a1ddc3cd94a5287202943c58f58824f0c0406e40f581ba17b42f885e5060203d2088c56901b9041606c82c081eb03742b482c1008e06d4071804d0be203d41b8810501f60b842f2838d0712097417a8030820b01342f880e301f60b0406e9657041604441c48159020a130c018812584a20292071c1b501ba19f42f685f10bca0b040718125024e2f140ef8307039207ec0238271030e4fb4103962283f70c442c741c98a7e07220efc2c1024e2f140da804d03be07ec1714003a23a45648aa910b000643ba0efc125036a00041b841c98b4216246b141278b3e0372092c0dd0b3e037416085690be217b42f280e3036a19f40268bc5024e0e345d38307024a0894a7b82d5054a1e2c18c81f4824b037416085690be217b42f280e3024e0e3433e804d174e0dec10e8125001206d433f82e10c92095c13685a321de44748ac910b04de18b40019154824f0b045e280dd0ad200240da867f009a08c4324825721aa46c48ae8127210207240ef4231858206d45e281fb81ba53dc0efce5703e906f62f285dd0ce21dec1f741b58bda17942ee85f10996013416080dd03f600fc648822505c20b8c12d833706620ce4018956b07a2) (ReplayFast.packedGroup 6 0x9bc11b402f805e045c09940bf827e00d405f4189883a06220c8c10d0a5d063e0178eee829b23fc0a68741072e16ca071c3ad004e038ca504045808a0024084821a831300bc237411f823e3592051c11f0145027e08f809e830f047c267411d823e04720c0c11f0465056e08f821c80ab047c02a400982b600220abc157001105660ac8008822f045c004409b813600220bdc34f0011036606c800882e312fc0044163897a00220afc4b1001105160a28008829f053c004414b82960022046c08d00110426084800881030204004413d827a002207ec0fd0011033e067800881ab03540044149829200220aac2030011051e117814682a717d40f340ad8ef602b20a6c53305e105062f881a6809f29e402740a3879e028a05fc40f017d04fe20380be8267102405f412f895602fa093c3f7017d04961d280be822f12b405f411587d202fa089c66d017d044633480be8137026c05f410f8cb202fa086c3f3017d042e20280be820b198c05f40fb87fa02fa07cc403017d03d620080be81e7150405f40e3878e02fa06fc3c5017d036e2a680be81831e2c08540b98a6e045205ac07b03d902b60d5833e814f0f2437640218042083c14782768143400c391812e813b550c19d409994de0e5c5198013018a16ca049c66f017d024615484e2811f02fc2618008810f075c3858200810b11541c24077879a148c03ac5f9074501be3f2828280a312d405f40399eda1d6401c805100de515493b406f9eda0144311952b282200e4931822b061201bc3de85150cb2120a037d2630072188c115807680733db4931854100a2188ca95822b007101160aa800880731d6428a8796806b011401a80390c463db4931952b277e02740af4039808a00e4193861f27422b0201cc03500724efc18f806f0abe15bc3de406f806a00e403781c5063501be01a804500724efc1da809d07f6021c22d9535043200c422d877b1ef6301418d4039806a54d401c85970a5a0c7c2a2808e807300d402280390132093201cc0750142080401a9535285a164427b854515b2171403781c501f2021401c836b00c200c405a949880eb01141fb85d7076e084c3d08075010709041d1836f272e0dfa01ad535008a020c0488035076a024c050c2b301b9024e12680931ce20b1a049c09b014d00d60419535006a024c0508149014f174c01840a1810602441634093806a007c9f38651274100d60488083008a093400f82010122020ca9a8045013602041db93d50bfe08d41c4821302921e84360869b032200d43f3401f8122020c0228093076e4f54a1685e30142093406e85f9010202ec1ca801e81430114a1680a70bfe007c11a81490d81024e041804501262b043b2831310220c6a049c3fb012254d471292e30f4a023a048cd6b063e54d42a0852d0121020ea9a86231eda498c2a080830123165c047c75909b5020e93180450c4654ac7b695350eb215043de87a509b501c60f7807080ef19641b4407183e207cc1814053893612442214035817e0a8c24784428057102c0414013802601dc27383cd01e64e5c1c1401380ee014c262803500560f04240801300a613142a4807709ce12a403886c3011e4824209857501260024048849705a2028424f836327c2112a050c79f0b3a20347e383168127004c2a48053005612a4038808f24121584209848100ee139c8f993a507060ee424f8e9f0a0e02e2048c0130a92014c01584a900e2023c27286e7049607446ab80de811f1b9c1e1810d05a657bc1254071802612a401583c100a6131403b920b241a532c1c180e9021a15840048e4d0196125c10b8e9900620b9c24f88728057004c01583831892014c2628077006900ae03b8053098a00ac01ac07107b100ae0f28013096a01dc190802b042e139ca6886c317125694225402b8026023c98283d88027023c1ec80351c860e0c25880bf00a6131403b84e706ca00ac1e080130772344c1088643201a158408693db08de1b0c29583bd101a357c4a18031116e192c2b5401387820d943cf859d002632ac321858f08961624212402b811e0f6401a8e43070601dc27383650f3e12c420e955b07725214432802b27b500d604783d90a9201dc273809307062f346558851089602443bd858b083a278c2518ab7042e068c05080351d4a163a01ac0350c8649ec2c280c503c613441a2858f02de36fa050ccfd01b6114cac6907e8127023c1ec8053098a02fc004849d0122002405f858b094606141dc80a11899023e02984c500ee01c2029c1131a02200c1ec8481078229d405f805300120ba40498643096e11fc23191a880a734041e080bf08f2131c710808f0c86078402940939a0215242c4965d0ec24c7c0c1884d09ea4a64126408f8782388425b8dbc811301b40a840778b1e00d403b808908960ddc04781a30b8e06e43af84ba811f0224225807700020f341dc84c909763c843a0897d0c8502260008077006a02240048093011e059c1dc408f800203cc1c183cd0b0235fc09980e914ba0f62044c00101e60e0c1e6808919d20ee2044c0771c8a0f6400083cd0b0200d4044923d11da16c4243816701290226000808e80ef00040798383079a160405f85390b5e23b491e808900ee00d41bb83ec80ef02fc056844b06ee02fc03b80ad08961e0c2628001079a160429c85af11e222dc07983830b4a)))) (q (q (ReplayFast.packedGroup 6 0x74024806700c218ec31680650662068416b911105aa42dc091833706720c740218617045a0bf43398007103237bc887910b0df204ac22f82ef019e222444284b3067a23940ae82290d9d001e026863b003a185c11682fd04de0124316806506620684003833705aa26bc22d82430c9e06f2032c84100ca001c1a98ee280cf26bc31d80430c5a08b415c95f905920acc1ac80b480cb26bc22d863b0c5a185c11682fb05f20cc419980e50586043440f404980c2012416582d51d260a448178353206d0126026815101da35bc00e826f0572206403080490de61c8c8899165218e454c33b80eb0c0e06da024c26f16c6185c40c80490c76025416182e701b6045c067801308b608b41378dfb01de1e2407a4061809a007430b863b04de3b6476b806500ce42e40a880ed10320ae46b791212206446c33b80b30c0e01845668883122a1a3c68286f3066a0b0c06d95fc80cf013431d826f0596018494f4065803a013431d826f0c5a26bc03082b92bf20b2405a911905f602aa030d1031a0a0d4c1989118803b013431d822d04de019476c8ed721d2445c14590310c5a018403380dd05820074308803f05fa0f5405080bb019e028c08581908177009c17f8d04814300fc0d18387013e033a033c06504de01348749117051640c4033911d0c5a0b2c166912304860adc05d88790129019e31d8def01410196026863b00ce0374308822d04de03fc03280ed003a0bf4160803f00c218b409381a105fe0bec013826b019d049e883828521cd0196026806701ba1844160826f0c7608b416a929f1082007419982fd0b8e0bfc13580d500c903fe026806701ba1844160826f0c7608b46f7871f012a0b0c173811701b6033c06a90030f122f2c07780f5828620a2077ce0705223b7a033c04d0c7609bc165806702a2090c050c1a501f1019e137804d059618ec03380ef15a20282077c067059602ec050c0a101d902ee16682c9056e01341658def007e02ec2d54067812a0b9c03340bb809a1ca43c5869a80cf0b2411680d5091a0b3405d804d059603bc309861500ce16ac1c382cd05922bec07f81650b1e0dfc27d94b108420dbc1b2856680cf013406a80ef0bbe0b24137863b07762b44136801700ce0c1c801804d04de1e243c780ab1dc903be11682b5059a0b24137804d059618ec17e82c309ba0f9406d80ef15a22f2cafe40ef8c7616ac17f815305ca163a076c5a302b102ae1a88198809b09bc2e980ed0156447c88b82972062010c026806101de206479f9095057603d40f090d7061204fa07ac04307c220b468240ab84de02ac2e980f505260a4481d80431e7e206484e82bb221a03b40f090df0612068207ac26f0ba602ac40c80ed21320aec883826f03c2068459890d881db03b478d913d04fa43da076d11f05ba445a026c5d304de0184021809f0146013407680f501560b9c04a8043009a15a41158127105a3d940b38841026e4ad207ac5d3008609bc030809f01460134076910301ea0d4c88c41278c3a136a07ac26f008601840519103223e0b5416b90b9224607fc43f911d1102049c369924f2236180407a82bf212a00dc065839e81eb448c88f8629224226ac0da40ed84de174c15d80ab223e0b240218061223203d40d1819d059603b207ac1d3166204ca077c0ab223e445c14090f501de26ac055911f222e0a5c818828121ea174c077815702964254890809502e255a488d81ad08660f02077c2d7059a089a055c5d304de069c07a829304fa1c0c07790f7015605b416c82cd217a07f4883416d812a055c8a08145029605c485e90992ad20d2489c40ab8ba609bc07a829301de010c13e90f700c23b7c77081a70e0617f404f80a3009a06e42ed85e70c4e18fc1f5914103460674134816d0156441c36888810da619320dcc26f01ea0a4c2e980ef04fa43dc0308043013e028c026826d0346074c7b292d281eb069c2e9807b227a0a4413c903b21f6018402180f504da06e4173809f0146068c02681d3018e0c240bb9131004e0d5c159910c837306e416b82cd22920d4c88641b99356055c8b081b9012903d6021863f1356055c8b0809501ea06e60a2814b02e2430c84e95690692454207ac63f22c219d44d581570bce176c0308ef11de6027c051812701ea45441f5860703460674134816d0156443436881b79106245434741b58bfa19320d3d13f0526457a0abc1c702ad068642082d5027e099c1ab8122827f04fc68281a719620a440d041a78c5a524414981a186ae441a0abc727012904fe4208d0505aa048c31d813f2261048e164910521760b5c89a887f24ae221488a912901a644c40189115220a42ec1488285206643ac30b81a1212e0654091815701f21c7c16141a19bde2064897913302561bfc0fe4199859606648988133059244aa0ccc199059a068489a4199833200c20d0c63b217644540d090970246055c07c81a50c2e0a6c39182c2834b0b1c1cd86110585068688a82b9056e37bc8759133225e182437c867502560bbc06c88872a6a230c348912c833344548198151050e0ae4875413386a24454099825b006204fe149912882670d4488a835f10820b3489a86fd012a0b2c116813300620a54144903321d6010c56883730c82128442d8012826704cc14c82b903f104ce88a90eb0c0604cc43488872252034c16691348267) (q (ReplayFast.packedGroup 6 0xa403a4015806e01b40c980c5002a0fc451992cd1d61005600a8029840a0f3200ac1b103ca086c00a8003006e001c01880290136036422182f71f6654d401540298362079410d8015000600dc01f8007006200a402e80b7023e0474370802c802b00dc01f80c500da06c423b814b01921044252812f190e005408f40378362079410d801d074616b41b3836107464a6c4328949047a01a42d68367072205d403e85df0e9e024c1e693a908360db40378442805751ec1e6402988ee00a402980590886063c10a40298362079410d812908ee08ec01f80070062064c21480290822122c24280f11e32025408990b9218602e42ad82eb07e2431444481250bfa493c1ce90be8053062420e8119023d002621681c107b100161b786cb0859000e8ae8007223a000c0048029005608e4002915900861f5c01b404386420e32002c00921de010c8a780290446219c92b8005221500ae024800921de010c8a780290446219c92b910b00564564002c00510fe0d4c87c90c105aa451a015c00900520b04021804b190e011c01f90dd00561e2c92f831b07be13e2025c00900520b04877910b016e43041a98cb9228e0b5c87c4049801243bc021914f24ce088a001c0090052001c06e804922ba1c4c0014049801200a406e871d22b9010e00480290086037422682c08087010c0148009058200740259454808700a400490ef22aa180c003911d01ba0b0400e892d0c3611340258df1192a08dc8ae915910da1c4caa7925b006a0a9c8ae80f309c2002487791550c06165c3d780bf22b6037c3a3872f05f900de0148043221500ae8aa90390056453a004c0292216002401b82bf0092090a01bd11d003a08f48ab804d053e00dc063404d8052442c00480ed00930b6c021c353228d002600e823d22b2002415f8061018d002688e801d0052442c84d8009015e0a7c36891552276495c44280d2805300a40248243001200741698042809300a4877909b000e4474121817d04be0b2c8a3957922b243e4433862f24f2087c89d404385760a7c0ab4029a23a001c15b9157057243bc026802913ae21a4443804905a60184021404da23a0adc15c801d000e0124117806905a60b2c16783ab22b201840ab90f9228e18bc04a89a102720c742504049a182001c88e80ed003a0ae415b90ef22ae4f24433886924f2221c02490f900b62f4412a915922760c8c168914680930a7489d9155006e093a004c8250011010e00382ea806f1c14357402d80c2055c0898094803b00c4003c01d000e00b413d829121ed00b600e800721ea09fc88b401d803a0134137802d012a018c021803701ba065430b806502962ca402482e700be3b5c192912680cb01ec026802d012a001c03280670f16449a03dc037000e43f48908279227d019e0268063005a09bc00e803701ba185c04a80610c6a0b0c07d85d5000e0194892911b152e435c1848d0480cb1c1487c827922750186073887922461c148b1403784de00dc40c8067000e028487b4043800e273a01bc04d0c22018c016801d04de0b044d7804308b6019476b8061006e060416180a30aa2017c4aa4037803a440c84a80af1dae013416089af08b6010c0b5861104de042c08680fb01f2446c121911d085e017404f80370da2448c31a867b069a0bf41f285b90e5e14bc3a281c521ad00de01b826f1102493c1cf860b03c244947b290d680c3019484a801d05820134308806300c203e403d911c80c3425476b8063005a09bc02682c3009201840f090d680f7007488180af009a26bc07d911b085e00dc066882f249e0e7c305912506163412032c04d00c6007416089af08b6010c0b58611005a0254003826f05ce01940458b1b0c6a19ec024824305860bf41f2805d021a05ec29780ab00f62102055c16905f6009c07e81ae8117001c016809505ce022c055827921fe1bfc87c40aba6764502045c063003a001c0a282e080cb01947674061809a007416089af08b6010c03081c512a901ee58d82db0485018e0038062805b001c0168063a06240b413c9034805b09bc00e8007009a018c38e8717032a00b441082e0805b013400e826f0e3a1754182819500f61c5c00382e1192204f401680a3033a05dc08581d2803b001c026801d01160ae40a880ab20620aec81e80b305a640fc37c80950e464102059d01120620024098903881570074026800701160ae40a880ab21ea424c09682bb001243f416990ff0df202543919100815709fc13d91168117154c045827504f643a2045c007240e43d200ec01d01160286033938721d9022e00e8067000e43da033c00700ce43d414290e480cf09e413990e8803b001c024801d1d9e3b5c032c2791dbd018e0038a0c8093001c026878f1419007602689af08b6010c003801d00c20124829830911690126026826f008626bc30b845b003a018402480630586179c4aa81c5060e0c543c58a0e80c7013415c8043135e116c00e80610092022c1218723141d0186026826f07c639543bd8789141d007602689af08b60ae402195f90c2e03e4121808b00c2058400e4061809a26bc02182b901f2090c04595f90c2e01840b4831502221e2c3a7809508d2264a030c04d135e116c30b801d809a03e41378111064a0072024c177033a074a00ec0630129001e026801d009226bc3168007126e004a003c26f009a) (ReplayFast.packedGroup 6 0xc2a58023004e0dfc6b8843713be05bc036819b268a0e62013c7f1000500963fc8380801b002401184470842001c04a800d0046000c2a582010ff2034400d85dd0385002601184470842001c04a80030b1a008c3fc9303004a023c0af84f906960022012c0972aed008e00181c10025007e4c58098803b000c98180128033013c00940018002000a00ac4150b3601fc21d400d907600c2005c0030b16114448b84568007004c00580030745002e0059611002a47ac476923d0032000c1bf94890731000e00588df0005002e00a802323d623bc91085330106116c00185850aa206b43ad80950202003410685250ade1e94005816f063609240f484db021e255424c801c801b000c01181ad012a124c006801d83460092006c1ad012a008c24980150a6647ac47792210b0a020c00181010eb6154447680190b321354012893725a6191c006907d0f3e231c20f88a30826007403c83d3021e18e431a80a712a600cc236401d81061d6c001855125a6178400a80230a6647ac47792210b0a0404429801925fe274c00e400d81061d6c0018551004606b404a8493004a4b4c3bd89370032178400a853323d623bc9108585020223c445b885311da4dc422d84cd004e4bfc4e9801d0846003421a8104801b007c00687bd0abe417429782fd077a0ad47e18688804f191c49b807907a6043c1af809c804b00548f588ed247a006401284cd29121162012c0150b0a41f418680848047020c00180150b0a13540c6836d0b3a15440d6875b012a17840118367195613640cf879f275225044a28853117620f420980290886231c01284110aca15c40ee81db25fe009c05e852d0232145416240298eb607ac2928f590f4a092400684da804b000c0cf8095002a161426a88c70822046cb118155042a4ce4065816f0b7a52749aa80308047020c001875b0bc206b404a855106da063400a81a3015a4b4c26c8465179a22fc46780230bb6043c82e800d0a4a1ef4221868b118a078421c402380061d6c2f0818d015a13645e688510f3e15449698937035a025400a858509aa01e497f89d3003a104446389730886036405a401d803e4bfc00e401f8ac2523200ec4d30ef6000c0d1801d017a009c1328119068600f458d803a803b000c00a85850566030c06280cf03c6056c8f64003802a161400183b30276007483e83a8803b0074001813b002a0ecc8f588ed247a5224b0883ae803b000c1dc4015800600541dc801500060ecc09d8103272e31fc1d44015802a0fc41d193bf0799005600c8015004628d41ee9397081a059c04a869311da48f4a4483f502f2004a00ac01318fe4efc2c0801906de41f41bf400ba3d623bc429858103c603140a640038362000c00c821b003a004c00192f711de214c0d88019043614ec2c080152746078c062816b00160dfc3ad823d0bd60b1c15985230122247c00f8085074231fc266401f8b5a16f4040832a802b000c97b88ef10a606c400c821b002a0dfc21081731466031400540158362000c00c821b0eb608f423084a70082011c2fd81f90541002e2c08d7f020e03a40444007835a004a001c3cd002a1364a0f801509b206341aa8241001600c43ad800300da001c0148367269e02b2003c16f003d000e0058031000e005426c824106aa000c0d8875b00560aa40168039004900b62c381ad012a1e7ca3d83f109aa06fc46380db005e1042012c01509b206c4001800b0062001c120875b00560aa42c38397005a0b0416382b3004a0d9c1ba81ab126e0f4a012c0030362005426c800b0062001c120875b00560aa42c38397005a01141aa8109031a065c1a393a9130e250c1f892f111261644070802507fe045412981a900d500b60058031002a136412083550006063406280d5015a11540cb83472752261c4a083f110a650d49d0402b816203642d981350089002e00a84d90482063411e800b0b5a00ac3ad81eb1eb100ae00a84d9048208f41aa800b0b5a115423093a912821e7c2ce82a903160fc40c1947b28aa0882005c02b002a1364120823d00d20d543cf859d000604240c681b1013602040468149029e01c42f582c70b5211ac15682b3028e148c04a845500160aa42aa93a90822250423988a1031614a41e4835d07e205fc17984828057005426c8241047a0d5400181091c9211540cb93a91282250c42992f1005601b404d853d037605bc230402b802a1364001810918a208f40c680ed02a2031406a80d9019e28cc0e680e3075a009c1f8857704ba00f4796930b0e461972001c01509b206c402a80070062000c120802b047a01b4039809302e9000e0c6893d1096330c04a84110916000c0c38523047d00ae0d88055000e00c400a84d9031a0d54120823d26c211540cb93a91282250c42992f11d620fc43b3854308c209140b7852526720aa2014c34703aa4ea200fc17327420fc200ac02b002a025401b806d0362079410d83cd003e0d7c07b802907e200d4092844901b21274001401f87460f340d881e50436001c018818d003e02a41b68cab01ae0d9a00fc3a3079a00dc015803f0362079410d8007006206349d3801f005211941b083670716429a015c1b103ca086c0038031006e063403a83cd00ee14b41d1801f00520d7c232836107ae0d9c3d88392805300dc03680f728f60fc200ac1b103ca086c0038031002a))) (q (ReplayFast.packedGroup 3 0x1c210858f0a4604843a087f90f6d004e0118009000e10844299221003d00360118003000e0dbc2c7858b001a0e649d48947203a4dfc012837e801b008c00180070b1e068c3fc88b50036030402b40098026000c0118201009d001e0118201000600640098007012a272401180030842111c0048497001a12e41c788fd0a6e0054016842c802b032c26a80030b1a487499c874110a2215c4608014801b004c0048023088e000c2c68007012a009c216802906fe061400680a48053001c04a80130046111c0048027085a56b40018421005200ac018883b005b0294981402b80460e6404380028053008c655836e804f) (q (ReplayFast.packedGroup 2 0x1442a487f9036600443db8141010e49341968031002e003c0b4826712aa028c7858020800b002400180071a020254011858f06de16743cf842109aa161400684b9071e004c4248941002a233c45184130016058c02884a326320014a6c400b80460024210838f0a6e12e400385230015005601180090006) (ReplayFast.packedGroup 0 0x616840118201000e162c00080050b1e07dc291801d02c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40756 : (runProg 6 (evenMask 217) (s40756,get4 s40756 0) p40756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h64 h78 h87 h88 h92 h93 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R Z6686 u64 64),(R u1 Z3 1)⟩,⟨Z776,(R Z4366 u22 22),Z776,Z776⟩,⟨Z1881,Z5252,Z1881,Z1881⟩,⟨(R u49 Z2525 49),Z5960,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3521,(R Z6873 u64 64),Z173⟩,⟨Z998,(R Z4686 u62 62),Z998,Z998⟩,⟨Z2054,Z5383,Z2054,Z2054⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3774,(R (R Z7319 u16 16) u64 64),Z330⟩,⟨(R Z1301 u93 93),Z4848,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2213 43),(R (R Z5497 u22 22) u62 62),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2852,(R (R Z6292 u16 16) u64 64),Z2852,Z2852⟩⟩,⟨⟨Z501,(R Z4084 u32 32),(R Z7482 u64 64),Z501⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z4987 u26 26),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5755 u32 32),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3042 107),(R Z6469 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z6752 u88 88),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),(R Z4474 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1925 109),Z5284,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2557 113),Z6006,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3591,(R (R Z6931 u16 16) u64 64),Z189⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4736 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2076,(R Z5410 u62 62),Z2076,Z2076⟩,⟨Z2770,Z6178,Z2770,Z2770⟩⟩,⟨⟨Z354,Z3829,(R (R Z7339 u16 16) u88 88),Z354⟩,⟨Z1362,Z4879,Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R (R Z5610 u26 26) u32 32),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2880,(R Z6348 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),Z4206,(R (R Z7646 u88 88) u92 92),(R u107 Z547 107)⟩,⟨Z1755,(R Z5020 u32 32),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5777 u32 32) u62 62),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),Z6508,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3401,(R (R Z6778 u16 16) u64 64),(R u65 Z63 65)⟩,⟨Z922,(R Z4560 u32 32),Z922,Z922⟩,⟨Z1972,(R Z5312 u62 62),Z1972,Z1972⟩,⟨(R u113 Z2616 113),(R Z6040 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R Z7062 u16 16),(R u65 Z232 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4787,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2092,(R Z5446 u22 22),Z2092,Z2092⟩,⟨Z2786,Z6218,Z2786,Z2786⟩⟩,⟨⟨Z383,Z3882,(R (R Z7359 u16 16) u92 92),Z383⟩,⟨(R Z1410 u92 92),(R Z4922 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z5645 u26 26) u62 62),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2946,Z6392,Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),(R Z4248 u62 62),(R (R Z7758 u64 64) u92 92),(R Z591 u16 16)⟩,⟨(R u43 Z1793 43),(R Z5193 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2481,Z5806,Z2481,Z2481⟩,⟨Z3211,(R (R Z6566 u64 64) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R Z6824 u88 88),(R u65 Z117 65)⟩,⟨Z970,Z4608,Z970,Z970⟩,⟨Z2017,(R (R Z5350 u26 26) u62 62),Z2017,Z2017⟩,⟨Z2667,Z6080,Z2667,Z2667⟩⟩,⟨⟨Z296,Z3735,(R (R Z7187 u16 16) u64 64),Z296⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4808 u22 22),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2155,(R Z5474 u22 22),Z2155,Z2155⟩,⟨(R u87 Z2823 87),(R (R Z6256 u16 16) u92 92),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R Z7389 u16 16),(R u65 Z434 65)⟩,⟨(R u29 Z1584 29),(R Z4954 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2315 109),(R Z5685 u62 62),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2988 124),Z6432,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z4331 u22 22) u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1859,(R Z5215 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2509 113),Z5842,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3262,Z6646,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3310,Z6696,(R u1 Z18 1)⟩,⟨Z811,(R (R Z4430 u26 26) u32 32),Z811,Z811⟩,⟨Z1885,Z5257,Z1885,Z1885⟩,⟨(R u49 Z2529 49),(R Z5968 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3547,(R Z6885 u16 16),Z177⟩,⟨Z1002,Z4696,Z1002,Z1002⟩,⟨Z2058,Z5392,Z2058,Z2058⟩,⟨Z2731,Z6142,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z334 87),Z3800,(R Z7324 u16 16),(R u87 Z334 87)⟩,⟨Z1341,(R Z4862 u32 32),Z1341,Z1341⟩,⟨(R u43 Z2218 43),(R Z5502 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2861 u64 64),(R Z6302 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4098,(R Z7526 u92 92),(R Z508 u78 78)⟩,⟨(R (R Z1676 u88 88) u92 92),Z4996,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u109 Z2356 109),(R Z5760 u32 32),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3083 124),(R Z6476 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R Z6763 u64 64),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4488,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z5290 u62 62),Z1943,Z1943⟩,⟨(R u49 Z2576 49),Z6014,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z193,Z3633,(R Z6995 u92 92),Z193⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4749 u62 62),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2080,(R (R Z5431 u22 22) u26 26),Z2080,Z2080⟩,⟨Z2774,(R Z6186 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z360,Z3843,(R (R Z7343 u16 16) u92 92),Z360⟩,⟨Z1369,Z4885,Z1369,Z1369⟩,⟨(R u107 Z2238 107),(R (R (R Z5615 u26 26) u32 32) u62 62),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2890 u88 88),Z6358,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4218,(R (R Z7672 u64 64) u88 88),(R u107 Z556 107)⟩,⟨Z1771,Z5031,Z1771,Z1771⟩,⟨Z2435,(R Z5782 u32 32),Z2435,Z2435⟩,⟨(R u109 Z3145 109),Z6518,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,Z6787,(R u65 Z67 65)⟩,⟨Z927,(R Z4570 u32 32),Z927,Z927⟩,⟨Z1982,(R Z5318 u22 22),Z1982,Z1982⟩,⟨Z2640,Z6052,Z2640,Z2640⟩⟩,⟨⟨(R u14 Z258 14),Z3683,(R Z7081 u64 64),(R u14 Z258 14)⟩,⟨(R u87 Z1185 87),Z4793,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2096,(R Z5450 u22 22),Z2096,Z2096⟩,⟨Z2793,(R Z6230 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z390,Z3886,(R Z7372 u16 16),Z390⟩,⟨(R (R Z1434 u26 26) u32 32),Z4931,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5664 u32 32),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R (R Z2972 u26 26) u60 60) u62 62),(R Z6404 u88 88),(R (R (R Z2972 u26 26) u60 60) u62 62),(R (R (R Z2972 u26 26) u60 60) u62 62)⟩⟩,⟨⟨Z602,Z4268,Z7803,Z602⟩,⟨(R u107 Z1827 107),Z5200,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2485,(R Z5816 u62 62),Z2485,Z2485⟩,⟨(R Z3235 u64 64),Z6608,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z6842 u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z981 87),Z4626,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2028,Z5359,Z2028,Z2028⟩,⟨(R u124 Z2671 124),Z6088,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z300,Z3741,(R (R Z7295 u16 16) u88 88),Z300⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z4826 u26 26),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2176,(R (R Z5479 u22 22) u62 62),Z2176,Z2176⟩,⟨Z2830,(R Z6268 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R Z7399 u88 88),(R u65 Z446 65)⟩,⟨(R u87 Z1603 87),(R Z4959 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2320 109),Z5693,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z6440,Z2997,Z2997⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4340 u22 22),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1864,(R (R Z5220 u22 22) u62 62),Z1864,Z1864⟩,⟨(R u113 Z2513 113),Z5853,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3294,Z6658,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z6715 u16 16),(R u65 Z22 65)⟩,⟨Z821,(R Z4444 u26 26),Z821,Z821⟩,⟨Z1889,(R Z5271 u32 32),Z1889,Z1889⟩,⟨(R u113 Z2549 113),Z5980,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3557,(R Z6916 u64 64),Z181⟩,⟨Z1006,(R Z4704 u62 62),Z1006,Z1006⟩,⟨Z2062,Z5398,Z2062,Z2062⟩,⟨(R Z2757 u22 22),Z6152,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z341,Z3814,(R Z7329 u16 16),Z341⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4867 u32 32),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z5588 u26 26) u32 32),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,Z6320,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z516 43),(R Z4116 u62 62),(R Z7560 u64 64),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5001,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),(R (R Z5766 u32 32) u62 62),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3099 124),(R Z6486 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R (R Z6767 u16 16) u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4498,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,Z5298,Z1959,Z1959⟩,⟨(R u49 Z2590 49),Z6024,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,Z7025,(R u1 Z201 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4772,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2084,(R (R Z5436 u22 22) u26 26),Z2084,Z2084⟩,⟨Z2778,(R Z6196 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z369,Z3854,(R Z7348 u16 16),Z369⟩,⟨Z1397,Z4893,Z1397,Z1397⟩,⟨Z2242,(R (R Z5623 u26 26) u62 62),Z2242,Z2242⟩,⟨(R u49 Z2895 49),Z6372,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4230,(R (R Z7677 u64 64) u88 88),Z565⟩,⟨Z1776,Z5043,Z1776,Z1776⟩,⟨(R (R Z2459 u16 16) u64 64),Z5789,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3198,(R Z6544 u92 92),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R Z6796 u92 92),(R u65 Z71 65)⟩,⟨Z934,(R (R Z4582 u32 32) u62 62),Z934,Z934⟩,⟨Z1990,(R Z5323 u22 22),Z1990,Z1990⟩,⟨Z2651,Z6060,Z2651,Z2651⟩⟩,⟨⟨Z277,Z3708,(R Z7129 u92 92),Z277⟩,⟨(R u87 Z1189 87),Z4798,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2100,(R (R Z5465 u22 22) u32 32),Z2100,Z2100⟩,⟨(R Z2811 u23 23),(R Z6240 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z400 u88 88),Z3987,(R Z7378 u16 16),(R Z400 u88 88)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z4936,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5668 u32 32),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2978,(R Z6412 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z613,(R Z4308 u62 62),Z7834,Z613⟩,⟨Z1838,Z5204,Z1838,Z1838⟩,⟨(R u49 Z2495 49),(R Z5826 u62 62),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3239,Z6618,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z158,Z3496,Z6857,Z158⟩,⟨Z990,Z4648,Z990,Z990⟩,⟨Z2046,(R Z5374 u32 32),Z2046,Z2046⟩,⟨Z2677,Z6096,Z2677,Z2677⟩⟩,⟨⟨Z309,Z3760,(R Z7302 u16 16),Z309⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z4833 u26 26),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨Z2201,(R Z5484 u22 22),Z2201,Z2201⟩,⟨Z2834,(R Z6274 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u14 Z466 14),Z4048,(R Z7422 u64 64),(R u14 Z466 14)⟩,⟨(R u87 Z1607 87),(R (R Z4964 u22 22) u62 62),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),Z5698,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3018 43),(R Z6448 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z752,(R Z4350 u22 22),Z752,Z752⟩,⟨Z1870,(R Z5241 u26 26),Z1870,Z1870⟩,⟨(R u113 Z2517 113),Z5859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3298,(R Z6669 u64 64),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R Z6730 u64 64),(R u65 Z26 65)⟩,⟨(R Z825 u78 78),(R Z4452 u26 26),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1905 45),(R Z5276 u32 32),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2553 113),(R Z5992 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3583,(R (R Z6922 u16 16) u92 92),Z185⟩,⟨Z1018,(R Z4729 u62 62),Z1018,Z1018⟩,⟨Z2066,Z5403,Z2066,Z2066⟩,⟨Z2763,(R Z6168 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z345 87),Z3820,(R (R Z7335 u16 16) u88 88),(R u87 Z345 87)⟩,⟨(R Z1358 u94 94),Z4871,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z5596 u26 26) u62 62),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,Z6332,Z2872,Z2872⟩⟩,⟨⟨(R u43 Z528 43),(R Z4194 u22 22),(R (R Z7577 u64 64) u88 88),(R u43 Z528 43)⟩,⟨Z1742,(R Z5015 u32 32),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5772 u32 32) u62 62),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6494 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R Z6773 u16 16),(R u1 Z43 1)⟩,⟨(R Z906 u22 22),(R Z4508 u62 62),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1966,(R Z5305 u62 62),Z1966,Z1966⟩,⟨(R u113 Z2604 113),Z6032,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R (R Z7056 u16 16) u88 88),(R u65 Z225 65)⟩,⟨Z1127,Z4780,Z1127,Z1127⟩,⟨Z2088,(R (R (R Z5441 u22 22) u26 26) u62 62),Z2088,Z2088⟩,⟨Z2782,Z6208,Z2782,Z2782⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R (R Z7355 u16 16) u92 92),(R Z378 u16 16)⟩,⟨Z1404,(R Z4899 u62 62),Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R (R Z5636 u26 26) u62 62),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),Z6382,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4240,(R Z7682 u88 88),(R Z586 u16 16)⟩,⟨Z1781,Z5050,Z1781,Z1781⟩,⟨Z2476,Z5798,Z2476,Z2476⟩,⟨(R Z3207 u94 94),(R Z6558 u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z6812,(R u1 Z91 1)⟩,⟨(R Z959 u23 23),Z4592,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1994,(R (R Z5342 u26 26) u32 32),Z1994,Z1994⟩,⟨(R u124 Z2662 124),Z6072,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z289,Z3716,(R (R Z7178 u16 16) u92 92),Z289⟩,⟨(R u87 Z1193 87),(R Z4804 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5469 u22 22) u32 32),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R (R Z6248 u16 16) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z404 u88 88),(R Z4000 u26 26),(R Z7385 u16 16),(R Z404 u88 88)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z4947,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u45 Z2309 45),(R Z5678 u62 62),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2984 124),Z6424,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4322 u22 22),(R Z7841 u64 64),(R Z617 u92 92)⟩,⟨Z1850,(R Z5210 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R Z5833 u62 62),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,Z6630,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z162,Z3503,Z6869,Z162⟩,⟨Z994,Z4672,Z994,Z994⟩,⟨Z2050,(R Z5378 u32 32),Z2050,Z2050⟩,⟨(R u49 Z2694 49),(R Z6108 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3764,(R Z7314 u16 16),(R Z323 u23 23)⟩,⟨Z1283,(R Z4839 u32 32),Z1283,Z1283⟩,⟨Z2205,(R (R Z5492 u22 22) u62 62),Z2205,Z2205⟩,⟨Z2844,(R Z6284 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z489,(R Z4064 u22 22),(R (R Z7433 u64 64) u88 88),Z489⟩,⟨Z1617,(R Z4982 u26 26),Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z5704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z6456 u88 88) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z772,(R (R Z4361 u22 22) u62 62),Z772,Z772⟩,⟨Z1877,(R Z5248 u32 32),Z1877,Z1877⟩,⟨(R u113 Z2521 113),(R Z5871 u62 62),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3302 124),Z6678,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3307 124),Z6690,(R u1 Z4 1)⟩,⟨Z808,(R Z4367 u22 22),Z808,Z808⟩,⟨Z1882,Z5253,Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z5962,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3525,(R Z6877 u64 64),Z174⟩,⟨Z999,(R Z4688 u62 62),Z999,Z999⟩,⟨Z2055,Z5384,Z2055,Z2055⟩,⟨(R u113 Z2718 113),(R Z6124 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3793,(R (R Z7320 u16 16) u88 88),Z331⟩,⟨(R Z1302 u93 93),(R Z4859 u32 32),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2214 43),(R Z5498 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2853,Z6296,Z2853,Z2853⟩⟩,⟨⟨Z505,Z4088,(R (R Z7502 u88 88) u92 92),Z505⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R Z4989 u26 26) u62 62),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2334 45),(R Z5756 u32 32),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3044 107),(R Z6470 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z6757,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4476 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1930 109),Z5286,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2558 113),Z6007,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3613,Z6953,Z190⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4738 u26 26),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2077,Z5411,Z2077,Z2077⟩,⟨Z2771,Z6180,Z2771,Z2771⟩⟩,⟨⟨Z356,Z3830,(R (R Z7340 u16 16) u88 88),Z356⟩,⟨Z1365,(R Z4881 u62 62),Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R (R Z5611 u26 26) u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2883,Z6350,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z548 107),Z4208,(R (R Z7647 u88 88) u92 92),(R u107 Z548 107)⟩,⟨Z1756,Z5023,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5778 u32 32),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),Z6510,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3403,Z6779,(R u65 Z64 65)⟩,⟨Z923,(R Z4564 u32 32),Z923,Z923⟩,⟨Z1973,(R (R Z5314 u22 22) u26 26),Z1973,Z1973⟩,⟨(R u113 Z2617 113),Z6044,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3675,(R Z7063 u16 16),Z244⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4789 u32 32),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2093,(R Z5447 u22 22),Z2093,Z2093⟩,⟨Z2787,Z6220,Z2787,Z2787⟩⟩,⟨⟨Z384,Z3883,(R (R (R Z7361 u16 16) u64 64) u92 92),Z384⟩,⟨(R Z1411 u92 92),Z4925,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5648 u26 26) u62 62),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R (R Z2968 u26 26) u60 60) u62 62),Z6396,(R (R (R Z2968 u26 26) u60 60) u62 62),(R (R (R Z2968 u26 26) u60 60) u62 62)⟩⟩,⟨⟨Z592,Z4251,Z7797,Z592⟩,⟨(R u107 Z1815 107),(R Z5195 u26 26),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2482,Z5807,Z2482,Z2482⟩,⟨Z3229,(R (R Z6568 u64 64) u92 92),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z6826 u88 88),(R u65 Z118 65)⟩,⟨Z971,(R Z4616 u62 62),Z971,Z971⟩,⟨Z2018,(R Z5353 u32 32),Z2018,Z2018⟩,⟨(R u124 Z2668 124),Z6082,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z297 u78 78),Z3737,Z7280,(R Z297 u78 78)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4809 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2172,(R Z5475 u22 22),Z2172,Z2172⟩,⟨Z2827,(R Z6262 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R Z7392 u16 16),(R u65 Z437 65)⟩,⟨(R u29 Z1585 29),(R (R Z4956 u22 22) u32 32),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2316 109),Z5687,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z6434,Z2989,Z2989⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4332 u22 22) u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1861,(R Z5216 u22 22),Z1861,Z1861⟩,⟨(R u113 Z2510 113),Z5843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z6648,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3314,(R Z6698 u64 64),(R u65 Z19 65)⟩,⟨Z812,(R (R Z4432 u26 26) u32 32),Z812,Z812⟩,⟨Z1886,(R Z5268 u32 32),Z1886,Z1886⟩,⟨(R u49 Z2530 49),Z5972,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3550,(R Z6900 u64 64),Z178⟩,⟨Z1003,(R Z4701 u62 62),Z1003,Z1003⟩,⟨Z2059,(R Z5395 u62 62),Z2059,Z2059⟩,⟨Z2734,Z6144,Z2734,Z2734⟩⟩,⟨⟨Z335,Z3810,(R Z7326 u16 16),Z335⟩,⟨Z1342,(R Z4863 u32 32),Z1342,Z1342⟩,⟨(R u43 Z2222 43),(R (R Z5504 u22 22) u62 62),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2864 u64 64),(R Z6304 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4100,(R (R Z7530 u64 64) u92 92),(R Z510 u78 78)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z4997,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u109 Z2357 109),(R Z5761 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3089 124),(R Z6478 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R Z6764 u16 16),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z5291,Z1950,Z1950⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3635,(R (R Z7000 u64 64) u92 92),Z194⟩,⟨(R (R Z1041 u88 88) u92 92),Z4768,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2081,(R (R (R Z5433 u22 22) u26 26) u32 32),Z2081,Z2081⟩,⟨Z2775,(R Z6188 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z363,Z3845,(R Z7345 u16 16),Z363⟩,⟨Z1371,(R Z4887 u62 62),Z1371,Z1371⟩,⟨(R u107 Z2239 107),(R (R Z5616 u26 26) u32 32),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2891 u88 88),(R Z6362 u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R Z7673 u88 88),(R u107 Z557 107)⟩,⟨Z1772,(R Z5034 u62 62),Z1772,Z1772⟩,⟨(R Z2456 u64 64),(R (R Z5784 u32 32) u62 62),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3153 u93 93),Z6522,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6788,(R u65 Z68 65)⟩,⟨Z931,(R Z4572 u32 32),Z931,Z931⟩,⟨Z1985,(R Z5319 u22 22),Z1985,Z1985⟩,⟨Z2647,(R Z6054 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z262 14),Z3684,Z7087,(R u14 Z262 14)⟩,⟨(R u87 Z1186 87),Z4794,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2097,(R (R Z5452 u22 22) u62 62),Z2097,Z2097⟩,⟨Z2795,(R Z6232 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z392,Z3976,(R Z7375 u16 16),Z392⟩,⟨(R (R (R Z1435 u26 26) u32 32) u60 60),Z4932,(R (R (R Z1435 u26 26) u32 32) u60 60),(R (R (R Z1435 u26 26) u32 32) u60 60)⟩,⟨(R u107 Z2275 107),(R Z5665 u32 32),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2973 124),Z6406,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z604,(R Z4274 u32 32),(R Z7807 u64 64),Z604⟩,⟨(R u107 Z1828 107),Z5201,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2486,Z5818,Z2486,Z2486⟩,⟨(R Z3236 u64 64),Z6610,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3491,(R Z6843 u92 92),Z139⟩,⟨Z982,Z4628,Z982,Z982⟩,⟨Z2032,(R Z5361 u62 62),Z2032,Z2032⟩,⟨(R u124 Z2672 124),Z6090,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z302,Z3756,(R Z7296 u16 16),Z302⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R Z4828 u26 26) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨Z2177,(R Z5480 u22 22),Z2177,Z2177⟩,⟨(R u87 Z2831 87),(R Z6269 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R Z7401 u92 92),(R u65 Z449 65)⟩,⟨Z1604,(R Z4960 u22 22),Z1604,Z1604⟩,⟨(R u109 Z2321 109),Z5694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4344 u22 22),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1866,(R Z5221 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2514 113),(R Z5855 u62 62),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3295 124),Z6660,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R Z6719 u88 88),(R u65 Z23 65)⟩,⟨Z822,(R Z4446 u26 26),Z822,Z822⟩,⟨Z1890,(R Z5272 u32 32),Z1890,Z1890⟩,⟨(R u113 Z2550 113),(R Z5982 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3575,(R Z6918 u16 16),Z182⟩,⟨Z1007,Z4708,Z1007,Z1007⟩,⟨Z2063,Z5399,Z2063,Z2063⟩,⟨(R (R Z2759 u22 22) u62 62),Z6156,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u87 Z342 87),Z3816,(R (R Z7331 u16 16) u64 64),(R u87 Z342 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4868,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2226 107),(R Z5592 u26 26),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2868,Z6324,Z2868,Z2868⟩⟩,⟨⟨(R u43 Z519 43),Z4120,(R Z7563 u64 64),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5012 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R Z5767 u32 32),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6488 u88 88),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z6768 u16 16),(R u1 Z40 1)⟩,⟨Z883,Z4499,Z883,Z883⟩,⟨Z1962,Z5299,Z1962,Z1962⟩,⟨(R u49 Z2591 49),(R Z6025 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R Z7026 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1071 87),(R Z4774 u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2085,(R (R Z5437 u22 22) u26 26),Z2085,Z2085⟩,⟨Z2779,Z6202,Z2779,Z2779⟩⟩,⟨⟨Z372,Z3855,(R Z7349 u16 16),Z372⟩,⟨Z1400,Z4894,Z1400,Z1400⟩,⟨(R u43 Z2243 43),(R Z5626 u26 26),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2902 49),Z6374,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z573,Z4232,(R Z7678 u88 88),Z573⟩,⟨Z1778,(R Z5045 u62 62),Z1778,Z1778⟩,⟨(R (R Z2460 u16 16) u64 64),Z5791,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,(R Z6548 u92 92),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z6800,Z87⟩,⟨Z936,(R (R Z4584 u32 32) u62 62),Z936,Z936⟩,⟨Z1991,(R (R Z5325 u22 22) u62 62),Z1991,Z1991⟩,⟨(R u124 Z2659 124),(R Z6062 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z283,Z3710,(R (R Z7136 u64 64) u92 92),Z283⟩,⟨(R u87 Z1190 87),(R (R Z4800 u22 22) u26 26),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2101,(R (R Z5466 u22 22) u32 32),Z2101,Z2101⟩,⟨(R Z2813 u23 23),(R Z6242 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z401,(R Z3990 u22 22),(R (R Z7382 u16 16) u64 64),Z401⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z4937 u22 22),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 Z2299 45),(R (R Z5670 u32 32) u62 62),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z6418,Z2979,Z2979⟩⟩,⟨⟨(R Z614 u92 92),Z4312,(R Z7836 u64 64),(R Z614 u92 92)⟩,⟨Z1841,(R Z5206 u62 62),Z1841,Z1841⟩,⟨(R u49 Z2496 49),Z5827,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3242,Z6620,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z6858,Z159⟩,⟨Z991,Z4652,Z991,Z991⟩,⟨Z2047,(R Z5375 u32 32),Z2047,Z2047⟩,⟨Z2681,(R Z6100 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z315,Z3761,(R (R Z7306 u16 16) u64 64),Z315⟩,⟨Z1254,(R Z4834 u26 26),Z1254,Z1254⟩,⟨Z2202,(R (R Z5486 u22 22) u62 62),Z2202,Z2202⟩,⟨Z2840,(R Z6276 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z472 14),Z4056,(R (R Z7424 u88 88) u92 92),(R u14 Z472 14)⟩,⟨Z1608,(R Z4965 u22 22),Z1608,Z1608⟩,⟨(R u109 Z2325 109),(R Z5700 u62 62),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3021 u60 60),(R Z6450 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z753,(R Z4352 u22 22),Z753,Z753⟩,⟨Z1873,(R Z5242 u26 26),Z1873,Z1873⟩,⟨(R u113 Z2518 113),(R Z5862 u62 62),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3299,(R Z6672 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R Z6732 u16 16),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z4464 u26 26) u62 62),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1913,Z5277,Z1913,Z1913⟩,⟨(R u113 Z2554 113),Z6000,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3585,(R Z6926 u16 16),Z186⟩,⟨Z1019,(R Z4730 u62 62),Z1019,Z1019⟩,⟨Z2067,(R Z5406 u62 62),Z2067,Z2067⟩,⟨Z2764,(R Z6170 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z346 87),Z3821,(R (R Z7336 u16 16) u88 88),(R u87 Z346 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4872,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R Z5597 u26 26),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2874,Z6336,Z2874,Z2874⟩⟩,⟨⟨(R u43 Z531 43),(R Z4196 u22 22),(R (R Z7596 u64 64) u92 92),(R u43 Z531 43)⟩,⟨Z1743,(R Z5016 u32 32),Z1743,Z1743⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5773 u32 32),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6496 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R Z6774 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4512,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1967,Z5306,Z1967,Z1967⟩,⟨(R u113 Z2605 113),Z6034,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R Z7057 u16 16),(R u65 Z226 65)⟩,⟨Z1128,(R Z4782 u62 62),Z1128,Z1128⟩,⟨Z2089,(R (R Z5442 u22 22) u26 26),Z2089,Z2089⟩,⟨Z2783,Z6210,Z2783,Z2783⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R (R Z7356 u16 16) u92 92),(R Z379 u16 16)⟩,⟨(R Z1407 u92 92),Z4900,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),(R Z5638 u26 26),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2934 113),Z6384,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4245 u62 62),(R (R Z7686 u64 64) u88 88),(R Z587 u16 16)⟩,⟨Z1782,(R Z5052 u62 62),Z1782,Z1782⟩,⟨Z2477,Z5802,Z2477,Z2477⟩,⟨(R Z3208 u94 94),(R Z6560 u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R (R Z6819 u88 88) u92 92),(R u1 Z100 1)⟩,⟨(R u87 Z967 87),Z4596,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1995,(R Z5343 u26 26),Z1995,Z1995⟩,⟨(R u124 Z2663 124),Z6074,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z292,Z3719,(R Z7180 u16 16),Z292⟩,⟨(R u87 Z1194 87),(R Z4805 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5471 u22 22) u32 32) u62 62),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2820 87),(R Z6250 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z405 u88 88),Z4004,(R Z7386 u16 16),(R Z405 u88 88)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z4950 u62 62),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5681,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z2985 124),Z6426,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4324 u22 22),Z7843,(R u109 Z657 109)⟩,⟨Z1853,(R (R Z5212 u22 22) u32 32),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R Z5837 u62 62),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z6634,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z164,Z3506,Z6870,Z164⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨Z2051,(R (R Z5380 u32 32) u62 62),Z2051,Z2051⟩,⟨(R u113 Z2708 113),Z6112,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3765,(R Z7315 u16 16),(R Z326 u23 23)⟩,⟨Z1284,Z4843,Z1284,Z1284⟩,⟨Z2206,(R Z5493 u22 22),Z2206,Z2206⟩,⟨Z2846,(R Z6286 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z495,(R Z4070 u26 26),(R Z7448 u92 92),Z495⟩,⟨(R u87 Z1618 87),(R Z4983 u26 26),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2329,(R Z5707 u62 62),Z2329,Z2329⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6464 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z773,(R (R Z4362 u22 22) u62 62),Z773,Z773⟩,⟨Z1878,Z5249,Z1878,Z1878⟩,⟨Z2522,Z5894,Z2522,Z2522⟩,⟨(R u124 Z3303 124),Z6680,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3308 124),Z6692,(R u1 Z8 1)⟩,⟨Z809,(R Z4368 u22 22),Z809,Z809⟩,⟨Z1883,Z5254,Z1883,Z1883⟩,⟨(R u49 Z2527 49),Z5964,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3545,(R Z6880 u64 64),Z175⟩,⟨Z1000,Z4690,Z1000,Z1000⟩,⟨Z2056,Z5385,Z2056,Z2056⟩,⟨(R u113 Z2719 113),Z6126,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,(R Z7321 u16 16),(R u87 Z332 87)⟩,⟨(R Z1305 u93 93),(R Z4860 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2216 43),(R Z5499 u22 22),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2856,Z6298,Z2856,Z2856⟩⟩,⟨⟨(R Z506 u78 78),Z4092,(R Z7507 u88 88),(R Z506 u78 78)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z4990 u26 26),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5757 u32 32),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u107 Z3045 107),(R Z6472 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z6758,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4480,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),Z5287,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2574,Z6008,Z2574,Z2574⟩⟩,⟨⟨Z191,Z3620,(R Z6970 u64 64),Z191⟩,⟨(R Z1038 u88 88),(R Z4741 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2078,(R Z5413 u62 62),Z2078,Z2078⟩,⟨Z2772,Z6182,Z2772,Z2772⟩⟩,⟨⟨Z357,Z3831,(R (R Z7341 u16 16) u88 88),Z357⟩,⟨Z1367,Z4883,Z1367,Z1367⟩,⟨(R u107 Z2236 107),(R (R Z5612 u26 26) u32 32),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2888 u88 88),Z6352,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4214 u32 32),(R (R Z7649 u88 88) u92 92),(R u107 Z551 107)⟩,⟨Z1768,Z5024,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5779 u32 32),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),Z6514,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3405,(R Z6781 u88 88),(R u65 Z65 65)⟩,⟨Z924,(R Z4566 u32 32),Z924,Z924⟩,⟨Z1979,(R Z5315 u22 22),Z1979,Z1979⟩,⟨Z2626,Z6048,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3680,(R Z7064 u16 16),Z247⟩,⟨(R (R Z1145 u88 88) u94 94),Z4791,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2094,(R Z5448 u22 22),Z2094,Z2094⟩,⟨Z2789,Z6222,Z2789,Z2789⟩⟩,⟨⟨Z386,Z3884,(R Z7370 u16 16),Z386⟩,⟨Z1412,(R Z4927 u32 32),Z1412,Z1412⟩,⟨(R u107 Z2272 107),(R (R Z5652 u26 26) u62 62),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6400 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z593,Z4252,Z7798,Z593⟩,⟨(R u107 Z1818 107),Z5196,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R Z5809 u62 62),Z2483,Z2483⟩,⟨(R Z3232 u64 64),Z6604,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R Z6828 u64 64) u88 88),(R u65 Z126 65)⟩,⟨(R u87 Z979 87),Z4620,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2020,Z5357,Z2020,Z2020⟩,⟨(R u124 Z2669 124),Z6084,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3738,(R Z7293 u16 16),(R Z298 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4811 u22 22) u62 62),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2174,(R Z5476 u22 22),Z2174,Z2174⟩,⟨(R u87 Z2828 87),(R Z6264 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R (R Z7394 u16 16) u64 64),(R u65 Z440 65)⟩,⟨(R u29 Z1588 29),(R Z4957 u22 22),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2317 109),Z5689,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6436,Z2990,Z2990⟩⟩,⟨⟨Z724,(R Z4334 u22 22),Z724,Z724⟩,⟨Z1862,(R Z5217 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2511 113),(R Z5845 u62 62),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3291 124),(R Z6650 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R Z6700 u64 64),(R u65 Z20 65)⟩,⟨Z813,(R Z4436 u26 26),Z813,Z813⟩,⟨Z1887,(R Z5269 u32 32),Z1887,Z1887⟩,⟨(R u49 Z2531 49),Z5976,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3551,Z6906,Z179⟩,⟨Z1004,(R Z4702 u62 62),Z1004,Z1004⟩,⟨Z2060,Z5396,Z2060,Z2060⟩,⟨(R Z2755 u62 62),Z6146,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),Z3811,(R Z7327 u16 16),(R u87 Z336 87)⟩,⟨Z1343,(R Z4864 u32 32),Z1343,Z1343⟩,⟨(R u43 Z2223 43),(R Z5505 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2865 u64 64),Z6308,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4104,(R Z7551 u64 64),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4998,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),(R Z5762 u32 32),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3090 124),(R Z6480 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R Z6765 u16 16),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,(R Z5296 u62 62),Z1955,Z1955⟩,⟨(R u49 Z2587 49),Z6020,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R Z7021 u64 64),(R u1 Z195 1)⟩,⟨Z1042,(R Z4769 u22 22),Z1042,Z1042⟩,⟨Z2082,(R (R Z5434 u22 22) u26 26),Z2082,Z2082⟩,⟨Z2776,Z6190,Z2776,Z2776⟩⟩,⟨⟨Z365,Z3847,(R Z7346 u16 16),Z365⟩,⟨Z1383,Z4889,Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R Z5620 u26 26),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2892 u88 88),(R Z6364 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),Z4224,(R Z7674 u88 88),(R u107 Z558 107)⟩,⟨Z1774,Z5036,Z1774,Z1774⟩,⟨(R Z2457 u16 16),(R Z5785 u32 32),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3189,(R Z6540 u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R Z6792 u64 64),(R u65 Z69 65)⟩,⟨Z932,(R Z4574 u32 32),Z932,Z932⟩,⟨Z1988,(R Z5321 u22 22),Z1988,Z1988⟩,⟨(R Z2649 u60 60),(R Z6056 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z270 u22 22),Z3688,(R (R Z7108 u88 88) u92 92),(R Z270 u22 22)⟩,⟨(R u87 Z1187 87),Z4795,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2098,(R Z5453 u22 22),Z2098,Z2098⟩,⟨(R Z2809 u23 23),(R Z6236 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z394,Z3984,(R (R Z7376 u16 16) u64 64),Z394⟩,⟨(R (R (R Z1436 u26 26) u32 32) u60 60),Z4933,(R (R (R Z1436 u26 26) u32 32) u60 60),(R (R (R Z1436 u26 26) u32 32) u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5666 u32 32),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2975 124),Z6408,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z609,(R Z4276 u32 32),(R Z7822 u64 64),Z609⟩,⟨Z1833,Z5202,Z1833,Z1833⟩,⟨(R u49 Z2490 49),Z5819,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z6612,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3493,(R (R Z6847 u64 64) u92 92),Z141⟩,⟨Z986,Z4632,Z986,Z986⟩,⟨Z2043,Z5362,Z2043,Z2043⟩,⟨Z2673,Z6092,Z2673,Z2673⟩⟩,⟨⟨Z304,Z3758,(R (R Z7297 u16 16) u92 92),Z304⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4830 u26 26),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2178,(R Z5482 u22 22),Z2178,Z2178⟩,⟨(R u87 Z2832 87),(R Z6270 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z455,Z4036,Z7406,Z455⟩,⟨Z1605,(R Z4961 u22 22),Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R Z5696 u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3011 43),Z6444,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4346 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1867,(R Z5235 u26 26),Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z5856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3296 124),Z6664,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R Z6721 u92 92),(R u65 Z24 65)⟩,⟨Z823,(R Z4448 u26 26),Z823,Z823⟩,⟨(R u45 Z1892 45),(R Z5273 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2551 113),(R Z5984 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3581,(R (R Z6920 u16 16) u88 88),Z183⟩,⟨Z1008,(R Z4716 u62 62),Z1008,Z1008⟩,⟨Z2064,(R Z5401 u62 62),Z2064,Z2064⟩,⟨(R (R Z2760 u22 22) u62 62),Z6160,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u87 Z343 87),Z3817,(R (R Z7332 u16 16) u88 88),(R u87 Z343 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4869,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2227 107),(R Z5593 u26 26),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,Z6326,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z521 43),Z4189,(R Z7565 u64 64),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5013 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2381 u78 78),(R Z5769 u32 32),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z6490 u64 64) u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R (R Z6769 u16 16) u92 92),(R u1 Z41 1)⟩,⟨(R (R Z904 u22 22) u26 26),Z4500,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1964,(R Z5301 u62 62),Z1964,Z1964⟩,⟨(R u113 Z2602 113),(R Z6026 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3653,(R Z7036 u64 64),(R u1 Z213 1)⟩,⟨(R u87 Z1072 87),Z4776,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2086,(R (R Z5438 u22 22) u26 26),Z2086,Z2086⟩,⟨Z2780,Z6204,Z2780,Z2780⟩⟩,⟨⟨(R Z375 u16 16),Z3861,(R Z7350 u16 16),(R Z375 u16 16)⟩,⟨Z1401,(R Z4896 u62 62),Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R Z5627 u26 26),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2904 49),Z6376,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z579,Z4236,(R Z7679 u88 88),Z579⟩,⟨Z1779,Z5046,Z1779,Z1779⟩,⟨Z2474,Z5792,Z2474,Z2474⟩,⟨Z3205,(R Z6552 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z6801,Z88⟩,⟨(R Z957 u23 23),(R Z4586 u32 32),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1992,(R Z5326 u22 22),Z1992,Z1992⟩,⟨Z2660,(R Z6064 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z285,Z3712,(R Z7162 u64 64),Z285⟩,⟨(R u87 Z1191 87),(R Z4801 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5467 u22 22) u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R Z6244 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z402 u88 88),(R Z3992 u22 22),(R Z7383 u16 16),(R Z402 u88 88)⟩,⟨(R u30 (R u29 Z1470 29) 30),(R Z4942 u32 32),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u45 Z2306 45),(R Z5671 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,Z6420,Z2982,Z2982⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4318 u22 22) u26 26),Z7837,(R Z615 u92 92)⟩,⟨Z1847,Z5207,Z1847,Z1847⟩,⟨(R u49 Z2499 49),Z5828,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3244,Z6624,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z160,Z3500,Z6863,Z160⟩,⟨Z992,Z4656,Z992,Z992⟩,⟨Z2048,(R Z5376 u32 32),Z2048,Z2048⟩,⟨(R u49 Z2682 49),Z6102,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z3762,(R (R Z7308 u16 16) u88 88),Z318⟩,⟨(R u29 Z1266 29),(R (R Z4836 u26 26) u62 62),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2203,(R Z5487 u22 22),Z2203,Z2203⟩,⟨Z2841,(R Z6278 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z477 14),Z4060,(R Z7428 u88 88),(R u14 Z477 14)⟩,⟨(R u87 Z1615 87),(R Z4979 u26 26),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z5701,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6452 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z756,(R Z4354 u22 22),Z756,Z756⟩,⟨Z1875,(R (R Z5245 u26 26) u62 62),Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R Z5864 u62 62),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3300,Z6674,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,Z6742,(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R Z4466 u26 26),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1918 109),Z5281,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2555 113),Z6002,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3586,(R Z6927 u16 16),Z187⟩,⟨Z1025,(R Z4731 u62 62),Z1025,Z1025⟩,⟨Z2068,Z5407,Z2068,Z2068⟩,⟨Z2768,Z6174,Z2768,Z2768⟩⟩,⟨⟨Z348,Z3823,(R (R Z7337 u16 16) u88 88),Z348⟩,⟨Z1360,Z4876,Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R (R Z5608 u26 26) u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2877,Z6340,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z542 107),(R Z4202 u26 26),(R Z7622 u64 64),(R u107 Z542 107)⟩,⟨Z1752,(R Z5017 u32 32),Z1752,Z1752⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5774 u32 32),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,Z6504,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,(R Z6775 u16 16),(R u1 Z45 1)⟩,⟨Z920,(R Z4554 u32 32),Z920,Z920⟩,⟨Z1969,(R Z5308 u62 62),Z1969,Z1969⟩,⟨(R u113 Z2613 113),Z6036,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3670,(R (R Z7058 u16 16) u92 92),(R u65 Z227 65)⟩,⟨Z1131,Z4783,Z1131,Z1131⟩,⟨Z2090,(R (R Z5444 u22 22) u32 32),Z2090,Z2090⟩,⟨Z2784,Z6214,Z2784,Z2784⟩⟩,⟨⟨Z380,Z3880,(R (R Z7357 u16 16) u92 92),Z380⟩,⟨(R Z1408 u92 92),(R Z4903 u62 62),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z5641 u26 26) u62 62),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2937 113),Z6386,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4246 u62 62),(R Z7722 u64 64),(R Z588 u16 16)⟩,⟨Z1784,Z5053,Z1784,Z1784⟩,⟨Z2479,Z5803,Z2479,Z2479⟩,⟨(R Z3209 u94 94),(R Z6562 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R Z6821 u88 88),(R u65 Z115 65)⟩,⟨(R u87 Z968 87),Z4600,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1996,(R Z5347 u26 26),Z1996,Z1996⟩,⟨Z2664,Z6076,Z2664,Z2664⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z7182 u16 16),(R Z294 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4806 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5472 u22 22) u32 32),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,(R Z6252 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z406,(R Z4010 u32 32),(R (R Z7387 u16 16) u64 64),Z406⟩,⟨(R u29 (R Z1492 u13 13) 29),Z4951,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2313 109),Z5682,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2986 124),Z6428,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4329 u22 22) u32 32),(R Z7847 u64 64),(R u109 Z659 109)⟩,⟨Z1856,(R Z5213 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z5839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z6638,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z165,Z3517,Z6871,Z165⟩,⟨Z996,Z4678,Z996,Z996⟩,⟨Z2052,(R Z5381 u32 32),Z2052,Z2052⟩,⟨(R u113 Z2712 113),Z6116,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z3771,(R Z7316 u16 16),Z328⟩,⟨Z1290,Z4845,Z1290,Z1290⟩,⟨(R u43 Z2210 43),(R Z5494 u22 22),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2847,(R Z6288 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z499,(R Z4072 u26 26),(R (R Z7452 u64 64) u92 92),Z499⟩,⟨(R Z1621 u93 93),(R Z4985 u26 26),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2330 45),(R Z5753 u32 32),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3037 107),(R Z6466 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z774,(R (R Z4364 u22 22) u62 62),Z774,Z774⟩,⟨Z1879,Z5250,Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z5954,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3304,Z6682,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3309 124),Z6694,(R u1 Z9 1)⟩,⟨Z810,(R Z4424 u26 26),Z810,Z810⟩,⟨Z1884,(R Z5256 u62 62),Z1884,Z1884⟩,⟨(R u49 Z2528 49),(R Z5966 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3546,(R Z6882 u64 64),Z176⟩,⟨Z1001,Z4692,Z1001,Z1001⟩,⟨Z2057,Z5390,Z2057,Z2057⟩,⟨(R u113 Z2720 113),Z6140,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z333,Z3795,(R (R Z7322 u16 16) u92 92),Z333⟩,⟨(R Z1306 u93 93),(R Z4861 u32 32),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2217 43),(R (R Z5501 u22 22) u62 62),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2859,Z6300,Z2859,Z2859⟩⟩,⟨⟨(R Z507 u78 78),Z4096,(R (R Z7511 u64 64) u88 88),(R Z507 u78 78)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z4992 u32 32),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5759 u32 32) u62 62),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u124 Z3080 124),(R Z6474 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z6761,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4484,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z5288,Z1939,Z1939⟩,⟨Z2575,Z6012,Z2575,Z2575⟩⟩,⟨⟨Z192,Z3632,(R (R Z6981 u64 64) u88 88),Z192⟩,⟨(R Z1039 u92 92),Z4745,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2079,(R Z5417 u62 62),Z2079,Z2079⟩,⟨Z2773,Z6184,Z2773,Z2773⟩⟩,⟨⟨Z359,Z3842,(R (R (R Z7342 u16 16) u64 64) u88 88),Z359⟩,⟨Z1368,Z4884,Z1368,Z1368⟩,⟨(R u107 Z2237 107),(R (R Z5613 u26 26) u32 32),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2889 u88 88),(R Z6356 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4216 u32 32),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u107 Z554 107)⟩,⟨Z1770,Z5030,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5781 u32 32) u62 62),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),Z6516,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z6783 u92 92),(R u65 Z66 65)⟩,⟨Z926,(R Z4568 u32 32),Z926,Z926⟩,⟨Z1981,(R (R Z5317 u22 22) u32 32),Z1981,Z1981⟩,⟨Z2628,Z6050,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z249 14),Z3682,(R (R Z7067 u16 16) u64 64),(R u14 Z249 14)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4792,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2095,(R Z5449 u22 22),Z2095,Z2095⟩,⟨Z2790,Z6226,Z2790,Z2790⟩⟩,⟨⟨Z388,Z3885,(R Z7371 u16 16),Z388⟩,⟨Z1421,Z4930,Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z5663 u32 32),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6402 u88 88),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z596,(R Z4264 u26 26),(R Z7802 u64 64),Z596⟩,⟨(R u107 Z1819 107),(R Z5198 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2484,Z5813,Z2484,Z2484⟩,⟨(R Z3234 u64 64),Z6605,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z6833,(R u65 Z128 65)⟩,⟨(R u87 Z980 87),Z4624,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2021,Z5358,Z2021,Z2021⟩,⟨Z2670,Z6086,Z2670,Z2670⟩⟩,⟨⟨(R Z299 u78 78),Z3739,(R Z7294 u16 16),(R Z299 u78 78)⟩,⟨Z1220,(R Z4812 u22 22),Z1220,Z1220⟩,⟨Z2175,(R Z5477 u22 22),Z2175,Z2175⟩,⟨(R u87 Z2829 87),(R Z6266 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z443 65),Z4026,(R (R Z7396 u16 16) u64 64),(R u65 Z443 65)⟩,⟨Z1591,(R Z4958 u22 22),Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z5692,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6438,Z2991,Z2991⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4336 u22 22),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1863,(R Z5218 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2512 113),(R Z5852 u62 62),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,(R Z6652 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R Z6708 u64 64),(R u65 Z21 65)⟩,⟨Z820,(R Z4440 u26 26),Z820,Z820⟩,⟨Z1888,(R Z5270 u32 32),Z1888,Z1888⟩,⟨(R u49 Z2532 49),Z5978,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3553,Z6911,Z180⟩,⟨Z1005,(R Z4703 u62 62),Z1005,Z1005⟩,⟨Z2061,Z5397,Z2061,Z2061⟩,⟨(R (R Z2756 u22 22) u62 62),Z6148,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z3813,(R Z7328 u16 16),(R u87 Z340 87)⟩,⟨Z1353,(R (R Z4866 u32 32) u62 62),Z1353,Z1353⟩,⟨(R u43 Z2224 43),(R (R Z5508 u22 22) u62 62),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2866 u64 64),(R Z6312 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,Z4108,(R Z7556 u64 64),Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5000 u62 62),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2360 109),(R Z5763 u32 32),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3095 124),(R Z6484 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R Z6766 u16 16),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4497,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z5297,Z1956,Z1956⟩,⟨(R u49 Z2588 49),Z6022,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,Z7022,(R u1 Z200 1)⟩,⟨(R u29 Z1062 29),(R Z4771 u26 26),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z2083,(R (R Z5435 u22 22) u26 26),Z2083,Z2083⟩,⟨Z2777,(R Z6194 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z366,Z3849,(R Z7347 u16 16),Z366⟩,⟨Z1385,(R Z4892 u62 62),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(R Z5621 u26 26),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2893,Z6370,Z2893,Z2893⟩⟩,⟨⟨Z559,Z4228,(R Z7675 u88 88),Z559⟩,⟨Z1775,Z5037,Z1775,Z1775⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5788 u32 32) u62 62),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3195,(R Z6542 u92 92),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,(R Z6794 u88 88),(R u65 Z70 65)⟩,⟨Z933,(R Z4576 u32 32),Z933,Z933⟩,⟨Z1989,(R Z5322 u22 22),Z1989,Z1989⟩,⟨(R Z2650 u60 60),Z6058,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z276,Z3707,(R (R Z7117 u64 64) u88 88),Z276⟩,⟨(R u87 Z1188 87),(R Z4797 u62 62),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2099,(R (R Z5464 u22 22) u32 32),Z2099,Z2099⟩,⟨(R Z2810 u23 23),(R Z6238 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z397,Z3985,(R Z7377 u16 16),Z397⟩,⟨(R (R (R Z1439 u26 26) u32 32) u60 60),(R Z4935 u62 62),(R (R (R Z1439 u26 26) u32 32) u60 60),(R (R (R Z1439 u26 26) u32 32) u60 60)⟩,⟨(R u107 Z2277 107),(R Z5667 u32 32),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2976 124),(R Z6410 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z612 u92 92),Z4296,Z7833,(R Z612 u92 92)⟩,⟨Z1837,Z5203,Z1837,Z1837⟩,⟨(R u49 Z2491 49),Z5823,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3238,Z6616,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z146,Z3495,Z6856,Z146⟩,⟨Z989,(R Z4644 u62 62),Z989,Z989⟩,⟨Z2044,(R Z5373 u32 32),Z2044,Z2044⟩,⟨(R u124 Z2674 124),Z6094,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z307,Z3759,(R Z7301 u16 16),Z307⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R Z4832 u26 26),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨Z2199,(R Z5483 u22 22),Z2199,Z2199⟩,⟨(R u87 Z2833 87),(R Z6272 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,(R Z4044 u62 62),(R Z7410 u64 64),Z459⟩,⟨(R u87 Z1606 87),(R Z4962 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),Z5697,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3016 43),(R Z6446 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z751,(R Z4348 u22 22),Z751,Z751⟩,⟨Z1869,(R (R Z5237 u26 26) u32 32),Z1869,Z1869⟩,⟨(R u113 Z2516 113),(R Z5858 u62 62),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3297 124),Z6666,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,Z6725,(R u65 Z25 65)⟩,⟨(R Z824 u78 78),(R Z4450 u26 26),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1904 45),(R (R Z5275 u32 32) u62 62),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3582,(R Z6921 u16 16),Z184⟩,⟨Z1009,Z4720,Z1009,Z1009⟩,⟨Z2065,Z5402,Z2065,Z2065⟩,⟨Z2762,Z6162,Z2762,Z2762⟩⟩,⟨⟨Z344,Z3818,(R (R (R Z7333 u16 16) u88 88) u92 92),Z344⟩,⟨(R Z1357 u92 92),Z4870,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2228 107),(R Z5594 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2871,Z6328,Z2871,Z2871⟩⟩,⟨⟨(R u43 Z522 43),Z4192,(R (R Z7568 u88 88) u92 92),(R u43 Z522 43)⟩,⟨Z1731,(R Z5014 u32 32),Z1731,Z1731⟩,⟨Z2382,(R Z5770 u32 32),Z2382,Z2382⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z6492 u64 64) u88 88),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R Z6771 u16 16),(R u1 Z42 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4505 u62 62),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1965,Z5302,Z1965,Z1965⟩,⟨(R u113 Z2603 113),(R Z6028 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R Z7055 u16 16),(R u65 Z221 65)⟩,⟨(R Z1093 u93 93),Z4778,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2087,(R (R Z5439 u22 22) u26 26),Z2087,Z2087⟩,⟨Z2781,Z6206,Z2781,Z2781⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R (R Z7354 u16 16) u92 92),(R Z377 u16 16)⟩,⟨Z1403,Z4897,Z1403,Z1403⟩,⟨(R u43 Z2246 43),(R Z5632 u26 26),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2924 113),Z6380,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z581,Z4238,(R (R Z7681 u64 64) u88 88),Z581⟩,⟨Z1780,(R Z5049 u62 62),Z1780,Z1780⟩,⟨Z2475,Z5797,Z2475,Z2475⟩,⟨(R Z3206 u94 94),(R Z6554 u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R Z6805 u64 64),(R u1 Z89 1)⟩,⟨(R Z958 u23 23),(R Z4588 u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1993,(R Z5340 u26 26),Z1993,Z1993⟩,⟨Z2661,Z6070,Z2661,Z2661⟩⟩,⟨⟨Z286,Z3715,(R (R Z7176 u16 16) u88 88),Z286⟩,⟨(R u87 Z1192 87),(R (R Z4803 u22 22) u32 32),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5468 u22 22) u32 32),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2817 87),(R (R Z6246 u16 16) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z403 u88 88),(R Z3997 u26 26),(R Z7384 u16 16),(R Z403 u88 88)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z4946,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 Z2307 45),Z5676,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2983 124),Z6422,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4320 u22 22) u26 26),(R Z7839 u64 64),(R Z616 u92 92)⟩,⟨Z1849,(R (R Z5209 u22 22) u26 26),Z1849,Z1849⟩,⟨(R u49 Z2503 49),(R Z5830 u62 62),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3246,(R Z6626 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3501,(R Z6868 u64 64),Z161⟩,⟨Z993,(R Z4668 u62 62),Z993,Z993⟩,⟨Z2049,(R Z5377 u32 32),Z2049,Z2049⟩,⟨(R u49 Z2688 49),(R Z6106 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3763,(R (R Z7310 u16 16) u92 92),(R Z321 u23 23)⟩,⟨(R Z1278 u26 26),(R Z4837 u26 26),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2204,(R Z5489 u22 22),Z2204,Z2204⟩,⟨Z2843,(R Z6280 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z488,(R Z4062 u22 22),(R Z7429 u88 88),Z488⟩,⟨(R u87 Z1616 87),(R (R Z4981 u26 26) u32 32),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),(R Z5703 u62 62),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z6454 u88 88) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z758,(R Z4356 u22 22),Z758,Z758⟩,⟨Z1876,(R Z5246 u26 26),Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R Z5868 u62 62),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u124 Z3301 124),Z6676,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,(R Z6747 u64 64),(R u65 Z29 65)⟩,⟨Z828,(R Z4468 u26 26),Z828,Z828⟩,⟨(R u109 Z1924 109),(R Z5283 u62 62),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2556 113),Z6005,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3587,(R Z6930 u16 16),Z188⟩,⟨Z1031,(R Z4732 u62 62),Z1031,Z1031⟩,⟨Z2069,Z5408,Z2069,Z2069⟩,⟨Z2769,Z6176,Z2769,Z2769⟩⟩,⟨⟨Z353,Z3825,(R (R Z7338 u16 16) u88 88),Z353⟩,⟨Z1361,Z4878,Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R (R Z5609 u26 26) u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,(R Z6346 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z545 107),(R Z4204 u26 26),(R (R Z7644 u88 88) u92 92),(R u107 Z545 107)⟩,⟨Z1754,(R (R Z5019 u32 32) u62 62),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5775 u32 32),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6506,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R Z6776 u16 16),(R u65 Z62 65)⟩,⟨Z921,(R Z4556 u32 32),Z921,Z921⟩,⟨Z1970,Z5309,Z1970,Z1970⟩,⟨(R u113 Z2614 113),(R Z6038 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,(R Z7061 u16 16),(R u65 Z231 65)⟩,⟨Z1140,(R Z4784 u22 22),Z1140,Z1140⟩,⟨Z2091,(R Z5445 u22 22),Z2091,Z2091⟩,⟨Z2785,Z6216,Z2785,Z2785⟩⟩,⟨⟨Z381,Z3881,(R (R Z7358 u16 16) u92 92),Z381⟩,⟨(R Z1409 u92 92),Z4921,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),(R Z5642 u26 26),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2942,Z6388,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R Z4247 u62 62),(R (R Z7753 u64 64) u92 92),(R Z590 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5056 u62 62),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2480,(R Z5805 u62 62),Z2480,Z2480⟩,⟨(R Z3210 u94 94),(R Z6564 u92 92),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R Z6823 u88 88),(R u65 Z116 65)⟩,⟨(R u87 Z969 87),Z4604,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2006,(R Z5348 u26 26),Z2006,Z2006⟩,⟨(R u124 Z2665 124),Z6078,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z7183 u16 16),(R Z295 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4807 u22 22),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5473 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2822 87),(R (R Z6254 u16 16) u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4012 u32 32),(R Z7388 u16 16),(R Z429 u13 13)⟩,⟨Z1572,(R (R Z4953 u22 22) u26 26),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z5683,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2987 124),Z6430,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4330 u22 22) u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1858,(R Z5214 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2508 113),(R Z5841 u62 62),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z6640,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z172,Z3519,Z6872,Z172⟩,⟨Z997,Z4680,Z997,Z997⟩,⟨Z2053,Z5382,Z2053,Z2053⟩,⟨(R u113 Z2713 113),Z6118,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3773,(R Z7317 u16 16),(R u87 Z329 87)⟩,⟨Z1296,(R Z4847 u62 62),Z1296,Z1296⟩,⟨(R u43 Z2212 43),(R Z5495 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2850,(R (R Z6290 u16 16) u64 64),Z2850,Z2850⟩⟩,⟨⟨Z500,Z4076,(R Z7478 u64 64),Z500⟩,⟨Z1661,(R Z4986 u26 26),Z1661,Z1661⟩,⟨(R u45 Z2331 45),(R Z5754 u32 32),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3041 107),(R Z6468 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z775,(R Z4365 u22 22),Z775,Z775⟩,⟨Z1880,Z5251,Z1880,Z1880⟩,⟨(R u49 Z2524 49),Z5956,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3305,Z6684,Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40756 ok40756)
