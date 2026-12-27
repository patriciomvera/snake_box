import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31040 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16846282943) (lf 7674638261661448142890) (lf 155653)) (node (lf 94569074278532) (lf 13087014976) (lf 94569074278532) (lf 94569074278532)) (node (lf 35738222026797) (lf 954857684640202796) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 936836692550746120) (lf 2056347) (lf 2056347))) (node (node (lf 900803498022609030) (lf 3506479) (lf 8781695117560772362300) (lf 900803498022609030)) (node (lf 15906250925) (lf 79169132593168) (lf 15906250925) (lf 15906250925)) (node (lf 15503843527) (lf 102261024309300) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 1071944681774759950) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940559) (lf 3440993) (lf 14026940559) (lf 14026940559)) (node (lf 35737416605713) (lf 9150404799263056248856) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 927843784262795322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995246) (lf 1062940782262845478) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715631349897) (lf 107212987924510) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 94564442800168) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 113258019946574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 1044928583045021738) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 7158066364012550996100) (lf 7584096321) (lf 7010591507102250238000) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 112161125564492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738356211743) (lf 1116987273641721900) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 6936723444023752441864) (lf 876645) (lf 876645))) (node (node (lf 1187973) (lf 3408183) (lf 1187973) (lf 1187973)) (node (lf 25841409253391) (lf 1080943082922835984) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 954876376337989684) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7010564466812788293646) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 1080947480969609240) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071971074416656526) (lf 954875276826345536) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 882802294725836848) (lf 16040714415) (lf 16040714415))) (node (node (lf 1532059) (lf 878301994572759086) (lf 1532059) (lf 1532059)) (node (lf 31339772715033) (lf 100059853537320) (lf 31339772715033) (lf 31339772715033)) (node (lf 679959) (lf 950360685974847502) (lf 679959) (lf 679959)) (node (lf 8121147447) (lf 846777896021753912) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 8707908134668730171440) (lf 2617319431)) (node (lf 32438613270539) (lf 136352529055840) (lf 32438613270539) (lf 32438613270539)) (node (lf 4362592305) (lf 900815587818078254) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 7674647250169005228040) (lf 1925283) (lf 1925283))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 954842294161932304) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 927841584031465526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1062937482922655764) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 133602945163411) (lf 783713204902936606) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535388905489) (lf 8322285632) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161873) (lf 936849888300892216) (lf 7584161873) (lf 7584161873))) (node (node (lf 1810581) (lf 113262784528436) (lf 1810581) (lf 1810581)) (node (lf 136351858475160) (lf 109957605818408) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777753) (lf 116011094540348) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 1044949473765949520) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 40133852274697) (lf 3490079) (lf 8781496956978144444472) (lf 40133852274697)) (node (lf 59926672416811) (lf 783705503087001616) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747322053) (lf 927837189072076846) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 8560226073697495678984) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 774702703086764056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 954863184882860086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 101166076919864) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1253401) (lf 89620398735384) (lf 1253401) (lf 1253401)) (node (lf 11363716799950966136882) (lf 86867861569566) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 132505178579089) (lf 1080973870054113352) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919390896) (lf 1071986464424575084) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 855771900802187414) (lf 900827140340645946) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399648939) (lf 783720899605282860) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 950360688256548912) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 6936804525309719674918) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 16779165886) (lf 7231970447087142141994) (lf 1204357)) (node (lf 1026915284114751620) (lf 136352529055808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 68723570860077) (lf 94566322012204) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 792723703497883656) (lf 8389402717) (lf 8389402717))) (node (node (lf 1171595) (lf 3326257) (lf 8560172060188781084734) (lf 1171595)) (node (lf 8707709976289488486564) (lf 79173159125008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 113254932676660) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 846766899429081102) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773263) (lf 3539297) (lf 97317584773263) (lf 97317584773263)) (node (lf 62126769446953) (lf 900803493190172696) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644899552838074382) (lf 1080966172667281466) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 801734202898137130) (lf 16175194347) (lf 16175194347))) (node (node (lf 6789122479188201341064) (lf 109962102112296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642742935) (lf 918829986595848232) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 1080980466318442580) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 846773497975242800) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1122437) (lf 3227907) (lf 7010609521500759752752) (lf 1122437)) (node (lf 26940786663433) (lf 113262784675918) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 837765192095268910) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 6494019600652427411464) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 61026049810447) (lf 7600959357463881646096) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 1117009263874179124) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 8560136005003482988558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (node (lf 131953275027600) (lf 86865713889310) (lf 131953275027600) (lf 131953275027600)) (node (lf 44535523156041) (lf 112158508154944) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 1071953479075741744) (lf 7584211053) (lf 7584211053))) (node (node (lf 12550627475) (lf 918829992434565166) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542169) (lf 102258876825640) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 14161313952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2040055) (lf 1098979475154960440) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10134560903) (lf 3358995) (lf 9003074054247129382960) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 131954482577520) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362543153) (lf 95663954591790) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 9150666003643397701648) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302231115) (lf 1116992771199598646) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 828752501322219540) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 3539325) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376418857106) (lf 86867861471262) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192777) (lf 7600977402648716738632) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 882808891795603516) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 136352529055796) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 112158508154920) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 950356289538883622) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554745) (lf 6494019617145101828134) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 8707800052675719594040) (lf 79791760533807327459983364)) (node (lf 11879686315) (lf 1080943082922639376) (lf 11879686315) (lf 11879686315)) (node (lf 117111747289221) (lf 1080959575597514798) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 720657313769357326) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 7379481339386699038744) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980293) (lf 1080963974449463350) (lf 13758980293) (lf 13758980293)) (node (lf 132507057823949) (lf 114360216453200) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560988180) (lf 107212585041944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 900806795214782494) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118928) (lf 9150512914241415659596) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7852679219) (lf 828753601907589158) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805829785) (lf 1080971125435793466) (lf 10805829785) (lf 10805829785)) (node (lf 138001394393259) (lf 94564442865708) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007691) (lf 1098994319904112696) (lf 1007691) (lf 1007691)) (node (lf 2056379) (lf 9002839861568947552294) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204359) (lf 8389599329) (lf 9002857878166480322602) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 918844288233209928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723570810925) (lf 918828888426643500) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832804045) (lf 936838891574001672) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403045515) (lf 3277107) (lf 8707908152260916215888) (lf 10403045515)) (node (lf 26941189349391) (lf 837748699823554576) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 136347495432244) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 6789149494732342476814) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14026940553) (lf 3342691) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 1116976278525181976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 1116994970491748410) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058031) (lf 936842191719497770) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7969822190145161576584) (lf 13087244328) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 1116988373152940072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 1117009264142909524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498644) (lf 1062946280089419824) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1220741) (lf 3326211) (lf 8707709976285125509168) (lf 1220741)) (node (lf 57727112241161) (lf 1080980471888609364) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819325103) (lf 95665833541678) (lf 12819325103) (lf 12819325103)) (node (lf 1876163) (lf 6789194527430081380360) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 7600977371862391160848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 8322285620) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 90170692108308) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225878470707) (lf 774706001621647390) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412361) (lf 1117005965339246656) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 855781796473192498) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684845205) (lf 1080971124630487086) (lf 12684845205) (lf 12684845205)) (node (lf 66524279119897) (lf 112155286831144) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777815) (lf 116011228725310) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 1044938478649671740) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 7010609522600271380530) (lf 11208351879)) (node (lf 102816082649227) (lf 684626312492679184) (lf 102816082649227) (lf 102816082649227)) (node (lf 614467) (lf 7527172397661583638574) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8560136001704948105224) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955787) (lf 3375437) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746027) (lf 783709901133512728) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772262603) (lf 900819989354315830) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1098968478964940820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 89619861864464) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864371) (lf 819741997895434270) (lf 64325255864371) (lf 64325255864371)) (node (lf 101553901283135817486237712) (lf 918844283468480584) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1071960076145508412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399822) (lf 107214598045750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94902964506261946789871642) (lf 116556554731560) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901657) (lf 950356289807319082) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 6789194543922755797030) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 110511187370119) (lf 3195179) (lf 7674728343549600366652) (lf 110511187370119)) (node (lf 12684992683) (lf 8855211853688846254096) (lf 12684992683) (lf 12684992683)) (node (lf 8412670172895966150788) (lf 1080959576402952238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 765699907113009166) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398537) (lf 3408215) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 83567179104280) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832771277) (lf 927843783054721082) (lf 14832771277) (lf 14832771277)) (node (lf 1080994218402152652) (lf 134151425753204) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 101715094462613) (lf 878304192522305566) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 9150539910550412492830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1080976068271931468) (lf 942163) (lf 942163)) (node (lf 16443662515) (lf 1044926384021766182) (lf 16443662515) (lf 16443662515))) (node (node (lf 88521290481808) (lf 109964249595968) (lf 88521290481808) (lf 88521290481808)) (node (lf 7010609527555859234970) (lf 819749696624312364) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 6936615357632695353352) (lf 1810643) (lf 1810643)) (node (lf 8389615677) (lf 8560136018197622521894) (lf 8389615677) (lf 8389615677))))) (node (node (node (node (lf 1335435) (lf 8389402689) (lf 6789203556619568693296) (lf 1335435)) (node (lf 100617059360903) (lf 1080973874818842696) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356244535) (lf 954857685445673004) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 1098968478159634440) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3391797) (lf 8781713156148537688168) (lf 13624500363)) (node (lf 61026184060967) (lf 918813493921579024) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 954875276826345524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 6936768483318561112078) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 97317584773257) (lf 3309929) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526737) (lf 918817895189413912) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532717199) (lf 1080973869248479296) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 801737501433020464) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959644179) (lf 107213927219244) (lf 3959644179) (lf 3959644179)) (node (lf 31339772813337) (lf 113254932578344) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 1117024657305698416) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 855781796741627954) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 57728185999369) (lf 131952334995552) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292319) (lf 819750798014988334) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 8560081958509419560968) (lf 1892547) (lf 1892547))) (node (node (lf 43433863553039) (lf 3522881) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 8855364976076177129488) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 837769592691966006) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 801728704534691860) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 3342709) (lf 14295408787) (lf 14295408787)) (node (lf 92487031319405306755432466) (lf 6862972508620426952734) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 1117009263874179136) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1071954578587369522) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1548449) (lf 10939269172) (lf 1548449) (lf 1548449)) (node (lf 66524279021593) (lf 136347495432232) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 116010289233968) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 936853187104211006) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 3359007) (lf 9002866889763781591090) (lf 1122313)) (node (lf 8633913990596238000266) (lf 711647910256951312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 8855355985369596788782) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7231979435594699227144) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198697607) (lf 3408207) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384938639) (lf 83569326489624) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 927841585239539766) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 91270472269862) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671546503) (lf 107212048171024) (lf 10671546503) (lf 10671546503)) (node (lf 33538930286613) (lf 837756398552432670) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 954873080487510088) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 1062957274937262148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282383) (lf 100066497888310) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 1117024657037197352) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 950367284923760682) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521802424) (lf 8707655927592038826022) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 684626317392527492) (lf 3326251) (lf 8707800054874742849596) (lf 684626317392527492)) (node (lf 11879686309) (lf 783705506442493968) (lf 11879686309) (lf 11879686309)) (node (lf 98531217785703672605851654) (lf 100062001020980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 846764700405825550) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 3391835) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 1116976278525083672) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132676) (lf 1116994970222854202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 828753601639153702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520954912905) (lf 918841536971112478) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957911) (lf 86869740879902) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 1117004866096398412) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 828755800930844714) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 113262784528448) (lf 1351843) (lf 1351843)) (node (lf 9224218816401005428890) (lf 837764097012875308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 792721504474628104) (lf 2056403) (lf 2056403)) (node (lf 8389369917) (lf 9003074048749571244070) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577847487) (lf 9002803834970951778346) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 131952334995520) (lf 125355869642914) (lf 125355869642914)) (node (lf 68723839311931) (lf 94564442964012) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126020867216195738) (lf 1044923083607834632) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 900803498022609028) (lf 3178801) (lf 8781713131959281877052) (lf 900803498022609028)) (node (lf 12684992677) (lf 900799095143563280) (lf 12684992677) (lf 12684992677)) (node (lf 13893165191) (lf 102262903357492) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 747687707626749966) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417992841) (lf 3473761) (lf 88520417992841) (lf 88520417992841)) (node (lf 62126769446957) (lf 819738703387082776) (lf 62126769446957) (lf 62126769446957)) (node (lf 100948774286038799349235726) (lf 927843786141843514) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 1071947981517602854) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 119307817394313) (lf 10939170856) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802102669479) (lf 94566321848360) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 9150666037728258162766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300533) (lf 1062942981554536490) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 7674674293757002055728) (lf 1409359877)) (node (lf 1035927981061849222) (lf 112163273048140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356146207) (lf 94566322274348) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 7010510420318724866056) (lf 876647) (lf 876647))) (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 61026049810471) (lf 1116971880478670864) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 113256140750900) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 7674674275065304383502) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131953275027628) (lf 83571205996568) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071971074416623758) (lf 112156629106752) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8855513644349823500462) (lf 936845490254381104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579283) (lf 95668450885678) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136297) (lf 100062001020968) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 116009483796500) (lf 974919) (lf 974919)) (node (lf 7986896951) (lf 936849888569327672) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617368583) (lf 3440913) (lf 8781695110963702595632) (lf 2617368583)) (node (lf 58827831877675) (lf 10939760736) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738222010417) (lf 918829986595995694) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 9002812823478508863496) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3260741) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155279) (lf 1080943082923098128) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 954863182198341686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1098966279941685268) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 3391869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 837756396002246686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192781) (lf 1117024657037197376) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161841) (lf 1044936279357980728) (lf 7584161841) (lf 7584161841))) (node (node (lf 14832607381) (lf 10939531316) (lf 14832607381) (lf 14832607381)) (node (lf 136351858475160) (lf 109959484866600) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510288981) (lf 103365099642940) (lf 6510288981) (lf 6510288981)) (node (lf 8121032793) (lf 1098992669294493776) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 40134926016521) (lf 3522847) (lf 9002857885863061717048) (lf 40134926016521)) (node (lf 59927477723179) (lf 79169132494864) (lf 59927477723179) (lf 59927477723179)) (node (lf 125907840344261) (lf 954858784957300782) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8707800026287440527368) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842271574581174410) (lf 3244369) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959233624260750) (lf 7379472332187444281368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249052440094493458500) (lf 1080963973644025910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057873101) (lf 103365100175420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759285257) (lf 107212584779800) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593337364) (lf 1080950779504230430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178546321) (lf 1117002667073142856) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367650955440) (lf 1099008062188847212) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 855771900802187406) (lf 918841538850160698) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399648923) (lf 783720901484331052) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 950362887279837232) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 7010591501604692099110) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335429) (lf 16510730430) (lf 7674692304856976687146) (lf 1335429)) (node (lf 1368103) (lf 10939760704) (lf 1368103) (lf 1368103)) (node (lf 35738221977645) (lf 7527172396562072010796) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820749) (lf 828752500516913160) (lf 6241820749) (lf 6241820749))) (node (node (lf 1269899) (lf 3162419) (lf 8560226103384309628990) (lf 1269899)) (node (lf 1433647) (lf 819734301314039824) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 116553870213172) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 882795696448110606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817679) (lf 3162467) (lf 114909770817679) (lf 114909770817679)) (node (lf 62125695639569) (lf 918817891968090136) (lf 62125695639569) (lf 62125695639569)) (node (lf 131405666967755) (lf 1116994970223116346) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090799) (lf 846770199171924010) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7969714099905612644488) (lf 10939531304) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651925142) (lf 927837185984806952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 1117009263874277460) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 855780697230000176) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7231970450385677025328) (lf 10000343173)) (node (lf 57727649128487) (lf 113260637421646) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638307647519) (lf 95661807009838) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 6936741458422261956616) (lf 1892581) (lf 1892581))) (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 34637770711055) (lf 900799096754339856) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455598217) (lf 116556554731572) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 8707709957593427836942) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275011216) (lf 927828389891735582) (lf 131953275011216) (lf 131953275011216)) (node (lf 53331750412365) (lf 954876376337989696) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 1098975076840013872) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550627467) (lf 918841538044854318) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023605) (lf 102261024309288) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 11007164511) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 855787294299766844) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 9003083061446384140336) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 136350381604984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11806208975238779568176) (lf 1080959575597252654) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 7010609499510527197192) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 3408201) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 1080943083728535568) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302214667) (lf 100063880151094) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 846766899831734292) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3383707) (lf 3691241495) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 1116979577059967006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 918844281589432392) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 936852087324147772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696838159) (lf 10939760692) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638710399019) (lf 113256140750888) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 950360687585460262) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456441) (lf 6936741474914936373286) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 7674701321951836094524) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 79173159026704) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 1116988373153349678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 6936642382528994508814) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 3490133) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 783709904489005080) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906480331) (lf 1116992771468492854) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823917) (lf 127554355986536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573028832560988168) (lf 89620399226904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638307581975) (lf 927828391100006430) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360086160) (lf 927853681746493516) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 111830139851395719213236274) (lf 846768000417103910) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805829777) (lf 102265521143866) (lf 10805829777) (lf 10805829777)) (node (lf 105015911276715) (lf 94566321913900) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 1062965523153518652) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 7010609516003201613862) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1335431) (lf 8389599297) (lf 8707800044979138199594) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 927851487487967304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685107373) (lf 918828890305691692) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 1044925282631090184) (lf 1810645) (lf 1810645))) (node (node (lf 11476787339) (lf 3309875) (lf 8781695128555888640080) (lf 11476787339)) (node (lf 61026184060971) (lf 837748701971038224) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 8322023476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 6936723447322287325198) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11879587985) (lf 3178857) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 83571205734424) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131405666967695) (lf 927851479636181056) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1062942981286101034) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969822190145161560200) (lf 94568939257900) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 95665833492520) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 1117024657037197408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136355885498596) (lf 1098975077108449328) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 1351813) (lf 3350935) (lf 8781496952580097933360) (lf 1351813)) (node (lf 31339370061833) (lf 116559172304980) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819325087) (lf 6863008546213539004462) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 6936768480020026228744) (lf 1876131) (lf 1876131))) (node (node (lf 17043571204107) (lf 3408193) (lf 17043571204107) (lf 17043571204107)) (node (lf 91277957943850287122137102) (lf 918813495263854608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668971721) (lf 131949717749812) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117024664621465800) (lf 747685509006147604) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10182981059645083369476) (lf 3391859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 63225610002451) (lf 774706003769131038) (lf 63225610002451) (lf 63225610002451)) (node (lf 62127843434569) (lf 113258019799104) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 936846589766008882) (lf 7584211025) (lf 7584211025))) (node (node (lf 1548443) (lf 95668451377198) (lf 1548443) (lf 1548443)) (node (lf 35737953443865) (lf 113254932676648) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 129756533358700) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 1062952877159186492) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 7674692309255023198258) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 684626314640162832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1614019) (lf 9150485876150976970798) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 8707709954294892953608) (lf 7852630117) (lf 7852630117))) (node (node (lf 113811198697611) (lf 3391821) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384971407) (lf 83566373699608) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772278987) (lf 918834385984782390) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 7674638249566820237332) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 107212047908880) (lf 12282175639) (lf 12282175639)) (node (lf 33538661834773) (lf 819742000042917918) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858317001) (lf 927851480844189768) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856721) (lf 1098981673909780540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777367054) (lf 100066497658934) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124558541550665770) (lf 131948912312360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 6936768496512700645414) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 84122371432581) (lf 3244331) (lf 8560172059089269456956) (lf 84122371432581)) (node (lf 130304812884139) (lf 774698309066784784) (lf 130304812884139) (lf 130304812884139)) (node (lf 1630279) (lf 1116988373421981742) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 792721504877281294) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851336) (lf 3424599) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 62125695688745) (lf 918817891967991832) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906513101) (lf 954865381221597242) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152620) (lf 765703206855852070) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88520954929289) (lf 89620801388574) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407757334) (lf 954849990743326750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 1117004865827766348) (lf 679955) (lf 679955)) (node (lf 16846348531) (lf 1062940782531280934) (lf 16846348531) (lf 16846348531))) (node (node (lf 319523) (lf 112161125400640) (lf 319523) (lf 319523)) (node (lf 9224227824150620029098) (lf 819749698503360556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 738671711876186120) (lf 1810635) (lf 1810635)) (node (lf 8389566573) (lf 8781496947082539794470) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597579) (lf 8121098337) (lf 6936777509209513541680) (lf 1597579)) (node (lf 127005338427527) (lf 109962102538312) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356244527) (lf 8855392013067104190508) (lf 35738356244527) (lf 35738356244527)) (node (lf 778271) (lf 6272640657369000624136) (lf 778271) (lf 778271))) (node (node (lf 1187979) (lf 3506485) (lf 1187979) (lf 1187979)) (node (lf 61027123601455) (lf 927820693310537744) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455614661) (lf 112156629106740) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487591464) (lf 9002803819577788989454) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114910844690577) (lf 3342697) (lf 114910844690577) (lf 114910844690577)) (node (lf 132503030849709) (lf 927825092565123096) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405532684431) (lf 1117002666804314176) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 828759099197292592) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 94568939749420) (lf 1302683) (lf 1302683)) (node (lf 66524279136309) (lf 6442876968) (lf 66524279136309) (lf 66524279136309)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 136355885383892) (lf 936846590034444338) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 8707746005082144538672) (lf 13221798021)) (node (lf 10920940896786848227336) (lf 131948912312387) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 12819226783) (lf 837765192497971246) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 8707655911099364409352) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794827) (lf 3547567) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403519221931) (lf 9150512881256066826256) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769540) (lf 837769594571014198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 828750302298963988) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 3252619) (lf 10268876933) (lf 10268876933)) (node (lf 92487031319406406267060242) (lf 783713200876404766) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434513) (lf 116556554731584) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 1098976176351641650) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1810593) (lf 13086752820) (lf 1810593) (lf 1810593)) (node (lf 136901614297241) (lf 8322023464) (lf 136901614297241) (lf 136901614297241)) (node (lf 1630359) (lf 116010423451698) (lf 1630359) (lf 1630359)) (node (lf 8121147497) (lf 1044939578161299518) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13745036271623) (lf 3408159) (lf 8707800049377184710706) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 711647912404434960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734412161093) (lf 918829989817319470) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7674701293364533772296) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198828687) (lf 3440975) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 1116976278524985368) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162635) (lf 927841587118587958) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 93469495525418) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282224791) (lf 1080971122617221136) (lf 12282224791) (lf 12282224791)) (node (lf 64325524332597) (lf 837756400431480862) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858284177) (lf 1080973869248675912) (lf 114912858284177) (lf 114912858284177)) (node (lf 1085498367919587536) (lf 1098992669026058320) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014032031887) (lf 107214598537270) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559987) (lf 131949717749800) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 1044951123436044330) (lf 14564270233) (lf 14564270233)) (node (lf 9187586568371679461560) (lf 9002803832771928522790) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 7379382255801213173892) (lf 3408175) (lf 8781587031169715273788) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 8855220860888101011472) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893181639) (lf 1116992771199516724) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 936836692953399310) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 3318163) (lf 9731956873) (lf 9731956873)) (node (lf 35737416605737) (lf 83571205636120) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695823) (lf 102262903406650) (lf 1695823) (lf 1695823)) (node (lf 1080994217999302828) (lf 846768000148668454) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 101715631349909) (lf 89620801650718) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 1080950780309930014) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 954876379022393422) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 846770199440359466) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 116559171977280) (lf 1368227) (lf 1368227)) (node (lf 9224227823600260169882) (lf 900814488306450476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 828750301493657608) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 9003083055948826001446) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 1106053) (lf 16779231470) (lf 6936804527508742930474) (lf 1106053)) (node (lf 1026915284114751620) (lf 131954482479168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 33539064504365) (lf 1080958476085624876) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 1062937482117349384) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3211569) (lf 9003074060844199149628) (lf 1138699)) (node (lf 15906218149) (lf 927820693310439440) (lf 15906218149) (lf 15906218149)) (node (lf 15503777927) (lf 109955995140148) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 792723703900536846) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316511015049) (lf 3490145) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695672337) (lf 837753100017549336) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465358) (lf 954865382027067450) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 1098969579281874982) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119309428072601) (lf 10939269160) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642841255) (lf 95661806960680) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1080977168588996686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 801737501701455920) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8560118009296671146032) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 112163273277516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148527) (lf 1080958476891324460) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 7674593206973476683784) (lf 942183) (lf 942183))) (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 34637770743823) (lf 79173159223312) (lf 34637770743823) (lf 34637770743823)) (node (lf 128106595147913) (lf 113258019799092) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 7231970431693979353102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1080947481775046680) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1071970524325265550) (lf 1080976068271767616) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 1044931881311469616) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 107214061174830) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136281) (lf 1116992771199516712) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 950352989795991572) (lf 581655) (lf 581655)) (node (lf 7986798647) (lf 1044936279626416184) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 9003056039848619868208) (lf 4765048839)) (node (lf 32438747488267) (lf 13087244384) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362575929) (lf 927837185984954414) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 6936804508817045258248) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 3293509) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 1116971880478933008) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 100062001102902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 792723704303190036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 86865713987614) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750395921) (lf 131949717749824) (lf 53331750395921) (lf 53331750395921)) (node (lf 7583965233) (lf 1098979474886524984) (lf 7583965233) (lf 7583965233))) (node (node (lf 1810621) (lf 13087014964) (lf 1810621) (lf 1810621)) (node (lf 16644513944) (lf 112156629106728) (lf 16644513944) (lf 16644513944)) (node (lf 5973385289) (lf 134154579902580) (lf 5973385289) (lf 5973385289)) (node (lf 8121032761) (lf 1062977066414997608) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 7674701319752812838968) (lf 40134926082057)) (node (lf 59927477755949) (lf 918813493921382416) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111478853765) (lf 8855392014166615818286) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 9002947931467330224136) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574581174406) (lf 3375445) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 774702705234247704) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504266) (lf 1116992771199860790) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 104464611803198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 1116979577060065310) (lf 1499191) (lf 1499191)) (node (lf 1080978823360118984) (lf 927853679867445324) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085497268139327664) (lf 765703207124287526) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 855771900802154638) (lf 102265520914490) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 138001394393267) (lf 837764092583641132) (lf 138001394393267) (lf 138001394393267)) (node (lf 778267) (lf 1062965522348212272) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 8560118003799113007142) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 137455464202430) (lf 8560136020396645777450) (lf 1597573)) (node (lf 30239724216359) (lf 13087244352) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311925) (lf 900814489917128748) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 846766899026427912) (lf 8389369941) (lf 8389369941))) (node (node (lf 1400971) (lf 3195187) (lf 8707800059272789360708) (lf 1400971)) (node (lf 26941189349415) (lf 819734303461523472) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 6442975284) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 936838891976654862) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3228003) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 83569326686232) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858300559) (lf 102262903668794) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 855777398426681386) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 13087014952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 95663954444328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 116556554829908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320661) (lf 936845490522816560) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7674692308155511570480) (lf 11074084997)) (node (lf 31338833174537) (lf 113262784905294) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 95663954493486) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 7010528434717234380808) (lf 1925349) (lf 1925349))) (node (node (lf 1679533) (lf 3506491) (lf 1679533) (lf 1679533)) (node (lf 61027123585063) (lf 8855337954478412857360) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906181) (lf 131948912312372) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465828) (lf 8781496933888400261134) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 86867861372958) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 113256140750912) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 828760198708920370) (lf 7584211049) (lf 7584211049))) (node (node (lf 1319067) (lf 95668451147822) (lf 1319067) (lf 1319067)) (node (lf 31339638497305) (lf 102262903357480) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777863) (lf 116009618112550) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 882808892064038972) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 8707691962986127622194) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 136352529088632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 1116988373153087534) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 7231970428395444469768) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198713999) (lf 3424585) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971431) (lf 1116971880747565072) (lf 131403384971431) (lf 131403384971431)) (node (lf 99740291179273090748661770) (lf 900819987475267638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 936838892379308052) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 89619861667856) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286643) (lf 86869740519454) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843385361) (lf 8855355999663247949896) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 1044938478381236284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 13087244340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064487979) (lf 113258019799080) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 950362886608748582) (lf 6510288921) (lf 6510288921)) (node (lf 136905641238745) (lf 9002776811174164250662) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 79791760605869319544422404) (lf 3424553) (lf 8560145037491505184828) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 774698305040252944) (lf 11611234469) (lf 11611234469)) (node (lf 8412634141899923931268) (lf 95665833902126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 90170692059150) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 3539285) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695688749) (lf 8855220865286147522584) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 900822184887844922) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 129753379242092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560971784) (lf 107212585271320) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93694038668630720082395158) (lf 9150512888952648220702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823225868432) (lf 954875277631717452) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577896691) (lf 855775199671861286) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357598865) (lf 107214866972730) (lf 88521357598865) (lf 88521357598865)) (node (lf 105015911211163) (lf 819749694476828716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 1071972722408276028) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 7231970444888118886438) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1597575) (lf 8389533793) (lf 9003074050948594499626) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685099180) (lf 927836087681400876) (lf 12685099180) (lf 12685099180)) (node (lf 1810637) (lf 1062939681140604936) (lf 1810637) (lf 1810637))) (node (node (lf 13624270987) (lf 3326259) (lf 8781713142954398154832) (lf 13624270987)) (node (lf 34637904994343) (lf 837748703850086416) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 109957605818420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 6936741461720796839950) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14027071633) (lf 3211625) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491159056) (lf 900803494800850968) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131405532717255) (lf 954873077803057216) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1071950180540858410) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 107213926957100) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 4295393320) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 131949717749856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136355885498580) (lf 828760198977355826) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 1613957) (lf 3514795) (lf 9002857881465015205936) (lf 1613957)) (node (lf 57728186064937) (lf 116561319788628) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015642808479) (lf 819750793988456494) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925351) (lf 7010555456314998652936) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3440961) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 8855355968876922372112) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013001) (lf 136347764326452) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664621449416) (lf 765699907515662356) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10268876947) (lf 3277173) (lf 10268876947) (lf 10268876947)) (node (lf 92484965266054652776169490) (lf 774706005648179230) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523123217) (lf 116554675683392) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210993) (lf 1044932980823097394) (lf 7584210993) (lf 7584210993))) (node (node (lf 1319061) (lf 107214061666350) (lf 1319061) (lf 1319061)) (node (lf 66524816023593) (lf 6442975272) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023635) (lf 134154579869812) (lf 2023635) (lf 2023635)) (node (lf 2023607) (lf 1071960076413943868) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 7674701316454277955634) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 684626316519211024) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 900815591307804718) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8781496930589865377800) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3457357) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 819738698689347608) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197963) (lf 9150503894947532996662) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 8707655917696434176020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546515) (lf 918823943845543952) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299827) (lf 819742001921966110) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 8855365006862502707272) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 1062953976402378814) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 86441664369572064459407374) (lf 107214598307894) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 136347495694376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 950360687853895722) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933528) (lf 7674638259462424887334) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 110511187370117) (lf 3260715) (lf 8781532987974186729532) (lf 110511187370117)) (node (lf 15906218155) (lf 783705504295010320) (lf 15906218155) (lf 15906218155)) (node (lf 5302198343) (lf 100059853537332) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 801728704132038670) (lf 7449927719) (lf 7449927719))) (node (node (lf 10035389090457605750792) (lf 3473751) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622097) (lf 954846689523826712) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906480325) (lf 102261024358458) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 792724804620124198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715631349911) (lf 107212987432990) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 1080950779504492574) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 112158508318796) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 1071947981786038310) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 112163272884288) (lf 352291) (lf 352291)) (node (lf 9224227824150620029082) (lf 837764092986343468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 7674512142180183867400) (lf 2056413) (lf 2056413)) (node (lf 8389566525) (lf 8707718977986822127654) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1335443) (lf 8121098305) (lf 7674647272159237783600) (lf 1335443)) (node (lf 819750800901554310) (lf 109964250021960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356244511) (lf 954857687324721196) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1417355) (lf 3522869) (lf 1417355) (lf 1417355)) (node (lf 61026184060943) (lf 954842291477413904) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1117004865827602484) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 6789203537927871021070) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030849681) (lf 927825094444171288) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071971074416656582) (lf 109959484866624) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911055) (lf 846773497706807344) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269907) (lf 107213927448620) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 136347495333928) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 950350790370050062) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1062947379601047602) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3293455) (lf 8707800048277673082928) (lf 1105927)) (node (lf 1400875) (lf 131954482479200) (lf 1400875) (lf 1400875)) (node (lf 860289795624386718) (lf 837765194645454894) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1990891) (lf 9002803816279254106120) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3178821) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 927820696397660176) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 900819985864589366) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 846764700808478740) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 102816619585683) (lf 783713203023888414) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 131948912312384) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194641) (lf 846777895753318456) (lf 7584194641) (lf 7584194641))) (node (node (lf 14832607393) (lf 109964249595956) (lf 14832607393) (lf 14832607393)) (node (lf 12416630936) (lf 918844280247222312) (lf 12416630936) (lf 12416630936)) (node (lf 2023575) (lf 116010826104888) (lf 2023575) (lf 2023575)) (node (lf 8121131113) (lf 1062953976670814270) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13745036271621) (lf 3440927) (lf 7010609525898806263864) (lf 13745036271621)) (node (lf 1417261) (lf 9150296708473952649232) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 927837187193028654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8560145008904202862600) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3457359) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 83571205537816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 954863183003811894) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 96768030408752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282159239) (lf 89619862355984) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864341) (lf 927828389891932190) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595473) (lf 1117002666804510792) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587504) (lf 1062977066146562152) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014031999119) (lf 102265520652346) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559979) (lf 136347764326440) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711884953) (lf 1062965521945559082) (lf 16711884953) (lf 16711884953)) (node (lf 1121531562716496056) (lf 6789203551122010554406) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 900799099506311300) (lf 3440943) (lf 9002947960054632546364) (lf 900799099506311300)) (node (lf 12685025453) (lf 9150368766067990708240) (lf 12685025453) (lf 12685025453)) (node (lf 15503794375) (lf 100063880069172) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1044923084010487822) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805715087) (lf 3375457) (lf 10805715087) (lf 10805715087)) (node (lf 26941055115281) (lf 819738699360550936) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523106831) (lf 900822188377571386) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 882796797167697958) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 107212987695134) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 1116979577328959518) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1080977167783559246) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 855777398695116842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1400995) (lf 116561319460928) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 918828887084367916) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 846764700003172360) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 6936768498711723900970) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 1138821) (lf 16779231422) (lf 9002839863767970807850) (lf 1138821)) (node (lf 125355399856260) (lf 136350381572160) (lf 125355399856260) (lf 125355399856260)) (node (lf 68723570860085) (lf 1116987273641459756) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321741) (lf 747687707224096776) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3244337) (lf 7674728344649111994430) (lf 2885804043)) (node (lf 15906349229) (lf 79171280076816) (lf 15906349229) (lf 15906349229)) (node (lf 8486430125394151096454) (lf 112155286831156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 828752500919566350) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416572945) (lf 837753101896597528) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929432590) (lf 954865383906115642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143398363182) (lf 792727003643379754) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 119309428007049) (lf 13086752808) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642841239) (lf 900815587817930792) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771141) (lf 1117005965608026190) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187077582389300) (lf 828759099465728048) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 9002839867066505691184) (lf 4630683653)) (node (lf 31339370061863) (lf 113260637192270) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148511) (lf 1116987273910353964) (lf 34638576148511) (lf 34638576148511)) (node (lf 942115) (lf 8560036922513145774088) (lf 942115) (lf 942115))) (node (node (lf 13758734481) (lf 3359035) (lf 13758734481) (lf 13758734481)) (node (lf 61027123585067) (lf 7527172381168909221904) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013061) (lf 116554675683380) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 7674692289463813898254) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1116976278794076184) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712209) (lf 1117004865827602496) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1062946279820984368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550660251) (lf 900827139535339566) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542185) (lf 100063880069160) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 11007164499) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 1062950678135930936) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 58827831894059) (lf 131952335093872) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362575921) (lf 954858784151830574) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 7674674271766769500168) (lf 1597603) (lf 1597603))) (node (node (lf 113809185431687) (lf 3342661) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221903) (lf 79173159485456) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 1080963973643763766) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 801730903557947412) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3506557) (lf 2080579607) (lf 2080579607)) (node (lf 1089971177395601554) (lf 954849988058710046) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843418129) (lf 136347764326464) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 855787294031331388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282853200020) (lf 131954482479156) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1531963) (lf 1080976068271767592) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 950352991003951142) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 1071984265669754984) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 9002866893062316474424) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 79171279978512) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 954858786836348974) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 774702707113295896) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432139) (lf 100063880413238) (lf 14027432139) (lf 14027432139)) (node (lf 130307900154029) (lf 107763146686532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573011789929414664) (lf 89620398997528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772796967) (lf 86869740617758) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 8855365009061525962828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1990771) (lf 792724804888559654) (lf 1990771) (lf 1990771))) (node (node (lf 855771350710796430) (lf 107214866743354) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399583387) (lf 94562295382060) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 1044951124375568440) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 8707691956389057855526) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138823) (lf 8389599345) (lf 8781496949281563050026) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 918844286085726280) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311917) (lf 900814491796176940) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369933) (lf 855774098281185288) (lf 8389369933) (lf 8389369933))) (node (node (lf 1663115) (lf 3227955) (lf 8781587035567761784900) (lf 1663115)) (node (lf 34637904994347) (lf 819734305340571664) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259970569) (lf 131948912050228) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1044925283033743374) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 3309923) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191848) (lf 1080947480969347096) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131405666967751) (lf 1080966173472718906) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 882798996190953514) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822186296669536392) (lf 10939760680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 1080959575597105192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 1080980467123880020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205973) (lf 1044931881579905072) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8560136023695180660784) (lf 13221568645)) (node (lf 57728185999399) (lf 116561319559252) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819325111) (lf 1080959575597154350) (lf 12819325111) (lf 12819325111)) (node (lf 1990885) (lf 7674611221371986198536) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648376964) (lf 3350935) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 61026049777679) (lf 900799098633388048) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 136347495694388) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 9002857862773317533710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (node (lf 32439284441139) (lf 86869740421150) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 1080977167783411776) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 846774597218435122) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269909) (lf 107214061436974) (lf 1269909) (lf 1269909)) (node (lf 66524279119913) (lf 109955995140136) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023641) (lf 116009886548010) (lf 2023641) (lf 2023641)) (node (lf 2023667) (lf 936852087592583228) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10134610055) (lf 3293461) (lf 8781478939281100046386) (lf 10134610055)) (node (lf 102816082665643) (lf 6420151563962208682000) (lf 102816082665643) (lf 102816082665643)) (node (lf 581699) (lf 95665833639982) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 7674692286165279014920) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3342667) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 711652310450946072) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214411) (lf 9150485880549023481910) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 1062939681945911316) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 878297594512916496) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579221) (lf 6863008537417445982238) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 9150503904843137646664) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 1062952876890751036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399830) (lf 100066497396790) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576115755) (lf 116554675683368) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1062965521677123622) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 6567833615037838524454) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 84122371432583) (lf 3162411) (lf 9002866895261339729980) (lf 84122371432583)) (node (lf 130303739125925) (lf 774698307187736592) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 9150666020136072118318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 747685508603494414) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3359063) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622121) (lf 783709906368053272) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432133) (lf 918836583665762362) (lf 14027432133) (lf 14027432133)) (node (lf 130307497500845) (lf 130852890869870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84122774184073) (lf 878297595452440606) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 927828392979054622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 954875279510765644) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 936839992964677670) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805780625) (lf 109962102112320) (lf 10805780625) (lf 10805780625)) (node (lf 138001528610987) (lf 7822239236948668891180) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 738668413341253640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615725) (lf 7674692302657953431590) (lf 8389615725) (lf 8389615725))))) (node (node (node (node (lf 1204363) (lf 8389533761) (lf 9003083058147849257002) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 109964249792584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 927836089560449068) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1071946880395362312) (lf 794719) (lf 794719))) (node (node (lf 11476885643) (lf 3375413) (lf 9003074071839315427408) (lf 11476885643)) (node (lf 26941189316623) (lf 900799095143661584) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 109959484866612) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 6789194530728616263694) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027202705) (lf 3228009) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645356941328) (lf 900803496679899160) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 113813078204559) (lf 109957605818432) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191861423) (lf 1098971778305130538) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3959676955) (lf 94568939520044) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813353) (lf 109955995041832) (lf 31339772813353) (lf 31339772813353)) (node (lf 729171) (lf 136347764326496) (lf 729171) (lf 729171)) (node (lf 1117027414004498644) (lf 846774597486870578) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 8707718983484380266544) (lf 11074183301)) (node (lf 57727649128457) (lf 131948912312355) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819292335) (lf 819750796135940142) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 7674638242969750470664) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3506497) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155307) (lf 927820694518611984) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035209) (lf 837769590544482358) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 792721505279934484) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3309941) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031301390908245950482) (lf 6715398556030482104350) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192783) (lf 1080980466318344256) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 1062947379332612146) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684894357) (lf 100066497314868) (lf 12684894357) (lf 12684894357)) (node (lf 66524816023577) (lf 131948912050216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 116009886580778) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 1098981674178215996) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 8707718984583891894322) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 711647908646338576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 918829987938271278) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 9002857859474782650376) (lf 7852564549) (lf 7852564549))) (node (node (lf 113810124955783) (lf 3359055) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458746023) (lf 83567179005976) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634004080183119200394) (lf 918834387863830582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 9002857866071852417044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282159251) (lf 89619862126608) (lf 12282159251) (lf 12282159251)) (node (lf 64324987412501) (lf 837756396404949022) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 927851482723237960) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 936856485370658884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357582479) (lf 1116992774085738550) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550600218) (lf 8322285608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 950362886877184042) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933496) (lf 8560081975002093977638) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 8560226102284798001212) (lf 110511187435657)) (node (lf 103915728511141) (lf 7379481334988652527632) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181895) (lf 954863182198259764) (lf 5302181895) (lf 5302181895)) (node (lf 6912794663) (lf 828750301896310798) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023082331250702) (lf 3359067) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 62126769446959) (lf 83569326587928) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906611405) (lf 1080966172667019322) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218401956012) (lf 801732003874881574) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 101715094462601) (lf 900827138461597726) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 1116979577060327454) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1080976069077368908) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 792727003911815210) (lf 16846315699) (lf 16846315699))) (node (node (lf 417827) (lf 113260637044800) (lf 417827) (lf 417827)) (node (lf 9224227824150619963546) (lf 837764095133827116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 90170692009992) (lf 1728715) (lf 1728715)) (node (lf 8389500989) (lf 7674728331454972461094) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1597587) (lf 8120967233) (lf 6936804530807277813808) (lf 1597587)) (node (lf 1035927981531652258) (lf 927853686511222860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 35738356211759) (lf 1080958476085887020) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 6789149491433807593480) (lf 843877) (lf 843877))) (node (node (lf 1679499) (lf 3359031) (lf 1679499) (lf 1679499)) (node (lf 34637770743847) (lf 79171280175120) (lf 34637770743847) (lf 34637770743847)) (node (lf 110514274869385) (lf 112158508154932) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 6936777490517815869454) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 954846690329395224) (lf 132503030833297) (lf 132503030833297)) (node (lf 936862535504150670) (lf 927853678659469376) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911023) (lf 855780696961564720) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 95668450787374) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 8321925160) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 950352989393338382) (lf 680007) (lf 680007)) (node (lf 8121147507) (lf 1098976176620077106) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 9002947953457562779696) (lf 1006706695)) (node (lf 25841543503883) (lf 136350381572192) (lf 25841543503883) (lf 25841543503883)) (node (lf 4362592317) (lf 837765196524503086) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 6936777487219280986120) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 954842292282884112) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 918834384642506806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1044923084413141012) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 133603213631667) (lf 9150368773764572102686) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 136347495694400) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194609) (lf 855785095008075832) (lf 7584194609) (lf 7584194609))) (node (node (lf 1548437) (lf 113260637044788) (lf 1548437) (lf 1548437)) (node (lf 16644513974) (lf 927851479636181032) (lf 16644513974) (lf 16644513974)) (node (lf 1108004269683425430) (lf 103365099544636) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8121131065) (lf 936856485639094340) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 22541666230281) (lf 3473695) (lf 8560136028093227171896) (lf 22541666230281)) (node (lf 33538393350187) (lf 711647914283483152) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115941660810297348) (lf 9150512897748741242926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 3490127) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 6715389545532692463640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 9150539923744552026166) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 97867542036530) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6715326495144419672198) (lf 107212048400400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299797) (lf 954849988058808350) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178579145) (lf 109959485063240) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 1099005863165591656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 720663361889681550) (lf 107214866481210) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138001528627387) (lf 783720897457799212) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 1121530463204868280) (lf 6936777503711955402790) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 900803497552822404) (lf 3457327) (lf 8707908141265799938108) (lf 900803497552822404)) (node (lf 130304812916909) (lf 783705508321542160) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512007) (lf 102258876825652) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 1062937482520002574) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456911) (lf 3408225) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 819738701508034584) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028331806735) (lf 918836586887086138) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 936839992696242214) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119309428007061) (lf 89620801880094) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 94562295316520) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1117005965339394126) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 936842191987933226) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1466531) (lf 10939531328) (lf 1466531) (lf 1466531)) (node (lf 35738222026805) (lf 927836086473326636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1663131) (lf 882793497022201864) (lf 1663131) (lf 1663131)) (node (lf 16846348479) (lf 7231916403891613597738) (lf 16846348479) (lf 16846348479)))))))
set_option maxRecDepth 524288 in
private def p31040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ce8598168a2f7051c8a8517983d642728bbc43b22eb1c54405517382b2020e23f85be810302040028082a2831a948a051718e361c7c324514f8c0a15bc0a385cd0c36453a828c32f20a145be384870d0c9145b62ee818ca2d70e641b85169929623f28b3c859039d44fe2ee913e8d6b056435a5165834a030c0ef515f8752457a8a4c5c70ade45228b1c90522c3241c45b515f8ade171c0a3813102d2214c42a894b128a216447381cf0bc616128aec5d90d561f728adc6c504ad456609e81c6a2af0ef43ee51558d561d8a898c42f2261454e0cb87e30c36052c197842707aa22a44a2885b039d2e0609d81350041250e4a2894296ff2dfc5c051518c3610740cb81cea29f1614473894510b6215447f81cd02ce03b430e514d865e0d8a465c8e7128a232a8a5c32f07a945262c28169228f239c4a28854a28b053c0c651438cf220128a0c7a90d3e19243f38709100944fe0a9818c970715d43c790c50c912dfe5bf8819170544f64838860a27721644a588b0a27317543ec51378b9a187289ac5d30c26163a899c61108c2163a343c6890d0e16fa898c7e9221f1ed4403483383f61a24419458b83f6162c1c185bf0d12443a2c5c1fb043e0efc3d5858aa25f190431a804b044144b632c86aca257196c35651298cba1274358512783fa02341388258a24b097437951238e5a1c02434c869127624ac3804e1184ba1052101c2031c2143de362808d21ed448633086f8812f025c301511f856e1b1412a50fb83fe43ea88ec5d90b7d436e34286cb21b6089288dc7550cb219fc356492583fe249288cc6bb0552021c125511783fe0d0a88ac2bf0cfe38a2889c1d903e144465348a67102a29aa887c05704410ae604982b8a21b0aec85e510b83fe1dc41a348c591f6231215cc2b904ad442632c86f0a20f0af419144f789d613dc301510589d2180a881c26904b143e639390f8a20311fc01050ff889a15fc22f50fd83fe18d431e822500220d2a87dc00f002e089431b834aa1f31adc36f50f784ea096287ac5d30b7d24e632d86ae9067015c111458b8d1216fa01cc0390b151f7e41989388faf1f5c2d787de922f221c0d5c93b122d06a60d581a90041208e4118002a1e70a6c1874827904e000a878c6650de543b639886949ccb1b343014e639276248249bce190df111c622984f508e1080e0198202911724fc445478b8f1604cc41789369cc307e433282069c83223c49d8872840743740fc82070cbe1994730876521de39941008e4f1cc61fec86e8e370e76080c6594e2f88a611c26fac0570b7d24d633c86ac925b24b449a48258dbe0c3c412891e840307e40198283040120964a08884879719a4873428f83f243b2101c1f921da38d4412820303f219a41478e651c5e0a0c72783cd06b6390472383c70796396c1ba834506861dc40938e6506be37d2492c127219d21be419892490cb24fc432482583ea0a3c717424983f20922147c26d1c69080e0fc820304930974878420383f209243328285040509260fc90ed21de399471a826d1c5e398c32990dd1c6e07e4317865f1cc21cec1418e4f06aa0d7c3fd8e411bea42c484d891d051e20944378248a1b307e401d90d8a1e300cc10050ef83f219a4876c033040d20ae4158868922318a44198910a1d71154029851b0d06121a70cc6c10d86180a124c25d04910a3e7178e371c320a3c1c28e5a8387070c30150e990ca24fc441424984921ae41428e6290e325044384891800a001c110863504ad20b64168890841307e410450e783f2080a872c453007619ac23650e388a600ec335846e909f17542c9482f905e213a870c1f90cbe080a86fc93f10dd437613c8e34911b250444650db801e095a86cc66b040d435e008847f0286176c26150d58ba6434e3098590a1a324ec46050cf8ee20d2271ac0331c5b07e4100420583f200ec33582049c530144110490d8d9e026412c46fb9056243431446f78dee18b437d4e2383ea010c15082129c3b02dc6984ab1908203964a5885881c7038c00780e495532aa470e8ab10a7e14a455c4aa99c462ac4556852d1551388e7118d4d0a5e3552711c5470a76352270ec54d0a8214d46b34ab195622ad42998aa69c3701043398212852b387470d8e29052a38b270ece351c460a3c70e4e35853e0a3471a4e258132180a70cce251c6e0a3471746b5818a4332359c6b50c561aca709c22b1c2537ce70c83571be543360cd81de9ecb07cc0fa8f64893b12b424e85bea1971b2c39150c98d9a095a863c3f90fdb1fb43f58648898b069401044bf898a16b425f458b88a6162c3338470a18b1b243638602a18706740cf80208d3b23fc34dc94511cd187e34e861f0d35237e26484e28fff16fc3ff8602906b20d446f50c188f6133c2a9851ea17f11ec29150bd8fd2202285dc7e90eee0d2285cce1d1c6208bc71c50b78d96096a85ac16b216721644a5885287e70eec2ee81908327094c12b81a10d9a1b3c3014189832616c40c443f187e618041f850b18d721b7a857c66f0d761c0a856c1550346079a855c2f5204142a616c8224a14f069c0f050a5872a1064851c32f06e1428619783ff06c51cbe397872b20fd427e1df818ca13b066c0f0505588320cbc82a4b0196024274664839919212c065888b01072a2be284ec3a9073e31ea045c08b011e180a84dc127068d) (ReplayFast.packedGroup 6 0x22ec44e4829927620a241bc93b106d209e4a08826917f250445f48d59282247a469c93111a921164988844909724f4425486d927a21b23b5c9450ed523264a288c89063251441848af928a234a44cc945113117be4a585ee8247252c09148a79296229a266c8af099923d6457892e91e722bc48d48c7915e231a23cc8fb08f120f647d883c907323ec41c4629927e18a2411c93f104523c649f89268ed724cc3b54629921618a2467c90f0c5117be47b85ee919323e42f745a991ea16a2425c8f30b51212647885a8899b233c2664479919211e2091c849024520c64258122800720c400148299052000a10ac1f3042946e60a581cf8c36073a8c5c5cd0c3b185c30e43798ee204a41bc8346a27f066c0f4814f03c144de2ee91eea26b176c8f95119877644fa1a1c1ff068544562ba9134a1ef07d488c42b983fa0ae2714c1fb1c51433e0ff90cea19307f486450bb83fe42ea85bc1fd216d081e0fc820688df114c23747798af21de2095c57b0255088e0fd8222844b07ec112425383fa094a110c1fb0441087e0fd821e843b07ec10e45958aea16522c7c5750b1d164e2ba859289af115c26b446b88a611aa236c45308d9121e22a848684b707f412d425583fa095212cc1fd04b1095e0fe8256869307fc1a4434b83fe0d2a1a3c1ff068d0d160ff8344a13707fc84d43f382a60fca76bc42d237130163d7918a95c707f487b4ae183f64452486c1fd1219239e0f780a1013623360108b81029a062a42bc8e723fa2b845bf8ed7246e300c5718ae116fe29b402f923317f6152c3d4923317f6173430b8c05244244dc2d28901127a233442b849702ca1a343ee85d524623002602c60918112b8e5708b7f14da017c602832b0616153c5f387a9075a2b8c8118e310bb212dc3ee4ed798062dfc76b9237875a2f9a76bced7180a48cc5fd8065246e30049078c08a46f48cc5fd8605247248ea919c5d90d5646863d487dc9daf205460448e7a3fa300c6048815180a3b5c604860907262b842e6861716fe48cc536805f11ce2fec8cb854b1202488449e85a5028e0524466885716622fb424a8165221e11640968be70bea17e42c781311801239e57087a90b9a185c4c989950d5648dc3ea8c010ef615bc8d0913711fe251447392310b0948ce76b8c090c120e4c5708b7f247248cc5fd80652477488429e80a517f948ce57092391326265491b9233180148e60a38149166245f45f652378f521aac3ea85750f1e1e341de916f101620141be918d246b11f42df52338f521aac3ea877b07264524918c13117cd48be0aa90cca45b07342f58502a45711ec2ad84c2a4531324270522791fe2514473856f0b021dec3ea4ed798122b845bf85d50bb21f446008bfb00ca2f9c1de8785026244c45fa8415080e3b5c72b802b00fe48960088142a4470524910c5cd0c2e05ac8ca9136a31f051c8c7521f8d561f528bec43922f948760148078a43705241b951438f66450a8f2c13123c947f68fe8c06a433184c0e381410272485290bc67b0d61485604d8020a42711ec2df521186ba3e82907c5d51326265440a8c050f521f643ee878d22814836454885aa4171ea48bb5209865e3f7a731c4a50b7d23063708e631181481e22d8bfc928f23ac4a35205902a3012901c65f0d5d48063c28be6818b232c24940c38186031401051ff829e467a8fecc091022300a8fdc56300ee062c2dd84c2a3f3186c0a381cea3ef24f446651618b9e05aa430c86122c2112a8fac8b1089547ce0a781ed00ee062a8f8c5291821471e21d91c6911f24ec44751ef8f5a0eec3ee51ed8e26201440485b90f6a10f40669198a3d70bc41068ef4a21f10e488751e98e26032c40291e78b7246622c1c56f0b0547963c09148a3c717dc2df51e190be083405a887f926221fc15951df91ae21028eec7ad07761f628edc7dd0cfa16fa8ecc7a90fb1475e0a38168a3ab017c0b551a18a4e14e42a28bff23422ff28e9c1890316054c1df51d188f645a2483c5bb031523ae48388ea908f22ec42351cfa326210a8adc05301c1235e4a588d694e30c241838a7095c72dfc0408e3100be018c571416d83fa456a0b2c16d0b3a05928e6c7d5231645028e5d193116947262ce859b06e544ce2ba9132a38f1c5440451c58b6216f43ec51c38b7e1f543558486a3831ea440350b98a563bfa7ebcfd7047242e28dfc20d06e546f62ac90bea37724c443f51b982b646de0d381e6a36b133c30151b3894616fa8d8c147229146be28980e2a35b01cc0378020a1ab15d486a51ab8bb60632450c3d5114222a64a288a8a35315bc22d8580913f252c44f51598c2645628d3c71b234923be4a588ef0b5146963d787b30c91434e2ba90d2917322ec45c48dd926223728d1c06102d54686389847b099e1472851c7a10736428a8cfc433214d46762bc8602a337022c01051998aba148a8cbc5c90a961872431c8bb10c5228e49e88a2a32b24048c9c93d10ad46463d587a70c9145a6389851ca2cf185c0cb861d11fa252c0a3842922cd21668b48858a31f173430b81972166073a8c6c7e70fca19228c5c5790fca1de28c4c6590d5d213e2ba884ea30f0aa481951858fd210cc40645918aea18442c851838aea1642794cf291e0e0a8c77a5181829645428bfc6590de545f60ad91788b1b15d42c64905920e24121a1c1270685)) (q (ReplayFast.packedGroup 6 0x4522942c13125070e640b45281811a095a93fc71724fb1554290527b8096487293cc4570c0549de38a90bca4eb018c07c527388ea02e428352718c0a1872838c45b20e1496e33c918c84a316f40f3421984a2086401052578cf2196c32452418fca1e62913c42b016a074a907d18d1009480621481d0a29f04c48a74e138cca439a604c6610d7e1922467c8cf118a11721fac7e907e9301e05b92570a09300e30a86029803017c86d4bfb8e3a1c643244bf58cc611b2536c805100e1bf420b8a6d0a0d06960d280d103bd2fb624385be97cf1f8c2f74a6d91c2218c0e84995a44e07324c9c0e503a1215e31b879281ab29b4709885701aa175c6018993132a30244088c070f5204f4309858f2306199c3c6916f100a18043f4841522b129b6709885701aa175c2ba8c03132626546048811180e483c1dd87a9030205d40bd8be717da16fc5bf861303de163c8c18a6d0cce1e348b788050fd246345fa8415068a11f4203832f17f6018c71f4bff8ede1e4a5fec7e910192f7e23d851c81ab03546044b31899217ba19ec7a70ef103565fe812d1c260cf45fd8c03180218142e18811180e1ea4900858511ca23b446b889d01aa2f7c4028713166214c45ff4bdf90ae26544c98be70bba1fa43f28bf52282101c89b91a117da0e4c8a64b3190ae264c4ca86fd0e261c545ff8bdf08ea141c05e80b9166249a45365207806a11aa0c6c5bd03192ff6709833d17f6300c60086050b8630244088c070f52480406a920717fa14f422d858111ca235c92088050bea18043f48415038d490637e871317fe488e23a9122a40f1ea442b85dd1326265492d80a5015638b403e8151009a36a42df40d590ae18142e181e903de2cc4536854b0c2e23f447f890101ca235c34d91f70b02481c53687a910ae17744c9899516fe018c06a91a10d1a1a7c3528497231a11d4911880481ab29b45bf806310ae06041dd8bed029649045ff85550405033e06780d500410cee028833aa4df185486181c6a48311d4920526d90b21872934c14f22ca1ad45c052678f52201219fc33f0ef1499622d908ca38719ac717515f8a8a187219ec8571806384c8e18c09067a05f4932433d9812300c709915f24ce215c8e1807714da300419e8bfd0a8a01d402c92690ab22ffc264885722322fb430285c30c3a2424423926d1662053c86680b101e549b62e186050c3a23f446b80e50f52052c05b81d30a0a105c935c6fd101549a65fe8a6d0a8a38b4774526790ae470c9338c08867b30244c9899510ae01d403890c30bb6185493481c7013e00840a6812b031a105419e83e507b647041df526990ae499e0c09265a466457a930c8dd1205494e9298584a4bf160c929c69b11fe1872913c5a50a0547f62959122a387300430285c31812489c92f8bfd23fa494c34d88ff1022301c8e185270c39470e42b85db132a1aac26184bf127e16ec2dc85b308f611f401c91c2a3fb215c2ed86050b86062c0a78b3124c2149c2b1881114da301c8fe861ca4c3215c2ed818b0b76498292fcc011812489c42b8993132a457c2af85db24b61aac09a813b127e027c010522790ae18142e181e903de2cc4536925f17fa151430e915f23fb23fc34d88fd11ae215c2ed86ab244e15645ff8be7016e1e148fe858124c71164260525f90ae07bc53685db0abe497c29c8bff08f6498626186ab22bd497e2af86050b8618748af922790ae176c35584c3097e16e422c9226a4bb109c0cb91b8a4b7062c055809f24b3054446652578bd6073292ac47b0ad1494e09692010b0949462dc8524a49f10e40f044e98aea180c2c7803509d248da926c03508d9492e06b90cca45b156491652498c1a04c43c28584a48f056c3da8439071549161e38414a4871ed421c880ca48302dc4a2523f886648f63f48806a3e706843f491f2a477201c40284170dfa074c282923991ba217a041c04f0105451e098914882cb451c0b25237811602ba24cc4991197232c2c05231a34a201228cd0c50a32135a916c47b0a3d488e3898bfea42305241cc816aa3fb11cc23d91fca40b11d428151fda3da2ffa8fdc02f08d5057633086f282af05740ab48d388b6160c27088d311d147ce402850b0c050316305845b018a160a8f7c15500411e6e333846c8f2b1e6c3178794a3db132428151e98bd6140a8e8c1550255465e8628722a2cf1974236515f9022301a891c4c90a01447e2dc87dca2071b4c3ae4e139c26300a87cc47b0975436e1d09222a1af00ac017858ea1530574850c04d0b7d386e233858c9c2748146044b838cc2198c3ea85b90975055e0ab802094e3138428088d711a1252e3c68b82928b18649164941a3d247b249fc00521ad064e0fe8192927b176c8fd493b8b9a459a499c61b22bd24c63379122925f0e54850492786be484248fc55923a1246e17d8a708c2f185c8cb490f8c9a43e2485c1fd223d23ee0fe910291f307f486d48f78452384a45dc2311c3522460fe889083a3186c0e8420f83e6083a19dc1fb215107de0fb833a866f07dc19b433983ee0ce219ac1f70669084e0f98212842f07cc10b421183e60842125c1f5049509360fa824c88bb113422e445f889a117a281c6190a0516162b785848b0315bc2c041d58c3607520e6c61b0399074e30d81d28a13186428445078c32141a280c6190a01141630c8504913b) (ReplayFast.packedGroup 6 0xd241c649078b5a241a9c7c4c3097a1974717538d808e00a403e538b8bb6427a6d0cda10b7d4e262a385430a5a2ada9c3c56f0c162322465c8cb09252f9e0cb8be6a70b25fc4c08020a6070544038818aa4d304f486952538f6a1ebc1a35227819a1c8429145838c16160a8a4c1ef260535563c291489a9307ac9344b838cb22e0a10dc1fb043520c66a48d548b4f1814929457386ba169a266c14b244d11e62b98830824715cc091445188a21332227c44f08f14bd633c92f4871301541c44125809204929c1c02d1c59493e0ad924ea493171c924490b84d6242a47cc2cd11f1497e2e1860524bd1ad60f586b4a703066c0f481c6a6ff1ecc3d7918d22de202287ac57521e94dd629884750a0145162ba86130a33180c04a851894e307a48a24a4d899229c2504ca4d103220445044a4d941a207c52652ed8aee11542ee87a90b7d40f64fe88191469268620d84191341404e809903d04be41e27e3c5d525b13dd630992ec9c2f3f1c70b82311ee9381e2b1937a91ef381c9ba88f71ee10fb61f68602a6fb4c0414453698f6a4da250fd02b1d4a0a448044a13943e14ac29e8a12943f287c2988a10a5db175c976537b88a6115403b85db09794de62ae9376a0e314a4838537788ae11548b453759c0e3e3a943c45308aa4a1a9b2d36526e7208440a8a0d0c914dc62ea936f8c26163a9b6c5d50b1d4dae2ee857708aa1eb49b4c1530b7d4a3e94781cea6cb4d94324536782b60e3a9b2ca01102e29129b1c9f508b627f247dc08d11f54c4698886f10d8220127fbd0391fee08a472f93491f7d17b62ac90f887a710c491e43d187a617b41e853618cf21b1c324531581261b2c98a535f800a003c0574471806a198c238470b8e221c2c32449b3936626d4324535d816e31729adc0b916dd4a560469294a6b307fc0fe83f8a6af1de4324531380864c4a45dc1f3117549ee087927aa6ab07f412c863f00414d4e0468252a6a3042416180e2a69f0dec9a6c67f043d4d2e0cb91f8a693197c9a3c02d04111bd635786350de94d163aa832aa6871a141115341896e01f210dc6390436008299fc67f04454cf6025804705bd4cee33f93398096088a99bc685043d4cd6028821ca667311405b8a74a66313fc857532f80960882996c04b04394cae33f8220965702e405a8b2aa6532eec40a8bb4977f01045df53278d0a0882992c0410429354e2a2852f0a82354a398c7310cde1a5a424c043055e2efa3b5c76b10912efe33a82128dcf1b9c3244bbd97822efc2958bbca64723f4938c5c324e14c8626f8bbca63f1a5c98ec8f310d54c6e3428e28a63317743ee45a786b23eda1b7c2351f250db61b785a706d904960b78124a62f024c165825685731b1413582b8a5271aec14983112526092a98ac2d304ad4c4e14b831121d2084a6b3cf9506a63b221c4c5bd100a201c34282d7071208926aacd551a9a14c46b34f9d9f4e0d3c7ce438782520e1c1a34d498a8614dc2a48d489aab14ac29e8d54a6231afc378530f8e1e120428e530d8c22133c2aa86e908ce13e2985c4b10cba00bc23753099c5e12f2983c6590cc21f523afc55d063e1d7a982c5990b4a187442c81cea60704f430985d70b1e460c33380a1014a026c236807724b2062a980c08d04b54bfe017865d096211b2976c13d0b1d381e976822b046e381a976d2ed1c113e067d88f8f04be3e0297ec6cb25014bee38985670ec901fe015807ea5f31ef477852f784563e2297ac74722594bce7c58fbd04ca3eaa929c5c324a54bc64238908a51f170c94752ef8d960952976c2311ecd4bae7ca8f9f06ba3b1a00ec01d003e469219dc68506754ba640889cca5cf1414972c5df0c394b8e404880b0f664632970c0d701a2008296fc9190d2d4b7601b803b0b1d4b6e3168722a5b3184c2c652d78e2615743b152d5882e1bf485e52d38c12181c64f52d18e4242f2967c6610f254b361a287770eea201a965c7930cce163a899c5d322654b2636184d6a58f174c261521982560082262c031006a163a061d2b70185078e86192188187030c0acd2b703ca078c0ac84c4a58b46944054e6180663982961c08901c14b068c691a7900e469c40448d38a96234a95fc5590e261d8a95ec5fd09f14aee0d381e2a57316c42dd84c0a42b3b7c75883531dc5454e2039152a3a3028490a41a38346474295bc15521394ad641c89188a27144c2b452b389921412851d0a3114a49728a4c13122914ac62fe8808a3df05648f752af8e2a1d72851c14b214524460988910833b067426b8602a55b067488b48a5a27a2292944d28903a945360ce81c6a147109c85151498c1a452244dc89b22994aae3bf877d194d0496092815ea44b001491252a9806e4a9e3348208a36318148d850b3828e42cc8fc52a58ab21d8a469c0612441031630584c9018a1cdc46944a1896612842df467b8cfa19ec2df52a38c0a1612950c7bd0c3d4a7e7788ee306aa3b7a94ecf1925373c241468ef6a53305240b4458388b6160a94bc771213524463068910a52b09d40b6424f849e0fda475c0310285226e475889aa29b101c8a6529390e22212948c47b0ab2130a88ac1a107e91196232814122294a3e42c9270a51b14ac945c4c9017a48ea943c5d90d5612ea488c1490f0a4a1a02dc0db0a49000e488805b000543c636290f0a51348e428352878732))) (q (q (ReplayFast.packedGroup 6 0x1a42a13c4cf0aa62f7a9e9c06101f14b9642f80e511ba23f49728502a61b4f4c47e52d5900a201c37e8417251a07442f185eb0c3a498428249958a72181c30e88fd01ca235c4ca4493903e206c40884931a89457e303915ea3cb4c34a13519d8c921fb48ce45df8bc61872249c4932262479440f88110b961ee40e48aa503e22824665814b0bbe34a430385450c3a23f407292d5099a34cc627871328d1177e3f481a10c2a177c6999477899e51148b445df8c2a44c4665814b14161fa40d08539016e4b5447e94770c3a34ec2ef85751eea48ec301846728fd4b5605b80e511ae074c96a8c06932b132405b8994a8f3235c47e918aa51b217c07288dd11fa4b9a900c46309f145a6267855522d1124e8f2881f1022172c0e48aa503e233ec0cb84931a521514303861d11fa039492e8ccb283e313c348c0b52401124e0cb8811103e172c9468ccb02a6507c3da8c4f016a10a40e8885d01ca47dc47e94771a7615d42eb8f75027a44cc2df84591a3a11cc2a584930d222eeaa3bc60524e2185c29c8d1d1a6651d6267891ea51b204440f90a31925479640f881128f251dc40881ef28b6207c665881b1a8a1ee458991e528ea4a342d787af036a4b7aa3ac60719f6497407288fd28ea462a8f2d477103e204466581ef16260e94a2d8d3b23ca324aa40c55d22d14a363f4880507a61c4c627928d1a6551fe26891a4a8fb0c74957547b89024662a3bc81f102251dca3cc0a51a5146c609891b0a8ef181c0f7881f103620448988b131a8a33eca0f8c4f127651d629e852b1a3a34cc4a085fd123d466e2db8151233551ce24085bea783150c9e0537f980a45ba03fd0a900fd310e9bf88069883310c29e8c40877306849ac43b187622b5c1d78af087630ec41dc8b9498ef1e044994c33884230ca5f7cc7708162fbaa38c8f510d52b4e2c7879b23050ede1d583b5076e2b4a42cc859269551be0a5842103a551b61148bbea44f11ec913546b86f6201aa34c4312179519e02882228a5b14b469651bf829610ac8df54658cc619842c65463900e201438a843ca8c314ac05e92b2a8bf18d437950b5828e42d40e6520da41a0f5aa2ec0470041516e0a3814b16055166a2c82f505ee2b2aa2cca7f061a31c2a2bc2e9060229faa2ac2ef05f62f8aa29cc61016e29fa558cab103a151462ed93030041513e17a80f8a75318c401053a58f6a10dc4034c33884630ca48dc91b27524e94534544d8116135aa25c05101b951262dc8804a44714a4911446188c23dd2a23c3ff1a1951162d98602a887118425f5441815a1052a10c7152841264e4c988b0a87f180c86284d6a87b051c6aa543b8a1e16faa1cc5630ec9498e2399262a3db14ac8f6424f8652093c195542589925092a1bd4370e261c5462e54379afa1c8463454359eea00d49cc52aba8564aac6585239816e132491c5433860e2f4aa18c26d27b150be86b818ea2933dd42299148a85b0834636542ba5561e046c6523983a648e4a1254298d9e135aa13c7ed0c054e9e05b84c90c1e186c0cb841d0fc607449d3885b0b422322a12c52f0a05508e2da8804a00b407c1349004a4ef10c493b510188aa4402a10c7b5086e2032a0fc7b5086e45d2a0ec09d02ad506e2a386d909c92ac655880f6a74f186c9d354198f6a20129d3c4c9016e14bc9d381cd0b3e232442d4e259c4a064aa0bc4c9270d5056a0a82f706062f82a0acc6905d2307aa09d41318d20c245c6541385de0bdc5e95411971a0ba45bf540f8846108461b540d8ab642fa9d6c52d017a4eb2891c52d017a075491c93ac833f42dc9f5819f0c0517be26488d70bde167c89153d58e264f52a05c423083a30f2a04c4291891501e032816a90af18ac42b4d679ace3e82a02c6870445500e22b84d51701500600280aea7ff02249fec04701b900ee01d91c2a7f71d2440253f9a39e03e29fbc037040d4fd604480dca7e7049c1a453f1a26234329f7c21d043e015434353ed8956435c23641af835e180a9f5c09904b511fe23f90f4a2cf1b1412c44a98952459a9f4c03702854f9e316863d0f254f9602380789f3b199c01a8e2e9d9f3e7476753e38f6a202a9f0c2810ded2436486808d0c064f7e3f38258a7bb1984331859497cf186c5f353db8a8a169a9ecc08d015d08660fe8b93132208629ebc669040d4f562ae8520a76f184c86a93b6a7a7039426652318e2648c29e8c4830a494f3e3098602a79b11ec87a52df8c264b2e96590d2a57f0364010444f889e4b7a918c91f257e17f426986a724614f2e2f985ff038d4f26214934aa78f14f42a28a82a78b1df43bf8c76a7871b9432452fba5f61d729e0c52b1a5d4efe01484bca4ab130492a84bea77b012c03e53bb8cd21e4a9dcc5210a4a11ec2b653b7a1ca16529dad30311cd2ab629e8aaca4d3175c93453b388fe4e3a9d8d0d703154ebe26a808301b94eb637f92b2a757001400380dca753246c1808b7ea74f132405b81cd2472140a9d2c30906062dfa9d1c3490721479630591e4a74304e40a08020a73f0ffc201840117d523ae47581c6849f10c43f4824ea73b4e743bf877d19154e7664987811a75093e0d08413049d4e6e22a85770b7d067600b857b03394e667ba85d70f3649a292cc5b124b1427e2d785bd0f6a427a9cbc62d0c6a1ac29cac14d025506362d7818ca72707fc0fd838ca723) (ReplayFast.packedGroup 6 0x4974348881918c2336ca0f94d884970eec9c940b388d2073493c871909b2286c05988fd24e21142059c1970f520394453925d0d2207440e78cc1188a02cc0a285a1077610dc1c58d33065a18243f18be707b20f5435e84090495286e3d4841708523114699881522ea34ba234c467039a340c23381cd103233c20e6c7190f5249e42ee80b7039a11a40cb841d03a2528c9918e1d116223f437e92711032208440287e51436118481e8a3329b64a342af87d50f3219843ad4a1b8f5220143f28a1b1ab2358450e8f75228213b464b8bc305ca0ffc1d3844a88d3073405b927908ce301ca5188fd24e2177c40c932308d1301e0e687190f52119c20b8423103220844058c3f0e2a343a234ccfd08c2341a0e6c0b70e321ea493c938d032e0734a5181d111fa4c8c70e92710dfa201423489fd13f6345469d928d226e330c8a98c8a88d318547ba84611c36114c68e89ef190a20548c691531a321a7c89b8cbc839b4e340cb80b70e321ea493c80e908ce105c2138c0724e2202c37e8e1d039a167430e86091a7611a4665538da4f2119c603927119e6118467d947719d9301e38c87a9180e23f2946c6a90d464632228cd2b08c234cca3b8d128497114443c824a8bbf074c0e8859d0bbd49d689b87d90cb64802935c30724e911a61dd87ad082e054c1c585dd1eea49a4230813d08d21e341a4818f002201f270ec85f251a23742cc8506980f02dc07288d72946105c40586fd180d1c6624987190a72387238cc4930e32387669888191b0d1c669c6819724f2124c05b8e1d2946074447e932324e21c6440c94e09c3b4e3493c8493083a351c3048e1d24e2185c38c4e1d883a109c66487b5082e02dc47e80e511ae38742d2926b0a0d4e36233849319f220646884e1d832e07348a88e1c88c7118c8c64e1b8f1e175470d4b838bb22e0a951c5c325451ec62e19484867f1ec419f45838b8a160a981c0fb271943f62ed9302a1f71b3c9f54533870a0b241f590fb21fa096a274c61309d1031629980c483c702840f144998b8a1262920c661248151de3048616a4a34944405542189021492276c76309da1d72991c5c90a9602dca6f527981d252c2900c7710f3147561d691d4a23f16b488f4c5f816e02d462f4abd8a72537499147199a72118468d4467a97a07bc2338719157a2a948f0c82115952af638c8493297a119c55e87a90bba18540d087e924f24784a1084cf236a15d42bc8e910e422084a6d913119d2291c638860517f6133498380e511fa185c9388d610a4e4802a10c7190926119c55e87a90fd23a4437e928929b1478638c94bd092607bc2338abd0fd2068430a949123c234cc8da85751a7649c447e80e51d221c8462784cd23cb44c466551e18f521fa474886fd25113a463f492668e33206438c94bd03de119c6cec81515411c6640c8609092652f42338abd0f52177430a81a10fd249e440a913124ce0f4c6638c4b14061bf4266928901ca34bc47e84cf0e321c7430b919d1a324c1c2a99200957b535c40c8d4288cf1fa4a5e81ef0342185424994771b3a119c3d4926707a6201c89886fd082e3a445528a8f157a29ac53f814b05de083405e887f03a53a4640384172512538c66d8c61179a0bd48f084cc88cf18540d087e928ee361c5668d47016e14e474894dd11fa49c46c891310aea49a47ba846719d6180c3c9814b098e1ebc91d4e918842108c675942118e5367630a81a10fd251dc93c94bd03de124c0e48609103244c493b80e323ca17743d49267100e1bf499b841729c62a2c54d8a8114ea298c0a580bd041a0e5c0e98e911b3a217c0ba860311ba16fc26384730a11538e4038417251231145d98cc1099a02d4178820d10ff21fc42f5289900e105c05b853925aa16742cc923b0bd64a228f2caa31a6233246268539029610aca5191e511fa49c469c51e5834218542be846123ca251468d54e19b2211846b154df88ea4b92a6ec5392945536e6c788211a7553666c288211a65535e6a188211b31535605e92d4a9a70e648d854d18262169aa67c61509de163aa66c3a90732332a4a2c539016e172430b847511fa4b9446b894497fb10c45fe54cb8e2a499a9f4c6690f31049e09393e8a9931a8c3ee54c787b60e3aa62c6610f3147965038d3923ca34c2a61c57b0af20d1aa60c821297f206465954bd839202940f854bb877a4762a5cc0e5293b02f4a4e54b7991e20546494d439a8e20546a154b5877a4572a59d2610a0552c60e481f0a95f2b2440a8acca61b4c3493854ad899e4f42a55c537017a1bfc94681d2a94f017ca5345918baa1642a54c6ab097d529e1d0816aa94b005400d845501ba147aa51c8d701ca02dc8f4c1d303a216948f454a1828e074a913c23d0dfa0ac22adc55b244d52563539494a93f00cca18549d8846074aa4dc7e9284132de2148cb6a9331dec934939ca92f0bc407c54958d42192293cc57724f1524e54b85391a255246552854f1a89523e3418722a10b18ac2435011a10a40441309034a91b152c2988a9aa91719a47d75489880a33ea2abc1a1037202b497e83f6819b03342ab9487899e14829e2d3c519c21e0463e54858c0a1602a22c4cf288a1492a41c301060e2dfa93ec4cf24f947962ba84cf0aaa4c3c8f2527f899e49fa95fc0bd1579034e06992bea8ff22fc48a4c07980e16942834691832e)) (q (ReplayFast.packedGroup 6 0x30d2a47c5bf218a523aaabd555219a10f2aaac153029e10f28cdc14d2335142e862850b09ad554e38992669c4b06841f78e24aaa31a343ea52efa26209549778804957f488c2e48607157d447635786ad0f5a4472397d5510e5e41dc3939078aaa341ec84087392105553e08980ff03bd55367c48fb304c23deaaa5c74f26893b261168f6a924f3b244938fa8aa930d54a7355479f420d447cb44998a82116c24c554580de01dc0bb8beca6a31d349a2526183b24d4260dc18502ea16fa560c2772705162e9f783810b152a7636d86d5183528ce5198a9c957f498430e4a33957e206456048e18b461422431c85b10be232446e859f0a11212e30d88db11c2212c4318a32aa83015c110553b883e112c89d951ea68b45043f2926685b70b0c16d8762a67f10b489f51b9872a21848dc51298dd219227b0d0d715a53d5632c87d6919f11344674f0d8fd21052761c30f110e20ac4244e418f52202a6d8c81f24ce309a44ac2cb0cfe38a2416c82d1d7a3d4c1ae8f3c905b20b475d835b1d8520b61ac835f1e890fc632e846e879b137c246845c866f54ecaa0828f066e3c341e683f1077d0f361e6882c8e5715fc65545518fca0d121f8c3771dbd0cde14783371d610f263958550866f54ecaa0828f1e1a19fc1e483f1066e196c3588895267e43f41e1489587e219fc32d86ad0e9e0dec40548939cda3b941528eda8aa313fc2a84337866e3bc2417c75909421aca19bc87507920fc433f8121112a087c11083650702012c19b8893105e36a46fb9129004651dc09948958ed22b84090828b057a0ad444a4c298b620e04a9f48959cda3b9476d86b91c810fc633f87b90f9e1f4c43a882d057a0ad4778889506ca20cc99f805507e122560908769112a0cda1f8c87502420fc46148769112a4d141e78eda912b194c44a87df0fe61e1a614cdb50b7d20b63e9867f043e08849a7838100ae20b243ac3571de120b62df85f9100d0fc66d885be879319fc1968875242a0f3410f8221269e0e0402b83c91b623d542df87d322350f269a78f61024230a441683c907e130a633f821f0d5a1d3c9f1482d905a1d54135832287e32b849a7867f043e0e040f2832d07e22d0c614842318fd0f3615e82c110150f261e683c91e8d4d1619c83350ed20d946da953e87930f241e78f0a9ec319647764e41810e0f3c1268e41067121d69a28eec905b2b8473f8db30cfe1f3c3e98f632a7e0d941c0837b066e162c7aa882d05160ad416088751e263d8435d8087079e09329a2c755268a09fc05286f6aa87206460f4f0d851e3b621e6c3c9079a3c32aa0cedd051f197c147553f9066088c02a85beaa7b045c195553b8f961ed41df5539841a39baa9bca092a6b2804522881314813136a9a8c4d18d6204c6244c4d90322044626553598e631b440f8c4eaa672e445c68811172554c639a87450e7e42529a2c27f268954be007800700f954b61bf87cb077d3e7ea968f9f1f6e0d5c7cb4f9f86a60d7c7cf552d9d8e3b2c1aa8ed0aa57003c0038078aa533b2c0138facaa4f4f94023913f01bd54960c384b9010112ce3e984b30d650cde3b48336aa47030441e8876aa4318040f35299873e4a62a8fc0bd2a3b052c0e9551b8e26469490751a38b9e468aa8cc6070a8a462aa8bc5db271d545602392c2aa27066c0f34165826205949245511aa1249542b6550f80360034057550d8032002c057550b8cce4932a84c5d90ad9541e32d87c70f255416a8283070616312aa82ca7b061229d2a81c011002e03825eccbd9176a2f5440e8bd2aa03445c1a1812903152f665ec881b10222f6a5eccbd9102a2f72a7fc81113b153f686c82070cbe1302a7dc09304b5448e0cb9122a9f34bc407b5411a8220bbc17d8be0a9ef10cc0d3923d217a16f498a81e693934bb44e453a983f24ea410354f598f230b4a79c20d1735094e0498252a763175c09f93b0a9e31dc41a254ef996a206464854ed832e052c21381d4a9d7193433984910e721a5aa74c6511176117445f88668a33060403c42518a32094224bc59d0b4a125aa73cf9f1f6e0d347d44405880a53961978f96a9c70ea46aa54e1841a0acaa6fc51d0a42120c06e54d78bba1f62a5ec79926da1e4aa58c02d295b197c10354919f0e3e941158f68a90b3b241ab8fa8a8ef3bc4758857f1dcd4fae3438bec84ab1b3412a50f986361c2c3ae45538aa643e29e9c57527a54f3690993cd27a715e43cc538d8a964f4a93cc54524da133271fc7a1074646fa6acd1310f6a096c366880499e316ec0ef4c078cb21ac2519c5e703a9286e29c94dd1c3a1c6647e85de8d9f1fa440246bd891e1172276c3eb216d013e02780530b7e05fc91285d5078111a688b8345002218dc11242578d9e095a231c197083a0742230cc4f102a312a228ccc7102a332a06cc0d929590f664e7824b82a61eb412541cd8f6a1c8421b880a8167119c0e4871924f202cc29385390a96153c0e688190f52177451594d9145a355c8ae86ab03020eec26184bf28c611f4231438b872a112a0e6c46719e2344c69786ab226e330464491531a6502ce93c871908ce07240e6846901660e2c93888190f52177430a8a2b29b235ec5168f7524d2118470d878d194a2f346ab914122de0ffc03187dd226e202c2768181087a336c1a2831b065e105471f438b88d202cc0e688fd01ca) (ReplayFast.packedGroup 6 0x1a540e281b30c9624da34acedd04be3b8a325c1c5037e3ac43318ee71dba097437b81bf27ba198c33086590c963bac778947714660bf43b48df700521a523b4c0270e4a123c87f88c512324a8234ac25d037e4f74331866128ee28cc17582fd1de2196477586f70e4a192c05780891cda03bc77487491dde1ef435d866f0d1f1a54335c9130ca723c438043399db6090e730813384ba24b43298db31e2607d412f8f4f1dda06fc0e280331d8248dc05792a7002e02247b193b7133e39fc8e18f371eb204843b48357089a195c2bf8027146604cc075884d10a2381444588c70fbe4d2419c90ff0f123d74121868f0c51194e12e826504c23b6c7858daf006606fc0e280af1d6a48dc00b92a7276e3c5c329899f1e1224fc1ab86db21ce3264335857f1e1d267e1f289838eee0d2249fceb5276e3c5c3c591c31e1d24b67838f2704c623a676e82011e391e2e2bf802702421da41ab878a91b71ad48e848d9a396112a461c41d032e42ca235d39908d51e1e15f944a80bb236442d91e88007017400146ffab1a160a313d24f0c02490a079c0610a6a03ca23bd1ef0b7d03d63d685dd226e24e43ec40d181063234041899f138a270c6a48a8703d2053c86681350276033c09e8ca701a2328c09680b1227e105c0cd91ff2ac20d0c63c8cb11026183440b8caf195a17743d491cd173653d43bd839d01ea11dc64a84750a6a140c28384c709921bf464d9267268a18542fc87e523421ffc02790850f3111de89f8417133e04b409e8083194e07a4ab08c79196218344e2814f219a04d409d89c3019e205c6568813195e53d48ff83430bba47343bd8b9b073a03d49fb93350f5235240688ca301621aac8ae817d11ee0c8423b84cb0a4e24fc96144cb8f52140c28284730dfa16fc23cc5f924cd11de26480ad193503d646c88db0d36228c8e485848107267c09e8083191620646554083810603d44cf89b91376352454040f590322a244cf814f03d21ad48b28982810723a429c84770106206440f927111fe1a6c4e488e9133e04f40968c330dfd020e23b86fd01d203d406881e9029e43346428c330bb653bc3d492670bf2020c961447791d203d44cf812d03d2053c86680b1137e11dc6198c2a88ef14e440c881f0b4e497c93888fd11fe242446b88470a0e141495985a508ee17ac2658479004a03ca23cc44d0cae117445e88c3125a1e1c313876908f126fe474853903d2053c86680b1137e0bd4a7c927088f311e441149bf91d203d44cf812d03d2053c86680b1227e105c642956118ea53bc2ed85390f522e54106956510f6220443e869b106a228c95185070ef616942d187d907260dca474c0d11912206465240f5933e04f406881e9029e433405880f5138226fc6508d49150a152c64492711212211c9358b9881eb14c42e4899f027a04b40f4814f219a02c477c91ff2ac230cca7783430bba4bb49748819102a26e46458c2b191e35245408b9500c60bc48e6877b0b0a23a442280f4a39b1ea48e652e9829e53bc976899f027a3be42e481e9219a02c464989cb1a922a245cf861d25e249aa925c5dd226b1ea489a46ff8dfa30c44e58cb519561bfc2ee87a9254632cc3bd9135a68a1f5277cc6050c1232aa4cfcef9133e323277ccef9133f267ca774ef9933e36b665788131961267e619814f03d217740c580d1219a545489a95909307272c4e68b8081a307a4ab0898325d2176c0f4814f219a2724068924b13722e040c5938b00ea1ea4010857b2425260e974847b0bb607a40a790cd13920344925913f0336260c5c08a71031601d4010857b272a16fc1ba87a92715260e97485db03d2053c86680db133e55844db95991df226dc0fd83bf13061ea41068dad24253be60fd8ef9041a260aaccc39d13054ba64e49599138626e440c89ca9393053c4e292e9139156660f4814f219a03449258b812b2253bcacbccaf196256564098c8ca9df53bc4088c932b27207c65a559183d2053c86685dd2b1f4c0c0c5558d91ca235c91152b18f5248f2928d2b124a1562e3d4923eab1302e4a2755878912116c2a08f57a40e3d5a936c6910a8a49b2ac2c78d0f1e45c2ac1c44b227645eaac0c0612346112407c557f88b640e2abec3bd0fb142ce1d48ce9826242ca663ccc719d1338e36484d6998f331c40c8ce2aaf717643ee55798c5619e43cc87d4aaef176490955738bba026c050957300de46b45c09575829a45b2ab9d2590321130e2ec84c2a7ef19a49fb46bd8ca21af2ab8c1a70fd210cc1fb45bb8b5a16ec2d9867b094a1abaab7cf6f04623f02ab6c1e9219955ae109931d0d2955a69a2875aa88b1854a22480d8876036c40685fd0c0214942dd81e6aacf14f493852758f5a0eec2ee9274aacb0bc4a704d4380a20b2c10e481b9a86204440d8d44a4970544925478180260064070477d8f021df2ab1c579069155860cd924eaabf0be4627491b88b23dd2182c91b01aa557c5db830514c5557e17e82ff154130ce21d913e96e302b42738f0d0c052d2e3c08b4a8efb1df45a64b4f8f2a3caa59cc09501c11e063c08b7d0f0a2dc23c0c77f0f022dca59bcc3316722d3c20d8b369673106420f8b38aabb231c41d80688efb1df45a3555b82a24282619c41d18655566a268602a8bf088c0bb8686a73b18aca2f4c3ba73a351c69c8785192130d661d8b3b084e)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c4008ee4818319bc34b891310ca0a8c45d40bf8462023c76c400180b202c4043803f01da0002034c64d0d7203a408780ff022e37dc7368ee9010e00fc39c800180023bbc15484ff215e07d406040019bee39b4248823f1db200fc0438da71b5636a41c982c10d0a4cdc110836507060ddc1c0837b00ae3b7c77288930b7e0f3c2e0824d10e621dc44781ab106e20f406080bf09fa072c12086250ce207dc47780010242214c0b48068848300d434987df0f723bc43338587078a06fc87e846e847f19cc1188697263a388a036c4dd04023bac0368ee683eb23d441f406d9dba36a435c806d06560c84392874f05163bbc0df8337008207140d98123082a19d41f283df1dbe3b941b4870128e2085a091c035220a48da036cedd04823ba402c80e901fe39b4043803f00da1c943a78eef055213fc060883f11ea1c0c33a81bf066d01b6091806d037e1f3c35984ad23a501b632e806c824719744e4806d837e029449f40279e2e098412e8f3700da009c0918201004a195422c86b91dba3bac1208ee909be0f3445e88c521be248c0fa832b064603fc1458e6d010e21320fac7250dba1fcc5428ef08247009c02c806d1e6e3c5c130825d02463b747708eeb047e3ac40c4816303ea3b645708e6d041e3ba4120c7592a79083e01f80250caa12341e680ed2ab907d6758816304c23b74012865508b21134020822d03ea3ba424689c1079907d675881630eb2045c0fa8edf041e3bc4a3b833306ba2bd2107c65b0ee20714a5e41f5845a04841a781f504ba01041b383270516083c433888d104e090419a423f837e3cda091c02700da3cdc01e81bf04ba00cc9538f5f1e86016422c8ebf0312058c1ae857f067208fa01ec25d21c1009e0368f371e2e098412e8027007a4384701403d84ba4d245608f24804f097478b82611e6e01b426e86550d723b746fb8eeb021e00a401e84b9004e0b1c9f281bf14e24ffa013c06d1dd63c5c35c86551e6e098476e803d096e3ba426f84890052043c22681f51cda021c091804900f205bc0a9814d1d624cec0138ed908ba010c15088bd21be208c1268121078e445c76f412384ba3c5c1308edd0246043c195412380da3bac78b86b90caa3cdc1308edd007a12e46d484a50b7e19ec73684b71dd200a408787250e9e3bbc27f82a9037e3ac40c68123004e3b646d78675117a23c4381403d8052043c6d4844d03ea020403e9303002200f402581511cda06fc76c916d010e0a84758818d0d66009c41787250e9e3ba477784ff0cea1c0c4958929105620a437d8871042e04843b3824d06ca3b7c1e3834a89bb08046d48edd1bee3bac014810f1d8254941958321058e1374040807d009636ccaad44dd8d56222c702412f840236a476e8df71dd204bc014832b06420204a97807d26063b043a88187015e012c02682e309ce13c40d987fe88bf175c2c6406d9e2e113c0368f3704ba122c24782611dba04bc6fb80290912117ca9780ae88bf3ba46d481b309e22dc2227c2011e6d0cce0e28594847f2be44278af4825f043c08b8e0080db3cdc78b826100da080476e406d9e6e08040364123821e012c93d822300fa054c8d5411f84623d62036c68d1e6e116478b825d00da3b640478e6d0246047c09782a911263bbc99b832106f6043c08b8ee11bee3ba425f8239264104be08f868d08b20c8408781171dd212fc26f8c50823f195435c828b05823bbc393811f037e3bbc337812f08b2117c2be94770cd63bbc33786930f721e52091cf371e2e01b476c865509b2048c14582c11dde08fc097845c847f1ae408fc11f1179048e12e80a50641047e4788930811f03fc15f832080db3c5c35c826103ea19cc199808f1bee08c40918f591c4608fc151829f00d9023e19986731e2e3cdc12e810f089e3b840878321058e39b4145832b00523b041058da90caa1ae40e281b3037e3ac408f84d909be02bc774808f2a5e1d4425a84a30ffe0b8a08fc043010e11340fa88cf08ba1d9c45e88651046085c08f81211dbe0d941a342c78052043c0449303058e3ad4a1380ae889f00a4339868d08b209741c9822f0246388c73680892606011c9f280af0bb606fc538855301bd0cce79b812f804e06fc75841238caa219c4df886a80db195422680410d32244c48a891910ca18a441188bf10724c942b883cd0d7a117c036806b02920ccc3d186d909ba171c09780f71082211446b81230a0a179422785a88d33010432a844d0d321a5ca7586d90d7a233c45e88c70f3e2194411883b264a01b4035814906660e9407b83711146210a7acc673091e009432a94e911761b6498f4f378da609244cf4f1784923b6a10ac0410ce608c410a4f0984ba4e0a6d9c74f1b653b06024817700f13ad616195269c0b1d3c25283370b7e082c6d9d52d05c536be014825d010254ac24484b1015e3b9c26c845c99434c2c2589269010132662558b9988d601ea542c9c90f9e3dd43ca49c98f9e0f124e0c8c7107601b24dfc8bf11e6117436c8696933f3b6c77682631dc524fe01a846d21aa38ba49bc6732ad5222e0be83c490a318f433084150f32184c0d08e18909b491412647df8c9e1ef434947bf8c7a1e623c4c66904ba439a3b4c03704ba38b234ac8050c971c54190433986723d143e28f5e86731efc3de8f42848751fc30f41338266097412183391b52) (ReplayFast.packedGroup 6 0x29bc0fb837323b217643eb87a922721a5c19a8be11332265c9a2871326a21d3c3a38c1503960bbc06a41cb95ca30345bf8065183220a498580a51822072cabf48299c7a1fcc71d482783ee0dcc8ec85d9181a1f5c34b8ae5066a2f844cc899701d201845bf808105e21c9c9a2871326a21d3c60a85351c6d208e0308475017214d407c91df0a0d1ffe3ee85d50f311f7e46c91a28f3f1ea42ec928d0fb90f2e3ee91410e4d0dce1e580d516fe1a5c5728be9075a0cd45f081f707ca0bbc2068fa10f523c3420a9267100e44c421986fd0e26105c1b941658752059234bc72704821ea40fb94d72632196c2ee83350d2a2f844cc899706ce4574aa5914116fe2fa49e987130ee21a5c5fb879f17e2054c1c6936900ae4faa3cfc365041a0e5c19784791fb91a5e5bf8be103ee44c45f8847901aa08341cb82ef1fa11656215951e8953185427c43df8f52390492d8806866b1a5419a81f7132e2664393871504820d9e3d4934526310cd634a872706ce0cd459943678e2a10ec7208240866b0cd4120c24101a90cd60e492770e2a2b944cc899703ee1ea49a287dd01aa17042ea869683ef0e4c5bf83350f5207dc1e983df01aa0f9438a941f22ee45d4a3184170fc21f9425488190806265c4cc8bf1166645040a585950f3e0d9c42e80e5232622c422582e529061d8c5378563181a01948b045959332265c5f8924b082a0d145f483cb29c912a63d49175082e45dca0f8bf3166a065c92e885b11524e7c8a58bea87bf0cd43d481f707a62fdc34a8bf886cf45ec92e8ade866f3f4c74c82a11ff907de19a8b7f07260d9c1dd9131082a03543cf81f728aa2f8c5f58bf907fe106c22588b101ca4f2459a8337221e056c8148f470c020c8408481e683ef0cd41b383bb01aa1e7c1f29131082a0e4c40c84a9132e26645f0941117ee106c1ef81f718321f7c5998595032e13f23efc7a90872443c72090290bea1804386954b12961f520fbcbe9249207dc47643df97d203542e085d50fa21a5c60c843907bd1e7e573881915c90d9e1b383350ee717741de4367866a11e41b38be117c61a5640c80d488f34cdc23c93ee86cf0cd43d48b7f07260d9c20b86950d9e10cc06a86fd07ca0bbc389837310322fcc59a8c17041a02f443f951e86e72fc45998c15041a052c2ca82b3110221f489e8835114607541b987398bd6238234ac367066a1ea45bf80d5087a0f94177873910322fcc5fc820d0ee62004389870d077a10549cf869517d51dce06a88191b621f945fc8bf301aa10549cf877317d51ce65bf80d505de10f45f88c2317ee0834201873924ce1f9420a8be90ee70d1490447398f522004389870d01aa308c5fb840317e20ef420a8be90d2b37347e9832f0d2a3f7c0f695452a010d9e19a8b7f256203541b388190e722fda1b3c0d525624b3420a836717d51ce606a841b25622fc4611820d080610547f5472787ca035237fc57b0aea17ec475469985ae4cda34bcbe917ee2ccc4618c188ce30dec99b466b82fa00e42604629829e07a4ac790cc8c4b17340a494a68bcb46fc45284cc8b5322841b64595816202d405e8a6f182a1c4c9ea91990bfa51222b8c17f02e216fa2a9c55917bd14162a28c008933182c24c44fd9326112a19ac33501a913760cb90b4895b173402f82f10a7202e407c8841108a235c48192e6895310349cf8be4889f171c46143e587ca308c4108c2487cb205caa143df8f0a41ba1b3cbf317f2107c9cf9050867301849fc91a2866f10e459a4335848208fa199c44b22c649c2120c8191026308211fcc23103e309a0fbc8b9089507d609886fe8397072c29891f0839730342958c0a82bb181c30e412fa8f2488a048c6590e8e1bca047c03f091e01ac95a861e810f1afc3a5815c80db076c04894df01c5009e6258c69103231c2011cb93170a20645c6400184ba1b4c78b8261004e00042278da9133e3b747708ee7038a06cc0df8eb1082a008c1ef83db02463b7c08780a5069e37dc0c4816315e61b6c57d40238da6113c4cf825d082a0f1c78b800104c23b7477080271dce06fc75881b3038a36a435c812f07ca048c074810f01fe045c6fb8e6d11263ba401f81630046021c047824d1dde21cc036883700cd04be22786d3133e097420a81b31e1a0fea090c4ef0951030632e924c80db08b403682c11db1023e04382a909fe548c126406d84720c8c3a78eea80d30b049934001804e3c5c13082630da60974000899f040a3d22000c20100da193435c8da91dba3b9c01a806900023ba427780af038a005c0428089011639b4060832b06421c943a8828b1dde19bc0478ee5057a3b64021823f04621224ab5879b25f103067748df7095604ba047c931125221c412683c7079e260c76f400180d200d46d480011bee3b040478ed9009649ec03e8187093e02fe2df83832809023e19082c71cda0cac01a87390a4e36a4326868d0d721b4c047891d122602fc24480812a5e01f40c380af0026556c0e281b309b2048c36e87730eb6114c38586670fe63bc205fc0430ce6021c1458453017e085c433886b10e223d412693311dde0b1477287df079e3bc476f866703fe1dc438540bf8ce61a4c3dc8365077d023e736828b11e21c549988eee80031ce40348da90c9a1ae424880011cda07140d98123017e023c76c80c129d63bbc48988651176)) (q (ReplayFast.packedGroup 6 0x245640c895291db20644af489d816e2272470c8c302be23664ef881913d923463d483d2919f264440c89869197269440c89b49193260440c8974918f3c4c78082a1051a39fc07f8f2691871fa422b85770342300a45fc63f0c86191c31c863126e522967378e7105463a02450c20d05ce3f2244ec0b912dd13862ed936882bf057c2b5815f09c2207ca9a456b94122902270ca0102be28221b1c439221e056ca90415f82be13841b1889d141a18244b188b90a72462c484884701d2003400a8079130e017c86d89d1114a2694101941f140a15ac18585d901f2228405b8974914b02e4a4b489d82be280244bd4d5135517be4b680611439167e51888c51429163e23a853125c90dc645292eb06a252121b1c15f12a602940af8a0113ea181c45c859f13e214c427089630c3228343f1836312ea065c8c588fd01ca17bc8fc86fd082e39021b1c15f141a28044fa86071172167c4f885310f5213844b183c70c7e006c31c801522fa07ac4e8889722ee269412d822506c61b6c05180d486c727d423a845306c64d8c5268f0f05463bf21b1c7e308a617547e386130b1e26ec3bd812d080e0cbc1cc836306e21ff244bc15f13a20f1c00f8643069628344fa88b9140227c4298863f0c62281437885650daa416c19789ba8b3f057c31f86430c8e18e431888c50a05165e47e815c8b0318fc32186470c7218c49b289c683873e54a73835b2a8d06c60d881c289c31604270815f1172254c2cb816912e9165e500853908a6065c0a58427251e3dd44fe45818bba057c2bb845526d2274202ec607099214e430c8197016e01744ca8597119113860af88b9141a138405289f48a074d9450244e18992280429584530c7e190c32386390c623dd44fe936525da28140a78e0712ea13844f841f78f52518a0afc59f0a0607dc0af88b908a625a444b84c9148a4e9c4ac8817147a381c50b852909c23dd451744e18c1e15bc22d85c517ce234447284e10fe6160244bc15f03ee25a42cf85031172288c0528959016e17740cb841d0aee11549b4898d148a27541ce8307080613f22cfc1f702be05a44b4450392fa07de0fb88191302167c40c841d032e20842818897251e051497645039172149c29885390a0628649bd895a912f114c7ba8a348b3f20640af896c86e322744a441f79032057c4b68169829e4bb20afc3711032173432186470c6218fc31c815f26ca1ea4524850322ee230c4ed8149073e07dc81e92711202464c0b48131139907de4ed839f08a617544e68fc7117e0ffc197877b025a0d8c0fb929886e3190c32386310c7e18e445c815f26ca114c51e859f148a28bc3f184030baa3f1c30988a10ef6163c4e287a922ee26844ea812d07520cbc49789af0292225c44f88a711ae0dc41b683d507a2168c15085eb054614222cfca450c86191c318863f0c72057c9b28a3d0f5245dc46189d512222712281c8b90a62149c9438a1c82bf232c40c897d1196205c40c88b9147a057c2939287142e14d42948959014a288a0afc8cb102e206445c8a3d22f6217c42288dd10ba464c42d81970fc6058400d801502be288c05280df12b207c405b88c71cf6157c50b415f8f521864264860f270e2324517859f0baa140c0af80bd283e26ba465c98122f6039447e8197083a18fc32186470c7218c49b281611172006c00a8a45149217340ae8a25014a037c4af80b711950576295815c919729140748539132a1a540f88a25143a157c73d48c7828e02dcac048c58ac64a1a254c45308ae12a2461c439003600540ad917d01c2544a45fc45326dd22ee0f581c6917327e45148819145922969758ed1069e3ea2450c7ad02b64e6a44dc6430c8e18c431f863926c91c1e2fc85be8e0b53e430e46238e0a188c38348938dd64f0a447c669240122360ec82cf27f921fe0a4928290ef4f5c3ea487381125004961486b90d62b440308b8690d7017c0318ae8909f1e14951484d9c1a08a47b5484382920cbc8b5483f8baa434a41ec14f2ad920ee1d4813123ad20e621c93e2905f1f1473e4829872a54ea413c1d901c51ec66fa93ea8e4f171422d852908ea232a38cc38d04160aca34ac0b72646537438c43e58f561a7c3ee43cb9f463e341138f6e847f051c46941f7913221520e5c695079618140e581f7133a266c06a83e5047e1ea48ae8c0f104e1dec3938a730c2e152c47e88ff1212039446b869b108e1ec422d8c1310520d9c367934515ce2fe43ee806122f616b459a916922ee305cac48be290531bf43898715182e49cc5f148278f5207dc8ae8c0f133626743eb94d726a24d14aa58ae70e261c545bf83b3182e2f8c17788268e4f072c34a80d5047e1ea40fb83e522ba303c4cd899d0e4e4d449a2954b0e261c545bf8beb182e2f8c17783a7104f14c481147278ef6072c1e580d507ca08fc39384170f5207dc98c8ae71052209c5fc48298ef61ea491f8b3512662faa413c3c701aa2fac9cf8415075224cc79e81eb16691c9e3d480d5133626740fb9175100e4ac45f18beb0fca3c345fc841b22820ffc98c905d07522b9a35ec65b07bd0f2e0e58c1d133626740fb86bd184e1ea42ea91390f1a0f2a35ec695103e035234bc60724f11a560e58c2286e7009435e42418e121b420e5c2410d2a072a0afc015003e057c9cd43358f0a04c492483991135072e3938b7f104e) (ReplayFast.packedGroup 6 0x89c6db81f91cc2377413281432962271c6ed8d9f0e7619cc14b88be828736dc01989d51ba2375422185750af6366c3e081431b4a058c1ac8af08f8316dc2d5818f036a0642395c5790af60d246e98dd713b615e42bd83491ba61cac6cd8db7006627546e894ad1bb608dc4ef472b9bae36dc73080332962276c3958dd513aa37446ed82351b6e4f5c3e0472b9bba375c6db85751292274486c8ddf1b4a37643fd872a93bf376c02c8db70b6616ac86c8dd90982123c5cb49db9b6e0d4c1aa8da527ee377a4eacdb704f238d46db49d1805a15d42bd817d0285272614c946c8f2f15e42ba865b0f9e1e5a3edc5f9284501ae01f80eb00d51f066ed83930b6a16ac6ef87db0f822e724e3c0290aee15ec044945c938316ac30149bf859e209a1e4c0ed09be0f224dec675109251c438149b58cc24f4a493c3b3173904262a5854f1a9902560ec82c3012a042449391af087a1b3c2da87e924c214340d081bb0c050fbe2ba93ce812b04240ec82c3124e46bca0c842f03b20424930892705860ca40f881530bf214448d789a7012a0fbc3f387e518364e4c4da951b0d1602243c349b583e2054c4cc862b1c524e424d3c015003603724cdc6cf087917162e291a893072ddc40c8b7c93030df41bf8706924f042416183290586076408492611306154c26a80dd0026025449387af0f660edc4c049959ac620646ae498383b204241618095124e0edc93088050bfa1f9428e94df0902006419489818eb6224c1904927a4c20b0c08487130651238e47185470a862aaa471caa70a9e352a2a9c5b91006147228bc7b30f5e224a271c5b30a2e180a07bc5411cbd02560ec8109058649844ca87590e9e26049d581f11336135428b93fd0aa6545c0ec82c3132a1d3c4cd85fd11c604249308759130202c42a984c7124e0b9404a8983134e182cacb93c724e223fc48488af108e138c07b845b150526c64098cae935f15143f580f6935735cc6ba88131a45266e93089950e9e1d64161810903b2266a4d3cca71952124c5a3499d8bea20124c0c4cf1335249e0ec8109058649844ca874f0aa626722b9c927130215cc76549a59a2e116c69a49a19a3a116c69d4553a75615d40f8939924d2176c2a9876d275d267608482c303b226543a78321275652b44ce899908263a4421786cf0f2a0efc92981c38386551ca73499d83b204241619261132a1d643a7843d283217f44cdc08929bd02564ca874f0eb21d5493082c302120764352869f01291b4666b8cbf10263352269cd271a4620446944095876e025406e94df0026134ca8d40958032024c04a87ed0da2546a4ccc011002e03724cbc81d102632ca4cac2c302120ca20e1d5490385264e655845b192d260e6438c9f102632724c0c9270ae60d6c768492190562482471d41908790fbe3da843c87db0fbc1f643c9879a123486888e3079125e64bc82f5061a31a24bcca7905ee2b0a4adc95b20861cdc823495b8e521cb482043f5834e0fd24a9d453016a4afa465c8cb135d253e4a78a05134a0be44a9494f929e26c417a895a929f0bdc186894e92ef16f4614488d966e30d2062c47501891e2e049888c8caf195c3c547278c161c9a120c7e70481141630385048d2b14d434a49718f6a4bba1e6c6550799146608c851892df02dc50d426f84de43c2338c2d70ce1024635f809092cb03ec9ff476d8eda541a276c2d109d90ede22b83b6929300b49eb493f84f2438204cc0992851095e04c82569267184470d4931a6ee04ba481d379025d035617a82eb01a921161658e290c6a4c5a0cfc6cb033d03162e280c4876f529409743b1876e0ec2420c7ab0cfe4c623f5c841108a039448185de867f1fac19f492f888243ca034c04b00d1246601a847109ea4b1c5fa42d985b24c6a477cfa504623da2476cc71185e31945768911198d238676e8ed90452089c70548d99ede3e341158fc09193232446c8fd7046a08cc71348d99192387c7e882371fc9232646488d9045208ac72448d9919238c411890249193089c117822d1c7123164629491044e08bc7c748c59ed23d9c11a8f708f7f18b43df48bf861e43a410848b991723c0c1498ef291730a641468f14913b467c2de9184901b1c84406489788761c8406d92508b3f4adc88b8f3083a302f421181d0825f167c09787b92a69167e09787b9141115ae2de923e82bf1e840a488ee825f167c097856b02be22e44f38897086210bc4d7897d13aa052c05e8a010fd21ea44618a230992527442f88dd275a28f491d85270a524a1c50b4897825e057c4f392b10ad5167e097815f13ce562c2b5412f8ad6246445f815f0ad6238444e8933118a284c0af88b90dfa23240978979157e25da097c8c5025e28442e48a1302be22e449887a90fd2225a097c8c5142622e437e88c50b3e114c3038f750c264db409688d913e204bc4b148d98c0e236447e890111ae464c91191fd12ca26f42cc83a923ad23668c5881912d9167e39288d911ae23f40ae92710b92167a46cc6fd118a488ca308715134d23264f189e10b2f172491188d70b2d22762b5815f117223b4497889d1266236437e88b90f5248f420b8a1b119124ce74888d8926323444f1489d816e22744688970917f22fc5028819149124be2b58919ab1624640af89ec9233057cac589189247176426049199032277a476c8ed12a5))) (q (q (ReplayFast.packedGroup 6 0x316e62d8cd7041a2f22781cf03104220646bb4f039ae2205c6ba4efd99e2362440b8d8c9de7331c634820d17a5147e28f812e9ddf1a7c3b14ed1902e32c26e6cdcd1a113afe35594429d7b38643794ebb8dda072a598c6191661375e1d38dd69d7314f4199470b85d224b21cec39d17460e9c63c405b8e16115c02d812e9d030c1c1994e7f8a8235d273ec30705ea2e3272fc0a7039517b635585ec9caf1aac2ec85ec9ca737849f78fd09c930e34343c5bf0d0e550249cc7d912721f7271ec819196938ee3c28d969c731c4c8de46ef8bd20f52373c6ef0dcd38de40c8ac49c6b23fc0ae480da15a0d1a0f2c7b508724d9a0acc43b03ca4adc097815883cb10ec40680db0b7a07920f0c5af0b620782718c7e729f5389e40b8d969c472fac4024e1f9d32461c7fe4e1b886642f2703c80b101216f4a904e05a47e10cc2de91b69c0710cc0d383fa9beb0eec09785dd0f521aac3e79141239a15e46fa91169803300477d4e01851e0a226fac011029a2fb26eecddd1e79377e877828898a30a246284ddd88923c726edc54b066525a640c89689bb302f429892d48b1f2bdc1ca8afe83a302f42c781d0934f115c4d34dd785f6112a0f0c8070c0207823d8c73d2059128625087b09bab4c044ea4db18c6e36c213fc27f039523d647a92669ba74634933439d873a0e545cd4dd1902e2b1a184c30d0612299a6e6c8171a19371ea798c788d7b44dc125936b086e1af43fd4db78bb21f526d8c63d0e4528566d88a1494db132405e8a6d0b4a48ea592c82110322c926d9c817164536c6410881916f5285650a8b789a1f208440c8d0e9b5f331c6d5c821102e339a6d3c5fd24cd369636c81ca953b2a7436c8d8e9b3f1ea46cdd307262135be9dc85689adb4e5c12c4c438cf21f72576caed1885095612a92669abb083477b4007800e096a6a6c43915da443a371c6e322512cde1748b369a7314940974d278dda1d72690d1910b7d2b96690881915c934866c8881f1a7533c6a6d8819102a34da66accd51a4115ae2b5919e84a31fa40d38433247e094485e4be580ee2f9266acd6d103235ba59cd42524c6237a1c1c09907d90e061c183810f61138e02985b30c06138c59c4989929a26242a5898a8e1f1c3ca3d4b018546418256dcadb124d2b5658083a9072a2b52580cba107322b5a56dc3b107520e9c56d40cb8e2607ac06549b7874e0e744db40cb8196157429091990bfe33c257cc3b11601249e1d88af9124e3242653cca71f5d061e0c3954491cf028403b85db11ce45249d94cb7822a3b8a327c64f0f7a286a654d00f053a3a52047c025011d308622b8c20994f3dfc12f8f8c993b3b8c76e825f1db5319622a84570a3a04ba628c1cb186b553461a825f04ca3e0a61acf9104c63dda617c08d04b130a63e786b08b8b182c2e24c2188aa3084097470b8e2e04bc3854c278c32505a612c2971f95308e1ae8ef09843157428f4c15982a3e1a60ec08d26a905660678158983300047764c1780023c4a016c02d26924a9c3eb4c159ef209847d34c138cf61ac2607c3511b7530360cb920d24b9302e22d853d24bd30263d4957a98073b64775822f1dc1300677582311bed2fe679e8dfd04723d32313c7b502b60e3c31382d903c900de5fb803717e624945fa4037806e2fde5fc8c011e5e2fdc1ad8edf27ee3cea600c351069a0d3c7a98ee327ee3af25fccf3d1e5a3b841a983551d764fdc7a24bf79e5a3cbc1ac8eb894cb29a453286d514d52fd67718ee106b23ac25f9cee31de20d6c7704037806e20b4867800927ad00de01b93f30c5e081a5f8c62b0c6a4b125f5c5fd100214925f4c8191741164e236859297cb176c9154be3868a53c43ba94d697c3053c0f4818a966f0c0c17d8b8e911b2cdc4468be1084a10ac5ab4be1996e2d425cec1b7213909462da8250972f17643d4921e87eb10cc1fa4093812603825c3c74b10092d4e2308b5318912dfe0fe84ed26ad184630891b496e317542df4b5398d2205c6364b478bb212f2230c461103220846384b43825e4b043914b358fca1f9c8b892c4966715cc9f981c295eb395c3f98e5295e707ec0fe82dc95db1f943f3916f258916a61cb832f084a08342d44ae98496274a4f1d3f713c52b9e36a8d3c95cb204469c4adf865e3312568c811199116362ea858c934f11540978903134e1c4c2924ac1902a33d22c6c58d0f1e1f5255fd50321752a162d88a192389163632e865b0b192a0e30085f50baa44e43ee8679129529ce12589d894df35ec3898d8e949b172c2e18d90948316e44054a31801201f2516c31f039528a640c8b48943b108c20d8b428d1f193435b868e9437010c33982972ad5286632d87dc91eb092c9b588f4942b205c5ba4a13ab0a4f8a508c683090d28262eb92ca93f3204c672477f8efe1e1466f49ed90322d4a4f1d0d90cd252f24f0c0372959277e211841b16b5276e15082a91fe52756144954d039527464108cc691eb17e40a983bb0bba44dc3cf83670cf603d245fce33046240ba43cc57b2ac51fee2ee91dc84a70b2c129421185320842255c4ab23f51f0614e831084e709cc0e5473b8af215dc92b472b86f60b5499a45fb8af215dc60442118cea0842221c87911ea1c021fbc02d040d050e6db82011bae17ec2fc85790af61cac1fb83f9068e0d941c283751b8e27546e88dd50886) (ReplayFast.packedGroup 6 0x18540c94067815a072a012c025014a019c7d780f10fd9019e7c4802509e2139c27781db00ce0a247da8fb11f5a0c5c744406789e2139c27784d9014e019c7da41db807e009427884e703b63ed41448fb31d121adc075829d06223dac33a886913910c46744829d1f6613bc7d6865509e213647d986b71b82072c4ea808d03fa064c16492f308820c54441888511e2235431186dd09f61fcc0978fb70cb62cd2144cfb5007e275404681011b823ecc12986b71ed61b6c0c9425384a64c5c44881a71cc9076e056802480cf097401f89d5011a37047d98fad0d6e1954370891d10de219444489c90f8224bc7b58e891f56224416583ed03b60a22012c9d5004a019c1888f890e5e3ed47d98fb11f5e1adc326866f09221cc4489886511e227247b588451d120a7427f870286233e244ea8fb51f620c4474483171f5a00d465b93d886233ecc7d8864d02024f6401a8fad091e1cc4489886513920c4218bc48f0ca10c464228f6a80cf00943ae89d51f12019c7da803f04ba0c443298fb31f623dac7d7864d09221cc44798889125e097404680a3062e2246165944a862f0c5c078906b03b23d2a033c02504ba3e243ae89d500ce3ed401f89c90532194c4328b8f11060b3c4978faa80cf097401280671f6a194e7d9803f0d6e3ec4744866f053a1f04049c6531105019e4ea808d0202019c7f98ded0596014404980dd0a1a3d44443c2191c3638c2033c0250eba27547b582cb1dc6370401f89d500ce3eac14d80268cef0b2c33b4317862e3c4c60846778cee2eda188c9c905322194441831101e23eba012cf89004a00fc3b0883797b62f4c40c8bb6904b3194046865d006a0304717816327b242fc2ba811d013208623f6c03f0ec229a2035c0f101d63a9a012c06b00491b6e33a828b10d22efa10cc1bb035a180a0b1c1fd0fda4f7a035cf891f661cfc7d98fb50d6e19d44e4829910d10096012806b0396086481890330e52058c5e34219807e01ac0e58025178e3ecc0b1c6db17b501ae01281631f1200fc0518a6901d63a2201fc73f0e6a420a012c9d5004a072c7c48fb31f6a3dac33f88451d120a740358cb7007d01ae33f934d04424d4c4488b8900221b6c10c403fa7b20014a0f8222804b058c7b5825d0e4a04844ea867f137e0a2c1648f891f663eb47da8e89007e3eac84f86b70caa00942208887104a20dc3f9806b1f6e122432d8c28a13f03ac18849bf93aa4d340468d5882c7275444a8f6a80cf0b3c08089bf0a1a06ec0d683ed051100fe7c48fad1f6a3e8474480eb004a1f0401f8887106e019c0b18ecb036a3b8a842c029021e3b0215dc2bb0d9641be13492809e8f012c55642d785ae2d0a328c0250ca201ac95a8730817f3b0403e84a3096a02fa556c02902224d0241dc83b0213151408447c181d61f02553c7cb093909ee332827b268d299633c9202907720ec2a18aac90772ad42a48aa68cef19dc53282f5061a2e3a33bc2ef2a09171e6628c49041a2ed22c7c58f073e3d1a109c5c71075011633b8045042541763898e909e2f504c5da8d3d05e631224d2c9a51a450c2e93a8e4886130c2478b8d3d06162ed2184cac306122a7a703c43b0e2a381a82dc02927c9388e2ec9172834b1c4c71140d7834a035c48f8b810be64e02828c25d06552ace29f8ab296bb2944584806315ad29de53b806514c12cee59d9333016a02f454d4b3b94b22d7405c8b3a95bf2b7c67a4da58ac6239a6cdc06515552c5652980631629025e04b825a983f1ea4a848d9a85130a249be90fb1cc930465638ab30daa2b0a36bc6d71b2a36946ba4ae795ce348a36bc6d7183e1b54608504780023d3a36bc6d70db635c2821d4651d791b6682186d70db234a2821cd450db634927c3c5d71f0e460a5d7cbaf14c6019454b4baf80c2017c5d74719865a1c6281ecf5105463c2a812c81327e1408e6ca8c63a4ee34325e7cbcf05de318a263c4c727a93f9605a80b7286d2cc617a8b309fbf204c5bc4d278636349a796cf2d158d010635d80410cea0a8c7ebc8690425384e12e8e131dc53f26174830114f13f0640e8fa79026365273ece7d14f20bd41778a669f4b0f1416c838e9eff09f40e54e9d9efe217a701c2e92a752d2e05c8e9c8efb181c936450b8bee142a37fc77d1695189e21c8626879300941e445f18be21bfa4bbc5b712ed016e22a805a950b1fa4701478b8b7a2a12081c1030f150f3601283cc824300d40904f958e1a1c24389812f0c91237e29488de9d6b041475a4f8f8afa561a335c17f0cd53e36632956899d3171c6744ec383de55ca14bc2971d85142e2f9850a8ba31ea484f415f8ba2057a036c5ff00d91df63dc877c956302dc5584f878ee228227c1c4ff055e26f27bfc8dd1e61212e4258f309eef05442df4f718f5e518a5b6c43b16692cfe62f8b3f01722db2598c0b509f916860728b310b4245420e8c5c903a11ede3db94729edf14442df4f67903235e228bc7130aba1b3c28b87609e631324798405b8c62190c02d4f5f88761c540648e069a73115422b8d38966b2cd48d345938b22164a7acc42123713d4e24f807c9e8f0ea463c4f45825e15746324f438baa1e3c35287d49e7717543ea4f37906623da798c52924092a7654e81ca9e5f540c8564f2d860e2f5a78bc30d28653c4e40c91e09d7f157c75f4f0f85de2b6209bc1372729)) (q (ReplayFast.packedGroup 6 0x1c4c097870d0e1246945bf8aec89670ba417384b28513009438a803f807e31320cfc713025e1c3438a819e846b0a2411a419f9f2a463457685790706067a286d44d0431139e2738e95051a3a4a273c2911849040e6f882911c5503be1f7879480d701ac72780ef1be100fe01f82ef020500fe11a82f10965009632984e7007e00942868615206240cc39492671c821f9420b8369062e0e4c4f180a50f5240d43ea87f30bb217546ca8d451596363c6ed8d608ca7009401f84e70a1a40c4819872924ce39042fa87e5082e194432983170726278c3d490350faa1fcc2ec85d51aee36546a28d611d72363a329c5fd03f2197c946918d21ca19f481586530a3a1494080856c8ca71594816883109be35c2328ca050a67292440c8a3c8a1b139c01f903120661ca410344f190b2462a103c207085a364c40c8d9889cf0094147875c83e707cc0e344b7820612ce5da8103177620445dc44a18cea3f5a1e4c033015a38b21b5cd37161e35144888c8e807f00fc1b583c8885b207c7e043c9814a02b4182436b807e00943ae83698cbe02b48734317a4ce1ea43f287dd0fae17549f44313a31a5062188c43727c50b2e345920e853b34e49a241f38a22306c889403f804a0a5c16581f3004a1d7401f803328620c4414e87a90bba25243ea431180f24f9499e80452a0a2e3a170c7d724ce1ea43f287fe859707cca588024859301f404085dd2ab50a765ec8211060e081a0f9c02503e60a5e01980a31c59081e40d8d3c83e7081c01281f3052e0a6c728822b1c410a6e11b82291fe108465658ac310222b22081c10317aa20645ee420784220094019803f040e4f5c14b875d05360c1c7898ac285372a846a28af5046e03ac7544297851e0092144c253159a207c5634253902638da11acaa51546204454f42339d563a947358eaf1d3e1fcc32b4207806608cc019872b040e18ac9f19466846752b4113c2271ca208cc82f4227846e08d47224211804a07ce01f828f0eba20da081c813103e2f5a049caa11a4a151469e404599520a4c1488eac804b3e24012803f008a097417e809303e608447b592f7044e3ec47d081031f6637044ea82530ec22b0c56588110fe652bc3e78fb684a7023401480f10c2a3b04a9284e7155a12dc02680470b7e0b843e583ed1ad90846022809303e62754052804b005202340fe807900fa176ca13812f0042430c5c0857b029a04aca02853327c507ce02c825d13aa040c144409383e601144ea8025109a048470682331f42024c12e8dc10c2a3b8c0d6821083e701147da89d5004a21340908e0d04663e84049867f04ba21147448fb303e63b8c08a8faf079220947d641f384ba4f6400293e3044501160e580ad039600fc01280451f6607cc7b592f7044e3ec47d092ff1f5a094c74482970ec20a6c7d74253805203ec023831683e701147da8dc1005200fc01289d5009607cc3ae8fb1046a3e8405f8faf053a3a2427f80ef0206094a14ec04b0052023407d82cb1a8601e4448912f267e096a14dc0ef09be028c55a429782222ab425b804d010205f40c0856727961492129c07d217e2ae205fc04b0052044405f41f393aa4cec33f932f05924f8a022cfb5004a2134090867f13aa225402287611b823ecc7d78e0d1d1208cc1e48fa11f5a25dc32e80c1154e1ab2090ce0d046e3ec2022c025109a00fc4ea804503e637047d98e0d1d121adc11b823301d60a747d88fa1024219fc4bb84b301263eb47d5865508820c4c441888511e2235431186df09f61fcc2508fb70f9644aa0f9c045004a213401f89d503fa1d740908fb31c1a3eb474486b704661954075829d1f42024c7d584410626220c44288f111aa188c36f84fb0fe604bc7db865b15d9024e164934e808b009442689d5011a040416588911a860144070822102b63704286863504b610b444390a6804b3e2401289d5007e01146328761012638340f98fb51b823ebc12994871d1203bc27f80a51571094e12e8029011a07f4023861501e2430c1678211a17a24320f9c0670125076e83c80ef1d55024e01289d5012609741448e0d020704347714093808a1d8401f802513aa072c7d98e0d014600a47da86b71f5e024c74480ef09fe3e0c55a8ab91ed6137c85f804b17323eb2049cfaf02063dac0f986750126076a081cfaf0596076c14d8fab02063b8a0f9c29905363fac0818efa83b7316453d854518d101167da81db09e2139c01f802513aa023414b825d1b823ecc7068029022203c4145804503e63d1c7d886510cde3e843e2868e83e7370404682e107da4f7c0c9c2191dc501164ea808d04ba3704078828b1f6613bc7d68655089a044435b8dc31b7e13c427384d9059e094c9798f6b032607cc33a87011f6224ac494868f10561bec46a87c30f761ef410880450dba0da41b587ef0ed50a5e03381db9f6a00940ed8115022237f20edc02513aa076c144d3d9005238320edc03f004a09740548fb31c1a1adc0ed8e89053a0c447d8864d05123e843288f6b10920a5c50d886710262354487465180960c5e03c831583023b8a188c29d1e8e12dc7b589bd09f6159a0edcfb30d6e097401f89d503b619dc7b586750532009c049c2cf1f56024c49741db804a076c706430f8cde19d47f842898cde1f1422490ed122e0c3a0edc047155a1d720c9c4b7260500960128f8881e3) (ReplayFast.packedGroup 6 0x45c39282330f720a9c29a828f0046499c72087a905fa0c3c2ec915d09464214383430f8ace01f40268bea85fb0a3c70b8fb10d6e0c3c3268701125624a40d588d510e21a4c17e84890ab21e6c253848f1c5643dc6f84535813a02a408b8535265a44dc93d45359a72499c7208e910a6a18042b385ff0bb2159421e45ff8bb207ec33e91ef0aca20cc10f821d098218ac3d586768acb1eb41bd87dc855b38ac72a82a91be10a9e04e806d0eb6045c1b48e41055a025423f82a68ab31fcc7db44b58aea2dc2253d0731c9a08c47f6447fa07a3bea153cc01004508ce04e80a9004a0814036875b022e12dc62695370fb60a9c14781fb0a6a159c11987b502ae156425a868684671f6c01282e5043e08749f7862b0c6e1ecc008805508fe176c25387910d9e0f0c1a5922515f208cc80282a920c1156628681fb0fb620e43da815706f61a1c2ed81f117f114d628681fb0fb614d4a0c87b502ae2fac2d686868a6b20cc10f87b3034914363ed93e3101616bc9f742a7804a313425b809d01520814036875b022e0a9c04a82ad18020da698185592a290ab699a88390f0d0a9e9f19335054e4c0c2ac9526854f385c1b482ad054e3f2a1b4d06d1fd608c472542fd921e3ec2102c20500490be629289230acd0816134808d040a090615b927727be2022102c06d0eb6045c17e406d80da0c7c0e58113208e01b408780a101360c7418f875918ca07f4837825726a643243168635268a068435886cf07de16bc2dc93088247116c6af40d7a68a08d2036cfb306d20be43ac8c6500da0c6ca868faf24ce1f6c4028809046a16bc2dc87af0586148c0cf9495048217cc2ff923702464efa036c32106d20be43ac8c6505ca02a49339419100a202425b8c4d269a16bc2de85b9051e01b404a82051df60834286951512ca4f9406b89d329fe275a286c0a9271e45641e18af916024012102d34d189a12dc0608efb041a0814368436985f20bf415b880885fb09a419042f98eb217f417c86ab17be1a9c35082fd06d207eca86831b189a1e04147c28f1fe63f2c1548e9286d331948c642fd8c0217f42fa86cd04d21eea17cc75901820bf40fe950d063608144d48a2112aa283c2a582f885fb1d64632954b0bfa08d417e8faf033e147429085b90586202a17ec2350fd21f9c47d85fd18ca0b941908c4d0152027417c819f0a3a1484a6f85ad0b72120c57093031072202c04a88cd07862be4802906105463f8217cd07b20160aa41518ea715c23fba147c28f13b60a8c756428fa01e0abc74a42059f5e137c7d6419f9aa60bf42a585351ac9024e0d690c509650096147819f004a3e243d48205206240bc39b803310ee17642ea90d920560f2415280930146072c54e86d908b61ffa152cf031a490a5e7818d251a5220546914093812615b43d84093a1ca15b4815809320590a3e102819f004a3e240198653052e0f2497d4205833e0a3c7c44027906e009c1068cc68127024c26f8f02804b067c01282052062081c39b902f0e623e22102c0250e2a067c012820505f20da48178765189a12dc3478ffd022204047198e99066e08e4152901f0ce240a21b4c2f9040a028c87042f9840a0be48178713189a12dc11a868f1ffa0da474c8337054a02e481483830ce21f1480f436985b254547e982311c650be61028de305f219e43a6865f06d21c243898931231a1432102cde313aa081436592fd015a1c4c3f4850d89663c72220c0ed1d310e0e6c38d31103235fa17ecd4b1a9e20446a84007a7ae001c6ef42f983f207f44ea420593aa1b2c6ea40998f1a44e204bc0990706025a0edcf6b04563ec20cfc025033e08140ed42d3942a2d8a108c6370d0255e2102c205015a02ac04f82d311a21c6c12c8210840b029410242d3815a02ac97e82119c5a2752102c0ad03962f6417f82fd0421076e220819f004a076c16987210fde1ea405190ef039608148708fc70a1a1f5441b85d905f615946978d371a4a41c468c42d39e2e1184169883705ce195a169c821102a0bcc5dd41db804a067c0ed89d505f21c842b490ef0ed620dc3f683071a8a024c83c87f320f9076e012819f03fa1b2c17c82d105a61c8438f8b430ad21dac41b87ed060e076c6a280930fe6522c83e42f986121184407882105e60be4531480f906e0bc43f647ff9ac220646ad47ef93aa1b2c04680a325fa234412c47ed95863c4c5504441833e009422087310a1a081a220c9d50fda028c0e592fd05a24bcc220881b176a0bfc10347ed8612081c3e1c82110351f0640d8d3f0f7b203c6a047bb811a07f412c950f23391dae39f874520f11cc632f89348a1b1cfc3a1907e833f0094286819e8dc307c48234653a7ae2e5a276cd41198a32344888d3487db206464f428994aa2064529419f804a0a241f68765051e1a9438487130e2a275498081fd011a4bf40cf958b0fd2028c0dd80e30ca61f3c6ee8b3b1cf10fb61f684ed21de2e5a276c3ed0e2a1a3c3a686e125f50fb6389812f0f521c2438a89d5260207f404692fd01324ac489881a1015213b4398915d07da0ef40dd81c1272a5142398c71525fa028c3a692fa8dc3028c08a86dba08e072a356d1ef21991a3e13692fc8cfb47bc0f3467788fe38ba1f6cdc107d9143605681cb0e2a4bf41e48c34896706ec2864289804a1c541448c4d0966195e05181ca8ca7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9632286411366268c40c89ac853f015488e42599b5e1144662424f8fce1f949b2424da652205c4108bd683271a140c940d7849e0ca2012c79923b1007606b80ad014a0074195802481af093400e802501b2007412080d7004a093e16082bd1c81035e00e802501ae0362120c2070f8609047138d3e848320743de422f9fde402c151907a845b08b440b8821148508b64ff88151415067e2a688e281b30c8c051832881af035c012811701b105e60bb87c9242503b61df818281b300742b6856908f6009406c87211c82499c1618bea81b3007410387211f6a1ca47d940d7804a007414580d701da0a941038837061e3ebc08780290fda14bc2a2943701b103b607690790e6e41da076c73d0e8241fa06cc01d0f521f6c0bc88370bfe0c3a06bc025003a03b406c80d70146093c11682c50e4204bc0cf86a907be07fc107822f271241e4805906b20a61b541e789ea845f3c0c4f9419f803a1c841038235033e3eba116c01d18ca05e410386a90d46374c107ca4714722064501417982f241ec3949078833f151c0cf41798e661cf484140d7804a007406b80ed857609a404682b7101242f49ef40d9803a036412e80a3041e05e400e80250e5e03b4103420f81b2028c12e801d004a1acc07681798e422aa47d740ed8516499c72085fd058614845548fef20f641e48058ea70e5219d435d844321ed036600e802501af072c1958113133d01b689c833f0779007600e806d015a0094052864a803b01b405280ad004a035c2af84a90eb61a9c19080d9003a07ec15e8b3481b307f415b8b34803b01b40568025014a035c2af875b064224fc35586a70952509c0e5809f0156185425b941f01b20a7c75a84b11c0e13e437085fd09a2267c4028181003a46949298fa10eda26dc0e189b881b312dc764820f05863e847718b35078606d4009938101bd035e03680d70eb613bc05680a501561364392802506420a2c06c93bd1c5a3ec47d68e0d06e622f44788fb51f661adc337870081b3036403680ad014a035c05580ed00fa38b40bc85dd0fb61ea4aad4183845e3ec20bcc4b71f620c5411740ed80da02b401280a50642035c3ad84ef039602ac71680ec823f265440f88131abd03b6012830f096e390415b82c3023d036603680ad004a029419080d70eb6155409781cb013e02ac06c81fb057a0ad415f86e1033619f206cc06d014a020405680d701560364716830e81b301b40568025014a0c840e584b71c82482c15b86e081af01b40128759095224fc05280d9053e05e40fd8ae11f5e3a2407680d682f301b4012875902f202b4052832101b20a7c254893f0156060c1f8865d24d2090410793450f9e3dac7d78e891f4203b4116894c841f08d47d780ed1d11060e03680ad004a0294190829f0eb224fc30a84f90bfa060c1618808830705847d78fad1d12083c7d94179830601b430a80250eb202b4052809f064205e427c865d04830b0c72092171015060e03680ad004a029419081cb013e381c12086e082f3072c2fe84d124ee09648e386e081b301b40568025014a0c843ac84a9015601f404093030026012c06c8151009a05e41f8865d194215d42c39345182505e603680ad004a0294190828b0eb212a449f81cb013e185426c84f90bee13440c184b724ee09647448fb302f23eb20c1c6a50bba34820bccf651ed63ebc7da8655089a1c9435b867509fe1c0c495892921a21bec46a87670dba1fcc1a5899f030606040bc867b2a52192422e86a50cb6152c1c19063076a34b21a5cab710322a6a14fc025127e383208fcfad051e047a10bc86b14ee293a08fcfb11ed63ecc08f8e0c833f26ac29c8d1f103e35a2047cbbd09161234728406d849a0094047806c83274cdc110800f226242da047c2bb0e9e1d4439287150e261c340c9806905b24cdc11083630f6a015c0cf8023096e1ee489b82170986481c29a81f11cf237f47a68f491656023a0cfc1930e2a1c34110805700224cdc3da82d900d21c4c15d874f0ea20cc433888070bea17e43008faf0a6a1ed41b1819f226e085c0f888ea833f08d40cf84e103e237f40768e7883271c4c38a874f053e043ca8a8321013a338c087802905760d2c3d481930bf217fe77185ff03024c622ffc0790102388c0f8455982fa4c620c9cdc103250d2e1a58c4c8a6b0c7c08986da853f1d3c187871500460aec29a85591ef63dac14f8faa8ab302547714535861e0d2c01144a79f2e0d3c76544898f5a17e403c80810bb242a21a5cf7b1ed60a84744422f845e3daa198cfb11c1a08e47d042a787622b6c1d68b1084ab420480682a91d5108be1178fa080db01b4126d0dd004908ce7488e3124cd085e2ba85d50b161f72102ce9104a9021672084b680db0094036875b0e4a045c102823305160c6ca87950d26be0c4493b84a71d12088c7b28f6b054e010c0148c99015e005c0428fb31f5a3ec4326844d0ce63ed47bd86b70e0224ac494882b0df621c410b8767049a0cc41a58f9684470c4415e8bf104450a9e7b58489096e1ee41538fb2894f0afc16382c31c8212dc187cfb1061e3daa244cfb1061f08c470642fd92a62d020c6c1c7031a2672119c02500da1d6c08b823306410a9e1478e891ed60a9c02186210c9a128484042a7851e3a247b58043126e42047288041201908ce7d980a9004a0974102806d0eb6) (ReplayFast.packedGroup 6 0x8a15bc22d011e0ad4610803103f6007433f865906264d32116c08f056a007473082b7045a1d8c0888121096d08b604782b5184200c40fd801d0cfe19643a9941f0fb6463499d8805023a08b48d242b7811e0ad4610801d1cc200c40fd9345196e1d8a047c2b5003a1d1c0188685056e4cbc3a4822100ae246425f8e6102424a543898023143e0294051808f194e072a15bc715056b076c00e41838306348a154c6350df10a7e7da8e8905523dea137c04b0bba517a121c24320ea3a941549008845b1b0c10c4183830614f42958d1282373aa4148900c81fb1a140fd872105ad029e2d685b9260d00c600e8031014e1c5438980fd04de046c37586e910e5046e01880a70e261c54137801d0e921d1c07e87810e9608b408d929512622bb4413829f004509be018801d014e1d1c3a5822d02361c5494a80fd0e261d2419b8a61171a2e2c29c8fae840f14bc2a28d2c81fb00c40538715003a1d1c3a580fd1cc24a5407d811b04dd03f610380fd003a398477142078062029c38a801d252a1d2c3a3820704df0cdc01140a7803a029c15a837304dd0ad6018801d01221afc0569108814f093400e80a704de398418a426f84de0932053c031014e00720edc0a503b5029e35f9109014e02420d5c7ed03563c4c6e842a581f6545214fcefb1e3a0a34785429b8f5236da147c129222d09be137801c84eb176401784ba84df046c332811b07ee081a119c081243a176402684ba82db17543c687d481db115422b851e806300c400e80ed02da09ba076c16d01da007401886c5049a046c13a917e82db0074018827502d9081611982cf1c8105b600e8031011a05b493b916681db007401882050cca03b2102c2b91a721b140fe91a525c61b3c48540ed803a00c413580ed019a0adc102824081db0a3c00e80310d8a09ac14d831d040a25c407684b685371d548bf428f803a00c4135832b06420ad4018801d05720b32117c9a7268908b6730801c840f0f3c7e983cf05363882018c01d1cc200c20f9c51d0aa6120490741db81461bda0c1cd170a5234b206fd1a50595035653a8a79103229fa066ce410481010e2798c1e808319847aa403f813e2e0493740318062093402180310082022400e838302361964014803f155a319407d930327ca12e410789c70042053433d8dd32259010619b82df16a500fe023933d066e2d4a018c043006200fc0208023066e03f423f4041803a008c04284b7066e076c9338e9103061f84117804109e6033437580d505ea117473e40d5882e037c0ec88b8819b072c06a82e914c500fe0188043003a0e0c08d86590ea6319401f80cd01f60cda01fc01d0086046c3a98c650cb200c406681db05de00fc17889512689076e7e98ffd054640ca066cc4d0d3e0a949a2403180860b7c06680311e8a04043b184b7268a263c4c28819131500c602180cd05ba105c16f801d096e49dc3ed843b24ce1ea42fa87e10c021b040c180310dda1bac02080df03b626345338bd713162f145d58b2d1ba64e9c34584811795076e3d4881914d626444c78bc9175a2cbc6e9805d0d1612045e640df8f522ed44c28bb1130e298c5d48b291ba6017434584811765010639287530d5641ec7f7900b2606010472740318112072c653875309e61be4057935f0cc200c406f81f30fad060e93387e50a4e1d8c63286ab13124502066c04305be00741c1811b0ea63ebc07d80cc8237076c7e992f7205d033602180cd07060b7c023801d0dda4c0c04482dd0a4e1d8c63286ab087608d406f923102360c1c7c4411b89a615144ff40cd80860b7c16e83830112011c9818029015e509c21d80de8087007402180cd02330a0407f8320819b010c16180cd023210b472082070f86389a08cc0cd00860b0c72087c1040d033602182c3010a0c6c00e8755058e0c3a021c28f00862d4c011801d0eae3ed47d780cd09fe3a22066c01d0eaa1d5c7d780cd18ba14846d38c4c819b03340c1830f10323b8c08c8181010246f463040cd9892311493e91bd1881010e021824d1d120a7c18a829f063208b40218d39003a033400e86590632046c40b881d1042083c379844d1b2d046e7da82e309fe046a171cd7d1032361214fc01d00860dca116c2e3053e0c3c1168183061e3b8c0c081f1086a0ef214fc043003a0a7c074837385020caa14fcfb5003a010c1b98319019a0a7c08dc11b1f5d113631a8dd2853f1ccc14f40cd8cb20334a0686f486e72a840d5ca9f102a2a92021ce89063a00743ab8755059a0dcc2508fb50e4a0a3c0d58fef2016010c22641ab8e4a13fc0d58bcb24fe46f45e28541178106ae27f881f0a96188c49581ab1056187c4248ff08943299c22ec81914d50dce392828f176a298c1b98fef2016010c83d844d8d7612821b9c5450a722ec493e8bb2859b00743aa8183061e0c7477181811c0e07c214fc4ff1a5d08e614f934c808b011470f4227844e40bc80f82391c6504860908f8883270b340c94103820638ca035c06b06e638ca14fc67f2656015c14f444387e21fea220c71518990dce220902c8487123c121837280930124850433789ce0cda1f8c7c70f9a398c16443cf917e08ac1148e50876b2a940318d1c870721347c4434b8f52499c16288068237046c771433f95a2332a18ac30f045b0464771420f845a083a126c24d106d0ad619082b70109)) (q (ReplayFast.packedGroup 6 0xcbc1cc889f114e235c421836d07a2168c15185090bd61bba2b9c1e923fd078e35a81e2895f127c25785be8437155410d4389871231c438982fc871315cc52f8b7b01720e222b9c0b50acb254c3898aca8a9b33d4a048b608a6b04f49c0452f8e6a1cfc84c4337aade080a0c1c337030514a6496825f182d04fe2eb813f285d045e2e7811686b32c6c05e8aea8213042441d8aab15662b0a1a6cd6706b20d34763451f8f56310a28bc0b526b9117e2eb90d925ba4f5c22f419f86aa4062084c109033d14360408e46833f067c6ad85411ae113fe054941c89f329e42ca8ab68887110c8ac44ef89262d52255d34b0956074a273d2ab195e38ec6c544e183860d0c2b94007800e4df2192c5d9064913463d585d9299112e686b93e4895730f454980b516b1128645491bb0e320f5223fd32d180511c6303860519a9117635592a4889b166c34b4443827a119487e90c288830d0c8a69116886b1fdc73342379dba37dc11b8eea85570aac77a436fa04e0dbc82243f7924a433c1e7818e869f3b7c1a78ee0879f004451843898e262dba1c1cca528ea325a1b9c6fd2ac90c7eab3869d0b890c4e18f831286d302e43824337a91a524a198c5391a5d0cae45c8f28864b1eac91a43198b5e1ebc96543178aea184218ac81116250bfe23d82ff24590c4e3559438862334cc4088d3085ff17648f142f985ce5382110c5450441010e44e80432ae10b0e05282c2856f4fb42554035874a00d20cfc0e9033d08ae11582b685db0c446ac416d8f4e05b204cc7a70131016e323805a81db044407d80ed0142026c0f586ac85c714bc59c42d78d3e37d216ac6cb16fd0b360cb85a085970c7c28b42c7886e284a161d37b11cd0b063d591da857f26d442840f5877603d215ec4d91f1d0ae62058dd6856f1d0c32740cf81b604bc06742b58b7a555440342ad8a72347a154c5610ec21d8c34f86e2853f105c4ef9175187d0a7679b8c1a84f73b5481d857f209109d617682ff170909ae0ff81fd150a277212accf11a69093e2138c0c8437133c10d40d581aa07340974243a31a093c4f4422d8c2a46d48cb4227887244fa111c2fb05d22e4a110c6070e09087630787fc84371c4c0c685530d9d064e1068fd4831b1c4c5209168829b44c41de4125a4821d72080c1010999048620e9582823710c496841199dae203208bc3a1280d041e20981ca82071ff44a39248820344ec1c540fd8292451a06bc19719d1035621b8b34819b0e7c0a484190fbd02160df911880d3324ca668b1280af21d476f405194b228cc5288a81287a2a92022c5752085010e98a92ba806b1e8490d40318a76528a00ec031008600d400e82bf0231010e018803500a20b640218057265601143b1810706d10116022824080af010c018803505b201440fd82d501f6271c82d93030bb60334a0f91750b7a5012022c0fb20b607ec4e38029008a054c2219136808b03ec82d81fb138e519c1378840808700c401a82d900a207ec0218e29266a4cac3158639008a04841268d4d0ec604049fa4045806200d416c805100864cac99a850d06f6089c18b84b6808700c401a82d9062200c401a82d503f6519c3158639166901063da946a806b00c400e8041006a015c025804300d209ec997932d26561a2419483210eae09ac08b9137010209d403c404380ae00d40208031265e4cb434286890086313402287db1ab254ac270952e808700c402b803500964cac9968041008501ae04e90c3036a486202bc0350082007406a808500ae00d400e80d701fa01ac94a8e610ea60114090953281fb0104042823481af0904042c0350082007404280d585020c8205fc62b0551021602b8d39006a00c40fd801d043a4d1412a9295008a008a02bc0350082007402b80850e960a041924085a5ea02143a4806b0469021612a8bd880af00c400e804100ae1d2c06b4057806200d4342822100ae4cdc020801d043a1d1c3a4913700d6130c06a80bf03260d8c0818085092207c47a540bf95562a5c40c8aae810b046c8174035806200d41608d39057a01040fd801d0502021411192e30dd24d7a042c031045a00d607e828b008200c400e80351cc212dc0908dc1009600a490e93bd0bb609042208e07283e1d8ca0280bf071204940b98601031900d607e8041006200d4042804b0fb60c443d4921d04de4c62042c04b2686010e89b921c806b03f4020803103f60074021821d0ec639842798121010a507ca6587a9048620cc2fe86c117d618ac17c86f90ace11c401a809d181243d410d814d07790956730812080871c5400e80fd1cc20484020801d00864442121cd392996374c2fe8663014e0be210ec041003a06ac021c04300d503f60208031003a03f43aa87470ea6087411a806b06224cea10ec01d01fa00c40fd8747053903f600e80310cfe44b432c81fb01fa34e46e940fd8cb21afc07e408f89e615b2020c01d1cc2023c15a929505721d2c0208117853e3132020c08f057200743a587250062045c08782b5056e4a541408e610f72143474892670c021b0410e856506f616b402089190df21364198802304aa090c156421d843a10f402a954e8573007404782b505020c8a15bc67f0cb24cac3aa86af2236015c5a384f527c10ad6047831d006208b616082bd0199023e00e8e61056a023c1169295008a0adc3b181110242) (ReplayFast.packedGroup 6 0x18cc23682dd0916083c22b8455140e177412589b90c8a07e40ff95530e2617d43f48e410c5252f421e8f9f06363c3216dc2dd08aa281c12187a90916083c22b89850bba092c1ec8a0b0c1211bc2ba91330b221f3c1a689730296121c3898555290e086c0c682db0879121e4f781f903f618ec00989f7090e14c44a285bf12a205dc2b083368917083c22b82dd08aa281c2ee848b027a11be16e8455140e1ea4322800b0c661e643ea8b970eb21d543a7846f035a2012245c2dd08aa281c121820f141626e43228633027a27ec3cc8b970931115e10782dd08aa281c22b86ab13de1f3c2ee8243141618244dc848b025a04f44fd884f09321a6c47f8617014a254224cc785093227ba245c2dd13de282c22a8a071372090c00586330b2627ec3c2848b014a126618f89f2891727bc4c281f9001607fc009895100fa018c6f98e4288af0b7422a8a07130a1774121864503f207ec31988f702fa05dc0c087a90faa1e6425a8457127a4f34251895113ee14e446c445785ba1154503800b0c76004c03e84872aa618043f483b922b10d3616e8455140e17743228633069a1e643d487d488ab0b74121881114150ee60518414869b07a40a785750bae184c50492691eea29c40c595910f9212ba16ec24305ba02bc40f88190c8a190431d8633069a072c1748a4b082a23444d9434d85ba090c40c80a312ba0c1c4c742dd8486206416e834d041e49dc4f5434d85ba090c40f8819041e292c905834c85bb090c40c86450c8218ec31989b305ba0ee41a6c3c70486207c40c89cb149625fc1ff834d032e3d6453943b985ba090c40c89cb10320ee44f5913113b10ee640f8819072a27ac1db87e907fa083c525897f2aa654ec51542dd848620641dc82dd13d50fee302839501f90b7612188191396114c16e824310320cbc4ec42dd88a60b74121881913b208344c742dd848620644e5824310320b7422989d8877307f40ff8a8485bb07fc0fd83951fba0d9477b81e90779090e0fe81ff13fe270c12182dd14860ee44bd8a8508a627944e9832f1026106451f820f241626b41fd845506da227c8fa4455935a08344c543fb83fa07ec0ff82f512ae07ac94d43b9948611544f287e903fa07fc0d083fb102628fc21889ad0772104c0e582e9085e274c16e8243041e554ca9d8a2688ab290c4098a3f041e454c4e98ae9283e259c4d6834705de262a229c7b503f607fc21c815b07210ede3f483b8869b25ac4f5834787520ffc09042dd881a290a121c3950486274a155c34d094d090e1d583a9147e092c4b34225902a077204ec09d039507760ee8cac840b18ac96d41dda97e323a0d6c5f52579006e006806f00e6430c00d405b9926016c0478cb2825f0ff41998cb0811f2084658405b9396452465889cb003e0b0c0f78cb1003e029464b8c9f132614f47ab401f9df232ac29385630ac215749388c97193e329447f845b115e237a00dd39523a100360069536802b14f4932400d801a18fc32186470c7218c4281800d113614ca006c903025e11540d69169003e090c00d8a01035a0aac50b85cf00c2023c006801500f604bc22986430c8e11543188a230f52554c7ca87e91a7239044f380b1222637fc22d8a2f138a12d41d481dd09ba25f200fc9590037006c304808f002a06b415582430c86191c31c863112623e542938d391c8202c41028417222624548c588fd1212039442394a1103225d44f8805b2ac24e3446582251171006e4af81ad05ba090c2e682ab011e0034321801f0c8e006c3188015141a17bc51286211f2a457c69c8e4111fa2424058841701ca211ca50944f270a016c46542dd825e11548b442ab825e114c72b4243811e25b4047896912c508262458e5c835b226c328416988020072067c529208d02be223801c811f02bc04781691186033a0b4c12f0aaa1c5c63240cf815e02b40068015003e307406781cb0c7e18c4379800d082a08244cf40f19f0a3e4c1ab8ec4819f02bc04784531eea4dac09781b9035a06d4056800d0c62082406785550b02190c00f83470c621e647cf40cf8c621854097857718ca12a438b8ebc815f02bc4dd89c510322732057c4531eea190c31887990c8604bc9b5801f068e023c06780f118ca149c00d800d015e114c7ba85dd08ae18fc2bb86470c7218c40b483fd0506104c0d981bf038a449c13e83710c064bb43d4839312ee0b7420b87d50d1a0aac2f6936504860b4c12c915314910aae24c83b70555126650089fd13e227d45068785063d0ede1db8a4512be3a0451a43b7903225645118a17145e018c3c284988557233c4c6416982d20aac0b892ec8557190c9b5801f068e006c00680152752070a0b4c64326d6007c1a3801b001a00549d48f9e819f003400f8647019e20f2078c12f0e42023a06ece7305563c7a047c08f0c4604bc22a9169015a0c9a047c62302d20edc097801500360374860845522d2023c22b852508aa04bc8b4800d0aee006c31c8631015a03c40e58209186a06cc786822c8c47190c9b5801f068e0054229800d003618c40578f7525da05a44d3894f275203642c087990bba47640b88f9f082655544468f8a8c4329142a28a248c3f00047098f4e818707ac06145db83de176c03b93b48c231fa40d0911507f210c471245ff8c26252c86945bd833622ea2d0c1492509030e05080c28aff))) (q (q (ReplayFast.packedGroup 6 0x1ae03581ca8d1f09749af468984ba1b5a0b1c25d02c51a1e69381ca85970b2c0e546398c72072a342ce0103951a066ef81ca805b0974016430584ba0c122f7c5ef0395024612e8090810f0974043467f84ba3c3233ec25d29ed13a627481ca8cef0974a08425784ba095a252c25d17dd128612e8ff68827097497e43618ebe072a193c25d25510c8e12e91068643097447c4285850a072a13bc27703950a1e14381ca85070a0c0e5426d84da072a138c271039509e613c81ca85030a040e540a98152072a133c267039509a613481ca8637097419042c784ba0c9a123c6e50395091618d81ca8333097437b416584ba1be2055c6eb0395028e2ea82c721a5000e19181cb0006028c56140038646072c6ca8d3d03ba103400e84131a1209043d480e909422dd40018b210bba30cc89f814f03d225e421c8cc7065e11e41948ef31b923f3c2df94f1222e54043ea8009094a0b22001c4a116ea03a46ca8323039634f40ee840d003a104c68487e3146e28ec1d4816518d225e420d844b116222cc45a889f114e22648c980ab198e052419790a507a20f542cd87a50f46091c122819902d6000c3c18360815734f4055956082cb34f42508b751b2a077412087a9147210ec31d91c10bea16346c4816500be2f4a250c0e91b2a0c8c0e58d3d03ba103400e84131a121f8c12087a91472454c66384a116420d1c22789791b12035606a86130b1912860cb8d3d083a03a43d4815307761af447a8c6912f21bf47f2869110b6128442f432d8fd2217442f88a323760db419683f9244e499a337c1f11e7d194e201801c882b102c1c543239a7a0c8c7d38d928647077469e840b003a0c8c12e88d108290c8e12e866f0dae1bdc69e8d95081e194ca0a801d04824ac4786913124ce0c8c34c8ef31fb119d612e83228cdf0294337467383d615aa337cac303ba34f46ca840f0ca60974a0a8c692262331c080813f16e9040620f81008ca734f4684840104ba105400e4317883a21848a8413fab160902055c0ab22623422055cf1707fe00740de8c6908360ea451c834708962dd4459815b085a1a6c6c98d950f52492441c910f1b121b1c3f284b50b1a1a0c1d740258bba0eec0a9818f22321ea42ba861324d204fc012955b0f1e02cc1e587b707a60c5a01fc0ab007d19461ab901c835f050c6dc825f1b81030e0e081ae801b003406145db801a176a2ffc00d0bfd193e00688da83c700340f14443801a110a27fc00d09fd034e00680d28c97003497042a9801a0aa2324c00d1b4901ae006806a81bf003406f41f3801a07ca01fc00d007d191e00692e282c700340b14477801a11da321c00d0d5918fe0068dd28c7700345b642cb801a0b2a31cc00d0dcd18d6006937e8c6300346a6462d801a464216ac00d05a918a60068aec8c47003459a4621801a2a0a163c00d058d17be00688928bdb00343cf43df801a0f7a1b3c00d06cd173e00695848b2700348f74591801a492a2c0c00d226915de0068ec28ac300348e64533801a552a294c00d2335149600693448a0700349a844e9801a43e226ec00d2a3512be00694948953003494644a7801a4742251c00d2461127e0069258893300349d04157801a055a245c00d26c106a600681a8890f00346a4446f801a2fea236c00d2359115e0068b8088ab00344a54405801a45021ecc00d23490f4e006918c8797003486143b1801a431a1d7c00d0c9100860068020872f2fdc5f9929717e902fe05f8c06869f1dfc9e28cea869b0e5c1d78cc885bb2b541cb83a7075a2bf216dc41108162eea15fceb118463b8213ec34f1d6109ae330920084970ec456d8bb8848736f46078dc483f700348f7909c8347044c7704179a56e0f6c0d140e7801a4e7437986410d7e374a056d42b1c7500962ea937115a6127c25a40198c0627041f785b527a628643ca4013857e4482005c1ff03fa090c16e89b908aa281c5058609001625840098973041e1ea42298a8504d6482c4e7840713460e64197801d082a00640fe81fb03fe09f494e401992c2273c0a481eb12a2234ca5a89ee80270b7400589610486115450389b9002604b400c89dd037e0eda00cc20f1416454c4e7941f130a268c1d68429231d004e0a385cd141618240098d5513f61754869877b041e00644ee87e3080e454c00e89cf082a507c4c289a32792216c42e894323261ff40b591d50da601944a8831313dd00663d485d50c8200640d086cf0fd20edc38983ef0826135c05284e880270eb44c2400b841e004c16e8455140e177450589b90c8a002c3198025078e101c00e841523b21ea4056879922ba4e62012c20f004a0b7422a8a0720ba2772012c20f00260b7422a8a070bba191431980e714e204f401240e785ba27dc0098455140e17741ec89b9048625cc0738985072e46840fc87590d5627bc2988fa281cf0b7422a8a0707b2052c0098243141618244dc81fd03f207ec4c28397118a1aac4f78531128a0f2c4a88753182a195a009c48b041e115c16e8455140e26142ee83d9137218cc3d4824b0d562e5c1a693d301ce004c0bc929081cf07e40ff831b07a6072c4ee84150809004e4fb897303f200640fd80131346039c10680bd1d05092e16e82db13e6115450387a90bba002c4f7824b13ee4e6416e8a0b08aa281c4dc86450c6627ec3cc87852aa21c9a125c00b05b6) (ReplayFast.packedGroup 6 0xd609780cd006a2d24646869303ba2e6c08b810722621fa474888d105f631e4aa986fd281e30b40a58ca31b8e02f4159888110fa44f441a88a303aa1ce48df4117825e02ec57b869303ba03345cd87a90bba00d45a48c8d00160ff46408e1101b631e4a31814b0fca0d142028561022e091438a875d298a45245438307062d045e09780351692323406680bb15ee1a4c0ee80db18f2052c6408b9b07fa30b4177831681b71ea42ee800b0d7a23d40a983bb226e1fec34e870922921cec18540bb825e323417c80bb1c22058409780db0b1e31e46468035169203341fe87e911a2554c6168e03194502ee0978cb102c2036c2c78c79191a00d45a480cd00160ff40838c8122f61f8c090885b049e0b944a187a928c61f9420280bb192a128c5cb8ca30ef6045ca208c9a822f1f8c0978035169232341fe860f274e1ff454386d3287102ee0b0812f01b6163c01a8b49191a0ff40838c8122f621748c980cd0f52045c00594630fca101442f88dd02420b94392814723462a1c96b8e5f1946326c798922301764a4a08bc12f01b631e401a8b49028e0584066811702f352d464a40db825e00d45a48c8d07fa036c616913119022e6c1d982ef0241036e349941f03b903360979596806b04bc64683fd01a22bdc0bc8a8709d2033465180db185a0bd435d8c790b1e107c22588b1113e00d409780cd194632340688af702f22a1c35d858f18f205241fe84e901b630b417a841f089622d48c991a3192a32c427d86cd923e17f4aa946bb825e323465880cd194613ec356c71310711a9e1e38e10819b04bc658812f191a033427dc81703b903360978c8d019a562c6d640cd825e32340bc8a871962033417a8c2d241626c2066c12f190213ec6588c79191a034457b8179150e0ff40668c950d4e1aec65746a7825e565227dc12f2b2e056c27d84e902f21eb421c9131221e20e4a0f87e505b2540c9d144e9825e32340688af709d20ecc5cd44e9825e13a41b18c7889d304bc2748c8d01a2002c1b28cb10d4e544c4098629195e0ef43c546a7825e38146408c8d0832034457b836509d205e454383fd087630b417a80cd08963254458889f0d760d940978af7006b32bc6e380348d2704bc327ced11919152e0f5922f0c9d13a60978c8d05f33b440ee427f91a244c461584cd18e904be2748693025e0be4540827f1926041c40888150cfe324495881dd24ce554c20b86fd12de3222274c27f025e324c408958b19210be613f812f020e324c33f86a702f21a4c4088c912aa623448988e91191230ac63a86fd017a10ac2ca885f23760be45ca43838a72152c1c1427f825e09fc24dc6ad192111262e18c271c6909fe3d4849b039204bc005827f15e2324c708881503ba11246458f4324d218a43c68405226e10f414384e8889304bc649881503ba09fc57884490936065c1dc8a810d3a31d40a58427251e1514a208c868d6f1c4c29292d684ff112424d812f0d9a30ac35b8c7504fe4972366c49b08924f2413fc0e511fa04bc0058c931c22182440a918b03ba149c3668c890e2614947c6827f0ec51b3629c85310a562a046428c871d760c4a35bd41f296d126e708865709351a9e09794b6893704bc6498225025e1a4c0688a81093630ac3538c850d6e1aee3d494b48d6f04bc5ca812f0d26034457888390dfa1c4c2568c888d4f04bc24d8c2b0d26324c30480d115e22a0430b8909108e1a9c0ad8b9505e24e3405884392a251ac641c8363221e491c3898abe8d4f04bc64986090c2e24048c98af118ea18945ca449ba4161a4a224cc7f025f1acc353812f11a21ada097c819025d0d9e38a8366825f0f1c70886b105ca1a9c35d86b3025e1a4c005882108920774a65941f0e2a1f9c63e852524ba1d8c343875d10ba039429392d30156228c47e92710c3a462c8e48cab0b922bec1058c971eea126c06f46b18d620f1c708812f0d26206435386b300160ff441081dd283e091438a8c7d0a4a052c3ae831701560e4c17046b18d621a9e40c86cd186204bc3498afb0daa320c0a383fd0d4e0c5c1778b9e8dab1acc097869307fa041c174882122621fa40ee8c7d2aa60e7ca9d8ca48d9b1acc0978693103230c402d8a8905ea02d43668c8310421ea43f481dd0d9e554c37e928919491b3635985dd0d7604bc349800b07fa0f1c0cb84fd10420e4c0ee83e50f52468434e86a50d870f4ca3146bb825e1a4c21186bb0d83206461846bb825e1a4c20e86b18d621ade40c8c828d6b06e460c46b191a21aca097c6b50d661ac441081dd2416562c40c80d118fa30c46558afb1c22107c1cf812f0cae2a22097c81905ea04bc2a28067193d1ad635986b110420774905958b10320ff421c917d151220e48878c311956320c38982f508363cbc65290bb0a72491c1c983328d67207c71e46b1903e38f4068800b0f521754a608f430c6252ec3c684051f2a0ef417046ad9022324a353cb9f07662bea350c77b24d21bfa34ec7b502a6002c2ee83bb06ce507c8d087090ff6457439d83f71c911a4e5a28a2916991996332912489db13b4586417983d606fc005864f02f20ee22c7c58f191919f633e95708d232c3c59280028c230eb45db425d84ba30ba073c25d01cd13fe12e8610817f097405f401384ba004a0e5c4ff0395001e00381ca86270c4c0e5404384ba010a022c25d0089)) (q (ReplayFast.packedGroup 6 0x72401a83fd160e32ec6878d110b9a0ea43da941f053e30fc5d6814705de112c45888b501ca464ca4e816b1a0601943668cfc820300c41148253103e20648988259020233aa129c229006244c46738259020227e2114c253226208a2129c031103e206441082532262331c01880351606516c67587e924ee554c1098c3919b652e44294253a2623382114c031006a2bfc66e814729c6339a08dce190cc60592080c6130342041c89882b2808b002c3d494630fca10142ea83bd234100c6114811b07fa011440f8031020e108401a88191a222eb41298a95060e0e2c7ac8101116222dc2f18c3f29ba241430b8715048a340c22e8cfc8453046c0228031020e343a08dc0450062041c01a8395029610841b281c900160ff419781972302454c18b885b10ba217c07288211152464c45188dd11fa0f441ea90a506da0a342f085e90fc21e742cd85a30f4a1874a3188050a4e118437e872129b24a2428493751e264c4c3ff8229058648443484045806a0e540a5842107fa0ae41978197023601148a9831724ba2b1c17a830d10b631b400188a929961f841ea404582360ae401a804504e6000c16f915316450b7e08d87a90572065c01a832f072a052c21083fd22a645ec090885b10ba217c17b87350e8a22a445188dd18da0f5485285e90fc2168c28088050e42360208dc2b9006a454c08d4273806228b415c8197006a0cbc0228107072a10841b281c900160ff43d494630fc21f941ea8405115622b496b88a3227a0db48bd94ed04160d64058871528fa09cc16f42b98062041c01a8d0d008a2c141ca814b1aaa34144098d0b06ca07240af85d50f52041c00594631e860f4c1de83e4808b00c4083842106ca072401a800b07fa01146868813102e342c00187a90bba518c5d587e10fca0d1420285610ef6094c549830707163d6408088b30bc630f44a187fd0e2a09148814253820e0ee2022c03522a6011208dd0a31b2d011601880450cae3cb2063c7150b0100c615c80c7006200d41ca842100160ff48a482e91032094c08d82230665046e708811b0cfe47041ed80311042206417482b9018e002c293830305860be2181c67f03de14c429e8303014a35da181c5dd06ca002caa9856118c22f343c484790603083476c42f98062208440c82e90cfe046c01a839507fa1ffc62a95531c06355a174ce1111a2046a15cc3fd006a0e540188e11023610841b282f905722064410857d19d2084ca6985eb10a6464c3bd88d7116a0e2c174867f24ce234437e88ed2aa62e5c630937518a90be6708811b006200d41ca83fd0cfe2064410926711a21a443898aef1c062c7215cce11023600c401a839500160ff440c8253057219fc3d491c124ce23441ed84610c26380c2c694d908de1e343bc42b9823638441b281a10c260ace2ea800b0cfe499ca5d870d08a9094e0188e1119e2208440c811b006a0e541fe867f24ee499c6338e0314dd046e120811b031f49dc708411b87fa00c440f8035072a206408d8c4d05d254ec6c3411b848219fc06383fd0062207c21080350e2620142dc9199016251bc07288b105720e2c1748b90818f0ff4018881f006a108406384151eb222c445b85e301ca2414a37818f10420404a6e86171c22094c1598d83023631ba159d2770162317c71c8c5284a707240188035018e108420a88b101ca51bc33f88211c22499c46888190711093e4688b52831f19fc0188421006a031c20a88b101ca51bc0c78819046a1c9493394cb0ac9063e7898030818f00c418088191e260c0411a867f2996515a018c67f031e031c0188e11084200d41fe881700062344aa9824f01ca22c47e4838a849f51bc28b84f8831f093c0c780c71c2206841b2867f1d22554c0e280a50136338c4e094bb077a0062127c15f0061063e00d80c682bf205c001401b8cfe07bc2ee8e11001647041ed81bf038a0284294801b0315045e05280131f21031e0188e11006a204c1ca842107fa205c001927718d60ba408084152a76094c4588d7f01ca1c4ca3786cf0162479a022c035072a052c1fe8316806301142108e110cfe10c40638003060600c40cc8689103a40dc1a58d96806300c40528ac68063031c00183030cfe38440d08045084200d41fe84151eb222c445985e30bd6039401888af283651bc6c08d7501621c84a2240c79c220f1c6318045806a0e5421083650cfe01148e080c7100e184c0df8318818f139c3ca83bf20cd01160af8c6d05d20ff401a8101158e38440d083dd018e063c08b8d8d0c261754022870b00020c8c4634117831e031c63682e907fa00d40808ac7072a108408b8b230426472c20a411798da0d942ee8bd7014a076c3448116831f031c63682e907fa00d433f83952aa6063a063c15f18da0ba41fe803502022b1c70883950842031c0c7d53b1b01031e6cb842d006a002c389855d0d9e154c2dc85f309aa148c063818f1b1a31dc59194030ba1063e00584990631057e63682e907fa00d40808ac70cfe108430d81b703de20a420a8f591646360445888b50bce03948c994a1042602c46c6818f1b2e10b40af871308e646620c7c00b0baa434c3c7878d08de499a097c1ef077903362ee91a081770fcc0db818e806b04bc6468035073a04bc05d8af702a600d41c980cd037e06e48b64161801615da08bc20d0cea394c6f2858b1fb1) (ReplayFast.packedGroup 6 0xa8e825900305463f6a14ccfcd0532405a183c58b02fe0f12181c8c511ee05f41de42ff96c23f7c5bb42c38586295a17ccbeb0acd0bde0cd95130b7e138c1e986830c8d0ba62eb879480af015c75842df8afe22c2161c00114c50ae63088690856f14fc68b42b3806a07c415f42a990f2090a14fc7730fa90a763028b131a3a15241484103806a0ff43c2860d02050a468c591950b4109ce1f192ac84a71dc4a5e422f9d9a3f0c1ae8fa281ab002c38a83d901aa507c2a888048453002c1ec880505c22ffa10ec7b5072107467e18f9b06ae3b320afc691164a205458941259a8200d467a8b0d198a0cd469a412182422a7c2a38002824315142a18aa08203028c1988aa081ab0f645fe40cd8c32218a063cb2d00022ed2051c0a31a5a14ec54f40a38a9e14dc54d408580064f04692407f80022852031cfd90e7a3f52022cb6b000234b2018ca5b153e0006031881f008a02140008035014600c46398b27068e0bbc5ee4031814600041e38e11006201140428197083a072401a800b07fa031c03f8713045e03341b0875d05ca0d1c5778add14aa0e9c59840cdaaa61f943898e410f6a002c05585ef05c212041bd868a80ff031c05180310f6a01140428001006a002c03f8b9722ba0e4c06a80cd0aea3d0c3c686291f2a0df4192863e81ab028c02280850002065c20e803507fa0d1c27e8aef017a2c7203fc0a3008a02140318001032e00d403f834715de2c740e88b1680ff031c05180310f6a01140428001006a002c03f80cd1e86175489c81170c5101fe0518001008a021401a807f0c26033203fc0a300020114042803500fe1754066407f85ca031c0518001078e384401887b5008a02140318197006a002c066878d080a278c3ee80d50aea3d0c7ca875d070223dc75d807f1ec103565c98bcd03a22f0a066c0cd05de2bbc2278c66819b2b742278bd0818f028c0318821008a000401a869108c20d1c177824c814700c400083c70146036c05d85dd226e1fec32d93d30b764da2051c001078e3844031881f008a02140cb841d006a0ff46398657046a0354598403180c600c44e881c900020f1c022843d010a018c0cb841d0062002c7088c390452390431486fd0e2602ac66d81d112de33441898a8e808b031c00083c70c26384406685d50aea028c04280310392002c12c80450f521c54292824506ce3dd47a186870ec62e9c22f82b7053a08da063c0cd0146021400083c7006200d40058e1119c2113c58185dd04b21c54a658525048a049406340cd84a6028e1118101019a018c01a83a9000210748c7812d1042113c042800b283e028c6c741018d7a088a06ac3a707562f72066c063283e2c92042c81900c7040404287ad000200d400580cd0006018c1a3844f102e0bdc77e80d518d9018e066800300c636ca066c001078e040404287ad00c6065c20e803500160ff406683471646507c5758121163e3d0c56c83a709fa2cc4058835914a61c3c1e989408243018c01a8001068e0214a0f8aeb032e10741fe856f0c1a048422584fd166222c4058835914a6131c5f34121806a018c1d38ad8819b00040318035019a057c22781210109057e042941f179d03360428063019a0486a0f8f0f15d5033608080850f5a3d0c2ea800b0c52033489c811786ea1582066c08502020004a0f8e7d22f6217c46e885b128622a43d68f4305ca065c20e800b07fa1dec3c684051f2a4b5c15492670ec61d743f085630da60f5c06682ef05222f145e08f31179503361fe8c6d043a315a042c063020200041e38031039200d457f844f19ba011412c4063806202140058063039200041e380cd0202177421e80c704b10336018808500c604042ee8001078e002c6d792cd0ac1018e1398031010a04040668ba30f920e4c3bd8001032e10741fe8a8d16620c1c2258317186e13f445988b5028a16742d280b1016e1a6c8fb8cd904b249fc17f8cd3199a150403185c5092a246c66e40cd819a045c00140cd8202033432d87c7010a00041e381c900161a7c3614117810a00c46d540cd819a0402042c085020102ee1dd81530bba02ea080c101022e204c0188ce7283e10b2080c1171f82045c4098c6d006a000420e81171026057c1fe819707562cc45638a2d02020bbc5eb4101806a000408b88130756002c1fe8121164607bc0809149169d045e08b827382be195a08bcac5022e0c1c5ea411787fa000420e8197022e2b145988c6b0062339427e80b7039a35fa111d41f0481057e3538000822f00d41d38bd482031dec93484e68003057c8988000810f06e4043408583720212043c1bf0311006ea63838c8003040412985dd02be00c40e4800b020e000412c927725621fa4aa98c370cee0f6c66c80bd0ac21e2400d831b01c63a12000c81904a6057c3f4803100022a3c12c92672382554c37e841712de336a000c25302be1fa408381010bba00c400581ef04b2499c8e0927707b60f74111856100021e2408b80871dd9094e018825313f2339a129c031103208a640f8cea82bf00c41148cbb02be040412980db1a1d094e114815f103e3442114c81902bf34340af80311972040406d90251a15040601881c9006a002c1fe810104522c1465c8147075238446868813102e342c001941f281630f45d582ef089622c407284ab293a28b435b8d008453206440f81010062)))) (q (q (q (ReplayFast.packedGroup 6 0x53f41e485b30b5652c425d8111026607e44e380330af616d42db809d004201c402590ef10ee0f141258de91bc2379c6d0822b1b9504cea4f8133035d07663208164839b0c8c77041a5994e1d047c04179a85a339a099c1b902650346068861e82d7145c59e80b916d5059e17e895314bd01e6024807881e71da43c4882c80bb01747d540d1819e034412f8e611db503467308edc80bb3df41318fbc80b7198427a8252803f016c00f8035001605e464680d115e2173413f8b4503361ea4166890123260a2c642806100ba322438995530d5a202c29285f518ea05240b58167072604b488f81c703b2069202ec01f01a22bc402d828b190a0b34484884700ba073405c80f285170b3447e88d702f2007c13f8b4501a22bc4646805d039a016c3668c890a7202e414585a50292141c63a86fd10710a2e00f817904fe2d14ac58c7f191a324c01a801d08121fdc02e81cd00b61b3464480b90a721ea48ae83930d5617641668901232623fc45788fd11ae18240688af10b9a05ac02c8067190e132414584cb08b24ae213fc01f01a22bc40bc805d039a016c16688fd01ca4f2413f8c7e859b007c6468179192618240688af100b6185c8c58c850a721b3464440d182f201740e6805b003e03445a280b501b61ea45ca8c75099a10ac42f91bb2aca1bf4112c99b101505e600f8c8d003e126a02ec01f191a007c0bc8b45192600d400e805b003e002c30488110fe249dc38a941f192231fc63a85250812497421382450d0e039464388fd00ba185c64484a3190905e600f8c931022482c648405b803e05e402d8b451ebe007c02d8b4502f200d400581e3014a0344646801d19160e0c643405b803e323424d801f02f2002c02d81691911016e00f822500b6321a112c0a502f1016e00f8c8d19261ea401a801d0ff205e400584c90a56016c6458613229216345788629044a462c20b81cd11fa49dc072934b18fd016e01a801d0fea007c646817900b60c7c18e8715073a3212145c52b245105e600f8a8081f3115c0e340eb80b223fc45788fd11ae03ac171401f81f2007c6d640f9803e32c401a838d003e05e489880f882f3007c01a817901a22d243298c810fd20a2caa98ca28517007c63c8421173600d40d088d1039a16546e382ef065905e600f828b02f2029464d4179803e002c145816919461ea41668c791692108457b82e106b205e2170c01f001605a465180b10a96007c5a480f9017a23440e6428b803e0a2c0e688d101f300d407c428b859a0b843f49553077a007c14580e3169207c465180bd1ced0b861458a1d087a0ef433742cd803e00d4ac580f98ca6320200fc0f901a20b341de80f90872034400f881915122bec359920b1c821ab40e686fd194a12b45cf42cd903203e400f82cd05c21c5435842e181f220e4166c0f901a22bec00f8a89059a0e446418c7d073e10641da906505c21c543a890ab03990ed607c80d115f6007c544843b039a0bd417086fd0e26200c6528823192e4574ac942e181f2034457d85cd003e2a24166800b076a457c9388c9f1956207c65a89330a4a0b821dac01f151203e40688afb1202464c3128b9e872303e4ac586b281971ebc84d8318803f00d400580f903c6007c05283ec803f00d400e80af103203e40f580cb0ad6320c65284010a5628b400f8f2280b7016c01a801d0707182c0e6800b15e2324c4088c910f5205a464484c90a5608945a2958b18fe102432b4225828e02f449d923b0fd231fa02dc22500b607bc0e680350016007464988110fea324418f85dd01b605a46428c7508f232245ca8563041a42e2112c05b01a203e202dc22500b507360e68c2c835f06bc7308142839b1b046154025827a009207cc819169a03e465281cd2b250b361c18545193d0736389800b0d9a3a4464b8c830b9205a454480a70aaa327c3be915f186223f40e680e5230231f2053d5530bfa1c4c7c680a70a3905a6aa985fd0e261574a408f8d014f029c0f940f9859a327c0b48c3101f2029454440f98846207c65a80bd0a720bd455e86950fd603e46558c9700b23afa0b4d5930e2a002c01a88d10a4a320c0b48686859b181c29581d318620e4405b8a89103e016c65a8afb299623448c587e119060b3447e439d8ac645521c8c1d318620574231946f1906526c63e41d3899214ac21180bd02ba074c2ef85a529650e36222801c855f1a3c90e420b84160aba186c7e70619036e89880da815b15f405643198f520c62137c3bb04dd0e2e40f902487034c04628401380260a1a0f1c1eb03c50d9e229863086c3184c29a41ed83fe1dc41d740fb890e053c0f690cd01f6062a049c1bb01250b5e00582d680d702a403541f383e6191a1aec0bd06b33a74a504261967e2aec52e80bd14f9050e0a1826104be098c6f242619bc609846f542fd81d20bf44a9935a86af08c47414347975e2d721a0caf50fea10d207bcd1d1a5226845528bbb076a03da199cf231e4e137c79041c3966613841a081c28497092c4934105820a0ca2198d3e926e24eea192c7650a161d72021c43300850a9e67c8cf509262d5a125c2a704950c8e0e18371036e0c8c0e18371036e3bc2191c3511dbd0c5e32d8c1282bb039447e885f11ba05742cc91ec8627442c94b9574855f229415082af1e290c36862926685db42dc176430b82b60a3a14fc29f0fad) (ReplayFast.packedGroup 6 0x33c207ad2b128810116958825d1c22019c12e80f5256238448e087e50fc21ea408080451e760a6c3ea83d50b622e748bc9509021204941a483cf04060932092c03503a209dc184903f0ca23b4a080c0f52562017c89b913f259a096403f8cf51a822d840808ae7084e415a022c38f0fa20a5c12e80f52562083c8e087e50c0217e42fa87a91c820494333862307a611bc3cc8b530d06523c0a282b708ca0874006807f0a9a011467a912316c108763e8856900f2130a092c38f0fa2097409281bf26dd04961c787d104ba03d495891c10fca1f842fc87a91c820f541f9812524aa0ef41b1848905b200241a4821c87e70f540f583f2824b00d42b6810907960c2c0ad812504b2415414243cb879616fa1c7c25d01ea4ac4708820f23821f843d48e410c424c643ee806707aa06e40f040f5a562384410791c10fca1f842fa8e410f52122c254865b0b1a093403380f5238a535c1ea91790ada04240408203871e080a07ad1c125623844720820f0fca122c03385f50f5216341f684a90cf21f840dc83f301ea09641dc913f0ada042403f8fb919ea109c5b043f3877a55841eac07f07aa350469a8ae702050976958801d04ba193a1f6c4a914c9097604883e11a8102461ff8284811f0a141ff81dc80bf0244143801d00be4ac412e828507fe07740488287003a017c12e92b1050a0ffc201808e850b343c6e6405f81220a1402f43e587c2350467d94d9065e109405c8ea087c3101c560432d99ee076e6a2840703b9017e12e91c11c821b1c02f81db0de2367c14b950917061774090832c84bb02448e087e51c82002c12e4091a562470433f801d0722470472086c70cca024212ec70d0bdd01768e08e410d8e4ac412e801d2562017421f82af85de31fc2048c92834b324c40a8c8c833327742048a0a8123066402fd1c100ce19fc9588ae309e6390435f87a9224a024498380a50bba06ac0d78305055e09340d28e0900be1a42104c2091cb6421c247908a8413082472c849121110826246820887a336a40614265a002098c816425f84be40441e8904884bf4044132825f20290f461319002871f2c5402f8d9a86b31e3441f42bf851a39ba02dc03504fa0afc0e2805a84872cbc0008bba80b70d6402d8012836300d41f483e104ae0dc412181b0856f06fc9269370840f081c691410195be00d2051c1010146000a026c1530aea04f43098f750bae45249b493b1031601347a942a396ca20445b042938a860ada094c49f0315022e0df8035011609041b8810701aa0aa41f18129006a022c1208371020e17d41f283d11f0e0f5a094c035011609041b880d5283e31343da810705520fb43f390bb0022005c094932b04b60e3c40082931efe0a8a1f6c24107c7506438982738366071404e83e281ab041c0058345222e0a3c139862f0c6e18f43bb801109ba0354152865703724b0c0ef42a5868a1dd4a314189854a06221f2c7e521760d14008941f10724c9c0f2408b8cb6002c12093d317fe1e5442b93e70eda184c26e8805011606cc1f1c067287d0f6601a8283037e06e413e4299806a06fc02b41cd86e206dc0e6429385320a4c1468ffa87af1a840008c3a862b2c4418a8b0c87ab2c340008ace87a3195c159421d88720872154c2a9006908760ad821c879743aca8941dd803e07721cac983103e3f7a1adc00b07ba48f431485af05fa1e521acc3590d69013e0278bec8217042c8894351866e093218dc00b220219aa0d7c31b031e41420d1c18f03460c6a0cfc19f06b60d4480d419f833e407a09cc1f903fa3142028caa515162a7c09c81af07320f2c52c9153102201445488aa30c2606841ca43cb87962a44ac582348797066c5458139035e2a9454f8811066a2a8c5198613072b0ef42ea85750f5225440d5858d061a02641f283ae82732a9454583cb152204e40f4915314b104e654583cb15220cbc5528407072a2a8c2ee81ab14c600741e88a59186604e453a8479222e35721e8ce11050e2a9454884070fc61ea454589510392065ca3185a90fca29d42028f7f255d0f2e1ca8aa315160f2c0d591ff0fd22a2c46895531d22470453a8b3b01c6298c34c953887971fa454f81e914b2119c54c81ab11a2554c53a8a9b16760f260ae85948283184c0028141048905569348f750886542a09cd561002e2a2c917815500122a440cd8a9f12a22a9409c812b02b2540c552834510221f9455195531b3904e6008895108ae04e40d78a81066a28ca1cac7b9046909160e384c50795063e0c78245003a1c541ca43c7887e00721dac2a708120e9e5b38d47092635021d2c4ef19d50e7e2fe930f07a50e76200840f13d50e56a348391803e0e0e20582ee855f0abc27a823287033eec7b682311c1d0d361a683a707560e545d2434d869a2ee41cd8ba086b30f84708432d81020d1c101418f831e0912191c00b0c5a0eec14f431d9ee63f141188e148233079c08c830a85fb18bc96f40d79a7633ec06b8b6685df1044a4442ab8556359a171cdc105c336ec1a98da285ab256c3a1852e8517103414542cd859a34742038cec859b10341ff8cfc85170ffc583428987021b2c35f8c5084ff023416a425386960ca2115c167081a2cea0d7c28914a104cea2c8aa52abe3512025d0d9009501c666583a51625012e2d985ab009624fc13c8f090981012e01985b30b56)) (q (ReplayFast.packedGroup 6 0x23e3418454810f0d3463a8b950746324203cc1dd00eb0694410864e80af10442058d44808b102c2088d3a805f027424c82448057198436291248037063c20b923d1119004e009802b24ea054c1dd91370f5a015c2ee800b017645247ba84b1005e0fdc9de801a8057015c009807929e1004e1008012805317d43b789e28027004c01581b90052002c0df81b3015202740339395004243f42b681091dd100a60dc80131efe0a1c015805700521f3c00581bf036602a404e80670089004e0df8e110342015c03a8661136a004c30a84f709ea1dbca5e40759c221ad4039c3dd256101be8d982c880bf07bc050809b022204a2015c02b0772177400581bf03de06840c5939502a2129a015c00b077201bc03981a9037e4e54253402982c2177401580572342196c3d4915d27a6021c01482c88057021c02b85dd005605cc3d493190cb64f4c16083f100ea24e2015c057129200d413e802b02de015c3d493190cb64f4c1f840578ff6017c0838057007a008a02bc1bf011e00d402f8107014607bc02b40a3806a177400581af01e21584182408f80be01e61ed92b080bf1fec708805f068a2f8c3bb8879051e18bc31b863d0f4e0c8c2ee80d5100a16fc357847b04e5017e0dc82010531017617880f080471ea414f401581f610f2006d1c1256218043f2805f001a0054708800b080a008c06d92cd00ce195c7bf81b9037e02a404e8045a5f64e5487e8020804747043f2800d002a002c20292b11c221ea402f85f91efe195c054806725f6176403c800d002a002c31491c10fca10149588e1100ce3dfc02f865725f60a6c33385d90bda1ea48ba8e410eca02a404e81b903f646bc2938283037e1b1c89385f50b1a1c4c30084c1257208dc880812b068a0ddc06382430586008c2388819052a037456b8bb3176203ac8c540158016390400691c100be011403086290cce1ea48ba92b100ba0a243a78a2d0ea218042fc85f50152027400a94a90bda176402482330a3203e200ac00d1c821ea48ba92b100be011402e82890ea2470431480610cce06b400f85f50b1a1d3c516801d0bf20b341648209087e03dc20387f719ea33bc00a8cf280c347042fa87a90c521634720917525620174144874f172e19b4033920680bb47043f281f90c5210143348b9700ce195c13c92fa808b007400692b10721003602280032562083c006810119e2017467b8d4500c21fec966825903ba0cbc89f878520b2109c5b14061808a018402e820f001a4ac4001810119e2023c196801c811f1a446a28cf7000600d43c28335057211448d8917d05a501fe254829a80c30114001800d041e0404678805d256233dc0308125065a06e400e4061835635140018b63032e07743c2915308a21fec8a7869080bb0114958805d00fe018202ec04525620174030c08f0039017600681b9024900361078045000647043f286010fc217e42fa8e410dfa1ea4958805d0b1a175431085cf08de523c0ee839316a6018414280911032106c00e94d900fe44fc006815b164a06ac099825901720b7c2254061828a07740018cf71a8a0cb46978609003a38440308b63032e10a44b780bd1542075406684c91cbe0a5a030c0031a8a1824697820f227e00340ad86910356028c12c80b9231610942bf88fc80bb47043f28045000633c43cc877b008a000c95881dd00ba024440c801d1c2201fc033913f052e2c941fd94d11b5e15148be8aca80bb01140ee86691c8247043f2820f02261dec3f092b119ee3514196801d1c22019c14b805d16c6018489b92cd02ae0962030c0030c0a15bc34892490206534447284db17cd01766a28003227e1a4492483350d36114447f917d2a3206aa022c05f238239040228815104203d4030877b01622d9c89f8b1303a233c40eb866900ba069403382970a8653420ebccf1102a208489f8b130b9a1dec10787e50c4611bca6c853716a618142fa85a7025a16f40d5813306d107460228821102a02c45b3806101ea00749588cfb041e47043f285f90bea39043d4858d0baa173c006846f034a2d4c79781ab05ee0d240ad8259065e10941f281d70b3d02c672091c10fca083c030811325620114410881519f618042fc85f50dfa1ea40cb80b10b1a17542e7846f16a65364a4784290a6e02f40a28e1d03a9044e32d848a81630114678806100be0744058873d0e82153c3a290411eba044c0d541d1808a205441091c100c24ac467d87e5226e4b3412c81a527d2055e19784271f3102c63bd8821102a2c4ca6881a480c301144108815041e470430087a9020233c430281570fae0a6c3ea83931a3a17742a48b1300c22d9c0a3922100ca0932030c5490b6218140f081e703d602c493881ab12022424469806123ee211c24b87432719055e022820f020203d4410881500be47043f28e41091612a41f6865d1a3a01742a48067052e268432b856d1f7d03d69588e1101ea019c14b4101a38217d43d4858d07be3cea07ad2b1008a03d48e087e51c821ea42fc820f09b2150c08041258f5244fc0f095612af9040670881b9050602a404e865705323ba41a285692a12055ca1d40f5a56238440228821102a33ec10791c10fca1f842fa8e4101ea0a5c0dc80a9013a195c0fd81ab16ce083c37e87a9032e04045a9877d0852170c4b78cf11a6616342374101841e1c842e794d90892) (ReplayFast.packedGroup 6 0xdb45b3820d18662d4a03fc0b1082e00c403f807901ce0a5c0a68091065a35045898cfb0a86181c8c588fd01ca4d2c5b384390779039e073803b00cd039e08482410cb2039c033407f8482042401887f50fee3d8c32c80e70fa6367c6da80b1041e01fc1de918906fa19ea03fc6a300fe0ef431c8375067906d612083bb04b202c4338824d041e2d4c21e9557041a0bcc07d80670a26094c6cf80628213042412087a90faa1774058807902220dd41de412784aa049c40a89111619049e14e8d4082130424730803a821309043d481b50faa177479d8127053600c403386570ada042403c8f3306aa3d6a0dac24105361ea479d90e3006202c40da92671cc219c401d827900ce195c1368297035615b40848079036e024416682bd04a906de03d83331dfe0a3478841b58bea180407a40619b2e119c5be400180020182017c001005d05060008140836700041e3419f8002067a0d8c00105c506b6000830e835300041444155800205520d2c00107190676000834082e700040e140f3800203ca01fc001007d02be00080ae82df00041db416b800213fa0b2c00103c5001e000800682c700041b0415980021102021c0010085055e000868482a300043404037800200da0a1c00107e904e600085f0825700049ac412580020aaa08ac0012701044e00092148223000494f410d80024562083c0010761040e000902a820300047a440f980023b8a07bc00118a103d600081c681e3000479e40ef80020fe2075c82f1ced034600080d081c314ec5584055890a16fc02a868a81bb00041df839681b300041cb40d58fca3dc2067c00102721d843ae84af0acd01f6241807d120d011e023952b01c102ee0d7827880e7000433e402b864e01cc33086c500564a540b284f309d602ec31b87111dde1e4a05dc1b5011a0c9c0b183d081471d24a10856681172cdc13a8c4b05ce2eda00ec001003a10442058d411a52313c5b38c190576095c2908d33017a14ac7464073836a01ca01dc001003a00ec3f4808a807700ec12087a9100a02c416884128077000400e803b0117022c157403b800200ec12087a9100a0074058807b085e096434c824d11420b9c10682631fb100ee12087a9100a0d2c01d82c68117000400e8401050900ee058808b01b20004052829701620904400801d18a2050c12f87f50146045408681b50432024c9db851500762d1c05d8efd088e09ec131826509be3ffa05dc0010db23514149901281470004067408b8002200416882c50e361c840a180a50966033a03dc24f048101ce0008c9c80bb2cec0b3881304c1014e73f8d5e806b244465e403180020072009c531052100467f49027051a401a000c20100623dfc0df80730026004402981b90482000405187b504465584626803506ea0ddc403880b21761c4c4cc8b3b00b739cc15f8e70806b004c00883c50026004402981b90146088c6268235001600d4026879500ba12da000c03100a6004c11a8241013a019c05481b3037207140838011001600d40008395249e05642c983c101ba4e2c626939905ea1e5407840538062195a009c0130063384400891310145004e00881b30372004c92780a2802706fc0dc81b3013a02a432b80111b52028c008800d0f52002c1be843706ea04ac14c80210fa216fc02984831cda2cec0b3881902d600c2008c05b0cae004402d80668023004401a81cd0176004402d810700f60354a0f80eb0fca4fcc159801324d20f5c04584b7046a31341788f7f06dd03ae02d807b020e02ec06a801105520f8a06ac2a50bea037205dc07b0022016c00580bb01161a94292836701aa18d205dc05b020e01ec0088287006a1f5c07b80bb06e2491c0db834d1dc102ee0cd830b017607a40de80dd06c620e421c87b51f4903760058345222e18bc31b863d0eee13740ce40bb8616002c31381df068a445c31786370c7a1374a81407b802200d412091d90bb2542408481bf045d004602d865700f6004406e80bb05d229c206ec07b00b600440458287020e02ec120879501ee15d42eb861305fa3e1c18c8bff28c60ad4724407b81ba199c008805b0496022c00580f5048218a442b8795096e31342c3858901de087c07584b900f503be21c80ee81eb016c008808b050e03dc12040dd8022016c125808b050e03741208857096e03ac07780f5043e03de0c792ae81eb088c714836281df07c477040eb91de382a06ec05b0022022c42b8795096e037499c8223265d037604085d326de06dc60140cd845a499a03dc0731ef23a1c1508f688023016c7bf80108033151c2a28002802306cc0e280110bee17e400c401180b60a1c0dc80a90cae002c03d80110fca17b43d4800d0f32200432d875d049a0b2411b407b836606fc0e2806700164dc404c878f2a16134418683ae8023016c14381b3038a006404e80670152195c083801300163e743df83d909ae53c4867920103961eb4008865b2aee01ec1929511001a04241c2835080b706fc0dc805a818f381419d8e1a81630034120407384e238440588072817704f40098794816338441ee80b1221a095c70883e907ce0f748e080ee816302ec0588789001638441ee92b1226248f485e83210f661ebc36583af0cb60c0c25b40bb9c2202c41ee92b106b60902058ce1100e708048988073077e041c12092770361028e1df80130779))) (q (q (ReplayFast.packedGroup 6 0xea02cc07f0061012e01881a100fd00ee12087cf000a000c938890110da005405780631b3e00ec05880751002450c12682970096020c32e8058810709043e7803b0162020c04287fe81071f3c40091430d52016640087a90cae09fc12980f680971a341c990d914ca08ec02580590c06024c28a84bc80eb09040318d9f052e083c933808309521f3c01d80c125b201d400180150ffe022c67880af08b609e481c40758482018c6cf8297012e01d4410881702463bf204bd08d0e52423a045c297000600543ff8cf1010b116c7df408384821ea436780631b3e00c4041807f0029020e04187370e52424a041d0950e5a424203fc09100f101f636582d1012e432c309821080eb269440a89a080c70a5c03a913104b201e412085d50bb217742e0803100c63bf42068077026221fc42a869b0b06357c41087fe80ef2c94591407580f209042ea85d90062024419683e1059a095402b8d4080c709042ea85d90bba17040938014807f057c40a8cfb12762d9a012d13104b209043d486cf00f602c4126869905e60834031401d802a00c400e8025004f0f8403a4025803a02c4013802504aa09042ee8015052e083c6a08cfb0a8601dc5b38439087603ec04181e9107a053c12c8133007e0cbc289819123b20c4c082901c80ef33ec0cb8d410dfa182c12085dd0f5202c420b9271251e4c1447e81450296235c12c91fd0ff644dc699877b0cb60c7c9e68d1c804f090493386010bea009412a801d0bba367c00a80b1082e0a5c0138077022a03d40f781ab0ad254c403e881519ea2d84696819701c101f605884171a82536455e8b6680ef09041078031025a01e41f08d4129b2031468e85ed02f600ba013c24124ce17f447a801d0bba367c00a80b1041e00c4013813502760abc03b843d0c9620f203bc13b026a027406993d108ad009e93386010bfa17d447a811501ea10f40f793b9012a0b3c16a80f70952197c0134025803a00540588417052e0904107803100f20abc1f08163229204f49348d4119f62d9c0d5812106b2181c0cb8025068a4c1412c843d0296173c91c92671a6617f430093b9026e02a4069401d848217743d4820f0fd21b3c0d0801d0aea0fbc309813d0d9217fc38e9558803b0a5c00e8121035644c412c807b016210cc12a80771a824c345b3407780f6005400e81ab04821ea436786fd226209640588433082e20540428b60803b090410781ef003a15da00ac2410f520a5c058801500ee200403f8cf7226210cc03d8cc716c6052c03e407f83b600c203bc03104821ea403b401584821ea4018801500ef1b3c19640278ada07ca00ac031052e02c44008015024201fc19640158e4202c440080311a8a1fdc3fa800304821ea414b820f011617746cf8109002a01fc293853d1a3211ec5f280770d524cdc01384bd08de373c7808ff921b200e43b8807918363b3a00ac2410bba02c41078014811700c40458109a2620cb2045c6910e4202c440080311a8a1fdc00182970482331c045807f0a7a34642ec9337176e009c6cf83a1019b0ef47f3408b865a00c203fc0311a8a1fdc14b80030c0e02c420b843316c601fc348918b11fa23fc07288af23f217ac272407f8482499c89880b1086601fc2ee8d9f0e4200c46a287f7266e009c7804085816a133442f91bb2aca093203fd131198e1c84625871d16c6000c120820f00fe06ac0f8930d0342177469b813d0bfd01fe0188241041e44c4663871d1a8a1fdc3fa87a9034207bc1b585750baa184c8f98d9f08aa425a03ecd2f010a4a2a02bc31f06be302a017c241000a1f3c3e8807d19e2015c018824102da1e3c04585750f52002c309802f0816024403387e90d9e068403f402f8016050430982410f1e05b42ba8031019a0abc04e802f00aa11bc08494d880ab1ea402a863e82133514309815f0aea09043d480b1082e173c5a980e70336023c23b40e78b9a2d9c0a394aa819b35140af85cd04821ea405884170ad61b3c898807b16ce11bca2d94ab29b1022e2ba87a9001610442068815065a068430980670fd21b3c03fc30d08de556202bc07d19e200c402b88210039015e005805700ce055203ec241000a1f443e7877b0f5202c4018857d0f7e01f41dd803f04b2093421886cf00f60074106847904221c8c20580af1032208477a806706520a5c5f2831f1ac101f600286050ef60e4c0af857d0162105c01880fd04b210bcab08091065a0f8406b4009a986442c1bc83eb252e09ac2df8009242605440c5810f00f9007612083bb04b2093401f807b041a1ea436786fd000a1f4405884310ad61fa403c877b082e0e4c0d0810d0f7e0954108872300fe022c07794c322160de4447929704d616fc0668009242650ec07b807d0a36007432b408b84820eec12c824d00f608340588417047a0ac404582f10cae06aa03fc03110f621f434d88a323920db41a992a30b0a1fe46a0403f84820eec12c8079000a00c4a788091065a0abc1f08cfb065e090400287d10f9e02c479a872d0e863ce478c8801069606d2002c241041e0e4c084807f077601e412c824d036e039c14b803f0c2a00140ac94ad022106de120807f049a0eec12c8079021200c4058843100f64d3c1068f0506be3b644f08eb281cf01e4058841700620244196926907c209546a08cfb0c16170c2a1832f0c3a23f4072889f24ba) (ReplayFast.packedGroup 6 0x2c28187d7072617642ee85d50f52007c3ab8001053e0d1c04084170872067400c403f8bba3904889801f0fa200da01ec6570baa007c2d685c10bba176400680050016029c0c1803d283e10e459d80e303e239ea01ec5d9003e16b42e085dd001a001400580a703060ef416e83470a19001620b8031059a10341ff828b000a341c6868605181633fc8b48e5f1a062a5455e853916b60a4421c8cba805f33cc2038d3a805b00bc0168b5513da2d42016c023005a2bf40298afe805b051c025802d19ce331466e94e318f100b603c8023009600fc016802f103233841d28213006200f48c9840b1cbe3344480956719ad00fe6658cc318ea1e1401f404b805a00bc02789cf16a23314249804b1991014e40c8b02809f00bc016805318f2013c031c40d0061014e017802d1032013e0058ce7074a012e2ea8003013210148d0402d805a31d406c80f30cad00b6011803b005a012c5818ce700ca334440f803d19d5012e0258052805b00ec011804f13b22c0c67383b31bf6207c00180af19d63c6c516818f0a6600b423f404f8046013c029c81915fd013e01d804b876603c42078656805f002c017403da466000a017c1eb0076195c050809b01da190c064933501fe232401e88e0804701e401780230ed2195a011c02f00a605c40be804b0bba002c0f78063004601a484d94c30c6e000c35587cb001614cc0b48503009e0472034c5610005008e03180230095018e017805302fa012c2ee803b0f9e018c034800328fa11e2034c303035a0c743fb80031996102c5164063805e04f402580530f9e1f240be85dd007653143b78063170e000a031c5790c6e54fc47b405382c2012e017813d0f2a0efc025834f069a195c3b48fa8809731d463d801f132d00be0f780a50cae012c02981f903fa00bc60c405380c602943688657014245242ed846b00a5018e673805993f23312029c33f03de207c6758cdf199e103c22d8100809707bc04d86570142029401d85dd001615dc124914900be176c235804b08da043c2bd826f00a632fc669881919ad014e0298ce7198a3374666840f05f6116c081405380a6330c25282fb11d1014e0298cbd10323342029c53d08b6128446c404b80161774094403f95fa0b748d8403b974e2fa45d1402f8c660762013c0671ae900963dc8027081a0ffc40e8024804f136420683ff004e0eac0178d5f00a62c8c40e84472046051c19c80b518d900be206881f004f365c5938d630c0e0ea411f402589b250d46c68d971abe02b40d99023071617146368ce711ca02d4072951c803b13640e4849303e2358ca1a80571b2100560748d81088e408c05b80e31d35001620683ff1a0e04c41454003848200543d48003006201e420582ef082204fc46886cf1a822d9c0028467058e104c068401981ae2c4a00ac0670005001605280038062090414b80631b3e000c00c81ab00f200140128015003a0a4c2a1873d0ab63504586824d07c20eb489885c708f20332012c0790062102c32b400580f20a5c00180190356018c12087a90162083c018802501221fa489888d10d9e36c410280270fb204bc002402783421e649e98613011e12d403e838701dd00960018297002a4f04296400584821ea400287d88007009c01880790816195c0018031004e01e4048913104b201ec12088d100c606ac1268479065247aa001c031004e01e4048913104b201ec12088d1000602bc03181ef004a093423c802e804b000c0f780250062009c03c80912262096412087a90d9e01ec46881a5015e018c287824d08f20ca41068dc918363f42012c031004e01e404882410f521b3c46887e90006018c1078db1040a00eca6b87d5000a00940f7856880771e649e9809302a9000e01380b10062000c219807e805f0ca40c94003804e090403187a9052e00bc001881716f2012c3f4807b007e178c3058a6d1dfa00ec6c0404b80b2009a01fc29700c6009c0178003102e2de403b807b007e217442f919311ba4eb46c0803b1dfa084c03c403fa262096403d829700c60904013802f0006205c5bc8077034a1ea42ca8d8100f200ec77e80fd0ef655f201dc2410f521b3c38e81a1041e184c2c6845500da11ba017c2410f5202c420b820f0c0e2064410815f05a6462c0a388fd01ca073c9a58195050a44c403d86cf04b2074c01f94d8804f02c420b8297003a009c6a08b130c0e020c67d802f09e22d9a017c079004e0a5c6a08607003a2c4c12080630162083c21c819b04b200bc025851f0075012e0588439009500be03c8027010633ec058843904b20cbc00e80691a82005412080631b3e499c2fe87e5068a02140178075021607ac6b74085a09a1ca48274083852e009c6a08607003a2c4c00a806304821ea40588417041e44c4219807b0d9e068412c80e71a6600fe38e80790077462c48091930b9a0a4443f8cf1025a17fa013c01d0076053400a8027006100ee00a8031004e018c12091d90f521f7432d801d002a205458680310fee367c89888d104b201e49e983990472171c7f34025807609040318d9f00ea009400e814d003a02c440082970062012c88793a516a601e41f08d410c0e00fa025c01d07790096018807f04821f3c00280b1100244c4012812f04a500ee12087cf0062000c00a803b19e249a403c83bd2262024201dc01504821f3c002804b0376)) (q (ReplayFast.packedGroup 6 0xbf442b93e70ede137403384b2802b000c00080390062007c205800b0f2a019c1ca803107fe10340018015103e29341d28d790d2e344493b8c72802b0ffc20687251b2e35d46c680ad004a128c00a40398006000401e80310006007c206840b0e4a06cc0d280af008609e4516803504d2011401c8eec808b44c401b4039803e1c941e281531db61ae4023888b02fe011477587591dca0dfc1ba81110f2e37dc774831700721274773404782260dd477240458c9a0d94858891d10ca0114772837b1db1011610a8df680870d9478d8f1f06ea0dec78c8ef506a60d5475b8edd1e5627841368e6112923c947838f271bf21ae4326821512421b7a01ec003034a02bc01e8f1b00020efa01ec03d0062000c00f840b04f100fe00283be807b000c00f800101b900ee05580ce8073195426f88c1079900d60d782808067195c018804300570e440014029833e409a011c00504690086000879480370e740cc40198fee1e147b1401381f23bc41af8eb0801f3d0483280951d4500260078009000a346c4088d1c801f002440f8819000600046b14009800a047c68b400580060006002800b0002006c00483bd001e00340098e4124ce1d743b187e51302019c2f7847d0902195c2b3401380021ea4005801b00120ef400787d52262507c002870900324c1c00d8009077a507c00087a90016003c3ea8709001a1c4c386801f03da0d9c3ea80310cae07c4009400da262003200cc1a90f12001a007c7cf0d4a045c1ef40098036001400087a9001600242c887d50ac21c4c352874700320f7a004c0db0036001400580010f521f3c0048e9124ce1f6c3ae876329e217d430087e5260e531402a8f75021a04f4a67811b02ea01aa004c02300361f3c002800100161c5400481350276003c07b808d0826019c18d865725f5003e3d487cf0ab21c4c386930700561d242fd83d31d7615c401c94a91422003c96480c280131c5406d93370e261c24386802300361f3c00280010f52007c010930703da00c4014800905b6195a014c0230e1a1c2400087a9000a006c3e78021260e07b400583d30bf61c4c38a80db00520ad40fb85bf107a02248ad402983424a5407740218e261c5400f800b0eca06a407b923d0342017c046841300ce0fac9ca8567015206c48808f770041008e00d87cf00021ea401988768037001400580010f52007c8d087d9080a140c29287470af218f43b78771014e1c548778125035203dc0d081c10826019caac401985ae0fac07b824902ad002647b830305c2061a002c00522620024006c39100610026002913100021ea400585330fba0eec3ea818f003e28b400481f1027200c4006858b06fa0dd42df80132aa61b3405387130a221f9c014809d04b6020476c8df70416085a009c0e3045639d41a98e6927ee39b2004c7a90fba0eec3ea818f02b610e488788390d5a0d9c1b185f907961d443338047097d0016018800b0002063c002801b0f5214cc23c87d5003e004c011800900ce0062011c0010f52002c29980050faa43649fb866904ce25249b8833124022f8431b80d50342041a00dc7a92aa6029c38985f90fd2390421e95551ede20f200cc03b145a063c00c8b8500a22ec45da8bbb1766101c05c815d17521334ac58b28803310341ff8bc917ae2e4c5e68bad03a6562c5974009803e002c000818f0f5214cc3ea87dd000a11e40098a2d00121034028801903d2060400d8381087a1fa436780672aa61d4419b82070a8a0ab200cc7f705023bb2004c01f00021ea400585330faa063c3ee800508f2004c51680191db23bac6d48231001a37dc0be81770092019c04e80a90502044c0aa8c5b004201bc77694f100123e74a818ee909be562c1158e8a8033063c39281e90302006c1c08095087a1b3c1c48def06ae3a3a009c1af0f12102c20882db03de008c1808c4e800b00043d4800b0a66455a000c001003e00d400c8005000217642ee85d5003e004c37e80631aea357c5918d8d03ea3602009c0050002007c748801280330014000801f2aa61fa4009c031081a511a002c0010bb217542d6801f000a554c8b487e900250016002958b000217642ea801f0026000401a801e800b00042ec85d5003e00143f48019006b00c420580668033007c009c031081a0ffc00c8d06800b00042ea801f299600140098cd5006210346338b7303a635ea009c0050baa007c018804500cd00168e094cb000217642ee85d50b8216b400f8013006210342058e5f03e2038c0b381a5000a053473b4013a4ce1bf4a6580010bb217742e0801f002644c40188019859a10341ff805719fd004e018840d0032004c6a88c551aae074c5b440138c0a015c58c80131ad5006666d8cd70b2e3342000c5d90bba17542e087a9003e0004898958b0fd22344aa9803d006213b400c8d151a3a00d4584401980321fa401f8d2b188e37645af403f80ae00fc0338b0a807f1e1448894d10a62330200ccb131a82006469d403d80021fa4aa991310bb217742ea85c1003e00c40228411162634746a080199a66332c30280128003000415780308003019c32b803d0016140c2ec85d50b5a00043df87d1009600643a88e4124ce019c01f82f8809702ac3a482288003002c28185d90b5a1ea43eb8001003202ac75d93fb0e92091c31483d301be17f439580a28033176403392fa8003) (ReplayFast.packedGroup 6 0xa004400680250022206400580190006001c0008023000a00240078d310a72063c62680b92262332421584cd261a25bc0ae8ae50dfa00cc2ba86130d9e019c065816a8017000c0038001004600940028009002220640078d310a7200c43fb800b002644c470d85730e961d4457c9068802700140068010801f000c3898011000a003c70d800c801f009400180070002008c00284b700222064004818f189a00640098087001d004e008800522620032007c00f199100460048005002a351a007c2250f3a1792004c00b002200240f2883905b20d8a004c013004a207c002800b0006001c0c78011002e000401188111a6614e400e8047189a02e41728ccb00e2052400d8033003e00242af800f084a009c67d401fa346473c9c6401b804a207c002800b0006001c0c78011002e000401188111a6614e400e801b008d004e012881f000a002c0018007031e004400b8001004620446998539003a55840388f410ea2004a00ec81f03d2058c41e8ae5031204b4a4c85a6802f0094408881f0022000c38988391996001c002801703d2011c00e803324fa02540c6401d8006001c0008023004a001400dc505096d005e00187130027004470d8003001600dc00f4011804a172c40f8811000a000c003818f189a0004011800b074e006405a80110e2600bc019877d0d2e479467d40118002008c0c780e31a6603ac29c87591cf5001e0088007000649dc0094011800e000c38a927700623d7c21d9177238e225c57987af0fce18ec015802d0005001e00a801b000a313400584b70022021c003865700460bc478d4007800a00540038019003600940338033002212dc6268493199210ac32b8023016a0bc44d74011800e0054898800b000a00c4001801f009200da003c015000a3134001803500720044003862f0c6e191431e87e50f5e301426e88050016491c0cd80050006007c006802119f6351c6658d3302ca4514197839b1696008a003c00b0022491c001801b0072001400a8c4d096e007401182f1003e021c01493e7259e001a008c0030016066c01c803b087200d400a8005189a007c0068469222e0d0ca7883451a8e332c00b8173276e18f41cd825b1876004201dc1ff0c5218ac31792cd023238a40f240399c3638140a1923f0ce61c4ca819252806b019c00dc031003601cc015401b8062006c00a8005189a00940018035014a00cc01c83110056006405e8025000a44c402183c9199100e601e8038806b00c400d80350075006e0b7801a8077005400c80250046001462682eb016a00c40718e7309260ed40598d31226200cc0ae84cd199100d600a8019004a008c0028c4d05d602d40018713094600242e48221006600be2678555013e537a016c067007500960028025002a00346a04025800a009417f802f00e6000c3f481a7025610cc31480ab2262031c0168005096e002c01887f700b23fd47f3843f074634fa016c005096e000c93b8c4d2262083402c8178804b001425b800324ee3134898802f00b210ac0128023016a1334016885f0f3a46ec1b986ce805b133442e88a31c7e46fc0d28d3e804b00bc898800b000a00c40018001005a00d401f8025007900fe0228d2c806b00140019277189a02f425b9131001608342ca885d114638fc69f80af034a3a5c99a8fd0805f00546a0400b800a002c89883be8017002c00283bf044e0f1200cc00505462d9a005c0030016004ea0f80050006007c00a800d1a8e2d9c66590a319f5003600a8003003e00c42038cf5102233e2005c005077e0014006803f00ce02740198041017600d4025800d0046001401880030016007c00a83c5009a30ec01780210032004c6a0812d27b5012e00280310006007c00a804880830bb40028c4d001a00c4001801f002a0104024c2a7080e0e9a020c049008217d42fc8601060e03d2024c32b0e26038c02e805a808f001418a403f805600c2006c003007e003432b4045902635fa021c0050ce6000c0188025007a0c4493b8c4d1022172c6658b67014a1e840a5842b017a00cc02180090c922c4c0ae94a0808711d4425403d80020b2c38992d70aba128c10d80bf0ec100e6000871325ae25042ae87610cb20e7a019c4d3006635d44098d728067207c7b34027837649dc3f48e1b04a210cc2ab402582de006c32b401d83d600ca000ca2d003e000401282490039009689883830061007600f834d077e068a00ac0030002010c0018031003e102c00a8a2d0046063c01c840d0366069425b8c4d007a0efc012881f19d6083400e839500c217942268d78804b31340d981a51b2e339c0bc87a1003a17941ca401d818e10cc7f14015808602bc0d981a5002a408401c80310006007c206840b0016000493b8433189a0e5400e80250946360405e8e970cae209a012c0310006007c2068001001600e40219277189a02bc0d981a5002a40842198395003a365c2058027001210342058025004607bc1658b2306ba360200ec40d0816207c2338d7903a6361c25182cb0039010e0188003003e0ffc2068d0d103e0004688403d8062000c00f83ff081a000401e40158062000c00f83ff081a000400a803da2620e2c68840158006000401c8031003e102c00583c3030a05ec0f781e9004600542ba926925be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31040 : (runProg 6 (evenMask 217) (s31040,get4 s31040 0) p31040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h18 h64 h70 h78 h84 h90 h96 h112 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31040 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),Z7572,(R u1 Z5 1)⟩,⟨(R (R Z930 u84 84) u90 90),(R (R Z4572 u96 96) u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1521,(R Z5467 u96 96),Z1521,Z1521⟩,⟨(R u109 Z2327 109),(R Z6773 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3542,Z7788,(R Z192 u84 84)⟩,⟨(R u70 Z1137 70),(R (R Z4828 u90 90) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1827 107),(R (R Z5603 u90 90) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R Z7065 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3760,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1215,Z4999,Z1215,Z1215⟩,⟨Z2017,(R Z5733 u112 112),Z2017,Z2017⟩,⟨(R Z2809 u63 63),(R Z7316 u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z608,(R Z4248 u126 126),Z608,Z608⟩,⟨Z1394,(R (R Z5322 u84 84) u112 112),Z1394,Z1394⟩,⟨Z2176,(R (R Z5845 u112 112) u126 126),Z2176,Z2176⟩,⟨Z2962,(R Z7418 u18 18),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3284 64),Z7644,(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R Z4630 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1578,(R Z5500 u112 112),Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z6797,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3574,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1160,(R Z4864 u96 96),Z1160,Z1160⟩,⟨Z1869,(R Z5632 u90 90),Z1869,Z1869⟩,⟨Z2660,Z7120,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5047 u112 112),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2046 u111 111),(R Z5762 u96 96),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2833 127),(R Z7336 u16 16),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4376,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1421,(R (R Z5353 u84 84) u96 96),Z1421,Z1421⟩,⟨(R u43 Z2218 43),Z6130,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3009 43),(R Z7444 u18 18),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,Z7678,(R u1 Z91 1)⟩,⟨Z1050,(R Z4700 u112 112),Z1050,Z1050⟩,⟨(R u64 Z1634 64),(R Z5542 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z323,Z3635,Z323,Z323⟩,⟨Z1181,(R Z4892 u126 126),Z1181,Z1181⟩,⟨Z1887,(R Z5665 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7184 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3868,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1296,(R Z5233 u126 126),Z1296,Z1296⟩,⟨Z2062,(R (R (R Z5781 u96 96) u112 112) u126 126),Z2062,Z2062⟩,⟨(R u64 Z2857 64),(R Z7356 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4444 u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R (R Z5385 u84 84) u112 112),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2242,(R Z6314 u18 18),Z2242,Z2242⟩,⟨Z3067,(R Z7474 u18 18),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z159,Z3465,Z7738,Z159⟩,⟨Z1099,(R Z4785 u84 84),Z1099,Z1099⟩,⟨Z1768,(R Z5570 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z6869,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z349,Z3688,Z349,Z349⟩,⟨Z1199,(R Z4956 u96 96),Z1199,Z1199⟩,⟨Z1964,(R Z5696 u126 126),Z1964,Z1964⟩,⟨Z2757,(R (R Z7297 u16 16) u18 18),Z2757,Z2757⟩⟩,⟨⟨Z565,(R Z4082 u96 96),Z565,Z565⟩,⟨(R Z1329 u18 18),(R (R Z5272 u96 96) u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2091,(R Z5812 u126 126),Z2091,Z2091⟩,⟨(R Z2890 u128 128),(R Z7392 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z773 u111 111),Z4520,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1497,(R Z5426 u112 112),Z1497,Z1497⟩,⟨(R u45 Z2300 45),Z6454,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z7522,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7598,(R u65 Z21 65)⟩,⟨(R Z934 u90 90),(R Z4580 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1528,(R (R Z5471 u96 96) u126 126),Z1528,Z1528⟩,⟨(R u45 Z2332 45),(R Z6781 u18 18),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3551,Z7798,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1143,(R (R Z4836 u90 90) u126 126),Z1143,Z1143⟩,⟨Z1837,(R (R Z5610 u90 90) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7073 u18 18),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z387,Z3764,Z387,Z387⟩,⟨Z1219,(R Z5012 u96 96),Z1219,Z1219⟩,⟨Z2022,(R Z5743 u112 112),Z2022,Z2022⟩,⟨(R u127 Z2815 127),(R Z7321 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z612,(R Z4278 u84 84),Z612,Z612⟩,⟨Z1403,(R Z5332 u84 84),Z1403,Z1403⟩,⟨Z2198,(R Z5853 u112 112),Z2198,Z2198⟩,⟨Z2970,(R Z7425 u18 18),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,Z7652,(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,(R Z4656 u112 112),Z995,Z995⟩,⟨Z1586,(R Z5510 u90 90),Z1586,Z1586⟩,⟨(R u49 Z2505 49),Z6806,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3591,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1164,Z4869,Z1164,Z1164⟩,⟨Z1875,(R Z5640 u90 90),Z1875,Z1875⟩,⟨Z2668,Z7140,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z446 65),Z3820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1252 u84 84) u96 96),(R (R Z5198 u84 84) u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2050,(R (R Z5766 u96 96) u126 126),Z2050,Z2050⟩,⟨(R u64 Z2842 64),(R Z7340 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4390,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1425,(R (R Z5363 u84 84) u96 96),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R (R Z6234 u16 16) u18 18),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7451 u18 18),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3401,Z7683,(R u65 Z116 65)⟩,⟨Z1064,(R Z4716 u126 126),Z1064,Z1064⟩,⟨(R u64 Z1643 64),(R (R Z5546 u96 96) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2521 113),Z6843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨Z1185,Z4898,Z1185,Z1185⟩,⟨(R u45 Z1892 45),(R Z5669 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z7192 u18 18),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3879,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1305 u90 90),(R (R Z5242 u90 90) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2066,Z5789,Z2066,Z2066⟩,⟨Z2869,(R Z7363 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z724,(R Z4460 u90 90),Z724,Z724⟩,⟨Z1467,(R (R Z5395 u84 84) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z6354,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3082,Z7489,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z163,Z3501,Z7755,Z163⟩,⟨(R u70 Z1124 70),(R Z4795 u84 84),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1775,(R Z5577 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z7037 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨Z1203,Z4970,Z1203,Z1203⟩,⟨(R u70 Z1976 70),(R Z5703 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2772,(R (R Z7301 u16 16) u18 18),Z2772,Z2772⟩⟩,⟨⟨(R Z588 u16 16),(R Z4104 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(R Z5283 u126 126),Z1371,Z1371⟩,⟨(R Z2099 u112 112),Z5820,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u49 Z2902 49),(R Z7401 u18 18),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z804 78),Z4540,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1501,(R (R Z5438 u90 90) u112 112),Z1501,Z1501⟩,⟨(R u45 Z2309 45),Z6562,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7529,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3276 64),Z7603,(R u65 Z25 65)⟩,⟨Z958,Z4592,Z958,Z958⟩,⟨Z1537,(R Z5483 u112 112),Z1537,Z1537⟩,⟨(R u109 Z2360 109),(R Z6787 u18 18),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3559,Z7833,(R u65 Z231 65)⟩,⟨Z1151,(R Z4849 u96 96),Z1151,Z1151⟩,⟨Z1856,(R (R Z5614 u90 90) u96 96),Z1856,Z1856⟩,⟨Z2648,Z7085,Z2648,Z2648⟩⟩,⟨⟨(R u70 Z392 70),Z3774,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1224,(R Z5018 u96 96),Z1224,Z1224⟩,⟨Z2029,(R Z5750 u126 126),Z2029,Z2029⟩,⟨Z2820,(R Z7326 u16 16),Z2820,Z2820⟩⟩,⟨⟨Z616,(R (R Z4308 u84 84) u126 126),Z616,Z616⟩,⟨Z1412,(R Z5337 u84 84),Z1412,Z1412⟩,⟨Z2204,(R Z5860 u126 126),Z2204,Z2204⟩,⟨(R Z2993 u126 126),(R Z7430 u18 18),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,Z7656,(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4680,Z999,Z999⟩,⟨(R u127 Z1613 127),(R (R Z5519 u90 90) u126 126),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2509 113),Z6819,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1170,Z4876,Z1170,Z1170⟩,⟨Z1879,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1879,Z1879⟩,⟨(R Z2678 u84 84),(R (R Z7173 u16 16) u18 18),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1267,(R Z5212 u96 96),Z1267,Z1267⟩,⟨Z2054,(R Z5771 u96 96),Z2054,Z2054⟩,⟨Z2847,(R Z7345 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z703 78),Z4408,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1429,(R (R Z5374 u84 84) u96 96),Z1429,Z1429⟩,⟨(R u107 Z2230 107),(R Z6262 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z7456 u18 18),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,Z7697,(R u65 Z126 65)⟩,⟨Z1082,(R Z4741 u96 96),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5551,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z341,Z3671,Z341,Z341⟩,⟨Z1189,(R Z4938 u84 84),Z1189,Z1189⟩,⟨(R u109 Z1924 109),(R Z5678 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R Z7200 u18 18),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),(R Z4010 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1311,(R Z5248 u96 96),Z1311,Z1311⟩,⟨Z2072,(R Z5794 u126 126),Z2072,Z2072⟩,⟨Z2876,(R Z7367 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z748 u16 16),(R Z4476 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1487,(R (R Z5406 u84 84) u126 126),Z1487,Z1487⟩,⟨(R u43 Z2252 43),Z6402,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3094,Z7502,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z176,Z3519,Z7776,Z176⟩,⟨(R u70 Z1129 70),Z4809,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1782,(R Z5582 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2577 49),(R Z7055 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z372,Z3718,Z372,Z372⟩,⟨Z1207,(R (R Z4981 u90 90) u96 96),Z1207,Z1207⟩,⟨(R u70 Z1984 70),(R Z5710 u96 96),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(R (R Z7305 u16 16) u18 18),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z594,Z4212,Z594,Z594⟩,⟨Z1383,Z5300,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5828 u112 112),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7406 u18 18),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z4556 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1513,(R Z5449 u112 112),Z1513,Z1513⟩,⟨(R u109 Z2314 109),Z6739,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3162 64),Z7534,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3280 64),Z7633,(R u65 Z29 65)⟩,⟨Z979,Z4608,Z979,Z979⟩,⟨Z1573,(R Z5494 u112 112),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6791 u18 18),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3564,Z7843,(R u65 Z239 65)⟩,⟨Z1155,(R Z4860 u96 96),Z1155,Z1155⟩,⟨Z1863,(R Z5626 u90 90),Z1863,Z1863⟩,⟨Z2652,Z7109,Z2652,Z2652⟩⟩,⟨⟨Z396,Z3799,Z396,Z396⟩,⟨Z1230,(R Z5034 u126 126),Z1230,Z1230⟩,⟨Z2038,(R Z5757 u96 96),Z2038,Z2038⟩,⟨(R u127 Z2827 127),(R Z7332 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4352 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1416,(R (R Z5345 u84 84) u90 90),Z1416,Z1416⟩,⟨(R u43 Z2212 43),(R Z5869 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7436 u18 18),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,Z7667,(R u65 Z70 65)⟩,⟨Z1009,(R Z4694 u112 112),Z1009,Z1009⟩,⟨(R u127 Z1617 127),(R Z5530 u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2513 113),Z6824,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z310,Z3619,Z310,Z310⟩,⟨Z1177,Z4885,Z1177,Z1177⟩,⟨Z1883,(R Z5658 u112 112),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R Z7177 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3849,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1279,Z5224,Z1279,Z1279⟩,⟨Z2058,(R Z5776 u96 96),Z2058,Z2058⟩,⟨Z2852,(R Z7350 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4430 u90 90) u96 96),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1433,(R (R Z5379 u84 84) u96 96),Z1433,Z1433⟩,⟨(R u107 Z2238 107),(R Z6302 u18 18),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R Z7462 u18 18),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7710,Z141⟩,⟨Z1093,(R Z4774 u96 96),Z1093,Z1093⟩,⟨Z1731,Z5562,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6856,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z345,Z3682,Z345,Z345⟩,⟨Z1193,(R (R Z4947 u84 84) u112 112),Z1193,Z1193⟩,⟨Z1943,(R Z5688 u112 112),Z1943,Z1943⟩,⟨Z2750,(R (R Z7293 u16 16) u18 18),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z556 107),(R Z4032 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1319,(R Z5263 u112 112),Z1319,Z1319⟩,⟨Z2081,(R Z5805 u126 126),Z2081,Z2081⟩,⟨Z2885,(R Z7379 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z758,(R Z4506 u126 126),Z758,Z758⟩,⟨Z1492,(R Z5412 u84 84),Z1492,Z1492⟩,⟨(R u107 Z2276 107),Z6422,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3101 u128 128),Z7508,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3525,Z7783,(R Z188 u84 84)⟩,⟨(R u70 Z1133 70),(R Z4821 u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1807,(R (R Z5593 u90 90) u112 112),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z7059 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3735,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1211,(R Z4988 u90 90),Z1211,Z1211⟩,⟨Z1990,(R Z5714 u96 96),Z1990,Z1990⟩,⟨(R Z2785 u126 126),(R Z7310 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z602,Z4224,Z602,Z602⟩,⟨Z1389,(R (R Z5305 u112 112) u126 126),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5835 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z7413 u18 18),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4564 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,(R Z5462 u126 126),Z1517,Z1517⟩,⟨(R u109 Z2323 109),(R Z6767 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3174 64),Z7562,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3255 127),Z7576,(R u1 Z18 1)⟩,⟨(R (R Z931 u84 84) u90 90),(R Z4574 u96 96),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1523,(R (R Z5468 u96 96) u112 112),Z1523,Z1523⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6774 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z193 u84 84),Z3545,Z7791,(R Z193 u84 84)⟩,⟨(R u70 Z1138 70),(R Z4829 u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u107 Z1828 107),(R (R Z5606 u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z7068 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z384,Z3761,Z384,Z384⟩,⟨Z1216,(R Z5000 u126 126),Z1216,Z1216⟩,⟨Z2018,(R Z5736 u126 126),Z2018,Z2018⟩,⟨Z2810,(R Z7317 u16 16),Z2810,Z2810⟩⟩,⟨⟨Z609,(R (R Z4262 u84 84) u90 90),Z609,Z609⟩,⟨Z1395,(R (R Z5325 u84 84) u126 126),Z1395,Z1395⟩,⟨Z2177,Z5847,Z2177,Z2177⟩,⟨Z2964,(R Z7419 u18 18),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z7646,(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R Z4632 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1580,(R (R Z5501 u112 112) u126 126),Z1580,Z1580⟩,⟨(R u49 Z2495 49),Z6798,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3575,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1161,(R Z4865 u96 96),Z1161,Z1161⟩,⟨Z1870,(R (R Z5633 u90 90) u112 112),Z1870,Z1870⟩,⟨Z2662,Z7131,Z2662,Z2662⟩⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z5049 u112 112) u126 126),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R Z2047 u111 111),(R (R Z5763 u96 96) u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2836,(R Z7337 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R u109 Z657 109),(R Z4382 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1422,(R (R Z5358 u84 84) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R Z6174 u18 18),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3015 43),(R Z7447 u18 18),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3394,Z7679,(R u1 Z100 1)⟩,⟨Z1051,(R (R Z4702 u112 112) u126 126),Z1051,Z1051⟩,⟨Z1636,(R Z5543 u96 96),Z1636,Z1636⟩,⟨(R u113 Z2518 113),Z6837,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3637,Z328,Z328⟩,⟨Z1182,(R Z4894 u112 112),Z1182,Z1182⟩,⟨Z1888,(R Z5666 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z7186 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3874,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1301 u90 90),(R Z5236 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R Z5783 u96 96),Z2063,Z2063⟩,⟨(R u64 Z2858 64),(R Z7357 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4450 u90 90) u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1464 u84 84) u96 96),(R (R Z5388 u84 84) u126 126),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u43 Z2243 43),(R Z6315 u18 18),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3069 64),(R Z7477 u18 18),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z160,Z3467,Z7739,Z160⟩,⟨Z1104,(R (R Z4789 u84 84) u96 96),Z1104,Z1104⟩,⟨Z1769,(R Z5572 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2554 113),Z6870,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z350,Z3691,Z350,Z350⟩,⟨Z1200,Z4957,Z1200,Z1200⟩,⟨(R Z1965 u6 6),(R Z5698 u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2763,(R (R Z7298 u16 16) u18 18),Z2763,Z2763⟩⟩,⟨⟨Z579,(R Z4084 u96 96),Z579,Z579⟩,⟨Z1330,(R Z5273 u96 96),Z1330,Z1330⟩,⟨Z2094,(R Z5814 u126 126),Z2094,Z2094⟩,⟨(R Z2891 u128 128),(R Z7393 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z774 u111 111),Z4524,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1498,(R Z5429 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2301 45),Z6458,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),Z7523,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7599,(R u65 Z22 65)⟩,⟨Z936,(R (R Z4582 u96 96) u126 126),Z936,Z936⟩,⟨Z1530,Z5473,Z1530,Z1530⟩,⟨(R u45 Z2334 45),(R Z6783 u18 18),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3553,Z7803,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1148,(R Z4839 u96 96),Z1148,Z1148⟩,⟨Z1849,(R (R Z5611 u90 90) u96 96),Z1849,Z1849⟩,⟨Z2626,(R Z7075 u18 18),Z2626,Z2626⟩⟩,⟨⟨Z388,Z3765,Z388,Z388⟩,⟨Z1220,(R Z5013 u96 96),Z1220,Z1220⟩,⟨Z2025,(R Z5744 u112 112),Z2025,Z2025⟩,⟨Z2817,(R Z7323 u16 16),Z2817,Z2817⟩⟩,⟨⟨Z613,(R (R Z4294 u84 84) u112 112),Z613,Z613⟩,⟨Z1409,(R Z5333 u84 84),Z1409,Z1409⟩,⟨Z2201,(R Z5854 u112 112),Z2201,Z2201⟩,⟨Z2971,(R Z7426 u18 18),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z7653,(R u65 Z63 65)⟩,⟨Z996,(R Z4666 u126 126),Z996,Z996⟩,⟨Z1589,(R (R Z5511 u90 90) u96 96),Z1589,Z1589⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3593,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1165,(R Z4871 u112 112),Z1165,Z1165⟩,⟨Z1876,(R (R Z5641 u90 90) u126 126),Z1876,Z1876⟩,⟨Z2671,Z7141,Z2671,Z2671⟩⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5201 u84 84),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2051,(R Z5768 u96 96),Z2051,Z2051⟩,⟨Z2843,(R Z7341 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z664 109),Z4392,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1426,(R (R Z5368 u84 84) u112 112),Z1426,Z1426⟩,⟨(R u107 Z2226 107),(R (R Z6235 u16 16) u18 18),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z7453 u18 18),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,Z7685,(R u65 Z117 65)⟩,⟨Z1065,(R Z4722 u126 126),Z1065,Z1065⟩,⟨(R Z1646 u16 16),(R Z5547 u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2522,Z6848,Z2522,Z2522⟩⟩,⟨⟨Z335,Z3653,Z335,Z335⟩,⟨Z1186,(R Z4899 u126 126),Z1186,Z1186⟩,⟨(R u45 Z1905 45),(R (R Z5670 u96 96) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),(R Z7193 u18 18),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1306,(R Z5244 u90 90),Z1306,Z1306⟩,⟨Z2067,(R Z5791 u112 112),Z2067,Z2067⟩,⟨Z2870,(R Z7364 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z741,(R (R Z4462 u90 90) u126 126),Z741,Z741⟩,⟨Z1468,(R (R Z5398 u84 84) u112 112),Z1468,Z1468⟩,⟨(R u43 Z2248 43),Z6362,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3087,Z7492,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z164,Z3506,Z7770,Z164⟩,⟨Z1125,(R (R Z4797 u84 84) u126 126),Z1125,Z1125⟩,⟨Z1779,(R Z5578 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z7044,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z3713,Z359,Z359⟩,⟨Z1204,(R Z4974 u112 112),Z1204,Z1204⟩,⟨(R u70 Z1979 70),(R Z5705 u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2773,(R (R Z7302 u16 16) u18 18),Z2773,Z2773⟩⟩,⟨⟨(R Z590 u16 16),(R Z4114 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1377,(R Z5293 u112 112),Z1377,Z1377⟩,⟨(R Z2100 u112 112),(R Z5821 u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2916,(R Z7402 u18 18),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z805 78),(R Z4546 u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1503,(R (R Z5441 u90 90) u126 126),Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z6586,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),Z7531,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3277 64),Z7619,(R u65 Z26 65)⟩,⟨Z959,Z4596,Z959,Z959⟩,⟨(R u78 Z1553 78),(R Z5486 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6788 u18 18),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,Z7834,(R u65 Z232 65)⟩,⟨Z1152,(R Z4854 u112 112),Z1152,Z1152⟩,⟨Z1858,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1858,Z1858⟩,⟨Z2649,Z7086,Z2649,Z2649⟩⟩,⟨⟨(R u70 Z393 70),Z3793,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1225,(R (R Z5019 u96 96) u126 126),Z1225,Z1225⟩,⟨Z2032,(R Z5754 u96 96),Z2032,Z2032⟩,⟨(R u127 Z2821 127),(R Z7328 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z617,(R Z4330 u96 96),Z617,Z617⟩,⟨Z1413,(R (R Z5338 u84 84) u126 126),Z1413,Z1413⟩,⟨Z2205,(R Z5863 u112 112),Z2205,Z2205⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7432 u18 18),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,Z7657,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1006,(R Z4686 u126 126),Z1006,Z1006⟩,⟨(R u127 Z1614 127),Z5521,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2510 113),Z6820,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z302,Z3615,Z302,Z302⟩,⟨Z1173,(R Z4878 u112 112),Z1173,Z1173⟩,⟨Z1880,(R (R Z5648 u90 90) u126 126),Z1880,Z1880⟩,⟨(R Z2679 u84 84),(R Z7174 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z484 u14 14),Z3835,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1270,(R Z5217 u112 112),Z1270,Z1270⟩,⟨Z2055,(R (R Z5772 u96 96) u126 126),Z2055,Z2055⟩,⟨(R u64 Z2848 64),(R Z7347 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4414 u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1430,(R (R Z5375 u84 84) u96 96),Z1430,Z1430⟩,⟨(R u107 Z2232 107),(R Z6278 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7457 u18 18),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7699,(R u65 Z127 65)⟩,⟨Z1089,(R Z4746 u112 112),Z1089,Z1089⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5556,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6852,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z342,Z3672,Z342,Z342⟩,⟨Z1190,(R (R Z4939 u84 84) u90 90),Z1190,Z1190⟩,⟨(R u109 Z1930 109),(R Z5682 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7232,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),(R Z4012 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1313,(R Z5253 u112 112),Z1313,Z1313⟩,⟨Z2076,(R Z5797 u112 112),Z2076,Z2076⟩,⟨Z2878,(R Z7368 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z749 u16 16),(R Z4494 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1488,(R (R Z5408 u84 84) u112 112),Z1488,Z1488⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3098,Z7503,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z178,Z3521,Z7777,Z178⟩,⟨Z1130,(R Z4811 u126 126),Z1130,Z1130⟩,⟨Z1784,(R Z5584 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7056 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3719,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1208,(R Z4983 u90 90),Z1208,Z1208⟩,⟨(R u70 Z1985 70),(R Z5711 u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(R Z7307 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z596,(R Z4214 u96 96),Z596,Z596⟩,⟨Z1385,(R Z5301 u126 126),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5829 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2930 113),(R Z7407 u18 18),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4558 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,(R Z5452 u126 126),Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R Z6749 u18 18),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3169 64),Z7536,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z3281 64),Z7634,(R u65 Z30 65)⟩,⟨Z981,(R Z4614 u126 126),Z981,Z981⟩,⟨Z1574,Z5495,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6793,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3569,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1157,(R Z4861 u96 96),Z1157,Z1157⟩,⟨Z1864,(R (R Z5627 u90 90) u112 112),Z1864,Z1864⟩,⟨Z2653,Z7116,Z2653,Z2653⟩⟩,⟨⟨Z399,Z3800,Z399,Z399⟩,⟨Z1231,(R Z5037 u112 112),Z1231,Z1231⟩,⟨Z2041,(R Z5758 u96 96),Z2041,Z2041⟩,⟨(R u127 Z2828 127),(R Z7333 u16 16),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4362 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1417,(R (R (R Z5347 u84 84) u90 90) u112 112),Z1417,Z1417⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7438 u18 18),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z7669,(R u65 Z71 65)⟩,⟨(R Z1015 u18 18),(R Z4695 u112 112),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u127 Z1618 127),(R Z5532 u96 96),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2514 113),Z6825,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,⟨Z1178,Z4886,Z1178,Z1178⟩,⟨Z1884,(R Z5661 u126 126),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z7178 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3854,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1280,(R Z5225 u96 96),Z1280,Z1280⟩,⟨Z2059,(R (R Z5777 u96 96) u126 126),Z2059,Z2059⟩,⟨Z2853,(R Z7351 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z4432 u90 90) u96 96),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1449,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1449,Z1449⟩,⟨(R u107 Z2239 107),(R Z6306 u18 18),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3057 64),(R Z7463 u18 18),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨Z146,Z3462,Z7719,Z146⟩,⟨Z1094,(R Z4779 u112 112),Z1094,Z1094⟩,⟨Z1742,(R Z5564 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z346,Z3683,Z346,Z346⟩,⟨Z1194,(R Z4949 u84 84),Z1194,Z1194⟩,⟨Z1946,(R Z5691 u126 126),Z1946,Z1946⟩,⟨Z2754,(R (R Z7294 u16 16) u18 18),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z557 107),Z4036,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1320,(R Z5266 u126 126),Z1320,Z1320⟩,⟨Z2082,(R Z5807 u112 112),Z2082,Z2082⟩,⟨(R Z2887 u128 128),(R Z7386 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z764,(R Z4508 u126 126),Z764,Z764⟩,⟨Z1493,(R (R Z5413 u84 84) u126 126),Z1493,Z1493⟩,⟨(R u107 Z2277 107),Z6430,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3102,Z7510,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z189,Z3538,Z7784,Z189⟩,⟨Z1134,Z4822,Z1134,Z1134⟩,⟨(R u107 Z1815 107),(R Z5595 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7062 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3756,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1212,(R (R Z4989 u90 90) u126 126),Z1212,Z1212⟩,⟨Z1996,(R (R Z5715 u96 96) u126 126),Z1996,Z1996⟩,⟨(R Z2786 u126 126),(R Z7311 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z603,(R Z4234 u112 112),Z603,Z603⟩,⟨Z1391,(R Z5308 u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5841 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7414 u18 18),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4566 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,(R Z5464 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R Z6769 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z7564,Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7588,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R Z4576 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1524,(R Z5469 u96 96),Z1524,Z1524⟩,⟨(R u45 Z2330 45),(R Z6775 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3546,Z7792,Z194⟩,⟨(R u70 Z1140 70),(R Z4831 u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1830 107),(R (R Z5608 u90 90) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R Z7070 u18 18),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z385,Z3762,Z385,Z385⟩,⟨Z1217,(R Z5007 u112 112),Z1217,Z1217⟩,⟨Z2020,(R Z5738 u112 112),Z2020,Z2020⟩,⟨(R Z2811 u63 63),(R Z7318 u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z610,(R (R Z4274 u84 84) u96 96),Z610,Z610⟩,⟨Z1397,(R (R Z5330 u84 84) u96 96),Z1397,Z1397⟩,⟨Z2178,(R Z5848 u126 126),Z2178,Z2178⟩,⟨Z2965,(R Z7423 u18 18),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7647,(R u1 Z39 1)⟩,⟨Z988,(R Z4644 u126 126),Z988,Z988⟩,⟨Z1583,(R Z5504 u126 126),Z1583,Z1583⟩,⟨(R u49 Z2496 49),Z6800,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3578,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1162,(R (R Z4866 u96 96) u126 126),Z1162,Z1162⟩,⟨Z1873,(R (R Z5636 u90 90) u126 126),Z1873,Z1873⟩,⟨Z2665,Z7138,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1250 u84 84),(R Z5052 u126 126),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2048 u111 111),(R Z5764 u96 96),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,(R Z7338 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),(R Z4384 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1423,(R Z5360 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2223 43),Z6182,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3019 43),(R Z7448 u18 18),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z7680,(R u1 Z104 1)⟩,⟨Z1056,(R (R Z4704 u112 112) u126 126),Z1056,Z1056⟩,⟨(R u64 Z1638 64),(R Z5544 u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z3639,Z331,Z331⟩,⟨Z1183,(R Z4895 u112 112),Z1183,Z1183⟩,⟨Z1889,(R (R Z5667 u96 96) u112 112),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7190 u18 18),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R Z1302 u90 90),(R (R Z5237 u90 90) u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2064,(R (R Z5784 u96 96) u126 126),Z2064,Z2064⟩,⟨(R u64 Z2860 64),(R Z7360 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4452 u90 90) u112 112),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R Z5392 u84 84) u112 112),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u43 Z2244 43),(R Z6342 u18 18),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3070 64),(R Z7479 u18 18),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z161,Z3498,Z7742,Z161⟩,⟨Z1110,(R Z4791 u84 84),Z1110,Z1110⟩,⟨Z1772,Z5573,Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z351,Z3707,Z351,Z351⟩,⟨Z1201,(R Z4961 u112 112),Z1201,Z1201⟩,⟨(R Z1967 u6 6),(R Z5699 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,(R (R Z7299 u16 16) u18 18),Z2764,Z2764⟩⟩,⟨⟨(R Z586 u16 16),Z4088,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1360,(R Z5274 u96 96),Z1360,Z1360⟩,⟨(R Z2096 u112 112),(R Z5818 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2892 u128 128),(R Z7398 u18 18),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4534 u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1499,(R Z5432 u90 90),Z1499,Z1499⟩,⟨(R u45 Z2305 45),Z6478,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7526,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u111 111) 127),Z7600,(R u65 Z23 65)⟩,⟨Z941,(R (R Z4584 u96 96) u126 126),Z941,Z941⟩,⟨Z1532,(R Z5476 u112 112),Z1532,Z1532⟩,⟨(R u45 Z2335 45),(R Z6784 u18 18),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3555,Z7819,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1149,(R Z4844 u112 112),Z1149,Z1149⟩,⟨Z1850,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1850,Z1850⟩,⟨Z2628,(R Z7076 u18 18),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z390 70),Z3769,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1221,(R (R Z5016 u96 96) u112 112),Z1221,Z1221⟩,⟨Z2026,(R (R Z5745 u112 112) u126 126),Z2026,Z2026⟩,⟨(R u127 Z2818 127),(R Z7324 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z614,(R (R Z4296 u84 84) u112 112),Z614,Z614⟩,⟨Z1410,(R (R Z5335 u84 84) u112 112),Z1410,Z1410⟩,⟨Z2202,(R (R Z5855 u112 112) u126 126),Z2202,Z2202⟩,⟨Z2975,(R Z7428 u18 18),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,Z7654,(R u65 Z64 65)⟩,⟨Z997,(R Z4668 u126 126),Z997,Z997⟩,⟨Z1610,(R (R Z5516 u90 90) u112 112),Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6810,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3595,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1166,Z4872,Z1166,Z1166⟩,⟨Z1877,(R (R Z5643 u90 90) u112 112),Z1877,Z1877⟩,⟨(R Z2676 u84 84),Z7142,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1254,(R (R Z5203 u84 84) u112 112),Z1254,Z1254⟩,⟨Z2052,(R (R Z5769 u96 96) u112 112),Z2052,Z2052⟩,⟨(R u64 Z2845 64),(R Z7343 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4402 u112 112),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1427,(R (R Z5371 u84 84) u126 126),Z1427,Z1427⟩,⟨(R u107 Z2228 107),(R Z6238 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),(R Z7454 u18 18),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z7693,(R u65 Z118 65)⟩,⟨Z1068,(R Z4724 u126 126),Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5548 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z6849,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z336,Z3654,Z336,Z336⟩,⟨Z1187,(R Z4901 u126 126),Z1187,Z1187⟩,⟨Z1913,(R Z5675 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2725 113),(R Z7196 u18 18),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3986 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1308,(R (R Z5245 u90 90) u126 126),Z1308,Z1308⟩,⟨Z2068,Z5792,Z2068,Z2068⟩,⟨Z2872,(R Z7365 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4464 u90 90) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1471,(R (R Z5401 u84 84) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z6366,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3092,Z7499,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z165,Z3510,Z7771,Z165⟩,⟨(R u70 Z1127 70),(R Z4803 u96 96),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1780,(R (R Z5579 u112 112) u126 126),Z1780,Z1780⟩,⟨Z2574,(R (R Z7053 u16 16) u18 18),Z2574,Z2574⟩⟩,⟨⟨Z360,Z3715,Z360,Z360⟩,⟨Z1205,Z4975,Z1205,Z1205⟩,⟨Z1981,(R Z5708 u96 96),Z1981,Z1981⟩,⟨Z2776,(R (R Z7303 u16 16) u18 18),Z2776,Z2776⟩⟩,⟨⟨(R Z591 u16 16),(R Z4116 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1381,Z5295,Z1381,Z1381⟩,⟨(R Z2101 u112 112),(R Z5823 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2921 113),(R Z7403 u18 18),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z808,(R Z4548 u126 126),Z808,Z808⟩,⟨Z1506,(R Z5444 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2311 45),Z6590,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),Z7532,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3278 64),Z7628,(R u65 Z27 65)⟩,⟨Z960,Z4600,Z960,Z960⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5489 u112 112),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6789 u18 18),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,Z7837,(R u65 Z233 65)⟩,⟨Z1153,(R Z4857 u126 126),Z1153,Z1153⟩,⟨Z1859,(R (R Z5620 u90 90) u112 112),Z1859,Z1859⟩,⟨Z2650,Z7098,Z2650,Z2650⟩⟩,⟨⟨(R u70 Z394 70),Z3794,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1226,(R Z5024 u112 112),Z1226,Z1226⟩,⟨Z2034,(R Z5755 u96 96),Z2034,Z2034⟩,⟨(R u127 Z2822 127),(R Z7329 u16 16),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z618,(R Z4332 u96 96),Z618,Z618⟩,⟨Z1414,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1414,Z1414⟩,⟨Z2206,(R (R Z5864 u112 112) u126 126),Z2206,Z2206⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7434 u18 18),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,Z7658,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1007,(R Z4688 u126 126),Z1007,Z1007⟩,⟨Z1615,(R Z5522 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2511 113),Z6821,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3616,Z308,Z308⟩,⟨Z1175,Z4879,Z1175,Z1175⟩,⟨Z1881,(R (R Z5650 u90 90) u126 126),Z1881,Z1881⟩,⟨(R Z2680 u84 84),(R Z7175 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u78 Z486 78),Z3847,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1275,(R Z5220 u126 126),Z1275,Z1275⟩,⟨Z2056,(R (R Z5774 u96 96) u112 112),Z2056,Z2056⟩,⟨(R u64 Z2849 64),(R Z7348 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4416 u126 126),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1431,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2233 107),(R Z6286 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7458 u18 18),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z7706,(R u65 Z128 65)⟩,⟨Z1090,(R Z4749 u126 126),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5557 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),Z6853,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3675,Z343,Z343⟩,⟨Z1191,(R Z4940 u84 84),Z1191,Z1191⟩,⟨(R u109 Z1931 109),Z5684,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,Z7234,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z551 107),Z4018,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1314,(R Z5256 u126 126),Z1314,Z1314⟩,⟨Z2078,Z5798,Z2078,Z2078⟩,⟨Z2879,(R Z7373 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z750,(R Z4496 u112 112),Z750,Z750⟩,⟨Z1489,(R (R Z5409 u84 84) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2271 107),Z6410,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3099 u128 128),Z7506,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z182,Z3522,Z7779,Z182⟩,⟨(R u70 Z1131 70),(R Z4816 u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u43 Z1789 43),(R (R Z5588 u90 90) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z7057 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z376 u6 6),Z3721,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1209,(R Z4985 u90 90),Z1209,Z1209⟩,⟨(R u70 Z1988 70),(R (R Z5712 u96 96) u112 112),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2783,(R Z7308 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z597,(R Z4216 u96 96),Z597,Z597⟩,⟨Z1387,(R Z5303 u112 112),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5830 u112 112) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7408 u18 18),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,(R Z5454 u96 96),Z1515,Z1515⟩,⟨(R u109 Z2316 109),Z6758,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3171 64),Z7542,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3282 64),Z7637,(R u65 Z31 65)⟩,⟨(R Z983 u84 84),(R Z4616 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1575,(R Z5497 u126 126),Z1575,Z1575⟩,⟨(R Z2457 u16 16),Z6794,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3570,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1158,(R Z4862 u96 96),Z1158,Z1158⟩,⟨Z1866,(R Z5629 u90 90),Z1866,Z1866⟩,⟨Z2654,Z7118,Z2654,Z2654⟩⟩,⟨⟨Z404,Z3810,Z404,Z404⟩,⟨Z1237,(R Z5040 u126 126),Z1237,Z1237⟩,⟨(R Z2043 u111 111),(R (R Z5759 u96 96) u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2830 127),(R Z7334 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4364 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,(R (R Z5349 u84 84) u90 90),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z6114,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7440 u18 18),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z7674,Z88⟩,⟨Z1042,(R Z4696 u112 112),Z1042,Z1042⟩,⟨(R Z1619 u96 96),(R Z5537 u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2515 113),Z6827,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3632,Z320,Z320⟩,⟨Z1179,(R Z4887 u126 126),Z1179,Z1179⟩,⟨Z1885,(R Z5663 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2700 49),(R Z7179 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3861,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1292,(R Z5230 u112 112),Z1292,Z1292⟩,⟨Z2060,(R (R Z5779 u96 96) u112 112),Z2060,Z2060⟩,⟨(R u64 Z2854 64),(R Z7353 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4436 u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z5382 u84 84),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2240 107),(R Z6310 u18 18),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3063 64),(R Z7464 u18 18),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z152,Z3463,Z7733,Z152⟩,⟨Z1095,Z4781,Z1095,Z1095⟩,⟨Z1754,(R Z5567 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3684,Z347,Z347⟩,⟨Z1196,(R (R Z4950 u84 84) u126 126),Z1196,Z1196⟩,⟨Z1949,(R Z5693 u112 112),Z1949,Z1949⟩,⟨Z2755,(R (R Z7295 u16 16) u18 18),Z2755,Z2755⟩⟩,⟨⟨(R u107 Z558 107),(R Z4042 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1323,(R Z5270 u96 96),Z1323,Z1323⟩,⟨Z2085,(R Z5808 u112 112),Z2085,Z2085⟩,⟨(R Z2888 u128 128),(R Z7388 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z767,(R Z4514 u96 96),Z767,Z767⟩,⟨Z1494,(R (R Z5415 u84 84) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2278 107),Z6434,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3103 u128 128),Z7512,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3539,Z7785,(R Z190 u84 84)⟩,⟨(R u70 Z1135 70),Z4823,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u107 Z1818 107),(R (R Z5596 u90 90) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7063 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3758,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1213,(R Z4992 u96 96),Z1213,Z1213⟩,⟨Z2003,(R Z5723 u126 126),Z2003,Z2003⟩,⟨Z2787,(R Z7313 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z4236 u112 112),Z605,Z605⟩,⟨Z1392,(R Z5310 u126 126),Z1392,Z1392⟩,⟨Z2155,(R Z5843 u112 112),Z2155,Z2155⟩,⟨Z2958,(R Z7415 u18 18),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4568 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,(R Z5465 u96 96),Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R Z6770 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z7569,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7595,(R u65 Z20 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4578 u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1526,(R Z5470 u96 96),Z1526,Z1526⟩,⟨(R u45 Z2331 45),(R Z6779 u18 18),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3547,Z7797,(R u1 Z206 1)⟩,⟨(R u70 Z1141 70),(R (R Z4833 u90 90) u112 112),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1833,(R (R Z5609 u90 90) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z7072 u18 18),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨Z1218,(R Z5010 u126 126),Z1218,Z1218⟩,⟨Z2021,(R Z5741 u126 126),Z2021,Z2021⟩,⟨(R Z2812 u63 63),(R Z7320 u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z611,(R (R Z4276 u84 84) u96 96),Z611,Z611⟩,⟨Z1398,(R Z5331 u84 84),Z1398,Z1398⟩,⟨Z2195,(R Z5850 u126 126),Z2195,Z2195⟩,⟨Z2968,(R Z7424 u18 18),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,Z7650,(R u1 Z44 1)⟩,⟨Z994,(R Z4654 u112 112),Z994,Z994⟩,⟨Z1584,(R Z5506 u126 126),Z1584,Z1584⟩,⟨(R u49 Z2503 49),Z6801,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3589,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1163,Z4868,Z1163,Z1163⟩,⟨Z1874,(R (R Z5638 u90 90) u112 112),Z1874,Z1874⟩,⟨Z2666,Z7139,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1251 u96 96),(R Z5054 u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2049,(R Z5765 u96 96),Z2049,Z2049⟩,⟨Z2841,(R Z7339 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z660 109),Z4388,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1424,(R (R Z5361 u84 84) u126 126),Z1424,Z1424⟩,⟨(R u43 Z2224 43),(R (R Z6233 u16 16) u18 18),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),(R Z7449 u18 18),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,Z7682,(R u65 Z115 65)⟩,⟨Z1057,(R Z4714 u126 126),Z1057,Z1057⟩,⟨(R u64 Z1640 64),(R Z5545 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2520 113),Z6842,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z333,Z3641,Z333,Z333⟩,⟨Z1184,(R (R Z4896 u112 112) u126 126),Z1184,Z1184⟩,⟨Z1890,(R Z5668 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7191 u18 18),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3878,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1304 u90 90),(R Z5241 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2065,(R (R Z5786 u96 96) u126 126),Z2065,Z2065⟩,⟨Z2867,(R Z7362 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z720 78),(R Z4456 u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1466,(R Z5393 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z6350,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3080,(R Z7480 u18 18),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z162,Z3500,Z7746,Z162⟩,⟨Z1122,(R (R Z4794 u84 84) u112 112),Z1122,Z1122⟩,⟨Z1774,(R Z5575 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6879,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z352,Z3708,Z352,Z352⟩,⟨Z1202,(R Z4964 u126 126),Z1202,Z1202⟩,⟨(R u70 Z1973 70),(R (R Z5700 u112 112) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2770,(R (R Z7300 u16 16) u18 18),Z2770,Z2770⟩⟩,⟨⟨(R Z587 u16 16),(R Z4102 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1362,(R (R Z5275 u96 96) u126 126),Z1362,Z1362⟩,⟨(R Z2097 u112 112),Z5819,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2893,(R Z7399 u18 18),Z2893,Z2893⟩⟩,⟨⟨(R Z776 u111 111),(R Z4536 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,(R (R Z5433 u90 90) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2308 45),Z6550,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7527,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3275 64),Z7602,(R u65 Z24 65)⟩,⟨Z957,Z4590,Z957,Z957⟩,⟨Z1534,(R Z5479 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2337 45),(R Z6785 u18 18),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3557,Z7820,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1150,(R Z4847 u126 126),Z1150,Z1150⟩,⟨Z1853,(R (R Z5613 u90 90) u96 96),Z1853,Z1853⟩,⟨Z2636,(R Z7077 u18 18),Z2636,Z2636⟩⟩,⟨⟨(R u70 Z391 70),Z3773,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1223,(R Z5017 u96 96),Z1223,Z1223⟩,⟨Z2028,(R Z5748 u126 126),Z2028,Z2028⟩,⟨Z2819,(R Z7325 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z615,(R (R Z4306 u84 84) u126 126),Z615,Z615⟩,⟨Z1411,(R Z5336 u84 84),Z1411,Z1411⟩,⟨Z2203,(R Z5858 u126 126),Z2203,Z2203⟩,⟨Z2986,(R Z7429 u18 18),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,Z7655,(R u65 Z65 65)⟩,⟨Z998,(R Z4676 u112 112),Z998,Z998⟩,⟨(R u127 Z1611 127),(R Z5517 u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3613,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1167,(R Z4874 u126 126),Z1167,Z1167⟩,⟨Z1878,(R (R Z5644 u90 90) u112 112),Z1878,Z1878⟩,⟨(R Z2677 u84 84),Z7143,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z463,Z3825,Z463,Z463⟩,⟨Z1255,(R (R Z5206 u84 84) u126 126),Z1255,Z1255⟩,⟨Z2053,(R Z5770 u96 96),Z2053,Z2053⟩,⟨Z2846,(R Z7344 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4404 u112 112),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1428,(R (R Z5373 u84 84) u96 96),Z1428,Z1428⟩,⟨(R u107 Z2229 107),(R Z6242 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7455 u18 18),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,Z7694,(R u65 Z125 65)⟩,⟨Z1070,Z4737,Z1070,Z1070⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5549 u96 96) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3670,Z340,Z340⟩,⟨Z1188,(R Z4932 u112 112),Z1188,Z1188⟩,⟨(R u109 Z1918 109),Z5677,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z7198 u18 18),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3996,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1310,Z5247,Z1310,Z1310⟩,⟨Z2069,Z5793,Z2069,Z2069⟩,⟨Z2873,(R Z7366 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z747 u16 16),(R Z4474 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1477,(R (R Z5403 u84 84) u112 112),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z6386,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3093,Z7501,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z172,Z3517,Z7774,Z172⟩,⟨Z1128,(R Z4808 u112 112),Z1128,Z1128⟩,⟨Z1781,Z5581,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7054 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3716,Z363,Z363⟩,⟨Z1206,(R Z4977 u126 126),Z1206,Z1206⟩,⟨(R u70 Z1982 70),(R Z5709 u96 96),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2779,(R (R Z7304 u16 16) u18 18),Z2779,Z2779⟩⟩,⟨⟨Z593,Z4200,Z593,Z593⟩,⟨Z1382,(R Z5296 u126 126),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5826 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7405 u18 18),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4554 u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1507,Z5448,Z1507,Z1507⟩,⟨(R u45 Z2312 45),(R Z6733 u18 18),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3160 64),Z7533,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3279 64),Z7630,(R u65 Z28 65)⟩,⟨Z962,(R Z4604 u112 112),Z962,Z962⟩,⟨Z1572,(R Z5492 u126 126),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6790 u18 18),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3563,Z7838,(R u65 Z237 65)⟩,⟨Z1154,(R Z4859 u96 96),Z1154,Z1154⟩,⟨Z1862,(R (R Z5623 u90 90) u126 126),Z1862,Z1862⟩,⟨Z2651,Z7108,Z2651,Z2651⟩⟩,⟨⟨(R u70 Z395 70),Z3795,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1227,(R Z5027 u126 126),Z1227,Z1227⟩,⟨Z2035,(R (R Z5756 u96 96) u112 112),Z2035,Z2035⟩,⟨Z2823,(R Z7330 u16 16),Z2823,Z2823⟩⟩,⟨⟨(R u45 Z634 45),(R Z4350 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1415,(R (R Z5343 u84 84) u90 90),Z1415,Z1415⟩,⟨(R u43 Z2210 43),(R (R Z5866 u112 112) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2996 u90 90),(R Z7435 u18 18),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,Z7663,(R u65 Z69 65)⟩,⟨Z1008,(R Z4693 u112 112),Z1008,Z1008⟩,⟨(R u127 Z1616 127),(R Z5527 u112 112),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2512 113),Z6823,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3618,Z309,Z309⟩,⟨Z1176,(R Z4884 u112 112),Z1176,Z1176⟩,⟨Z1882,(R Z5653 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z7176 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3848,Z489,Z489⟩,⟨Z1278,Z5223,Z1278,Z1278⟩,⟨Z2057,(R Z5775 u96 96),Z2057,Z2057⟩,⟨(R u64 Z2851 64),(R Z7349 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4422 u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1432,(R (R Z5378 u84 84) u96 96),Z1432,Z1432⟩,⟨(R u107 Z2234 107),(R Z6298 u18 18),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),(R Z7459 u18 18),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z7708,(R u65 Z130 65)⟩,⟨Z1091,(R Z4768 u84 84),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5561 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6854,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z344,Z3680,Z344,Z344⟩,⟨Z1192,(R (R Z4942 u84 84) u96 96),Z1192,Z1192⟩,⟨Z1939,(R Z5685 u126 126),Z1939,Z1939⟩,⟨Z2749,Z7263,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z554 107),(R Z4030 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1317,(R Z5258 u96 96),Z1317,Z1317⟩,⟨Z2079,(R Z5800 u126 126),Z2079,Z2079⟩,⟨Z2882,(R Z7377 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z755,Z4502,Z755,Z755⟩,⟨Z1490,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z6414,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3100 u128 128),Z7507,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z185,Z3524,Z7782,Z185⟩,⟨Z1132,Z4817,Z1132,Z1132⟩,⟨(R u43 Z1802 43),(R Z5592 u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2591 49),(R Z7058 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3733,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1210,(R (R Z4986 u90 90) u112 112),Z1210,Z1210⟩,⟨(R u70 Z1989 70),(R Z5713 u96 96),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2784 u126 126),(R Z7309 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨Z1388,(R Z5304 u112 112),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5833 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7411 u18 18),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4562 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,(R Z5459 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u18 18),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3173 64),Z7546,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3283 64),Z7643,(R u65 Z32 65)⟩,⟨(R Z984 u84 84),Z4624,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1577,(R Z5499 u112 112),Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z6796,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3572,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1159,(R (R Z4863 u96 96) u112 112),Z1159,Z1159⟩,⟨Z1867,(R (R Z5630 u90 90) u126 126),Z1867,Z1867⟩,⟨Z2659,Z7119,Z2659,Z2659⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨Z1243,(R Z5042 u112 112),Z1243,Z1243⟩,⟨(R Z2044 u111 111),(R Z5761 u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2831 127),(R Z7335 u16 16),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4370 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1419,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z6118,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3002 43),(R Z7442 u18 18),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,Z7676,(R u1 Z89 1)⟩,⟨Z1045,(R Z4698 u112 112),Z1045,Z1045⟩,⟨(R u64 Z1629 64),(R Z5540 u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3633,Z321,Z321⟩,⟨Z1180,(R Z4889 u112 112),Z1180,Z1180⟩,⟨Z1886,(R Z5664 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z7183 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨Z1293,Z5232,Z1293,Z1293⟩,⟨Z2061,(R (R Z5780 u96 96) u112 112),Z2061,Z2061⟩,⟨(R u64 Z2855 64),(R Z7354 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4442 u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R Z5383 u84 84),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6313 u18 18),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3065 64),(R Z7468 u18 18),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z158,Z3464,Z7736,Z158⟩,⟨Z1097,(R Z4782 u126 126),Z1097,Z1097⟩,⟨Z1755,Z5569,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,Z3686,Z348,Z348⟩,⟨Z1197,Z4954,Z1197,Z1197⟩,⟨Z1955,Z5695,Z1955,Z1955⟩,⟨Z2756,(R (R Z7296 u16 16) u18 18),Z2756,Z2756⟩⟩,⟨⟨Z559,(R Z4044 u126 126),Z559,Z559⟩,⟨Z1326,(R Z5271 u96 96),Z1326,Z1326⟩,⟨Z2087,(R (R Z5809 u112 112) u126 126),Z2087,Z2087⟩,⟨Z2889,(R Z7390 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R Z772 u111 111),(R Z4516 u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1496,(R Z5421 u96 96),Z1496,Z1496⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3104 u128 128),Z7513,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3540,Z7787,(R Z191 u84 84)⟩,⟨Z1136,(R Z4824 u126 126),Z1136,Z1136⟩,⟨(R u107 Z1819 107),(R (R Z5598 u90 90) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7064 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3759,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1214,(R Z4997 u112 112),Z1214,Z1214⟩,⟨Z2006,(R Z5730 u126 126),Z2006,Z2006⟩,⟨Z2797,(R Z7314 u16 16),Z2797,Z2797⟩⟩,⟨⟨Z607,(R Z4246 u126 126),Z607,Z607⟩,⟨Z1393,(R (R Z5317 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2175,(R Z5844 u112 112),Z2175,Z2175⟩,⟨Z2959,(R Z7417 u18 18),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4570 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1520,(R Z5466 u96 96),Z1520,Z1520⟩,⟨(R u109 Z2326 109),(R Z6772 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3250 127),Z7571,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31040 ok31040)
