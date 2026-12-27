import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 123155503644696) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862567473) (lf 950356289538883622) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778560549) (lf 9445669804630327558180) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 3244399) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060971) (lf 139648580960286) (lf 61026184060971) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 7231763262812585050120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639370194860933164) (lf 8707800044979138199594) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3422724115) (lf 783713199668314128) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 7084369475098456277038) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159329751244) (lf 8707908112678497615880) (lf 123159329751244) (lf 123159329751244)) (node (lf 70926621122665) (lf 1153035862406725688) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2080579601) (lf 1117015860944044048) (lf 2080579601) (lf 2080579601)) (node (lf 94298575369917379513745432) (lf 113262583201856) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007699) (lf 81367887446036) (lf 1007699) (lf 1007699)) (lf 17249018081))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957412) (lf 7084324430306089467934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1613893) (lf 1071972721200316458) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 936839987327336486) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171595) (lf 3219847) (lf 1171595) (lf 1171595)) (node (lf 61027123585039) (lf 1144006672784982056) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124504285802504266) (lf 9445471630853560107016) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773485263) (lf 96761184485424) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 1008898681950502928) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538930286629) (lf 9150593962542034059310) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 747675607495917582) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956185305) (lf 1153029265336860732) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 55528894308389) (lf 9371657641756916432920) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816283967642) (lf 136353133035596) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321741) (lf 747687701855387684) (lf 6510321741) (lf 6510321741)) (lf 3211529))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 837765199746654346) (lf 10603626526) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893181639) (lf 1071972721602969648) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004648) (lf 792726996932493354) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 25840603766799) (lf 13087473688) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 112161460944936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929432590) (lf 792708305234821128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 9003074054247129382960) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 1144009971319816208) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 15033172020) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 1098956382189092878) (lf 2023635) (lf 2023635)) (node (lf 16846315707) (lf 936856480001851454) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811120682653817520134) (lf 9150359763266782461976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 1004417075240370184) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668568) (lf 792723698397610020) (lf 140752589668568) (lf 140752589668568)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865974057410602) (lf 7600923336363444011038) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 57729796874249) (lf 130856849883196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020815994978472) (lf 93462649602090) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 783713206178758790) (lf 15033983072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783081) (lf 100067101294636) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523155985) (lf 936823494652952584) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523817079) (lf 1153019369732161586) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 918839882200645648) (lf 1269899) (lf 1269899)) (node (lf 35737953558569) (lf 7822284280641524072506) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 9002749779680795328532) (lf 5973286937) (lf 5973286937)) (lf 141304358953199)) (node (node (lf 26940786663461) (lf 8264979098121896673304) (lf 26940786663461) (lf 26940786663461)) (node (lf 96111964126363120197550110) (lf 950352990869733412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1990887) (lf 1098968476816965668) (lf 1990887) (lf 1990887)) (lf 3244331)))) (node (node (node (node (lf 90119) (lf 3211577) (lf 90119) (lf 90119)) (node (lf 89464347826477860678565896) (lf 6420223629252828135454) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8657575993) (lf 950356289807319082) (lf 8657575993) (lf 8657575993)) (node (lf 15638241445) (lf 9445795905419894161444) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3195253) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637904994319) (lf 94569274638376) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443753096) (lf 7674512142180183867400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194458083372) (lf 9003056036550084984874) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 12013723795) (lf 864777994168942608) (lf 12013723795) (lf 12013723795)) (node (lf 133053390676114) (lf 8264979110216524578862) (lf 133053390676114) (lf 133053390676114)) (node (lf 1745107) (lf 666610814203101198) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445950943320) (lf 107756703432764) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509813777) (lf 6198817661073102192664) (lf 6509813777) (lf 6509813777)) (node (lf 94300641436780481642561560) (lf 9150593972437638709312) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 104576584825608356753915930) (lf 882786895388966932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157564758855778496))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915941000) (lf 7822194193255813709854) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 97926681115943859833552900) (lf 116010288349232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 882796790993616934) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 9371765736944066543656) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 7674593206973476683784) (lf 13758980293) (lf 13758980293)) (node (lf 131407143362735) (lf 1062946276330930224) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 2080579607) (lf 94561490010128) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864357) (lf 9372062977818008420398) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 8560054940210190172174) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933528) (lf 1098992666072973372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 7084306412609045069848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126002723126591642) (lf 139651802185806) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1040479) (lf 8560036937906308562980) (lf 1040479) (lf 1040479)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 100066161770526) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13893165191) (lf 122607492382770) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757233557544) (lf 8560081977201117233194) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81604190059559036492267526) (lf 92363473453096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 136350717116456) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858267791) (lf 8560081958509419560968) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 936846584397103154) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3825410057) (lf 123151745187856) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8264979114614571089974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826967) (lf 7674728318260832927758) (lf 1826967) (lf 1826967)) (node (lf 16846332141) (lf 1062977062656868414) (lf 16846332141) (lf 16846332141))) (node (node (lf 127005338443943) (lf 95667712540696) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956079) (lf 1004399483456716814) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 8707655926492527198244) (lf 876645) (lf 876645)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 9150449838557864919070) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 140746079068220) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 1062942977796046890) (lf 7449960491) (lf 7449960491))) (node (node (lf 927837191354310790) (lf 756688302966505488) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105564995961000) (lf 9150422824656682041388) (lf 105564995961000) (lf 105564995961000)) (node (lf 53331750395977) (lf 1098953083654209544) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130803) (lf 114354578489400) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550660251) (lf 1116998268757737488) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136297) (lf 109963645616186) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 6494019607249497178132) (lf 16711885013) (lf 16711885013)) (lf 1153061708850118878)) (node (node (lf 31339370061863) (lf 7822284261949826400280) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356260913) (lf 116009483042852) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990851) (lf 936838887815741476) (lf 1990851) (lf 1990851)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 7822176178857304195102) (lf 97318121824393) (lf 97318121824393)) (node (lf 17181450416) (lf 116009885728810) (lf 17181450416) (lf 17181450416)) (node (lf 16443547845) (lf 7231889380094826070054) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3375481) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 95668786282536) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 738665109437841416) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 801737494453698608) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 1008893184392282128) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 738668407972724750) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 130849266188348) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6510092313) (lf 6862900447727854010392) (lf 6510092313) (lf 6510092313)) (node (lf 33539064487979) (lf 112163608428616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 1071938082557100052) (lf 1728715) (lf 1728715)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 6715398556030482104350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111478853765) (lf 950367285326413872) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1071947978161750054) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 7379562412976084877352) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513101) (lf 765686707202113544) (lf 15906513101) (lf 15906513101)) (node (lf 1076488969238724782) (lf 936845484885524528) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671562903) (lf 918828887084204048) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299797) (lf 1116992771199516724) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 801718803024461838) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 1099005860212703292) (lf 8523833403) (lf 8523833403))) (node (node (lf 94569275629700) (lf 9371702677753190219800) (lf 94569275629700) (lf 94569275629700)) (node (lf 35738221977645) (lf 139653010145376) (lf 35738221977645) (lf 35738221977645)) (node (lf 2089183) (lf 765702100633337892) (lf 2089183) (lf 2089183)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416811) (lf 7527109338470707314718) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 14965784636) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 801734196187250730) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044522893318) (lf 878307491996762156) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416572945) (lf 95669054717996) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 7674647250169005228040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724904574675183108148) (lf 882803388063383602) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972861642219094152) (lf 1008906378532012048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135252212596902) (lf 9150449851752004452406) (lf 135252212596902) (lf 135252212596902)) (node (lf 9076798002143725928598) (lf 6272631656766815633428) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16779215084) (lf 9003074065242245660740) (lf 16779215084) (lf 16779215084))) (node (node (lf 127005875364007) (lf 1008889885857579032) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 116008006696974) (lf 69823216705591) (lf 69823216705591)) (node (lf 843843) (lf 7674647265562168016932) (lf 843843) (lf 843843)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 113260301500446) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 1071979320820219984) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 882798990016888874) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473615) (lf 864774695634010128) (lf 3288473615) (lf 3288473615)) (node (lf 32439284424723) (lf 112161729380396) (lf 32439284424723) (lf 32439284424723)) (node (lf 12396576851988690042896) (lf 1071931485487349768) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783987) (lf 134148203708472) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261716) (lf 1117002666804314128) (lf 1261716) (lf 1261716)) (node (lf 66524816023605) (lf 123157785346106) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272217) (lf 8781415872393642328084) (lf 15101272217) (lf 15101272217)) (lf 70927023808577)) (node (node (lf 57728185999399) (lf 9371810764144247308312) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592313) (lf 122606552858660) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 1098968476816998436) (lf 7852597349) (lf 7852597349)) (lf 3326257)))) (node (node (node (node (lf 1138823) (lf 3277119) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 6420241643651337650206) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 950373881993625642) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 792724797909237798) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652502148) (lf 3473785) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 900812289283096616) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634004080183119200394) (lf 7674584199774221926408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 1044931877552980016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876947) (lf 783718697226534928) (lf 10268876947) (lf 10268876947)) (node (lf 64325524299827) (lf 112161863598126) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 8560027918612425900046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956300009) (lf 1044942872669356092) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 352291) (lf 7822131139562495524888) (lf 352291) (lf 352291)) (node (lf 94905178124558541550665754) (lf 136352864600136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 9002947938064399990804) (lf 1663131) (lf 1663131)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 95668115193886) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412634141899923931268) (lf 1044951123838697520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8707745999584586399782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1679493) (lf 548880) (lf 1679493) (lf 1679493)) (node (lf 1071953480082866342) (lf 109962437656616) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 61028331806735) (lf 8560054936911655288840) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 8707746005082144538672) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 819750793317302288) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930803) (lf 1116998268757737524) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777863) (lf 936826793187835918) (lf 1777863) (lf 1777863)) (node (lf 2056379) (lf 1153051255569743932) (lf 2056379) (lf 2056379))) (node (node (lf 125355869642884) (lf 7379472332187444281368) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738356244535) (lf 1004399483054063624) (lf 35738356244535) (lf 35738356244535)) (node (lf 106390194929471084095537232) (lf 8707628904894762926116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 102265185058846) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 129749620514876) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 936842186350592042) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 96217938911367) (lf 1597492) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132681310224) (lf 11543150636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8781650092016033906830) (lf 1062924286098341896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1098976173398392882) (lf 16712114405) (lf 16712114405))) (node (node (lf 118757524668552) (lf 1008908577555300368) (lf 118757524668552) (lf 118757524668552)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 738671706776043540) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 1035923583082487942) (lf 8264961083723387158552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638307647519) (lf 950356288330924052) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 90164114685988) (lf 1925349) (lf 1925349)) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 1099008066416705644) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 7674728333653995716650) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 1116976278524854288) (lf 5435957257) (lf 5435957257)) (node (lf 92487031319405306755432466) (lf 136350985551916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 8707800026287440527368) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 1062957271447273528) (lf 16577781943) (lf 16577781943))) (node (node (lf 122056462254230) (lf 13825064976) (lf 122056462254230) (lf 122056462254230)) (node (lf 35737953443865) (lf 8265042170506912530496) (lf 35737953443865) (lf 35737953443865)) (node (lf 778333) (lf 801722101559345172) (lf 778333) (lf 778333)) (lf 17249067233)) (node (node (lf 57727649128485) (lf 9371846792941266337816) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010417) (lf 1062972118612672548) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 8560172045895129923620) (lf 7315693637) (lf 7315693637)) (lf 3277107))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 90117) (lf 90117)) (node (lf 57728186064937) (lf 9150593950447406153752) (lf 57728186064937) (lf 57728186064937)) (node (lf 8657575997) (lf 116009617293350) (lf 8657575997) (lf 8657575997)) (node (lf 15906709733) (lf 8707908128071660404772) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994343) (lf 774711498374479912) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 7674485120582419595272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 9445669807928862441514) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 86864908501008) (lf 10134659219) (lf 10134659219)) (node (lf 102266796662930) (lf 8264961095818015064110) (lf 102266796662930) (lf 102266796662930)) (node (lf 123159329751240) (lf 9445777875628221857800) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926621122617) (lf 1062977062656868408) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 4362330137) (lf 1144037459110920208) (lf 4362330137) (lf 4362330137)) (node (lf 94300641436780481776877608) (lf 8265096213702441074752) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 679963) (lf 936830091722686484) (lf 679963) (lf 679963)) (lf 17249018049))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 7379472335485979164702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 1098994318964588586) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1044926379994841126) (lf 7986798631) (lf 7986798631))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 97318524510375) (lf 6863008542915004121128) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504260) (lf 6272640657369000624136) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140203773485231) (lf 882802288551755824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295408773) (lf 11274616848) (lf 14295408773) (lf 14295408773)) (node (lf 33538930286613) (lf 9371954891426951331886) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070630109380) (lf 8707610878401625505806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 1044949469739221052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88253503491431971867082756) (lf 6420223625954293252120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 137451504287914) (lf 139651667968076) (lf 137451504287914) (lf 137451504287914)) (node (lf 6241820749) (lf 747687702123823140) (lf 6241820749) (lf 6241820749)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064430763) (lf 6863008537417445982238) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15503794375) (lf 1098994319367241776) (lf 15503794375) (lf 15503794375)) (node (lf 13282128667113555558440) (lf 792726997066711082) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 878296495940796446) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 113260972589096) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 792708305369038856) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 9445795912016963928112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 100059182432272) (lf 1677893641) (lf 1677893641)) (node (lf 34638307581975) (lf 16643981364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728663) (lf 1152999578522845198) (lf 1728663) (lf 1728663)) (node (lf 16846250171) (lf 1062957271447273534) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811120685952352403462) (lf 9371720692151699734552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 1062965519663857672) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668560) (lf 792723698531827748) (lf 140752589668560) (lf 140752589668560)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 7822284265248361283614) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 134154579509308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 882798990016872490) (lf 1925227) (lf 1925227))) (node (node (lf 927828394254614662) (lf 16644595832) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 9371765739143089799212) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 1044909887320457224) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 9445831941913494585394) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 927847081589604368) (lf 1532059) (lf 1532059)) (node (lf 35737953558553) (lf 8265006138411358617658) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 9445471637450629873684) (lf 8120901657) (lf 8120901657)) (lf 9445881521099734106334)) (node (node (lf 31338833174565) (lf 102264782405656) (lf 31338833174565) (lf 31338833174565)) (node (lf 96114251527134608856891438) (lf 1004396186398179364) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1892547) (lf 1153011673150717988) (lf 1892547) (lf 1892547)) (lf 3260715)))) (node (node (node (node (lf 155655) (lf 3277113) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 6862945487022662680606) (lf 97318121824421) (lf 97318121824421)) (node (lf 8657575985) (lf 1004399485335765034) (lf 8657575985) (lf 8657575985)) (node (lf 16443613413) (lf 9445831934216913190948) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111941) (lf 3277173) (lf 110512261111941) (lf 110512261111941)) (node (lf 61027123601455) (lf 6715398561528040243240) (lf 61027123601455) (lf 61027123601455)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 8781713122063677227050) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 900806791724777488) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 9371783754641110941742) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1728707) (lf 8707529813608332689422) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943288) (lf 114354578505788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6510092319) (lf 6346391613663047041048) (lf 6510092319) (lf 6510092319)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 936830091722719252) (lf 1827019) (lf 1827019)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 94568603549726) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747322053) (lf 122607358115888) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 936839987327369254) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 7084387486198430908456) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480331) (lf 8560036922513145774088) (lf 15906480331) (lf 15906480331)) (node (lf 140203773255855) (lf 1071953475719888944) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691192343) (lf 819749693805658128) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864341) (lf 864791188308672564) (lf 64325255864341) (lf 64325255864341)) (node (lf 778329) (lf 8707628892800135020558) (lf 778329) (lf 778329)) (node (lf 1153058410315186392) (lf 1153035862406725692) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88255274414894044026257412) (lf 8264898033328603856920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026805) (lf 123159530176596) (lf 35738222026805) (lf 35738222026805)) (node (lf 778271) (lf 8707610890496253411364) (lf 778271) (lf 778271)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 9371765731446508404766) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 14965768248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 8707655929791062081578) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723237347941498886) (lf 878301994170105896) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967695) (lf 8707655911099364409352) (lf 131405666967695) (lf 131405666967695)) (node (lf 64329148440629) (lf 1098976173398360114) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 84628054252196339615170568) (lf 426000) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 9371783759039157452854) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 8560226076996030562318) (lf 2023623) (lf 2023623)) (node (lf 17248985325) (lf 1071986461069115454) (lf 17248985325) (lf 17248985325))) (node (node (lf 100616656707719) (lf 819738698689445912) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956063) (lf 116008006647822) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 9445525689442251440164) (lf 942181) (lf 942181)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 140752454680636) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 1071950177185005610) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973577) (lf 774702701744422928) (lf 1140973577) (lf 1140973577)) (node (lf 105564995944616) (lf 105564659515436) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535388905489) (lf 1152996279987961864) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114800375) (lf 127550328635448) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 918844280247222288) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 112162668904506) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 765693304540315668) (lf 14564368537) (lf 14564368537)) (lf 1148555360443678942)) (node (node (lf 26940786663433) (lf 8265006119719660945432) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592317) (lf 122606552809508) (lf 4362592317) (lf 4362592317)) (node (lf 1089999768121016514) (lf 1044925280483246116) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 8264898036627138740254) (lf 128104984289447) (lf 128104984289447)) (node (lf 2097345) (lf 122606955495466) (lf 2097345) (lf 2097345)) (node (lf 16443547813) (lf 8560054953404329705510) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3408249) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049810471) (lf 9371729708147047514152) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 738665109706276872) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 801737494722134064) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836929063844724740) (lf 10603446288) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864371) (lf 9150449847353957941294) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 738668408241160206) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 134148203724860) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6510092305) (lf 7084261376612771282968) (lf 6510092305) (lf 6510092305)) (node (lf 34638576115755) (lf 113263120072776) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 1098959680723976212) (lf 2056403) (lf 2056403)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 6862972508620426952734) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111747289221) (lf 1004410480854859824) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1098969576328626214) (lf 16040911015) (lf 16040911015))) (node (node (lf 1417355) (lf 107213658325008) (lf 1417355) (lf 1417355)) (node (lf 131403384971407) (lf 7822284270745919422504) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480325) (lf 765686707470549000) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696787118) (lf 1062946276330946608) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893319) (lf 11543085072) (lf 10268893319) (lf 10268893319)) (node (lf 64324987297813) (lf 918839882200645684) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 78069352562702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089211) (lf 1153049056546455612) (lf 2089211) (lf 2089211))) (node (node (lf 125355869667493) (lf 774702702281457688) (lf 125355869667493) (lf 125355869667493)) (node (lf 11658630518499585720364) (lf 139654620758136) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 765702100767555620) (lf 1826975) (lf 1826975)) (lf 3293461))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898341) (lf 7600896314765679738910) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874311) (lf 116011630624828) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 8707664936990316838954) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911371) (lf 900827139401121836) (lf 96217938911371) (lf 96217938911371)) (node (lf 91880723694654925561987088) (lf 864785690750517292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8191291231262545068174) (lf 74770817679368) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087123332661300) (lf 936846584397135922) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 118757524684948) (lf 12214255632) (lf 118757524684948) (lf 118757524684948)) (node (lf 135252212596886) (lf 9371810780636921724982) (lf 135252212596886) (lf 135252212596886)) (node (lf 1777753) (lf 6493992585651732906004) (lf 1777753) (lf 1777753)) (node (lf 17181868268) (lf 8707908152260916215888) (lf 17181868268) (lf 17181868268))) (node (node (lf 127005875298439) (lf 10200973336) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576082975) (lf 950373880114577422) (lf 34638576082975) (lf 34638576082975)) (node (lf 942187) (lf 9002812838871671652388) (lf 942187) (lf 942187)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906250925) (lf 9371873817837565493278) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 1099000918584492112) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 936842186350641194) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957263) (lf 918817891967762448) (lf 5435957263) (lf 5435957263)) (node (lf 92484965266054652776169490) (lf 113261241024556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 7674728314962298044424) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 140746078781496) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 1144024264971190288) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 9371954898024021098554) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711885001) (lf 792714902304587796) (lf 16711885001) (lf 16711885001)) (lf 70927023611969)) (node (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 70922862583865) (lf 950373881590972452) (lf 70922862583865) (lf 70922862583865)) (node (lf 7047258181) (lf 1153011673150750756) (lf 7047258181) (lf 7047258181)) (lf 3162419)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 774706000816341022) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 1004417077522071594) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 7674638259462424887334) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 927833887449972776) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 1062946276330897456) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 819747494782369808) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 113261375242286) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 8707601871202370748430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956283625) (lf 1062957271447273532) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 417827) (lf 8264852997332330070040) (lf 417827) (lf 417827)) (node (lf 94905178124558541550600218) (lf 113263388508236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 8781713109969049321492) (lf 2056347) (lf 2056347)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 9371729702649489375262) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670170696942895236) (lf 1044957720908464176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8560226090190170095654) (lf 1908841) (lf 1908841))) (node (node (lf 1679533) (lf 1597456) (lf 1679533) (lf 1679533)) (node (lf 8781442908838841073806) (lf 9150485872852442087464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 8707628889501600137224) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 8560226095687728234544) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 864786790262095888) (lf 10671546503) (lf 10671546503)) (node (lf 31339772796967) (lf 13422362676) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 1044913185855340558) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 1099009158747635772) (lf 17114816755) (lf 17114816755))) (node (node (lf 88858040197222780681601030) (lf 7527046284777389129752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244527) (lf 116007604027400) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345441489) (lf 9445498667844487168036) (lf 141302345441489) (lf 141302345441489)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 9371783745845017919518) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 129756532932668) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425576) (lf 1044928579018096682) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113810124955783) (lf 13087719478) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132547092496) (lf 1116987273641361452) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1712209) (lf 1152996279987929096) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 1153019369732145202) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 12482723856) (lf 3959676955) (lf 3959676955)) (node (lf 31339772813353) (lf 9371954895824997842998) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 738671706910261268) (lf 6510288969) (lf 6510288969)) (lf 115457101795695841518534718)) (node (node (lf 1035927981128999046) (lf 100065759117336) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823216672815) (lf 116008409333780) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 936838887815708708) (lf 1990885) (lf 1990885)) (lf 3457321))) (node (node (node (lf 79791760605869319544422404) (lf 3342701) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 9150593953745941037086) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 6051171642093026263048) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 8560172049193664806954) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 1143997876691730448) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406267060242) (lf 139649520484396) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1008921229322191048) (lf 8781587002582412951560) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372063017957968363702) (lf 1044949469739221048) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 122056462254222) (lf 1008922871206674448) (lf 122056462254222) (lf 122056462254222)) (node (lf 66524816023593) (lf 109964048269376) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 7674647256766074994708) (lf 761931) (lf 761931)) (lf 17249067201)) (node (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 1153037514090479652) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 8560226089090658467876) (lf 7315693605) (lf 7315693605)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 136349643374616) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362543153) (lf 122606687060006) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 8781713118765142343716) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 6862963506918730334248) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 8707502788712033533960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860736556) (lf 8707908131370195288106) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 10403094675) (lf 819741997224149008) (lf 10403094675) (lf 10403094675)) (node (lf 133053390700723) (lf 9371765740242601426990) (lf 133053390700723) (lf 133053390700723)) (node (lf 123159329734856) (lf 8781713103371979554824) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528306077753) (lf 1071986461069115448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6509813785) (lf 16643981328) (lf 6509813785) (lf 6509813785)) (node (lf 94300641405253634983526424) (lf 116561118134336) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007691) (lf 1098959680723943444) (lf 1007691) (lf 1007691)) (lf 17248821441))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1044928033423917192) (lf 7527046288075924013086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681079912863791333380) (lf 1153037514493132842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1062940778772758566) (lf 6912794663) (lf 6912794663))) (node (node (lf 1400971) (lf 3359103) (lf 1400971) (lf 1400971)) (node (lf 97318524510351) (lf 7084369471799921393704) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 6494001586253917896712) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452495) (lf 936845484885508144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 1116985074618007568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325524332597) (lf 136351119769646) (lf 64325524332597) (lf 64325524332597)) (node (lf 972894631594852500) (lf 6494019603950962294798) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410315284712) (lf 1062963868517138492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88255274414894044227608610) (lf 756688303771942936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 137451504287898) (lf 116562057658446) (lf 137451504287898) (lf 137451504287898)) (node (lf 794719) (lf 747687702258040868) (lf 794719) (lf 794719)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 7084369466302363254814) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490512007) (lf 1153037514895786032) (lf 13490512007) (lf 13490512007)) (node (lf 108807751456828358694338600) (lf 7231916403891613597738) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863553039) (lf 1008913529518686238) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365777) (lf 9371873823335123632168) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967755) (lf 7231916385199915925512) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 97860561862706) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 105557411659792) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 17046683700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827015) (lf 1062927584633274382) (lf 1827015) (lf 1827015)) (node (lf 17249034485) (lf 1062963868517138494) (lf 17249034485) (lf 17249034485))) (node (node (lf 100617059377319) (lf 6715398552731947221016) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956087) (lf 950352989393338382) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 7674638258362913259556) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 11879686315) (lf 8265006123018195828766) (lf 11879686315) (lf 11879686315)) (node (lf 99135164195684672269221896) (lf 140746078969916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 936842186350624810) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837190347636870) (lf 17047249022) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318457409704) (lf 7084387488397454164012) (lf 97318457409704) (lf 97318457409704)) (node (lf 44535523123217) (lf 1062924286098374664) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896951) (lf 4161241144) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671579283) (lf 1008911876090232848) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 747678906030800916) (lf 15101272277) (lf 15101272277)) (lf 1153061709118619870)) (node (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 950356289404665892) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 90164114718756) (lf 1990891) (lf 1990891)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241712) (lf 950357389318963242) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 765703199876530214) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 6862972514117985091624) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 6272631650169745866760) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 9003074050948594499626) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 918821190502694928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 7600923345159537033262) (lf 33538930286643) (lf 33538930286643)) (node (lf 1990867) (lf 6125057700878335901710) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950812216) (lf 127550328651836) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362280977) (lf 6420178589958019465240) (lf 4362280977) (lf 4362280977)) (node (lf 34638710399027) (lf 136352327729216) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 1044916484390223892) (lf 2056415) (lf 2056415)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 9150359766565317345310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713432342661) (lf 116010288382000) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1044926379994873894) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 8264979106917989695528) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 8707610875103090622472) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983758) (lf 1098975073886765104) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 837764092583575568) (lf 3691241495) (lf 3691241495)) (node (lf 33538661720085) (lf 1008906378532012084) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 792711603769704462) (lf 974937) (lf 974937)) (node (lf 1153058410180968664) (lf 1062977062656868412) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 95119098552453) (lf 92369177608216) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222026797) (lf 139652204838996) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843423) (lf 6494019616045590200356) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3473751) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131685) (lf 7084387480700872769566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 14965784632) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 9002803834970951778346) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81605370723245044590043146) (lf 900827139132686376) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 26941055115281) (lf 6862972516317008347180) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532717199) (lf 8781442887394336833544) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 1153019369732112434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84122774184073) (lf 837769590141796368) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 8265006136212335362102) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 8707800029585975410702) (lf 1630359) (lf 1630359)) (node (lf 17181917428) (lf 8707800059272789360708) (lf 17181917428) (lf 17181917428))) (node (node (lf 127005875314855) (lf 864774695634239512) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148527) (lf 116008006680590) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 801730897383931940) (lf 876647) (lf 876647)) (lf 3326245))) (node (node (node (lf 40133315338247) (lf 3228009) (lf 40133315338247) (lf 40133315338247)) (node (lf 15906218155) (lf 109961766567966) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614601) (lf 1004417079266902084) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1098971775351881770) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854089) (lf 83566373568528) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 936823494652968968) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130791) (lf 129749620326456) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1008916274136809488) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542185) (lf 113262180548666) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 765693304674533396) (lf 15101272265) (lf 15101272265)) (lf 2105473)) (node (node (lf 57727649128487) (lf 105563317338136) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862583869) (lf 116009483075620) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876069) (lf 1062939679261163556) (lf 1876069) (lf 1876069)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 92369580261406) (lf 128104447402121) (lf 128104447402121)) (node (lf 17181450416) (lf 116009885745194) (lf 17181450416) (lf 17181450416)) (node (lf 15369543845) (lf 8707628905994274553894) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770743823) (lf 837761893560385576) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 738665109840494600) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 96761050234928) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645083369476) (lf 1116979577059786768) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538661834789) (lf 9371810776238875213870) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 738668408375377934) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956300021) (lf 140746078797884) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 303139) (lf 7379409281792660979736) (lf 303139) (lf 303139)) (node (lf 94902964506261946789871642) (lf 116561655005256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728667) (lf 1153002877057728532) (lf 1728667) (lf 1728667)) (lf 3318163))) (node (node (node (lf 1122437) (lf 3391821) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 7084333437505344225310) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172896167502018) (lf 950373882396278832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1153012772662378534) (lf 16577781927) (lf 16577781927))) (node (node (lf 1679499) (lf 107213926793232) (lf 1679499) (lf 1679499)) (node (lf 131403384938639) (lf 8265006128515753967656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697860) (lf 765686707604766728) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144045712428351662) (lf 7674728336952530599984) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282175639) (lf 1116987273641295888) (lf 12282175639) (lf 12282175639)) (node (lf 93091568025198314593337364) (lf 1008911876090232884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777875) (lf 78069486813198) (lf 1777875) (lf 1777875)) (node (lf 2056435) (lf 1071986461069115452) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284316102788) (lf 6715389545532692463640) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11658630518499585720364) (lf 950352988990685192) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1843297) (lf 7674611236765148987428) (lf 1843297) (lf 1843297)) (lf 3375385))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 7822257243650597011486) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 116012436029500) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 93462515351594) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955787) (lf 13087637548) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132681343016) (lf 900814488306352172) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125297806) (lf 936823494652919816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114419) (lf 1044932977064640562) (lf 16712114419) (lf 16712114419))) (node (node (lf 972861642219094152) (lf 1144014369366392848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 109963377180726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 6567779561946705330196) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 8781713156148537688168) (lf 2089087) (lf 2089087))) (node (node (lf 819750800968704134) (lf 1116976278525083672) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216705583) (lf 1004417075643023374) (lf 69823216705583) (lf 69823216705583)) (node (lf 106994141370981130044981282) (lf 9445534696641506197540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 8265096195010743402526) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906181) (lf 1153037517043269712) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 1044928579018145834) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 1008889885857349648) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 116559775957036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573325) (lf 8560172030501967134728) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783975) (lf 114354578505784) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112399) (lf 1008918473160097808) (lf 4228112399) (lf 4228112399)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564270233) (lf 8707655917696434176020) (lf 14564270233) (lf 14564270233)) (lf 70926620958785)) (node (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592305) (lf 1004417077119418404) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 1062939679261179940) (lf 7047258149) (lf 7047258149)) (lf 3195187)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 6715389548831227346974) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 1044951123436044330) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8560081975002093977638) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585063) (lf 11274715176) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 8707601867903835865096) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 1071953475719856176) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268876933) (lf 837761893560287248) (lf 10268876933) (lf 10268876933)) (node (lf 64324987412517) (lf 9371873826633658515502) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8781388847497343172622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283609) (lf 1071964470836232252) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 102816351084699) (lf 116561923440716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126021966727823514) (lf 6272640672762163413028) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3244369) (lf 1220741) (lf 1220741)) (node (lf 102816082649227) (lf 864777994169122846) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412670172895966150788) (lf 1062965522348212272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500509225) (lf 8707908129171172032550) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112161729888388) (lf 878294296514854936) (lf 112161729888388) (lf 112161729888388)) (node (lf 1071953480082866318) (lf 9371846801737359360040) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364644900102929465414) (lf 8781415865796572561416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 8707800048277673082928) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 1008901980485435408) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 1117002666804314164) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 1062927584633257998) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 1153052355081388092) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120685952419553314) (lf 7600833261072361553944) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244511) (lf 122604673794056) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564909264) (lf 6567833613938326896676) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 7379562407478526738462) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933166948361) (lf 129749620613180) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 1062942977796014122) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198697607) (lf 13087752250) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318524526761) (lf 1144008871808237612) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523156041) (lf 74770951929864) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547861) (lf 936846584397152306) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 1144016568389681168) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 7379562422871689527354) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967257) (lf 7674584206371291693076) (lf 8120967257) (lf 8120967257)) (lf 141304358985975)) (node (node (lf 1035927981531652230) (lf 9150404799263056248856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216672799) (lf 950350791846445092) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 1044925280483213348) (lf 1876163) (lf 1876163)) (lf 3162411))) (node (node (node (lf 79791760605869320014209030) (lf 3162479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34637904994347) (lf 9371954882630858309662) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668906121) (lf 6272532570977943535624) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 9002893906963499352106) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219409) (lf 756691601501437968) (lf 5436219409) (lf 5436219409)) (node (lf 102816619585683) (lf 9372062976718496792620) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008921229322191048) (lf 9002947931467330224136) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 1062963868517138488) (lf 2039929) (lf 2039929))) (node (node (lf 122056462221454) (lf 14227767312) (lf 122056462221454) (lf 122056462221454)) (node (lf 66524816023577) (lf 8265060184905422045248) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007709) (lf 9002812830075578630164) (lf 1007709) (lf 1007709)) (lf 141304358969537)) (node (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 70922862567481) (lf 1153044111160246308) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852564549) (lf 8707800041680603316260) (lf 7852564549) (lf 7852564549)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 139648178307096) (lf 57728185999369) (lf 57728185999369)) (node (lf 70922862534705) (lf 1004417077253636134) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638241477) (lf 9003074047650059616292) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060967) (lf 7084324435803647606824) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 666607515668217864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 8781695107665167712298) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 837756396002066448) (lf 12013707411) (lf 12013707411)) (node (lf 133053122240658) (lf 7084387489496965791790) (lf 133053122240658) (lf 133053122240658)) (node (lf 696403) (lf 6051198666989325418510) (lf 696403) (lf 696403)) (node (lf 70926621024313) (lf 1099008059235991608) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 4362330129) (lf 17046683664) (lf 4362330129) (lf 4362330129)) (node (lf 94300641436780481776779288) (lf 123158187999296) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007643) (lf 81368021696532) (lf 1007643) (lf 1007643)) (lf 141303956119745))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957384) (lf 7600833264370896437278) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 97926681115941660810297348) (lf 1153044111562899498) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 91263626346534) (lf 16040927463) (lf 16040927463))) (node (node (lf 1663115) (lf 3383707) (lf 1663115) (lf 1663115)) (node (lf 131403519221931) (lf 8264961092519480180776) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432139) (lf 747672308961034248) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452463) (lf 1044931877553012784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1144006672784883728) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 765690006005432334) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153058410315284696) (lf 1071971067906097212) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88255274378863047984037892) (lf 6715371531134182948888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 137451504222362) (lf 123159127523406) (lf 137451504222362) (lf 137451504222362)) (node (lf 778319) (lf 7674593222366639472676) (lf 778319) (lf 778319)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578930204810) (lf 8264961087021922041886) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15503843527) (lf 1153044111965552688) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757367775272) (lf 7674638261661448142890) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189333009) (lf 123156577386536) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858300559) (lf 7674638242969750470664) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306159701) (lf 97860696080434) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31337759285257) (lf 113254932578320) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 7084387493895012302902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023647) (lf 1071934784022233102) (lf 2023647) (lf 2023647)) (node (lf 17249034477) (lf 1153035862406725694) (lf 17249034477) (lf 17249034477))) (node (node (lf 96218610196615) (lf 7084333434206809341976) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356146207) (lf 950356287928270862) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 8560081973902582349860) (lf 843877) (lf 843877)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 140751649374268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 1044928579018129450) (lf 7315742763) (lf 7315742763))) (node (node (lf 927837191354310794) (lf 711652306021711888) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105564995961004) (lf 102266124582956) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412305) (lf 1071931485487333384) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800631) (lf 107756703416376) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 12885426192) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 9371810782835944980538) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368585) (lf 8707610881700160389140) (lf 14564368585) (lf 14564368585)) (lf 1153061709118554334)) (node (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260921) (lf 1004399484933111844) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 882795691481989156) (lf 1925315) (lf 1925315)) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 7600815249972386922526) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581232) (lf 116009885696042) (lf 1581232) (lf 1581232)) (node (lf 15906676901) (lf 765703200144965670) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637770743847) (lf 8264925063722461151272) (lf 34637770743847) (lf 34637770743847)) (node (lf 5167996939) (lf 6493992579054663139336) (lf 5167996939) (lf 5167996939)) (node (lf 15906676941) (lf 9445795908718429044778) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 954849988058529808) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 8265006131814288850990) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 6272631653468280750094) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 129749620342844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509764625) (lf 711652307498156056) (lf 6509764625) (lf 6509764625)) (node (lf 34638710399019) (lf 139650862661696) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 1062930883168141332) (lf 1826971) (lf 1826971)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 9371720695450234617886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125908377215173) (lf 122607358148656) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 1062940778772791334) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 9371783751342576058408) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432133) (lf 6494019600652427411464) (lf 14027432133) (lf 14027432133)) (node (lf 1144045712696983726) (lf 1153018270220517424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 900814488306286608) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299813) (lf 12214255668) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 8707655914397899292686) (lf 581655) (lf 581655)) (node (lf 8523833459) (lf 1071984262045827132) (lf 8523833459) (lf 8523833459))) (node (node (lf 125905692598437) (lf 9150341748868272947224) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504365) (lf 136354475212896) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 765702100364902436) (lf 1827023) (lf 1827023)) (lf 3293455))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 7379535385880762466334) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259987013) (lf 116012436029496) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 9445525692740786323498) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81605370723245044590043142) (lf 13087604776) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416605713) (lf 7084333445201925619756) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532684431) (lf 801715504489578504) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316468) (lf 97860696113202) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 84122707067016) (lf 864791188308672528) (lf 84122707067016) (lf 84122707067016)) (node (lf 100617260679318) (lf 105565330604086) (lf 100617260679318) (lf 100617260679318)) (node (lf 2023575) (lf 9445669792535699652622) (lf 2023575) (lf 2023575)) (node (lf 17181917420) (lf 9445669822222513602628) (lf 17181917420) (lf 17181917420))) (node (node (lf 100617059360903) (lf 900803493190074392) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576148511) (lf 122605076447246) (lf 34638576148511) (lf 34638576148511)) (node (lf 942183) (lf 801730897652367396) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686309) (lf 112160789856286) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 1099000917779185732) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 1153014971685634090) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 837753097467133968) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 9150485875051465343020) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750363153) (lf 1062924286098391048) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 130849266171960) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269909) (lf 13422362640) (lf 1269909) (lf 1269909)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711950553) (lf 7231889370199221420052) (lf 16711950553) (lf 16711950553)) (lf 70927023808609)) (node (node (lf 31338833174537) (lf 9150449835259330035736) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356228145) (lf 122606552842276) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 1071946878650122276) (lf 7315726437) (lf 7315726437)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 9371702681051725103134) (lf 97318121808009) (lf 97318121808009)) (node (lf 17181450416) (lf 950367284923760682) (lf 17181450416) (lf 17181450416)) (node (lf 9003074085041038983332) (lf 9002776811174164250662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123585067) (lf 864783491727261736) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 7231862342004387381256) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 96761184452656) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 1144001175226662928) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661834773) (lf 109962840309806) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 7674584203072756809742) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 936856480001851452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 319523) (lf 7526983234382605828120) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665770) (lf 123158724870216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056395) (lf 1062930883168157716) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 8264925058224903012382) (lf 129204361732267) (lf 129204361732267)) (node (lf 7822338331541218279556) (lf 1004417077924724784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 1062940778772807718) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417349) (lf 123158389325840) (lf 1417349) (lf 1417349)) (node (lf 792729753094504590) (lf 105564391079976) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 7674611221371986198536) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8560172052492199690288) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 1144008871808172048) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 12885426228) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 882783596854083598) (lf 1827033) (lf 1827033)) (node (lf 2056427) (lf 1099008059235991612) (lf 2056427) (lf 2056427))) (node (node (lf 125355601207428) (lf 6862963498122637312024) (lf 125355601207428) (lf 125355601207428)) (node (lf 1423172670715281452) (lf 950356287525617672) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8657838161) (lf 8560054952304818077732) (lf 8657838161) (lf 8657838161)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 8264979101420431556638) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 122609505796156) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 882798990016839722) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198697611) (lf 13087653934) (lf 113811198697611) (lf 113811198697611)) (node (lf 11215841098488869093392) (lf 918828887084269612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125265038) (lf 1044909887320424456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 1062947375842558002) (lf 16443662549) (lf 16443662549))) (node (node (lf 118757524684936) (lf 864793387331960848) (lf 118757524684936) (lf 118757524684936)) (node (lf 135252212498582) (lf 116560447045686) (lf 135252212498582) (lf 135252212498582)) (node (lf 5973385289) (lf 738671706507608084) (lf 5973385289) (lf 5973385289)) (node (lf 70927023726655) (lf 9003074085033454960744) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1035927981531660455) (lf 7084369463003828371480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823216705567) (lf 950352989795991572) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 90163980468260) (lf 1892581) (lf 1892581)) (lf 3309863))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 116558836432926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595131529) (lf 1153044114113036368) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1062942977796063274) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 10200743952) (lf 3288473609) (lf 3288473609)) (node (lf 92487031301390908245950482) (lf 123156845821996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 8560226073697495678984) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783927) (lf 129749620342840) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 13690830864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119897) (lf 139650460008506) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 801722101290909716) (lf 16711884953) (lf 16711884953)) (lf 17249067257)) (node (node (lf 26940786647049) (lf 9150485864056349065240) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862583857) (lf 1062965521542905892) (lf 70922862583857) (lf 70922862583857)) (node (lf 7852630117) (lf 7674728330355460833316) (lf 7852630117) (lf 7852630117)) (lf 3227955)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 6862963501421172195358) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663171) (lf 1062965521945559082) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 91263492096038) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 1116985074618105896) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 8781388844198808289288) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503516619794991923246) (lf 1153018270220484656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441557) (lf 864783491727163408) (lf 14295441557) (lf 14295441557)) (node (lf 64324987412501) (lf 123156980039726) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974708232082422267924) (lf 9445471634152094990350) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905641238745) (lf 1098986069003108412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29140078370853) (lf 9150296712871999160344) (lf 29140078370853) (lf 29140078370853)) (node (lf 138001260109995) (lf 123158993305676) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 6494001601647080685604) (lf 6510321749) (lf 6510321749)) (lf 3178761))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 1008893184392462366) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302198343) (lf 1062972119417978928) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 792726996664057898) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 1071953480082833550) (lf 8265060171711282511912) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100948774286038799349235726) (lf 9002776794681489833992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 8707908134668730171440) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 11677319184) (lf 12282159239) (lf 12282159239)) (node (lf 31339772698647) (lf 14227767348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728711) (lf 1071934784022216718) (lf 1728711) (lf 1728711)) (node (lf 17114816699) (lf 1153055653616320572) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811084653856798556166) (lf 94568200896536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 950373879711924232) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062288) (lf 792723698129174564) (lf 123709958062288) (lf 123709958062288)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 7527136360068471586846) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 129757338239036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129196200) (lf 1153014971685601322) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113811198828687) (lf 13087801408) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751783085) (lf 6863008545114027376684) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 882780298319200264) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117027414004498644) (lf 1062947375842574386) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269907) (lf 900825483422728208) (lf 1269907) (lf 1269907)) (node (lf 66524279136309) (lf 7527136375461634375738) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 8781388850795878055956) (lf 8120901705) (lf 8120901705)) (lf 141304358985967)) (node (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 69823216607263) (lf 1004393987374891044) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 1062939679261130788) (lf 1925351) (lf 1925351)) (lf 3195179))) (node (node (node (lf 79791760605869320014209028) (lf 3211631) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941189349391) (lf 136350046027806) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769540) (lf 639585917903945736) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8560226092389193351210) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 774706000279355408) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 6863008546213539004462) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912791199944) (lf 9445669789237164769288) (lf 114912791199944) (lf 114912791199944)) (node (lf 66528440295481) (lf 1098992666072973368) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 999886538786652302) (lf 15033171984) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 66524279021593) (lf 112163071557696) (lf 66524279021593) (lf 66524279021593)) (node (lf 680011) (lf 9445534687845413175316) (lf 680011) (lf 680011)) (lf 141304358772929)) (node (node (lf 57727112224777) (lf 116558433779736) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575921) (lf 950352991003951142) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 9002947946860493013028) (lf 7852564517) (lf 7852564517)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p31306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404a81ac279032e0cf40de81bb0c42014c67d82b3190540ce4478876a063092c7ee502f9fee0b62816c0a11fab03c4641488d883610f6259843c8f7310642fe851708511e7601f8fd48f2b0e3c1d946d18f3a1ee208ac6d1022a1e54446501d8c1206da7ead01f036e18243078cf7090640740e98b3b153a18f45a18fd519c2074c3698cc707fe2cda815c60f036d40a620d843ca04f189c32e488b9106222a812c68105aa408e80a8874a043018c0ec501591421fb27fdccfb19061ad605586b490f718b467b43b78c2606ca0e9c1d3076e0e2c43d8cd5202a33447dd8cfd06563fea801c0a5048d3fee6448043020e06e42ed83089f73322467e8fb7820e3f1a43dc87b19a23edc670487b83a609a41db8cb707223382344c6890f2f1e5c43d4fb79f6e041c644832319a93ede0e983b707163f1c7fd423b913e1f3a0e9c199033632dc6688fb719aa3ee40d78ce106460c946448cfd020e3f1c35e823904760e7c1ce81d29f6f066465b82691fcd0ede7db83b70bef092c7f343b79f6e1b4c66385f70c1e06cc0db826b0086338465b8c89066233f480183b715b517de7db901d19fa3f9c1348cb719f217dc3698f7510e6400c3c687dd15b5407e0238615036d4076309803f036d3ede7db9011a022334280dc7cf0f1a21cc34050198f261f4a80bc5d50f2e219a7fec24b0da6331c01f81b90c1e3ff467c501586220c4c644900f19f940468088cd4a02709a41225011861a3382807c043201b184c0dc4ffd84ba33827dec667045d3ede7de8c8900863edc7fe8cd4a01719bc804c6710b393ff67fe8cb70da6400c56d87dd0f1a1fac670824b03be1b4c663900787f20b52802c42719e52b6e1258adaa00732dc800ccc704fa33b27fecfbd1912041c1358ffd1f8e0c247ffc6c10ea13ff667081af073e0e7411c823b03a61af47fdccfd064a33527fcc2d51fef1f3c44f87ea83a73d6c0838043177e2f040e98ff5883e16720e9c5eb004a074c2f580250df23fce09f83569fc7184c35e81b9002a0c1a1dbc7dd0f1a203c3a583b7080233fa56dc22f0cce09d467c46d384de335456d8c890da60cac7f14ff18fa23fbe45087de8da71b4c7f6c20b1fd13f3610582a31fda06d42eb85d91f993fb6008801303b2177c1224feb8546090a7f4c26f1fcf00fc0d84fb1851e3ec465b4fe582c60e927d8c279053a0a6c7d84fe399fa3f863098fdc9fbf0ecc1168fd3101d1b4e3698cfd0c2609bc7eec03f03711b4e654826f0da633dc7edc2191fad1b4e66a87050be207c430f86d30c813e4620d80470c2a10e2444c41b008e185421d46d384de335438285f115b63224435878f11121b4c28b8f909fb319cc1234f9199e61ece0238f908f2b1e543d94fd78c1206ca7e9c89f0fb92b6e137804315b633e47e8c60f03713ed63e888a10fe92b6e021826f19aa06e4304861319ee33f47e88cb71f6a33f4382867f1fa6338412b8adb1fab1e0c3a94fd399c20fec12b8ad29fa309bc0218f61036233540528fb9048a0b8467683f1166d3f3e00582f69f9b076400c82449f9714f41ab4fc9911e20a27e3c6bd06113f16023861503693f0e43b8fc1911e1f1a7dfc67d0162091a7dccfb919123ef666a832319c13eee30986bd061200540dc4fb980863ede0dc861319aa33f47dac32519c13ece083830890cb1e4c43285d49f63320c67d80ab1f5f19e41224fad8d063d1e3ee889f10e53c062b285be99e306640298291037d1eee45387ba81d314cc3de88971095039e073801901d1330e35e86de87fb0ff4661897709ba25e21fec96f172213845c943ed87fa3bd477483ed1e010ff61fe8f2b07ce3d1a1fec3f307fa3c2a666c15f02c60c22661c4eb09ca2e6a65ec04f0c3e06fa65accb5197a330c14b8ccc997b0a0413e8cf0996b32bc65e828b19693eae113821f0c1219627d4c0b10b3920ce336841f095617ac3528498903f02ac33982488f37225444b881e8cc3198453647999132226c3cc879b10661edc233852f02953e9e44c8fa5910e20ca7d1cca9198e09ec65b4661942a18f453f465f8cc2175c32f42c5858a2baa7d0c5ad0a1215942a84f9f83da078464d4f7f8b5a13d424884d288eb16bc7bf446988ea11a42a84f9d8cf609127cdcf8f0d593e663a187410bd53e5e7b7817f1f2b059c01244898c3e0702241c4890a72120a7c9c41b0a42184421e4f918c2a06e27c7c6770cea16727c6c4950b3a19d426c4f8b82be05840124f898aea055a7c3c8590c93228c42046478c92171c3234f85892e13627c1c5af0882124427984d29f031ce411a83a69eff110426b4f7d888216b427b84d29ef71cfc3b345bd8b5a13e42de4f798e721d4235ac67904911ace35a85df0d653dde2bb815687470904122815982c619ec33e859c829f056429e814e87430e8c2cd83a09eeb199c3404f738c363dc6334869e9edf04dc0b2817e9edb0ad40ee4f6b8c0a19627b4c68b0d1e17aa7b3c68d0d2217aa5c4c16902f12d461778348966302342424a698ac60dac38645798af229a453d8187130129a60c58193122915e65348b89031225a2295c5070a5615e428e49dd82ba05e24eac9d516622d441ae8b3893ab27bc4ee835913a92cc61b7836316613d96644814519a93d8e05180a70b393d862ec8f5f808606e27aec199052e0e3c1174f5b820e0c1a7acc195034d) (ReplayFast.packedGroup 6 0x1e5466a81ad17823ee41b481df1192089467083e720a23ff43e1889f0f9e0a8457288d1071e32dc83b8feb04822b3c8028019002602ac1e9834b1f2e2882150cfb903be41447fe87c7111e20441508cb7071e41f2150c2e1035a232411287951fd6090433c9005015633ec19b8c8305422b824d2c6731fd523260ef8213195233843ca8fb119aa0cf47dc81ad193206548288ffd0f86227c3e79039037a32dc310903519f61a6633c824286d30da4676879519aa06b464c81950d32078c0fe8a87195233dc65b908d19060a5404e8ce107ce41441c789b7045a0d9c3ef88a1102a419a34ccced0f2a1a6465b8ce120a20e3c54246998f2a335434c90771fbd1a663ca8fbf06d23ee40d68c990fa2228443189a51eca041c7db830919fa179435b86c10d7e17fc12188c9035a32640ca8bc105460a941538ca919f613543108a9b0ed6175434c8aa086d33ee46768ce120a228641b48cb721262a1e3ca8cd5035a32640f181fd195233dc316908a86d3414466a83e70f2a06b464c8195177e2f041c78a8503c607f46548cf70c5a42346418295013a08b43ef88a1102a0da419b906686d32a1456f81db06d2006c033806515d20c2c2bb86bf0aa128665438ce120a2335467683e702823ee43ca81df05c23ff43e187c5113e22843e787dd10120e0450c8337067a32dc654838f1eba2b3467d82950c66320c84ac06303b92a1e670905119aa33b41f38fb90f2a2b941c78cb7150e077c849cffd0f861f1444f88a10f9e202450c4a8799aa0f9c3ca905115ca0e3c65b81ad19322a1c84981e3048632a42ef908aa0a306b48288c98a1270f9c0d68c99150e2b940f1838f19520a8c65b50918c06423e31682130cb5201e0ca88071016227c44187cf0f9206f40dd85c7000206a2845c2a3048200640ec4fdf814a090250cc1411f7233b43ca8cd5178241dc12082430032004c00f80210156179433c830b190633ec19b813505420e047cb8acd077a28627dcccd5035a326419383291f7121ee3348299013a08c23cad08b19523f7c03182a910f6099465b824b19aa06b464c8ce106423ff43e3888f10221e52846c2a90c5a084c810487b99aa06b464c81df03fa21ec0ec4fdf84ca32dc6418fdf052a33b27efc265196e02747ef4ffd835a32640ca8ffc9fbf33540d68c9919c20c841328cb70496065467683e7071e3f7a845c265196e422c66a506380a60a440ca908d037e171c2e681a520c641fa846c1950f9e1f4444f88a10f861f7c0d285c920fd422e0d68c9903c6092c0ca8ced067a33841909039113e1f0c7fec1a51ffa068c2fd8cfd087a33e2844c32119c1421e07080610aa142163698cfc9027220c4095083820e0c0a840c6270d5d41fe04e8291046141f666a83fb035a326419083b28f2b33b41f38794a0f71bbc2b986570e5141e60ca81e3053a06f283bc1ad19320a8c6548ced03c640d282ec0ab20b941d6305874ca0e7227c3e181a8a0731f3c3ee9038a0e306b464c8253032a3d741168cfb013a0ab4641506f8b9a070a836c26520d7058c39c83a6a0d3029405e506782ea0f82832c25f19c1418e7e987c2a0c31af4183505f8d820c1a415c855105541761528244a0b708ec3e150598bb6179434a50578956167282ac4a90b39414e3ab869ca09f33840d68c9904be413a828c25304be32dc827ccf9014a19cc816504580a6070a81cc28f071e08bc11685cd0012070a81bc6670d0d40b61328246a04b111401250078832145c21350058bbe17940ee801b06153d763348f5ca0031f1480a82d4887b182c0d68c99004e00cc0178cf31912106c290843c9ffb06542ff832f03493f3e33286809f5709646704fa38f8e3e4e4478f6d90220eca56dc5670aa121b6302865c8f3b019c0ed478f808a3e4a369c6bd1eb506b63698cc70f3a06b466a8ce107f21e3c81b820f19ee40e465b8ffd03be09d467c86670bde40923c9c6bd06091e3e81c8cb70da64002396c0a101c11c96392853b0e591e363f785d1911e21b20b6c16d02d600920e9c63300c63db20d6c1ad19aa40e43698fa3195232dc0cc879d03be33b419e81bd0fa21e3c3ef8fcf15b60e3c67041ad99aa32a40d6833d19d906b63ce8ca90da6335481c8fa3196e06647fe81df198e06b400481bb0f9e1e3467087eb200d06b63ce8fcf035a32a430c85d10b9a171c66a902d20721b4c7d18cb703323ff40ef81d3198e1e4c1188cd10fba1f7c3c6878f100e20943e881bb0002012467683ef208a0e0c1c08c890dfa050408381251f560094288844d08364012822c10f20721b4c7d18cb703321e740ef8ffd0b9a08c43ee878d100e33540e98cc707de41127e7c03f1f9d40b681680131f9f1b4c3ce82270c1206e23c9d0390da63e8c6548cb703323ff43ce81df03a617342e782310fbe1f843c7879319aa1f443fb833b1f9e06ea826c8a7112140b604d90390da63e8c6548cb703323ff43ce81df205a09d467c8667014208c4641904b8fc24064678502d8f3a077c81c86d31f4632dc0cc8ffd0136173411887dd0f1a1fac6638ce119aa0fe481682d2a0931ce41d450478cd233ea822cf650701410e2f286ae8f171e2c0074ae195a207145705041855e018c12285df03b940fe14582d4a07b18247ee503b8f9e227c3f582d2a0733ff40e9826915b140de7fe81d315b1404e33c80ab0566)) (q (ReplayFast.packedGroup 6 0x122631b86350aa10fa639f82f58dee1d92117c5f10e0219020d5d0610d7a008c2f5410b8c6e1e72013c5e502160c22005c5df000f01740ec4005835a32640038cc71f56001c66381ab05e6172c6768ce107d2002c65482f504f2009c66881ad193206542e78005076a203c44f87dd045e1222002c1950b92174c00245cf800e331c1798ced19c20fa417a8f930fed172e1798ced000e331c67083e905ea3e8a244ccb7055e3f5221ec89b0767217c3db42f3804e40420d5c007198e33b41fa81aa8017001c66381ad193207840138cd119da0d0417a8279032a23443e1889f0f9e1fcc0dd800b05e506ae0d58cd485f3180c32d41ab800e331c13c802719a206b464c830f03ea0b4c54288d0800b06ac00282f886d3171c2e4869c85ef180c34a42f599da009c54d8cd083431f1c44788770d01001e6768279004e33440d68c99032a001c67e831d0bfe1ae40d0838b072632dc15282a3054e320c6548cfb00a60d0431081c30f9e1f4444f88a10f861fd417b8005209e06aa0d0c02719a2001c67e86b9035a326418e8ced04f206540d08cb706d232a4154843d1906027411987e1111e1fdc24482f486d3068465b802719a2001c67e86b9035a326418e8ced04f206541a082f50ff2220c3ea87e306d2320c1568cfb0cd218845414369813a014c83782328343009c668800719fa1ae40d68c99063a33b413c8195054a0a8c1538c83195233ec1a080530c420bd47da81c2800f06b464c83b3000e17b430085fb19e633e40d082670ce612cc34a41a18766001c6768279004e33440d68c99196e0e4c1b48c83055232a42e583410fc2223c0d045cb99da009c668839304f2173a0d0c5cb0b8e06543e987f7037a068417a436999da009c6688cb707261e5467d81ad19320ecc00385f519ee17ec67c8279032a02fc04e82c1046642443f087df0e36223c4508cd519fe1f4c40a875706d11e561d980070b8e33b413c802719a206b464c8195054e0aac1568cb71952320c1c9834100a602740e18ff104650ece6768279004e33440d68c99032a173421e8ca906820ecc67d82a7055a32dc641839300a6070c3e888a10fbe173e8388ce08767009c6688ced153609e40d68c99032a10f465485cd004e334467683410cd232dc1528c8300a6070c3e888a10fea174c1d9443d85460aac8238cb6800f33b40138cd1000e10f4244c33919a910f66768279004e33440d68c99032a10f467d82a705560ab465b8ca919060e4c029809d04661f8444787d3102206ea21ec5cf19da09e40138cd1035a32640ca862119520a8c1548cb719060e4c04e82330fc2223c3fb83b38f2a0bd2003cced04f2009c66881ad193206541d98cf9091233ec003886710361f643f3843d196e0a941518c831952014c1a081c2891333b413c802719a206b464c8195054e0aac1568cb71952320c21e834100a61f8480c81c2800f0ecc67c8ced04f2009c66881ad1932001c45087c50fbe1fd421e8cb709122a6e1c68ce0891306b464c9065004e334467682a319520d040d68c990f2a06541798005035510f60ca839304aa3ef21b4cced04f2009c668833920ee0fcc65b839307c5001e676827910fe001c8298cfe800f1f4467681ad1932001c67b86050e363354510908f1951001e43581ad1932065421e8ce106d2001c019802f0baa33cc64486b70c22148436f443d835a326437e864103fa33521b4cced004e33440d68c99032a0c541b48253196e0a941518c831952014c1a081e70912416c0d443b3887a33b413c802719a206b464c819519c20e3418a836904a632dc15282a3190632a4029834103861f3c3e9889f111e1f0c40b824b03520ecc0ef82ea86d3009c66881ad19320c54676838d04f206540d587c3113e1f3c3ee822f06d232dc65482a5068241146414a8383860024119481183c633523cac31519c1009e6768cd5004e331c1f787951f7206b464c81f5032a2a0c13c8811196e2a1c67c85fb04b60b5454281a4950f19cc052826d048d2046541827919aa009c66383ef0f2a3ee40d68c9903ea09344084a8399aa009c66383ef0f2a3ee40d68c9903ea2a0c65b824d04fa2042541ccd5004e331c1f78a83014a1e547dc8cd5035a32640138cc703ea09041258811a0022042542d0150f892a0e3ca8027198e0a2c1448ffa8f2b33540d68c99004e331c1c58ced07de338419082591f461e52510c33d0c4241e2464c62d2129204666a81ad1932009c66381f511a11e5666a81ad1932009c66381f506423ff235fc0af0b390d2e339824285430294122402785420d2c0d68c99177e2f040b18ce104be094c67c8cb7073e415c1a5879519aa06b464c8195014a338405e832104be009c0208cf919e619cc3008245054641dc65487cf03c641ca1a5ccd5035a3264844834a87670f94833436984f20a8c8388cb686970a8435f836907ca0e2c676879519aa06b464c8bc102c633841d98811111e1f1c46881e303fa32a467b834b211a320c0bf817514351afe1b482a10d7e077c1f2838b119223443e3888f1eda3382464ccd5035a232464c46bf8f2a1afc66a81ad1932232454146bf99aa06b464c8bbf1782078c0fe8ca919ee18b40ed801b00ce019418385db0d7e197432d8a198ae61542468cffd19c123261938329210a32221b4c1ad193233b43ca8cd507e2422456942a199da) (ReplayFast.packedGroup 6 0x43c684f859ca1df1d3c3a6859d0c1619c434a50ed890a43ae2a5872aa1d308f41d350e79ec602f2872c6650bde190c34190e390c221aa870c39f0b39437e01b8090a1bb00d405e8019012113367c784cd0931436e22084d2a1b31ccc3c450d7a13e1d3286ac43f097d434e320884f10d54346249859ca19f1534269488f827e223a7c3cf870a31433641b8842a14f167c36690a6a197146c32488590b49162639885891135432609b8024a18f15cc32b88a7914e1212862c6110871430e24884d0a18315bc2df50bf9eb22a1416d50bd82c605c2853c5a51f0e147283fc7330ecd41de3988758a0a71de47c64ff38ef20fa27dec60708713e7e0e283569f2f072c7f94f8d8dee32f63998764914f152c39448a3838a0d3a450c6570905227e01b803b0a49225e09f889580be1542447c139004920ce05388328f3315843cc48878b663e5a442c61b20a5220e2d78f8c90fb0cc48534875859641da0d3c601034d21c62f78fce90c7065c83f485f83d63e7a162c2c9058916e60f98cbc85f706647de41bb832e06ea0cdc19b05f506fe0cb81be8387065c0e141bd832e06f2118c199046108b60cc822c84670664119442588321092213c419084d10a620c84288a3f141c28f41a5832a069225fc5a7097d1476283851c8a33141c28c45a58b4a16e23acc5a90eb105de2d581768eb716a43ad44c18b4e130225ec5a7097906a60ca81a8834706540d1458990be1622007c88f001d1e8e44787a2909f228442748279142209a3e2c8a10f8921864508874906f221c41b47db910e1f6a424c8971091215644b88949097228c4254835914620d23fdc8a30ff51fa645187e8909b229c426481b90362212429c81b10e120b640d882c8f5f21543d747a590aa1e9240cc8831031202e441880a8f63220c3d845d5913e17523c5c89f0f15214644f887c8f53227c3d445d590c21752427c8630ba916264298588909b213c2c4484b90a21622299c84d0a65212642585328f232124299400f8f22003a85dc61f0383065c0e050b982ba42de098817894d31b8c53447df8b621f7a84bc577212d1e76284879c9f6b16c47da4fb98b5a3ee23dcc0310f7121ee0cc887a9ef716c47bd4f858b5e3e1221ac41b086910ee20d843a8d871434361410d8a1e04322e1c5ad0b8516fe2d685be8a53142429445258a12149224cc41f093110de20d84368873106c21c44d38b5e134a2e2c5ad0b89112e20e844a89ab16bc26a44d18b5e134226bc5af09ad13662d784d88ed716c43b547638b621d8a3b3c5b10ecd32660d68c98a16b04d47bb417d8b6605f20bcc5b302f11d962d887648ed316c43b450338ada40ca838c73320e133b63788cec9f9b098c7e645bd8ada16f27b7c5b31edd42ce0128811025e05422e0c5ad0ada1702858c15d027a05fe2d9817e93bb16cc4ee50af88861542856c01b024905ee2d9817aa15700d4047442f8a121b7421747df8dea1f7a854c54f02a5429e19583331bad429623785509887145c62150338b5a4292414d0331051429627c85bea147138c847479b8f361032850c7c70819427e39b87350bd542762cd8750a13717ac3e986e90e45229645385a9114a1d623fbc88f0fed426639885a907a21b9c3ac50978dde1caa17ac5b305e9146e283851aa0f316cc83c50958b5a1702849c63d15d9423e21f84668a4f15a4293508b8e5618ac2a850898dd61c9a1f4c5b107d14216283810f0a3941f62d690798ae2170241cc8a7107141de16889328a4f142429347958a121e52839c63d0abe01cc21f84e508cd148e29e854f0e4d10be2178522a0e316c43bb86eb0ec9149e36d8526a0df413438650678b6604f40b4817e86a312442ce434f869e153c1a850658dee2b3a828c11f026a15ac0a94acf8b621dec56747f38b661fca827c4cb01cd41363248892a08f0dc4822c6cd0e191ffe0ad87fea07315d40a947ff86920e643ff880d9146203281ac5070846146280ac035017940461778ec6a00b1a8c7f55001814200927fec70d0ffb41343fe4ffb908222427f8c43f108f229c42385329fd71bc437a85ea9047182c34a4821904620827eac8ad1077221c41d4b518dc60d7c5a84fb98f0a17027dac7790b8120567cc88149f6305745414faf8a1a167240ac3a5074e0bfc40a4fab8c5a19727d1cf6300493e4e39a874c9edb16b42b785c09ecb1bbc3934b898b662e227aec59b0e993c061978dd49003225c4004cff8dda1ba42f54cfd8e721d323e3c7c7114933ee2d889dc99e71cf439d85ea99db143439d86c299a30a647554cc78b621cfc3b54c898a12149a5e0c5090a45217642f885c977f19b417b47cf8b621f3a04cc4450aa1025e04b801101312ba63138ae58c061972570c6a30d4e17aa569c07108c92b3e3998764959b0bbc7674aa18aee054a54dc35d06912a0e2d9813d02f123462bb87dc900b208c40247878b5a15bc3c348678ce60912420c8a7114920c608f8170903b16a437383dd0eb1205611f85ea9023047408c8024901f16b43e747f98882121a3c3c7870b811fd642088a310611f8e2bb87e28fe704f45c447cf8ade1f3a3f1c13102a51f7e31387628fbb04d40a947d38daa1b642f547c190be1f023e7c7810b811f1e453881c8f6f16b478041a78066069a3cec5670a491e5621585248ba702942e7c2b11f5d172e3e7889f0f3d))) (q (q (ReplayFast.packedGroup 6 0x489e5468a9307ae2822912c6270b5e16c433686aca447052403b52218c4206fa90fc09d2409487605080e2a437014c30f81bea433139c56152178f461fba90ac1bf2427190c908c8530fb1284e02c80e2935726ac5098989031e23f24d5c9ab030a062447449ab93560604490520f8c664082298c5770e550d1e19183271be10d161a385310689483605582af0489482e0158f58a413019c03184d2a40f19cc133905ca40b19a414082d722d608c2900c0532401480e1598244a403187c8ffc28505ae3fdc0df51fd8b8e173434151fb80f247e641687a69aef47e46bb832d1b9947e618b83151aad47de2a787649d9347dc6c18ddb06363b228fad1f51722138c5cd51f7a3ee35ec1938dd0a3ef0c3c1888d5ca3eb137c2748b92812b016c0a68094a3e715a436d8bc0914f15cc45351f18a9a11bc0a844a38aae128a8f7c6030c161c8a082c105015200923dfc0630f7d092605282488ca7194c39451ed8076181c23b8438a3d70a9c12251e98ef6104a711c11f0a4937767118ddd1b5207bc64d4e239c46078c0fd8caa9c47335c0f28e229b3f18343088752994b32940fc81ed040a322a652cd9f03fe079c6524d9f9b3e323a8f3d1e71cce37ac1268ea6a3cf479c12782591b6d479e6e382531c91479633c82a0a3c71a3c3a750939512424c57c4095806e02528f0c14300f5477e0f381a4a3bb079c0f68dc0a3b71ccc3a751d9830a23028ebc4b10a01475600e8fea9b87390c6e182531d41474e8e991d51bea09746f251d584b2096c78751d39b863acc12f8ea093c327841c9838d1ccd278678683911ce923be4f088ef031e061448351d1a2c6196a34cc2a70d31473e04380810049367e0f98d9ea39b085c0d841b38c1e06ca8e5c5652129472647b84ed13f5471e67d853d178141de3709076a38b16842d251c381b6035401251c18086011c29247bf83ba1bd4319876a8aff1efc41d87bd0b56030c21f88490afe12fa8dfc5651f71400609b89dd02ba048c09d900102f546f67b3874ea377072431c51b9892e00923cac5670f2946de3388498a36b159c24351b3807a010429251b1a13e1d3a8d7ccaf028635a28d6d17d0c06088a7cac13702fa05ec09d8f94a3573fac3b4517d807e45f28d4c0a101c9469e67990058eca40143b351a58c86468e42987cca3431cc4452516da2da1d328cfc5970969264629e854d090923be4c8818911dd46762f286dea3031b848c0516f825a2d1684c880522dd059601f8b44826f059409b8178a33745142125199826e2e228cbc6930e9d4656321807923271e94437518f89961402864c5970ecd3fc609d90c88b4f169c7f8515d81be05ea44ec12d113942b60c089fe96a31e142e14aff82be05c2518c15d02e1128e2d18423094522761e78b50908b093412d82591cd11ed612982551d511b4600890ac8a5714ac1ef83d5148514ae51883d715fd147e28f83d107ba28ca28fc3d9079a0f6c52d44558a0e147c41f88450c92211c368889302961154387451f8a0e14ac28f918f02961ed43688847113a45728c7c45108be463a8c8ca6d030225ba8c7c84711221c3a8c6c801115642628c5c5a30a39462623c846b0aa1461e31586290aa146162cf851ca307274c0c0894a968b45f43a787530e6a184c36f4b43968a2d0a8b1c60522c546063b789809ee3066412681a69e030a047b84ee384a609647274e0b9c163b8c7808eda9dc70c6418e8df29c17382c7718f3e914b22942d2517d8c1e45f24f0ca5713c206044ac517f940229e40c0897ea2fb09d40dc4b4596821dbc5a2517ba2f6252451f818113a145ee520818513a545e637086e312a926062cf9104922b260448a51778ab2280e36685a32209267e39c83a48a37108c28d49819302267c0c48a029303063c0c08a7a922b23e448a8185130145d61d28f9d074108b604e827f045945ce13688669dc70c547715171807a0492402c805116145be1e88b50a2db166c0b8516b9fde1fb28a5c08d026a3e223cec163229510c621881230f3945a63cb8682914b229442b5167802602428b2c827101141060559040a2c7180c3a951618e620f543ac515f86220e627fac05d21553dee183801f002a02f2567d14f0ef61ccc3a7860b0b62058c7bd8acf0cda15047fa8feaa2bb113c387515b8a7213428acc62719e5455e2a7817ea2ab07147cb834f05fa00928a9c6e10e19454632786550bd5453e3bd87330e9942263be9088a29b0b84208514b8e7e0e928a4c6570e55451e6798764a28b20b43e646a18d4a1a842f551438c1a10e28a0c16701aa05fa86ac03521fd433606190d48947146486684a2a27f1464826d04d0e1144f642488aaa277184421a51398266024a89bc35f0e1944d62a58486a26711042685131826a055a897c08102660542896c041086d44ae02091298c2210ea865c59f0aaa13a421190caa24f05fc892c0d301b20092891cf8b02e144863bb911f8e664476375876285ff0bfc361511b8ca617aa88cc57702a9445e30a9028a22b04c40be51138a9e055a888c13102ad443e0508810a16704cc859510d88821402885c66d0d29442602e8220a20f152c26c5105a0de1472881c0410871440606d817ca1ff028405e50fd9152192428e50fb8ada16fa87cc03b012143de37b876aa1df058c39c90eea1eb016404850f38e7e1d9204cc0610131) (ReplayFast.packedGroup 6 0x1b8c096835f25e22dc45a291e917613ff62ae818925ee45bc8a786c51296254c4ad835f1ff945be97b894b12a6256c8b78986a5ef058c56790bd1062043c8bcc94b12a625f48bc835f22ed4bd6274896ea5e7058c39c90bd081e04741d392e7814a4b9a95ac56b25694bc60b190bd1062043c8bb8baaa5df1b3428e52ed8d8a453c540517fa2fe267453c818f12254bae7ad90610bb6179434a8750965f4bac1b58377165d4bae4e9835f13b545fe8bf818525d3062447b52e784ca02f2972c53b0a7a3e7a971c11f2596227c0a849cf86e20df44e7504587860ef45a54a439486411452d52e18022004c07052df90ea0b3c54443a982c61ce41d452dd8236048c0124f8182c63e02388c56306fa1c4296dc4cd06be2d3a65ec77919793b7e8b881709c9737242958e4a9a3734f468d82531a55394e7298e771dbe0e447874e53a5b639a41c68e52a5b70e4c1c78ed6a5b339743828e8ca5af091c2ec81b8a5ab10742858550a5a727b4968ca670302259a967c5b10a121ccc7b152cd85561daa965ce230ad6431495a50b38a7a42ca964c2a306ad0436097810ca15314ec85452c7826601a293ec44524f94b162a0850d06120d52959cea31d5a145c6b94e9f9d3e0fec2028eae9d3f3a7c1ff8ef29d2f3a5c1fd83f1080a3a8274bd2b31d2e0ffc77252b387ea0fac74a528f888a01a2822c3bd251d29d624384810c0e40a24bdc059006a024a487c90f030e064c53a490f921e062c4bd4a3f8ab24112389c713030e064c51f471392921c2e0c589028733058c959407f915220341cc407d80fa000403f452d8e1614b438952c3912221048ec4ffd8dc63ff444e52c18dee4afe09a8f9ea57b035c7c252bb8266020c0a852b9847a08d405e52b79c464ad436e9102899b157c2d184230d9a133295ac11f191146762ec919ca56742f401e92aca56315b427b85bea55f158c0888a02a55b1ce47c083a7047a02f2954d2a912ba0f144a648eb91d6061c4c552ab8b46146a081c13b02060092954c3b9077e2552947c3b9077e292a4cdc99b030e062c47a499b9336064c473522f83f248ba900c1ed240146062ae9180a14f157485352418ce64a3a8f8c3c524812c061ef8b00a3bf17d48ef434786560d1a3dac53923e114ae12687b48a3f14ac3aa851ea3b31dc48ec52898b3e4a22938c61124e13fd61088ff4a3d719e48f551cd807247320d3c195034d269613389a4a54f04c45c4529b8aca149294ac5711f7110be2b3842ea3b31cc41df91b98dc21d62837c4d709aa11248dc4adb8a122b6a266d06f0a3102b62ce80ad099945b60b485b325353c1e7408ebd049e3c92703ce071e0e0c941978dde9e0f3bb479b83291bd9381e7838e0706423cda844c565178136a6375877d0a6132ae2bb90888bbb17743c292a68bbb177483e92a6916f085c0da45dda552005c2f480230bba22dc8e586df024a45b245bd1d9116e060445f4ca58b361d3a42fcca5252a217c6d481f719554aa640792a79176062447052a585be1042951c24904ed4a8639c874ea5271bdc949529f883e142c94ec16325371ce42ce4e238ad6388a94cc7330b624a5e20f850b02ba167294acca51992371c0f28e1ca52704d42a8529182de1672947c2670d294a360988550a05b0294816528b892e134a944c5550b4949c6290843a872f1b6c67e4395872e161c1ca511b8c9a446a901c6270cea17aa609c5711f69302e055867924052fbe0c2818911d52f9e21d84b495bf0f741eb8ade97c72f9c5f78c1304b22f8a5f7c24f17dd2f9e6178be704a6302a61fc011003202f25fcd27117f2096412f8c3e97f32f9c12e8bf8911b0104306888c96f313ac5bc5287831223c2623cbfd18d609646235277a4ee2fd2942cbf51837306c1298c56984f309c1298c6a91f706240c288faa507030c50b528192ba0f3c4aa527f831e26728ebc5af0b5a475a63ccb27163e1dbc5924b13961e2c543b78b12989731e46255173814a45ca8ffc05323fd16e60cb85b8a4fb071c034527ba0b606a293cc05d011d49de61b825918ad49d68d186408bcf091c2f3802497df09345f7527198be30bc12d8bee98a3151c2d885ad0a6e1d2c9384c4b98a20fc46254c7987d60fec6264c6f8bda18042ff85fb18de31e4020888ca4e718b40eb526f8c1249ba938c7290f1149be10d926d807206d292ac21524a949ae3d287caa4d3177c34a526789721ea40655265843a0baa931c62d05f1498602e925f8c66076a92ec47b0125496e31681da9857496c1ff8c2aa4b730bc2028c4aa4b3017402c82ba94bb298c2118a5ca48b16c42d9924524b2490491ed23d14d5496692285b10b6629145a9925787ae2d1a92ac62d00ba076a929c6670461494631981d6961b0f7c5b3493b961a030c49d524f8cca1a0a580c3cb07ba2c02926c4b91ee530165f78c2f03c23012925c0370125075602e81d4a49318b40ec5165a2ca0e22923d05b24551b3e2ff86b90d9d49162d9924514870f2c1e283bf148549162d885b3248a2d2c1de8a4aa48b16c42d983b90786296a1d4c2350751490e0ec801d0bd549061ee83d1149948fe0279220a47b0f3c5b3523b8c66076291cc33d037948de3f682d6a46b013c0e052338b5e16cc0508a12a46319a4118522f8bea186c8d281a4a45b186c321522b80a60a7c910522985264882615c3fb1855)) (q (ReplayFast.packedGroup 6 0xac0d452b188923dfa92bc4af225921d643a92df124545de7b18498a22f018c07050df82c620c2296c63d0a5930a62158e2294071b4486f49cb8a7e1672386c4f50b7d16262b885be8a37206c3e6443986ca0dc41be89ca883f126c9698c290ae216fc20f8e23023e322420d8611087205440b892b702c210c4859441fa22e146c20f8b848a37107c9698c29093615c42c492b70a3516269698c290ae21624711811f0862106c98f81708b13107c28dc18712f912361ee9256883f1c3488b841f25b6445c386841f22ee123220fd2d3185204d42b8858902ae054c386911725624cbc50180810a22126c969811d086e30a42b885bf09fe445c087870d0b4615642d688df16f6107c4088f8b0846146c41f88412686048c5b2534392ce0e6439c8b110166167416282e718614ac696985890e1a445c8a58a03966e0dd455b4589a65e1b8496981350e1a30a42b891170b12043c0a945898ab2280a246d11718521c3499792b126861b842d185070b562cdc5c08b65147e12340ad8588a687445c386932f0dc2156485e810f1407280c59b532fa65e445c3868b8ea683061c4a9470d8e1a0dc4882c18712951c3699785a30ab2061c4c3894b0dc21b34882870d021e224485e884123b2256a4a7c94506be253a96dd2db169d4cbe6148c1325a545de8bb8b4e985325fc0c3932e9797313c61480f517950b461688ac6a67f09a4834533d8496439a99dc6f7198d4cbe88b8b86a5a7445c969932e8fbf1f7c2f552d3830e4b4a89fc559227d4cbe88b932ea6730714111532fa65e23da99bc56d09ee171299ac67d09314cce7cc859ca04b10748124b2b86ee0dac5955331821e42f22b2c5652366227a997c18325a54c9684f9324a5a705cc969532d8dee1d8a995c24d1be53ea67d483a2a6531b8c1b2870ca64f180c32c46dd8dba1a443a853258e9e1d3436b8f6696e74c945b183cb16e54c961de83d717154b56778832d1bc135de6bb8dd71d8a0c6c6c046fb8912076a2f4ce031e06078c71e44978bc617a437d92d4883f107c24b8810a647087c4648228912f05842ca813525aa225c40853219c4615ac08f8831256e106c218931fa5763e2a98ec55922094c6e00880bca633028498853178aea024a98ac13506ad4c4e13791cca6230164070530386ae0d3c3798308a22f4c449814047808e445a988c785082510d66cf8434a61f1e1420b51d18fbe4742986c5d90bbe196a97fc73902c64bfc76f530b88f6197a984c0431fa14c1e39b8246a18b0374034489f8aca3224862929a887311cc44f8438a60b09647044b5ba60a0f5c1e78b5aa60b2dcc1ee8b48a6070f940814fbd9ff646e2238c4711f794c0630a8f5ea5ff041c1d252fd85c2103a97dc16325ef1cfc1d352f3898e167296cc2e3082d4abe0218124a50314ec29e8352897f030c25f494da5020f5c1ee894ca38f01640474139869e0d5c09c8308839f073c1ab51c58c220104814518b8dee1da28bcc5370b394426305860d0a513f2e30981b69c9f393c1eb83df1611393e5b983d316452e567378e4f04b236ea5abc44909b12d568e68df2968b19fc2514b3f81ba0092384c70904512cbe2ae85a10d9a229246ec1110d9a462a46cc53b1f951c26884809087674b64742412387ae41da081c70921721c240818b8713da063c4b341039f62040c46c8a0116b20dac3718a3116824abc5d581230765236659786c516aa2d5c2d98b3f172a106c46088d9253e23748e3812b168a23925cacb5516ae28c459786c520022cfe8a78b3e965f3ec45ab86e30aba2cbc386889b10ba471427484ed12dd2d5e5188b551f622d5c09192f296ab3ec42888a31021e432c5ca8b548207040c5009179175610c451883b391c20eca8bccfb116b21b8c1b592af1681040e08186c522f228c497b914f167e159c5e0841b25f300f41d95199968a256a59fc15d13fe2cfc76f8bad025646645a28b6ea5ef3ec45ab843125e545e608186c51f621444518914f021e00f48bc818f11820eca979cfb111b60ece0ae92f913b9040e2ae8fb109364bdc5978a3125e61b8c386889b10ba0ecc8e284ed09be136c0878fb1165e15742d9897d2392252c45d89790a1210c42b3812b0296110403584810f1e453c4c38b4512b62e2439c8f6302054be60bd80a102054bce7d892f2a5ef057428881371dbd4bce4ed818f12a51c263848b8725db4bb4533510d890a443424152db96f61b8c96d8b36a5e313b44b352ed8312259a8bbc35f166d45be1ba8922972b1b8c2ae916f172a0d7c50151378dc644da87ec035081e0d5c7fec2111f0f017404948a589d2108c7c385a490b7135426c84410a091c268bf8ffd20ca41444528a79150229dc2d08a4125da1b34370855d026a1bf42d290a710b6043c42a90a9029e054c20783570e1215d41088660914b4144832849b114a2ec45d586e10ab24bcc5a08b710d9a056c1eb87310eb222a4455880d0c9221548c58a3f0646457a452d05120ca126c2d0855d03124bcc452810f21f945be59f90cb167543f64a5895b130e25f41eb86e10e621b3487e8758914b15742d0813502a615d44ad898712de0f5c370873109d222927fecffd14f229242ae86e314820d7c8b78a5922ee4714976c4ed122545de371885710b6210442a909925da1c328b7c163217a20c4087917714ed3ff67fe8b591682) (q (ReplayFast.packedGroup 6 0x16729eac41f12c11d7e2d8875f1ec64f542ce52938b624a4a9ecc133112945de8bb859c815302a40ae80e2a7af13dc07152b78bfe4ada7d1c12f1f454f567c784c509314f4e3708a3e95e71a6c5794a198cba196c3778a188a574f4c422852b1c814f4e6e08ded04a236c29e8c5690c514f3e7798df303c638d29adc10f1461059e0b3817e8e074d6c38387031e614d6e79f87051e654b560fd81ef1b45474671581e31bd1355e39991d090fb355c43e92d49b9b0cbc6e652ff86323782762cec506260ca46e74ec59bae0c7476252878a62181465548b1805217c422f8517084e4d343224821904237f42fc8df6904318042fd8f4c8d830a1c34f44c3a5fe42f21cac78308250416082817c80ff0bbc03f9098868b22a445588b1101a20044108395250e0d12225c13526b6452c04083090bc2143436085510b3a130c225528784f61032868d0d10bd53ed60ae85ad1f6a1de429a853b0a7a4a1c0be4037a22a00dc0bc53c98e72058c9e453cd82ba415a314c74d0e4a1c9c314909ea79704cc0418f88a11f052484753c9a0ae4a823e3c7c721314f1e79c8df3278b09547375157a2ae1daa825c6030e4916ee16a87ef203248aa04cc2ad231e132c2dd91a90d6613fc3b080989913412c4314aa180ba11ec32f809724962a8409a92548a5344242948c890966159c88153c3855e18b481053c1893a116421253bf8ae217129dec24b0d294eee25c939089e312e427853b9a312197a9c8cb81174e1dcc5d44bb38bbe1972085d3911765019608581db00ca1542923d24703513b6631081e123fd2de65bc89649ba7006400980929afb374c18d8ed9065e0c546be4dd3a772374c6f8831f1b9d374e18b83311ba54ee66aa8d590632358276cc31b1af20c746c9431b86660cb418d8ed8a76f0064009808ea76b4ed401780331b114ed66ac80311bcd4ece8e380592172038a9d8c5ff066600bc0d4526b805a49ac03c47e5813a21ec06587af0fc94ebe2fa81a8a75b078c0d453ab8fb21f9c9d4c1bf001208c29d3c56d0b894e962ba9025004a020c24053a38ada3ee29d0c0d5273f2044518539d80b246a29cdc0df216144e60a99139029d40de12a9036a50f1ccc056876291d723ac59ac18d030623fa089c10102251c4e3898a3d128a062459a510da72a375688685049aff266c4c9928713d5358e9cd8d7f1ac60c5c6ea4d7f865a0c546bf539b9be6365418d8edaa73333ac22f8f208043008400b80bca72f184488153958ae615bc2825393892a13625d9cb8d175e1dcc5d95391a7222e3c3b78b86a7231dc43ba8bb0a42f485c03e526ba4d6069a0dbd01f036e1824242538f8452088402e81dca71b17cc22f807d23f210929c5c13119f504162bb803782ae054c02c803702094e2601c901c848302ac120538782b604b41e781768b0342e40ae8a31026e16029c2c5ef0c3e118432153838be616e49c0c4252473209c3e84ecb83d248e26f0cde11ba63b641908eca9bc337846f8830f1de1378618683151bc14d860a78157023a150c2a4813326c14dfe0c489329727139c5c952978b664a5a9bec76d0825257652d818912b94dee499818914553e7e3778f9ea6f3057487f817ea6b315bc2e2535589a2135422480e0a00315dc393475980a60a140df467b82ba05ea2c1c7330ef21d3221cc3e508722752121c67b048516068008ede81d303a43ac88ab115e21243e0858302ed03a62c3858101d205da95dc45f084909ae1358fd09b0b0c0c182801b0bc207726c0d359170d355e6c08d85065e355a93ec67d048946160ab840f00ba08440ec517582c602d405d9174a08b021493e4a43a08a290a379c555230905ae0b593548a33155428c42ff8de60bfa955c557255515862ba92ba88ab158422a457f89ca15fa4c0c5591301451e37b9146972713bc5c95107a20e1da2391c64b0e453d962b487830db63d92875c53921d54dde4b38773130d4dd60b187390a82151c37686e90b3a4a7c7b484930fa61d42293c11f0a4d2c5610982e896032c045a983d916294dce376872a8047008c00b8124a55f041c95753718392089a9b7c64b0e552aee80793090ea12496492807115754db6287850d060d4dae7c182ad26954da61d3859d054a0a9c29f84d896af12445ab53638aaa4d8a9b2cc310b394b1e2ae92c6965702349b249cd965627341af89d6a69f4d3c40a5367807e4cfa9b2c575132205529b1c6c523094d867c5859ca6b34d645bd535f98aa094c60c535d9e6e39b41288eaca6b704d41a9535989de259a9abc50d0dbd4d5617e810ca6a7124426a4a6994d244dc4e652ef8d9a44da598c57516614b1e2cf92ee8a33167c28c49cb8922272c26c41c7838e4b1a1a8c5af06a110ce2198524967f072411040d781ae2cfa9a8c54b00d147ee8fd8424a69f074415f534d904e21aa9a5c49109e644ca7d7c5eb1f323eba67bccf71bf6079471d439b873622a2826d04d0a393e8e2a181331f45444e08f814ea1d314ec8894fa982da43a4012439b901a0e6a057cfa9015e09129a4c02b0bf606a2938c04524e14bae08392ea9f7b15f47de8a3ea68f206c3ec5345808606c29a1c2ad21ed41161e59044997b3ed429d8cbca65f07ac91f531f80863f2a89fc6e1227d4b7e03181da96db0f4c58a4b6996d2138c5b6452d86ea14b296dc05900494b4e14c8232a56f) (ReplayFast.packedGroup 6 0x38761ca88df1b8e203c4704dc7832622ea292c56b0a492ea610d9388966b164c2c685508ab7156c8514b1d8cca17ec3408fc324152bee339920c95e70b9c0e282ea95e3030c58e4aed930e2a040618ba895af0ef45bb4ad18552408254dc329256d28a607c846100f927062f8845f006126de13188b6936b12bc965498b84e23f6a498c10f26c524be66088eb81e231fa43ac0a1263646a2231c70108c520160cb8621202d1b8e64981eb1b4515fe1e886e7100a4262225c44b0afe42e43c293a28aff112c2bf8aeb27ea3ee22bfc93320f206344df44cd8db61d32225c44b252a2bac49981871455112e22588eb15d624cc3c290950aa614d42e1880f125e16b4a1b89c1131626d4a1a86e3289613d49e489bd136e030c2bf444b88962bec60987790e660bd4832943c885b121c241842d2049112e266844b137e203c2f3844b0302060c57587852396130c54d89348bcf3ec4515444b9f6228ac4079295089624bc22690930cbe2a2457581350ae2054c0ab85e7023a01740d882eb10ea38746e381e31d31179e497844d026a15c40a9924b02ad112e09a85710b5a054c0ab811d023202042258739253e3ea2225c571026a055c0408153023204740e28fb10b1216b4962844b0df2179c46a8f8a8bcf020408c811d0b12203c83e929515d616b42da88970e8e1d142f381871261179e2d688970b2e13d425780b501c650b42f382bb24ca085c30b88d521e1225e2ce84a721cd112e09a81530232055c44b844a899b28a457684cd15d64a544df44cd937e0f9417386e115a24e1c2b881350b1224bc2268ad912660dc41648ad709ea2bc497184cd15e92b5e3aa8af30d663a72514ca291f622cd2514cfb115a22bac3c28141101e472c2618af923962a6c3709387143628a450f837727a63fec8b04a9b8dc2170c8e5880f125e16a42da93870252060420f8ad7021e24a454d897c95af4e1c0b881650b36057c3a6874f1f8e12c46b18ad695371b341bb8454900b201409582ef1535260636686e306be2602569c42315a5514615682e692634e1c498841f126924be4978aed901e2be2497caed206624bc2da938715e2107c85c8a2aa89f0ab433d544da0b6482a497c92f27472bac4df818d126524be9d1892ea89716d49c389bb0f0e107c4e0492f937224bc46981810b02288aa1bc18114554e1e9c38933030228ac3b69437289342549fac53d13b94e1e9fa89be8aff15fc9c353f5a7ea50da8e0d1c1201910262048e94a8870a94120543795ee510c9be943715d5511e23d85048ff704cc0ab43358ff60cd2a22c5e10df20c241a95443a88647a45754bef97de28aaa21caf70eea41c457c54419f86069a95dc02d257550fe96a8ca6a2b31bac88f91590ec950f64758aeaa877386469682911c8150e628785090b2a3b7aa1bc77315f549460c789328047008c51841d783ae494437a8768a86b26d4096898aa6f305749bc8cf5807a05c2566c42319e91e663cc870e90cb0ee456647ff8dce04b41e183ab0e620bbc3ff47f78192066e3d787d6801b066411987e10fee2194006819aa8674d54073543196222c7c3ba8773164a4484593542f895e11c2a16c59d0e663e6aa15c607220550a63828461040e191a91dc2ab24750e1619b8384a84f051c014807aa843187ca1054258c36190c434823b052616e2a11c61f03e65086321921119e14156020905521cd1e2e0cc809d00961e2aa0fc8510d3d50761c5830aa83701747fa81db012604d481c500783e6401aa0cc035014225ec15693b3269602f2909c23b10de1e9c91a864506d601ea803c61f08be17e490985b88c7f21bc31f40318062401aa0bc1e70c3e014c90a541588e64b2c048541384263eaaa08c82d0f4e01eaa07c5ad0b621e22a06d07d0a09502e30f8d48916f00e445b54098076450aa03c645232601ea18fd34d0c8d045634a87371ec5040628b803102021ae418f8114a5974b2c21b54058552445a876c57321d9500e2b986ef22915006300842727ff45140d353fd8db63b7a9fdc03501214fde0c690b913a12a0e541859b21ed4e867f8855090db1bbc2bb909710da1c9a260c43f09ca13029a0cb370326252a883c15d1061125e2d98fb1092d438688093a0a1931bac8795009873a43825acd0c9220d292632b8a8e93b7058c80492a092a729245a78b5912a6276a5acd3f714924d045a74953831a254a33bc677093129264a988db14922d640c089daa7f315cc39548db91b616029fbd0b914912d664a990b914924a540c48b58a7eb1db483e53f38a9612029f8c3d50d361cc43ad4a8f8ae6121a50bc4cb0d65282650483d307aa285a504ca0b07be2aba4d1c55108de055a48cc919151e06240c78a092172268a9f7c76f158d4aee2f992baa5ef05a497b53a98c4219a414993a890c708ec7e98cf10b9a218a9f6c5450a72153429f9187043a11bc32e4e799cce38b41488d3a9a97352c6d381f319ed352e0ce81ff19ed35260df92110c81320e6a58c8308be352265bce7908be32da9f5c45f1bed4fa679e8e6f052638d24e5c5af13954f9e06f876b0b2e166c26c854d02fd4c761b886e10ee21b3498e51018266440235fcfbf0ce61afc12353e58a1a0c229f1c13506ae055c0a9805d24953e9e7d39072a7c3290452c82ef14914f7e20f8b8ca7bb21d45758ab7059a259a9edc4a70e66))))) (q (q (q (ReplayFast.packedGroup 6 0x30241fc88c920420cdc10a838102922ed21c6cc09071a2f1407b92db17690e3607680f5176a30641c4c03500ba085492e431d82f230240fa8c1104b24f9c0d181a5063a17ec60f438382f230240fa8c1104b20fe49f3819d183a17d40d287c50fda0e0c13b8a8905b608a40789170870705e460481f527ce304412c8c1d0bea06943e287ed07f20e0c5da92db178a03c416d431d8a1200cc18e4383983a05e46048c1104b20674284806b045248bc22f831d911a305a0bcd3e711c62ffc286850b02f23084319883d176a00ac0fd8aa107ca0c7433685eb0bda180c30581a9183a308c3e48705101605241c4431d95420f944718bff02f2308441e8bb503f600ac1c68c1127ce4e340d187c910160c741098a0f24e50c764718bff02f2308441e8bb5005607ec5508c11271a4f9c0d187c91116204c40583e507ce14342878c1d286a305c8948c230e0a0c741c18c0ca253142429a91c5008212bc3fc9128a86b238c5ff8179184220f45da802b27ce07ec608938d03461f2c4158c1f08be1b3c60c8e99178a507602580eb24d54b360758078984b173434043e791c62ffc0bc8c210c660e342c983e70e9e2d1e33686b087cf238c5ff8179184220f45da81fb005618cc1c68c1127ce16542c9850d0a1e1acc358866d182a0e9c9c683e703461f24405877b168e0c2c507c337184905e60bc817311c62ffc60a8175141e2f12529c27305cd05e60bc92cd283a2ed40fd8acb259a1a5c1c688e317fe164c5298c1d21ee49ca529d41d176a07ec529541d82f24b3434b838d11c62ffc2c98541000e18b460e81fd0ed62b2a966c8e317fe084c60e81df0422294e30d8a52984b05241c04aa1871a30444718bff0a8614d417483fb04222ed40ab814913d9294e2fa93e70a122ed401593af0f9a214c32086430e0a113422f8c232256305a0bccc15071a16542c98543074e05e452c83d51471283e0509404871b238c5ff85950b26164429f854305560aa426c8bc5182a05fc1d3838d02ea2a84529438d91c62ffc1548c15178a05d44718bff0a1a16542c983a70a1e304460a838d181a0c2c0e8941d05c20b7c2a182a902fe14fc2c882ab09b230842a092cd1542283c5138a7303fa4e343ab8c1d05f21e0c6124aa191c62ffc1558c2105522f1425c8c19283a0b842a1859502fe28540fe81fb183a2a845da541d9822238c5ff8c1507ce16542a182a902fe2f14a00c17514cd2d1e60a83e70a82150c6068353071a0ce45a35257889a117c2308c1724ae3062917c02b27ce07d40d187cb0f4a238c5ff922f27de30848ab8bc4a7df012c0768078953f30742a0853518461ca43828a9e91c7238c9f3c3211821238e471833b181a143419b93e691c7238c6085171a5b62f12471d3ef0f92202c0f185090a1e0fec471838117ae05048b848e387f6238a9fac14900f54fbe0f1850927de142430085fb182e223460f53efa75a06940198c17111a4e3460853e78a1e0c1a96dc0350a16143c05092daa7834e345fb825717c14e3612f8253183d45e629a9178a71307949c144f181de127427853838c4248ac9b1d3470d3d4d5691587d70f5e032a99ac49126a9469630d802b03fe11848d28f58a06b175c2ec86ae9d8b13bc5c84de18a1216726b0c557206921f62ba808d0ff10d1e43e8d61068e35641948d929b9b37347628de0a5ff006c00f80e09b9b4bfc6e64d6190fa0d1c19083251ac146d62758b9e907b08448da44f18d9e11647e4883d09e14ca63c4871b0ea14c6e4bf82c9163d4bbe22b85fca5c71de42e14cf988be33e2962c8df11ae0b2445d442788be109a1dacb41033e2b1a1c1c383076a0cdca0e4e998142132c0318e98a1c717bc30d887121c6190a3f2c2990fc94ade0169382a39300b49c645fd80664722080c5fd02011ffe1ac87fe838f02040e3529f80665002367c5f927810c7618e86cea50f1bac94350378bf640da452c5a111494a4e3009292a14709448514a9b83f62a6a018c5fd00614a661378fda84eb09d40d940b181624cd293ec0b124f929a69948a68a09b156482652978ab24bba246c3cb09194a4e01984289fab252c0c4818f148242e44e944c19faa1302925c6ed0c5a14c23a0c1d106ad0bfe3a082fea07f0fdc81f520f8bea00bc8d281a2a41b051c03d51c98c02466c0d351b580ba48ea8a1c041111a12cc8da9142a2af0ad490751498bf63d62851c27f013a494a849d093214637140f68dfaa147079c0f08ebaa12738ec70d81f91b4d405e2d9859d0a8605e226fc4df12f1391e8e48a009c3b17ec90548bf917e2b220a8c5750112054235ac2b30d69201e40383809b8f04f498148e3828a0e02463c2d51fee06f245ec6ab27cd1d7635580df16b24f9c3ae9156916714ec3b445dd917a22ca24bc5730909008e24b85dd004523167328e4704b236d2011c8c72172008a45fd3ef1595008e24b93f50836008c5e092970e8a104a24bc8df11c6405c45d818d092e231485c88be91c7371c46f48cd8aea4a4a460c8e30eea238224bc8df119a424c70e88bb031a23042b88496a127237c4639017830e22ea466c8df2532304c4608183118d125e0988496917b233445e4ffb9cde3abc1288f389f874a6c8079088919b01c403788cc9d3b15cc8a44e99856a039246dcfb111b522962aa88a49b9b378474c8dcd1d893a666f083251d89) (ReplayFast.packedGroup 6 0x3dbc1834ecb826e008c76548bd917a037c2a7817ca45f1ccc3b552278ed21a347f54cd19a5a334472049d9894e16724e8c9d106b22762570c02315c144760c48a4099e733cc88e520d83f637028e7ce951d420cf470c4b6996d22dc28e0c42314d946ae3558cc681b7450406d8024a34f07846f45195806a12128b8c85b0a0145be2cb8599074945862cb874c89834fc434d80c50981454e776825b1bad40063779000975b45845d6433186460cc48a9516b812e336a8b0c7731709456e13982e4a2534ffc94950b7860e35f26d6c039205535a601f901c9653079c70f4b2399d637cc0ff8f32954b1f4c3a949a7954a0dbc1ac89a6954b2a941ae89a896432c843ba877316512c8659187711641128e27484a2972b35a4756824d1cd923164628dad04a62e526d6cdad1bd1420601f905f9fa240343a943e783da0a1481783e6a087013c30f91949dc733041298cae9c9735cc1268d6a9ad3094c12c832d1ad13726735828d1a4d36e63c682d88b8f171c2e4869e9b5b23141278dc4972b39941268ea4908b2e54422932b1d5d2116771824f1b9514ae29588451b5a093c12e8db89b5b372412b8dac908b14ac422825f1c9540ee0529021950e4c1c3a74f138dae17aa6b0c5a31ac1393e30092469b7f36fc6eb8e55049a3a526dfcdbf1c7e09646d74dbf84a6093c6df46d78e6a1b5c3a64817a032205a53ecf131c9e28dc1ea8a7ca0230a147074fe380723f42789ce4f14ad3b2e8928f949d8f45bc4c24d6d8ad635b26e3d30306ae041c854422b8e6208ac1ea839b22c135b63d98d6c9aff00e410681b09adb47045e04d498cda4202611c08d0cae08a2610c22b07aa35b255fc5430a820d4a557c20f1fad2ab601c81b09553151c1a94aa785be2a22551c6a70dea331a54ec6eb27f122ce4599094900f0cf44034a938b8213fa546c92315172b1c0c48a149417178482142dfa0da0b7a504c18f135924761d0905f074d24662ae91369197248c2768ac085bf0b8c54e826f05c60b7c20988cb123a28245578a8b0efe246450583cd12352a2e5548a931515282e48c90b9079a269c0c78aa6941347a4504491d951a24745518aaf1412282c3bf818915592a8e8f48aa89197104c16f82e3183e1e0c5648abf026e2abc18188cb15460d7c6ec83151d8d232e61088cb0b0130861af9010957f0b8c49182e315921db43c28abf1429307e7728de5183e0ca41938f131f6e361a60fcee51bca0c3c7674aaf826e04f40be8dc7288a4082504ca09244d2a4e1e88a9295532abc1ea83cd15512abe55183db155d2afe0c4841f01762afa082c131020a42da60ec7330eee1d3a532d1cf029d1a1e4148686830b35fc0c28c1d031e06045324c1d9afe06340c24c198a823e3c67f4c17a2361c920c2cd7f030a06440c18910830b25940c2890881cb0acc02c84cb0156039260ac4cb09fd0fce3ab83f316a5304603b85cb247d303e2fa81ff1eb130363348293046130262eb926897572e5c2118baa964b062c53646c38daa1b0a2b4cb25163d11a618e94388877181c23485510cb215a421d4bff8fa61d32592cb110eea2c925f0c0230d62469c3564bd784a203b413f90a322d60b5a5e2d15b0b7d1cf613b852b270d0e4e66e8cb30726333a39dc73b0e7a2b848d54bb5879a28da59ec3471f66373254cca99194d2cee0e683569543006c00a8153262e053a54fc0530c3e0a146a44a99953238b24f0c9e11da92a660ff8da2941f143c9f24241855e0902445c2871115238e14682d6919307b41f348c790161f52141c2831d9517c630d85f1040622c63828640911718840de487984060b52409c2812461142e415887910de47f432143f9a69a190a1aac383050e07ac81d41798b2a164c1d38178863b150c29a815682f3143428783090a163034608817917c215042a1803f07f2303c1aa830d063a083c80e450b8a1a143c1848c0d182222c4286850f0612303460783f9176a05e45f0803f0a1630241008813203a222a409cc110a1630241fc8bb502f22f8418e820f17fe0cec07b8812863b2ed40bc8be1183a0c7459d85090a7e14d42428487095e011a1fcc50b181230440bc8be122fa307c12e803f17524b6c60e8bc51162303c1fc8203119208345ff861f050a0cec46348c98a16302460e820302f22f847e58a9e91630c34607488b983a01ac0bc8be10a7e14d480f8c17090a117c54c4813861a250a285c17917c209bc0bc8be110260edc2858bb502f22f84409900f17ae00a40ef820b04322ffc6078c1d009e187c4458c1708be48343cf823b03820cdc19d8fe31819222e0bc87b317c1204e285817917c2150429a8c231026222c0ef820b04322ffc6078c1d0e5217c43829301183a187c5da804f0a7e14d460b8485005a117c322886910de08ec3d281c100f60d7459e488b82f24d145f04813981e142c5da8bd7005205e45f085090a8614d40a381551026077c105821917fe3074027861f0be21c144588c1711121134a0348138a162ed40a3817917c214247e28c170a2e27fa285c17917c247340bc826f17c105e60bc8c0e87cf187c3ac438d8bea079c1c642db85b6064403e438d8c3e190a1c1c287265d0c7628492568513117c95b417991c62ffc9f38c1102f230241fc825903ea0e0c18e87c90f8a202c3f6838d05a609e41f38bc5051230521f3c62d1822)) (q (ReplayFast.packedGroup 6 0x144423861d0c85181e0758d430142064c0c780bd05be27b211cc1a70f961e94015860724d6012c02782388c0f181c71a908d01d6350a303c04f031e01ea2e6cdf319d6173479086250082136c2fd8ceb005638743e587cd0f4a1e5c429872713a2181c3088f331e7e50a477949d1808233ac8819029089a159c03c80490096013c6a18e35211a0aa43fc91a88e4f13b497387270d0517366f98ceb08b2127431285fc8b93481479e896305ae1fbc3f585d11fa608c42e485cd0c85258e13f827b1a8638d41069156927b092c3d948b78c1e09c445b491d84964732485d18f107a350c71a88f383ce1a6643187c3034d0d2e13390ef0d320d2c95e8fd88ecf092c7e8473f88ae1092393c6671cdd177697a89768adf183488143a988c21164799942b1e410bee34a8673108908e66a1908d1c6908b6226821d04223ccc1c68e3483370cf485d40c78472066c0638c6718d643bc2b782fb0b824a84757907d012e33ac11681f703d608146f98e351e66183c7d5422da0fa025c675942525423abc11a8e6f0496058c1c585dd0e7233f41d486bd04ea3d9c3938619045a1f0a17dc56f046a09e41c582731cde092c83e8f3905f61f847e085c10496025c675826f1be63874312c1fb1de515be6338c6b21de41f40b1838b18ce31ac125856f1d5e189473792a12016170404b942519d61ce40118cfd0d22412435e85eb0c3208b43e182751be607dc393cdf3034e4e5c790422d98ce31ac25b8fd310a208b46a180ad1e023cf2312c26d254115be83e82e90f0e170416f80970cbe09bc591436f814a0e8a063c2390336031c8a6862506de170448540c7818e105c11c85c1018e3abc0cd82390e7e1894a1292c506de24742b786ef0e4e1cac326860502c6319c6359333092a1f4a39fd425033608e41b7816318ce31ac49e88f30e7e1d9c2ce491d93de299a063c19b04720dbc48e893d018e24f40cd8239123a0dbc485d07d23964254896856f12163c8249ec19b0c4a08e23aec21704321d7248ecc6718d60b8c87740c7a66e039c0638d4291e73c545808a45146a0f6c53547678e7e1d9c87984c50a761712312c36f0b8242542b788f286df425429e8b88847308e40cd87f30472189485c836e8c4b104c5c3436f9de627441b1836e80af189402b81be847308e40cd42d192fe0b445c3423993e63e0420982391d5e4c6c5c3423988260ba40c2896313e6058c418893d146e350c97092ff14ba11042ba914b011a29d448e8f15231e08e479e9405053a38d252ed2cb1e422eac5cf4a3793e6297478a493d946e24f40c38b0e94bb05d451b829504ca39ba4f9cc6718d643ba4cac24b017925d601a91c69277092c175475da7323cca0cdc19b2892258c0cd893b0eba2e1c5b88bb1077e3c523aec93b02ba1d745c38b71163e0eec78a49638a023cac5cf897f09c22e9a49dd1e92172236c5b88bb116fa2802484c103175d23c647889e500e626a2063c9091276030406389629213242453080c51469242e8e08a5c91e7472c8968f2120fa23cc485818d132925b603a896c91eb23d403989f2886b107c4ba419b96e6104ca1b880f086903460cd80d0886b2dcc2099437086a4704479c18311e547064f3818127aa25a221ad1cb0b8210d47908a6f238229da527ca4f14a9242ea17897d0846242a4f7d3df16fd279e4f3841f13dd23ce0c388f9083e23caa1bca791402060c5c34b7d8afe2d025b9d07d16e5009e013859c96e72df42098a7916e63c525becc1320e2104c53c8579083e2df2a1ac03521cd2df64ba818716f9265e2828f2a932b265c4cc8423132950be486818d132d50961fe84ff1e552b5ea17942515ae2e3aa17ca6715020efc52c542587960f5c5b2541b9de637cc9e781fb107a33aaa0bcd43231e3cf252fc5ef2815297652e8a5e91472adc4a988a316214f1612592a11e7240ec9e2540784963de43a893070a551c2601a87088e832ab40d88043029d1be637c8740a7ff12c465253f99bda0c3c76b53f196f6108c5bf4af18e8a4222163c2c7158d2ac60608af0923f2ac448f807512bd2ac6038806f15613e9e7d3852c96771be459d53e799823a9422c8ea29f0b1a5c7c253e58cd2013c3108293037e4d1c34e53d18e0a3a9a9c6c43f12f12d161e483bf146526d63628b44936301c403989b0929f01044da46c18c421b0203fc73100fd250e4a1894ea0df008c83753858bde493a278c02d09e1109e2f98426a6d307cc9c24c0f8056303a361c6e90d851b3e01686cea50f1df494341218ad60482997c041285d413e156904ea65716bc9b441158166045298bc0352835268e2ba89a2868b0f341a253038db64f42074c5a901d149360f994249f4715247d145bb850a16ea03fc3d100fd46262fa94169a970a6492649db80d6352a3a1c74313b5439630d90e4a24f12e4802c29f2705250e1b2837112852cb67f891268e771cec80244339dde395414c8d3286df0dbc5964121824210ca570cae1198d449e0b4912699db33b457050d19f324342124c2490e792d2e2038ee4960b46245a583bb160946261e083b9161521b6323919300f90d4e84b81350dde0d4c1ab8a0f038a07448c4886c949f293c2118a509a8f1acc073869b1a8d4afe37792bea60313d486152b181ba4ac295bc6070cb927161e483c5138949a678a83ef1de5495e3068482a463) (ReplayFast.packedGroup 6 0x39bc422809b014208e46a18f3d04fe442c2828d9f089a08c21a5c5b5288e3ccc0fc84db0cfe092c1368e6f04723cf48c785051a861134239827f013a08c67908f71253e17f43e1859f25123f4c42c8231106a19ac2504239a88e3ccc2fa81f904721134239922d1e4221ac3e28f7084730a04a238f3303f213f4a0484b71e423dcc28d8f7080a345f402841c189724e0a070c273022a02f2028c0e100a23cac0e0827318ce31ac01085dd09060104306914321ce110c84f40e180a23cac67581c104e6319c635860305ee0454805816f1b2a050c2da85dd017a391c02085750f6a1202028cceb1be600ac0e082730b6a319c63580510a0a1404604844d08820d2c73782391e6617d4070918f0cda442c6a1860b0e9a1ccc35782ab284638d2070cceb005611342208c6b18ce0d2c11c8f3304e603843058d9f1e7e1d34790859710b6028405e803d1b2a0bee9d8914513810386220827318ce31ac08a8695017a402c9c98011007a01040ae80e1132205444d582e1030908e61398c6718d6180c88582f71e7a402c9c9816f211a365471a93e90286013c91f85cb00f507068be81c0845b00b42f993ef232648b20e0cceb18ce31ac0e0822d10ae120c20d8041111a18348a18443088a3e2c8058f12845b3abc6f9860310ae08b422686031e5603ec0fb88cb0c9e08e488580b705f63c8420d90290dae3d9a17dcc6718d649ac024804b11763e2c6a1909f015908e679581f701f6232c32b844d0c0618ec79e802309be25dc4998985226616841368597092a39bc8a89205244e1d3436b8009130e1b144be926b227d07066758eaf1be607dc2da81c11e6614142268239181e092c42290690ce600f46ca93b110463cfa11cc5f503ee00ac3e587cd0f4a214c9f7922d282d07066f98eaf0c060704116c24b05f507069978f210c0216d4282844d09b607dc015867f24164a7c2fe87c30f96167c944823b1fa61e9442c93ef106a350c250918f091e3cf440983831cde38d41579172809b031c026823926263ce46f981c1045a16d46f9890b1e5600d49738e6f04aa17ec33391ed1e4200cc24e85dd089a1a1c212490ba88e08b679981fd1de5070679c85b512163cac51b8f3310ae232c4858f2b006a4b9c73782550bf60844116808d1de638d4434886b0c3e08ec3e29149034a391c000835d038128de10e88ca921700d49738e6f04aa17eca238f330a0a11342398f211216069c79e84798f9a214c9164239809a031c757823908f22ea479985c984063bca23ccf391d5e16d423c8f2b006a4cfc7378ffb0cce17242268a371e6617bc23588cb041a38d251bcf2b0436232a2e4c5b510ae11e67578035267e39bc7fd8505089a11ec23c8f331a86027407885c884733abc6f9823913e707d4779496b806a497211ccf391d5e37cc02680c7047225ac11c8f2b0b6a232c0468e471d5e3cac07e841513a306444b34997893a17f24b5c44d04b617ec239847b1e423ccc0d387cd0f2e214c6128642847308e442bcf2b0bbb1774344c4ed1d8906de34487cc809b013442b81b691c7077c0d8485799d63ce494c8f3304de00fc97380bd1cde02846a18fed1c6a0a4480387278f663c820dbc04d007e33ac0638eaf036e077c102901d1e6506de0db861d84960ea47fd45cf8f66120a2b3c24b20790ea6950903a836f3abc6758f390b6a06dc2e78f2b01f60ea424180470ace1fe426fc4df12ed173e79c8f330bde3abc6758505089a11e46a180ed24022f5c71a8e6f014a09a42e78f3d245a1e342e644799e723ccc2f78eaf007e028405e82691cde199c2358e351d323cf4916861b0502140443484b7283d11ae13d861f0c86214c9d541b79d5e33ac79c81b71e5603ec1d48f2b0b6a232c4bb865712962614779837102050ea67c883a91e4212744b541b79d5e00fc67585b5265e3c840168505089a06dc6a193ef0f3e3f4c851861c836f16d4675850508f211ac226932f1e4200b401f918f1e7a1c9c71a820f036d1c9e02783830fae1e9403d818f00f1187699f8e6e85b70e0c9a386c0809b33ac79c80c71be6013475782db0056096c0fb8e1d0f961e9422685fb0c3a3cac07d872700f91876015825b03ee38743e587a5089a4fbc6a185b5231e2c7479e42db99d6031c02680c71be63abc0fb8f3904b638743e587a50f8a1fb430e82da8e4f064485f461d8472031a2e6c0ed11c50b6e7578f2b075203ec16d404d9be633ac79c8c6718d6013412582551cde02942e681e50e4d173679c8df3009a0954737824b19d616d42e6861d1e5602948f58f3d0a0212dc42b841305cd215e3328279054a0a8c6a193891c69187622682551cde029412591eb1e7a00ac6338c6b09b618746a1804b01de01e43cf823b24561c9e71a82a30745187605291eb20ba0a9433e913310e917362da89970b9a3c84303c04125cd17361d48f39093a2e42026cdf30bf633ac01585b50b9a3cac0288e1d009a1f2c3e6932f0f4a214c7998607089a48b479e918f1a86012c96646079e5608e62da850480a337cc3128cea809b3c8479585fb19d616d40d387cb0f9a1e944298505089a013405b803d151236540288f33245a3cf48c7941d1a8501461098e351de6013ca13404d9e423cac2da8ceb0bf6069c3e688530a0a113494f928910ae1554280844118ca31a411c8f33090a15d4303926b009a))) (q (q (ReplayFast.packedGroup 6 0x3c840ef820d08ae17cc2358e34847306dc028809f007209aa0dbc0e11e560144757804d093637cc0db8f3303f208c625992ef1e4106de6f980e11e563abc79e81b71a8603d41188ed91c6908c60708f2b1d5e37cc0db8d4301ea01443018f3d013e18b492a8215000e08c44f9834a8463027c02e802300a2070601a8a8702da4d3a0dbceaf1e7a014404f804d093606dc71a81e1096604547908e6f0bfa113411c411584da04520dbc02300a2027c6338c6b042a49543168603006a02844bd888f08de2862070c45100a1015610a93c280a301547958f3904623ccc2f78eaf00a2027c026849b01c206dc71a81ed0c3e07041258ffb181647946a1827901ea232411d87eb24d20b620e0c343091e350c8098e6e836f3ce4757820d22ae18cc6a18007056239bc7fd81b681c308c402a8f2b1d5e3ce47998051013e3cf4011866501c2092c7fd80a51afe38d40f682870382350c77980391d5e016420b80251e2a49a419e895311460bf496b40e19e723cf4332805504623cac7578f33013e0144026849b01c24e14439879710a21fc41a08e3503da0a1c36090e509ca0b5a1a0c0591e7a00e424d820d0126113423340558462014404f804d1e723ccc01c849b18ce31ac2578055089e092c7fd80a50ba619e41238163112e0e7c78a8e351db60d041a78952889f17bc757849b089e38d40f6861f091e39bc22dc2690229113e01c8c6718d60174106925f22ae18cc049808f026a001c279846d119a008c7cd8f15110e05b456b92a5022901567908f391e663abc6328c691e7a13f471a861d050e07b40cb861b0cca10642f790e5270a116c227887310ee1e5c11d88510baa17443f8888b037e1a74372872f0c820b541e28055227a46e227ec0391e723abc02e820d0126113423384bd849606c2233c5c921c908c602880e59752027a02bc059012501466f98eaf00a23ccc0fc80571e723cac12d85fb009a126c0728e350c3e08c41a18f3d1a86119c737848f8cce09ec8b493aa88cf02ec60540e59be63abc02880571e723cac04f825b00ba0394233827701fa24ca233c6330cf2174c15892a303ba0fa435740e59d5e3ccc0fc8f2b04b617ec026849b1e7a493c872861b10ee113422b8fc10ba23c848a486411de600bc38192711b29014679c8eaf00ae3cac0268df304b617ec24d80e51c6a07841188f3d0686350c0288e6f0cce09ec341887310ee3f4c7e0925300064522028c05118150d0e07a828523fe0b5c81191fc8463078412d85fb249e0a1c439887704763f0491080012291039679c8eaf1be6096c2fd809f009a126c3168215000e03948ab82b11a8639bc0dbc6671f5a428a072c09f1e723abc02b804d006a37cc12d80e1014225ec9a593b281c33cac0268d4301ea02ec49940579e723abc6f9825b0bf6027c026849b095e3c8401980571e6607e40db914880af37cc0198f391d5e096c2fd863b071238d40f091490bfa44a43e187cd0aae08ec3cb924f1e7a015c0708e6e80af136c0358c6518d203946a1828500a61d6402b81bb0c46119c417884706863c5204fc23122fa027a22ec1bf04f639ba228c4b1009908c679c809f19d63abc118824b1ff61174795845123ca174c13c8e35207a3ccc2dc921126d1114679e87b308a11176675804d093612bc79084511e7a47942e982791c6a0a2481e8f3288a33c842fc8ceb009a126c81e8f33040a0f0e9cc92bb05a74d34916423199d63abc1188f2b01f6014449942319e72027c6758eaf009a126c2578f210bf2014481e8f33040a4e6428592ba822b3abc934841115d5038633385f9019345a43e640c7841e35a204fcceb009a027c7578df303ee00ac24d84b109663cac79080fb0c0211642fe84250496211441687a727de01e46a1804f15f638d204fc04d09363abc79c8df30bf6096c675802b03ee45243e68797249e3cf43e287ed013e3cac07d868305ae199c13c8e6f0176479204fc04d09363abc79c8df30bf6096c675802b03ee45243e68797249e3cf43e287ed0f9620ac3e187a91fa608ec6328c6909b612bc790842508ba114402880c71a8603b402590a31cde174c8f28e3504f21d640dd82d31e2a188c1a183c30a660324067883b013e12f2063cdf31d5e096c67581f715123a6410f405181760136063804d00a208c407088b71be503866358c67046209cc0288035017a045479980a7014205849738e6f01c23cac24785dd1812436ca16448f8bea3cac6a18f3d09aa12e433482991ee6220443f85d11fde21ec247819f01e6251a247c61b2706190c71a844d0422374a08ac60302290386118827300a200d405e80a11a86029c9738e6f0b6a319c63594471216038428285011e6617b4226885b107a508471a4231a2fa08c21a5ceaf1cde211490f423180a208c47958eaf006a0d2c83480bd108a02846a180f512650d2e02882311e5637cc7578035049609b40598e6f06963ccc0fc85f50bba11342478f210836223428d84fd1c69146e0fc827b094113f602e8f8b25ba05c2250c5f50c3e0e34434886b04761f140df849580023d62247ceaf006617f42768e9f217d0d2e1368e6f049627cc2ee844d23da3c844658215069609ec71a434b9ee217f43e284ed246d08e67b887c304763f4c9d4887b1c6a350c10a897a846337cc75780350cfe16d426d94471e6607e41a59069017a) (ReplayFast.packedGroup 6 0x13c30f92128193002c028941b013e002c028804d03b233ac06481b71cde20f471a8df3095609cc1508d4308a23ccc30f8239247233c2228c66d0c06189c10e82eb27da47a426986ac854309cc209945083b337cc04f804d03b238d40648f2b009e00ac24d84b31e42180422c8425105a1e9c07c8078836f06dc04f41d99be600ac005809f0cda014402682ab0c662d1c3578491019248240ec81dd04260fa47998ef3047220ac3e593af15360c9c1878f3f1b2a3edc76d40c988a2027e0058051009a3ce404f8f33019237cc13782a1239a33aa150c0c91be609bc24d82a11c6a117422d8f2a88bb0394737849b095e3c841448291089e350a22dd36910d6209c95d8726889f0ab4265904f142e46a409d8cfa85430aac10582e4819303947378667093609540648ceb107a38d40f3883d1c6a187c0728e6f04aa199c2f7868310e621dc11d8fc10ba245240d28641000242ec1af8ef2819317bc24d80c9181d027e0058051009a027c71a8f392532506c94c8df301ca39bc12a85fb0c4e0a846a188630f8638740d38ceb1e42087423b92b685434a646f982ad05423cac77983f919d6087422743f98056482c3e587a507f1113e55382e887f3013c1a0c0f924450a8615692991be6189c24d84af142e132c79080230d6217f42ec844d22b21962072c2a70cf2038204fc00b00a20134155821301760b92005c051009a3cf4005809f116e33ac0728f33054238d40f9861b19d6126c2598f21273217cc1fc92ba85430144005809f041609d2072c0510016262c04fc00b009a37cc04f8f3301ca38d425884b304723cac790882b08ae21bc1c642398bea126c25884b31e563c84019873e81cb3cf404f8f330c3637cc2fa800b00a2013424d82391cde12c42598f2b1e4200cc22b8425104a20ac428886f1a96190c6a180e5164508e6150800a813f37cc04f800b1e7a0144026849b0c060d0471a823927d212c42598f2b1e420f0c67593ed043a430c17293cf2832350c25c8ac28787180401981e5009e11649c0922086972a1c1a1c73902c6415a1a0c6031e7a126c6338c6b211a084c31694131a86113401183411cde0a6404e84b109663cac79084b90066180421288250f520d0c67593ed24aa3fd409a8a188687012c07780ca8683424431682130c0619cc4d282a3248649cc169c7d305fd0a8602882a322e508e600581b7809a319c63593c9150d027e005827300a1002e0288f390016092c04f81151cde09545aa411584960ea204fc00b04963cf479c8051009a126c67581b7022a39bc01f92991e6617bc11c88e3013d08e694c8f331f8a12bc1058f2b1c6a1184926411599d63ce43328051009a126c7e68e3504723ccc2f781f3013e319c635811484733f6c02841b7836e37ca08ac4af022a3cac8938d42836f4f140054115854a0dba04fcceb07863c82005cf3d1e721994028804d0936027c799861b270a21cc43b8fd310a23f24005811519d6085c01c81b71c6a08e473793e910f6303434f8d43013612dc9d94239842e26dc13186130c2a3cfc79087b9268a36520dbc039042e319c6358fcd00ba39bc43d8d4315a20aa48e3809303aa04d42ba8488822b002c79e804d09364e1443b8fc910e608ec95d8f21022a38d42dc829d1e290456028820b04de3f12005cf3d009a126c9c288771f8221cc7e9823b00a237cc6078ceb001639bc43d8d4301ca38d40f393a881cb0aa4108805923524d2c4bd400b809a126c9c288771f8237cc6078ceb0ba221cc11d800b1c6a079c1c691492456069c226802f1a863c840528d9500b2106c40890f8801737cc6078ceb00a20844151800b01c30994150409f813e4a64028409f9e723cf4028804d013e33ac10e8df30bf6126c0708e6f01ca17ec4bd844d08ee3c84927803310521092072cd4310f63d1c92740e1843a319c6358265014a2a241d182a3279d027e6f985fb1e7a0144026809f1cde038471a93e9009e0794310944d037d038624d908d1a8621ec3f38797206d027e2fd809f1c6a079490587c304763bcc5108f14813f014413282130c4a2a22028c04d09363abc04f805101c23cac0db81150072183c0728f330472092c0da81df041a38d416984b31e410b4e30f85f308ae190c434886b0476209c46484251a860004605845c8473038479580e51e6604540db8051013e0134757849b096609d479081df041a17cc22b8e3508b6187c737864312c608c6434886b0476209c0df8001084903960728115836e03847958051009a37cc08a8f330462092c42285d3181612cc8b98e351a863c8413c8457231108c66f98eaf022a3ccc0fc80e11e560144026849b046104566f98051036e19b4070804d0c06189c08a824b108a302c2558a870e722f843a68f8309a63dac20e87d2822b013404f8051036e038408a8e6f1d5e08e471a81e10c4e3cac24d84b3006a3c840d385fd0f86113443193271a8643d42bb85c5082249a46c0426b8aee352498c86eb251908e631386030cda085457491571f062f8208ac11500a106de0708f2b00a2027c0268023036e092c7f18f3d1d5e126c6338c6b1be621142598f21006618040b68f3303f2115c169842482db2a1c8b9803503820afc02c816d0e72415a0e0c60322e6017492a8055038106de0708f2b1d5e3cf4028809f009a06dc0728f33047239bc33484b304ea)) (q (ReplayFast.packedGroup 6 0x23c83e840f154a042a100c201192608146f5420183f207dc67140c98002032464982011bad032600081f703ea334a026c6e303ee07846534001801611bc000800b019233049c382351d4a02ec7548eab0cca37041508d2d224e38640268ea723da0854751849d158101367548eab0bf6186c2858ea3009a21ac117922d1d5a11349cb404d9d5217ec430804c854300d42478ea323da13f4753844d21c508d60648001198200d47548eab0cca370415082351a5a0b1c753845b00ba386414f9383094212dc22684fe88b717eca0a85c91d46113423c81a6858f4cbc1c48ea30c2a3862150c5fb093612bc34194411d4508d606480011982016401a8ea91b8217eca0a8ea3034e1f343cb804c800300040d0c46f0015000600584770001015607e8f248003002c39e81150001014620b8b1080030a8400580011bd2375c20b840701fa259a000c00b05420b1c02880011e6a3c9c69f80f50bf625dc24e8f1d23da3cbc7778707080e261485f8725005e1e3c6c8400180160a84163805100aa00047928e2f1a7a188407a91fe80031a1c33285fb046a116c8f6866b0342452400080fd05ae1fbc3f5901910a2488434f84b91a41116e332845b1c52449c69b42358bf61a1c7158d3900a606840d391491e2e00bc8f6851a80ab014401a938700461cf4052805d004a01547928d3d051a03d425c85d512f208d45ac8f6f1e1e104456b405580aa47b42e9828d051634d22e9c5d30bf606848a48001000617f431280fd05ae1fac9338d328bfb3c3469d83f701ea17f22eacb19127e13842758b1b08ea2c5a2e9c5fb1e4634e414686251dd101562fd81a1034e188a028c05100a916ee2cb874e89fb00d42e9448f893a265c4bb844d09de43d483e8b9e80ab3c9c2e18eef082e123a028c0350e7a008c02a805123da16ec27e8f2d1c5e128422685d28b770a1c71585c30b6e03f44bf44fd8bf619948f6866b00b202940d09149000200bc28d84fd0b76038c25b869f1102214480c87eb244240fc71345bb81be4be41fe8d651b1a113425044fd89fa2c6228dcf231c56362ca05878f0e023ca2028c0511e4a3c6c71781a7050e1f143f680fd05ad014622d8e29050e014227ec5c30a350156011873d0b8613f4145873d014a119c2e1805500b2105c78585bb0c3600d485c92f91dca02446c3844d064e483a2ddceeb080e16dc5c344fd855e105ca18448f880e259c5bf84ed170d116e2fd8665091d0b1e15080c919c2339467382c718fe0a3407a84b905ae1fbc3f58fc10f524524000800301950b1e064800b0542339467384fd194e1cf422d82af19c2170c11482c68a3724fc2768b1e858f232c49182c71521142e22b899689fb17ec33282870a350a86005846f05410e363008033084a4d341c642a1801611dc1504369850e4882150c00b01920da46f782a119ce00d42858d3f0b763cbc2ea8e311192187c3e887c509f9175602e94151e3a069c3e688530b92113432385cb8e0e3bba2ddd32f07123c7471881a7050a155e3e287ed01e20b5a285c00b01920da4673873d006a0a846f785571c62172c226847b08e63cbc78e850b07190da600580c90e7a0da49c39069006a324c12d8ce486d3002c064824b06d237b464985d51a260a342dd8deb0bde18946eb45bb8712368c2dd84071bad17561b48ded0cca092c005873d0aae368c31082871bca1d5c81f869d092b206c3f843698496002c0648369092a187433586c11a7a175471746c18cd617ec0d084fc8d0f0a1c1468d2089fb069c34384fd08e644b48e5850489fb34dc27e91ff1c511a1e6538ce318fe23ac900466b8c361884716461d8496125430e8d3d1e5a0a342fa86251dd9196607889228c4b186c38384070c821e3416a461d816e092c2fd81a1034e188c30e805d28291876475861d19b9188e27e8f090c3b0fdc2fec41512cd13f60788d36892b4cbc24a84fd0bfa34f478d8615a456416c0d345fd8c424cbc2fd81a1034e34dc2eac0f123fd13f67148d21034e0a343e287ed08160b5224ad32f0712337c63f81a7051a1f143f682d5080e334a1b4c24b001613f42ea8e2f050e3c3c3ab903f0fde1fac7e0901910a248841b484948bab155c39e44fd80161cf406480b7049619942fd855709fa09e402884210baa146e0d091490002406c91040518bf60142285d1a3034d13f639e8557016e029428584fd0baa0a1c54882230a364c422eace29194e11cc2e9d2cb21e9142e2fd8665016e092c997848f0a15172e02c85c9a81a02422abc0a5055e146c23345338ec618d40ee451b82ba05c420a92c525f1014602881a1034e45247848001207e3fdc91041a18cca0682028ce2900a2389a285ccdf1c524c4423d8059050e43d446b939e89fb17ec332824b091f06840d3447781764e1a237c24b036d032600580c9036d08b622f822c88cf0abc88b40c98496032400580f70816259c96c892288bb03ec0768d3888b7008c228c62d013d0a8679a825b1bdd08e63109363247d07667cc9306836f0ea439e40c9819237020dac147022503267548b1d1d55027e8b191b080a3069c542903e809b3aa47e78eaa80170144005809f019222dc138860f19d63f6c799804d03be07cc0da8e35002248ea026c051013e032402688b719d6126c259929904ea3c84799820b0eba17cc01692bb1c6a3bcc412882b105a) (q (ReplayFast.packedGroup 6 0x38bc2fa924c8d0334f4328cd1304aa349a312c5f503fe49d46074623996621ec63f46099966339c14c8c7e8bab37ac67181e51c590a5e2ea82971c620a3c73545d59cc23c441498e268ba738b46d181fd1c3d0a5e14e82971c1d1726332868110e217ec6f544a19c56329c0778d20883b379c12a8e628563399412a8de8846b368c12a8e0e845f403c0b84001882e0ac40058001045e128420e8ea723b63aa42f78279046a1bf427f87530db246c406486190c66077c3208e1910d208ec8e781bc883b002c000822f094208d4313860923b60ace27f91b08563002c000822f094208d46168c2f23b61acc65287530e9e3e3c06485970d5e178c31386330c5e18c420e42358dfa3aa439e8dc10cf217ec11a827905620acc70c8d2d00a6174c2e48ea70c4e2a9420884fe8ba71cf411a82b11c320acc696805304f23aa46e085fb014a19e437e90c90d4e1aac1238be10176140475283fd0b92194475345c9a3ba502a285c1e51981092607c8cc0846b4a8411a423781de34b211ac73d0cf20922117c0010016105c11b880f046a1d4c11b80c90a16172411782790db6184c3a786750b1a476c65284ff236233fc35484ff007e3f8405d91c50a02077c37e85d30a62089c2b9809107fa01242ea45c981921d3c39a867523b6446c7b684fe8a1708d43a9823701921d3c33a85970b1a476c65286af0bc6189c319862f0c621acc20ec03f1fc202ec2e98531044e15cc9ca90f509a508de20b82350ea6476c3a78735046d08be3a986130c6608bc8d843f7882e042a11ac4150ea608d436c92a10e7a40ec05b874f0cea092415880a50d6a1cd4652841d0a16187449188cf156e46c40bf83f70d52285469a80c31585142e901822f845e237a20ec2350dfa4a8439e903b016e02ec3a7867504920ac405286b50e6a165c8ed8ca5083a142c40784ff02fd1076313911b0cae1ab400e841d043e172426942358e9e19d495082490e7a0ac48ed8753046a105408586230c3a2adc5648771159508d6950873d0e9e19d412482b1046a458c11042358e9e1cd48ed8753082a08d2311c6270d5a4cdc7b5461d8c3a07840f68dea8c3b368c0fc8e2c8c2b2c84589449d9c56127471445fd9cca09ec71545d38e4a174c395450b83be1cf415882b3044600d495c8ad70a1517567918e2b1e2e17cca0545d38c2630622e8c5b32741173e7f8817c82ff3fc40bf451b956a0624506450b9bca34d47868f0f1c4e17ec54f427f84fe349c13d8d2084ff09fc808445d88ba338407a8c7e85930884319938e80a31c2411440018016000402882c91eda1d4c95091db0e9e032420b87370db213fc84f8e950daa1b6488d8407039a07246c289531d260ce475044ff91be23943b988e0891f00e493c42c980160004164848e89fb092c82f44a18016123e20b847680a300042478050892b00fc05d81b0891f02ec84044798a82164c3b14477a3b6042a233c0ab08cd11c66ab810a88b714e426c422f87ee2d2a028c22f00a20004005845b019111be83e85c1012d116e3a9874f0d761ccc39b84170c26083411b8023080f1f4c67f872b0a7218e211bc613046b08d436f422f80a22ea4000408f8126025c2bb93d880a3023c000800b00a208bc11b8ce303da329a11bc20503d638b2117c00b0002023c117805083d301840714051807e4cfc11b81b7057607a4203805085b725fc4c2876f130d0b268e581648543117c8714237807e028405e824b267e08dc1138923059203dc15042c9880e0b246698eef1dda387c72a8eeb0bde013c9f28771281508de0508417046d0b566318c530a2e2f6a163c64d00462a92150ccb319ce329c13d82d50fde1fac80c827d9fa64ea211bc03f267e02f4125827d046e407213ec40719a63bbc7768e1f1caa1994143862107064eac16d823b0f2e1a043f586850bf20b5c2708ee708e23ba211bc60911be1d3c39991b10c9a059411ad1cb0215023e04781df01920002117c03f03be4072047c0010016023c06441af81ee23aa064c03f1f961d4a047c03f267e083c0478235019207a40d79387017a007c837822f0b9e0ff2117cf07035a34e45eb8e64835f101c383824b035e105c1174235814202f4125823519a63bac7778ee91dda395423080fb0bde0a04916878d05ad08d620385c3082e2e1c4b38b7f09da06bc791422f92ce2dfc5c684ed26b22e1a0d7cf251e4e39942f782810c49023e107803f267e023c05e80a1014e03240f484070e0e45c484a8417272a2e32047c20f007e4cfc12580b3035e023c06481b703d2101c38382d50fde105c2e88b8d0c8e4e5422690950a0907a66698d331dda2f5c72a41b79b920a0413f8d3e8193399c6718f2d17ae34ea047c063082e023c205896711be204497c89ed0302299a047c411011e3bac7778eed1dca3954332827d207e1254442408f880e2cdc0478707171a4e5439586ef12a6153c1ae911913d9023e46f8e671e5e3c34140875716221cec5c7400181923704000808f1c32078c74a408f801603240f481b71b82000404781f59d4e07f474a41e9819233040648dc1000207ec74a41a19022448a064c1a100164e1c00080c903ea08bc6d181e91bad08be0059387019207d4000808f1bd6080c6eb41f5800207d40f08e1f000207d40fc8eeb011f0174005800103be1cf492a862d0046001c11b918b006a) (ReplayFast.packedGroup 6 0x6823aec75d0d36448435a475d8d02013439f822f000211c489083a8857709fc15d94308e7f016492c827f28610ea6117804d12d618741d482d127ba4ddc2768693013d0ea670c83a91b81187675291a71c5508be30e8e1923ba3a9a026c22f009a386239ec691244d1c5e085809f09d62e5c32587018fa6435a35acab7158e1dd4564469b956e2b1c3b98aca8d03000433ac27305d506de0db8cd088bb18b431a924b1d3a0142100c2011b8233040ff8ea6846f117411b8cc08c4b083c23d80391f0d075e37b81d688a311448004623a12e492c0ee4619927e25e434d89868b97153c9a845c99a7a09446934383850e40bc1c141af835e24ba11bc2371d4906be0d780eb1a590c7e22f831f257516ee39991968a1703e4792449d80b62252142c2851ff2232213fc27f287511de383862488a31c5c38f90a5011d0ea60f181e11d290a5e2db80fd12c908be026850b1b8105fe5d08b9f0ede2e8a04fcba316fe1dcc5cf40218a062d5c2824001804202ec0008753194a08ba000c02101760ea4000809f02fe0aac24e417f813e008405a80b9000205fc7fa805d004606820bfc09f0016008405d938700021cbc23b8297001602ec9c3872f016a02e424d87530e9e1b6c2cb873702fe0b940ef82130b9643ac2578a8f225505fe65291db00160b8415486bb0d02008c0bf8451154a1a1431b84d90b762bb40ff87571bdd0a5e005802101764e1c397809f093600042e482e503be084c2e584af052d1726005802123b60b6c05d93870e5e11dc04f849b000209e417082a9117e1a04011806f01e6114435a84af0e7911de04f800b004202ec9c3849b000211dc17582e703be084c0e485cb0c321c922ddcac31246030c50a42a18046446a04fc41300420004005847701760b9c150874f0e6e1d4c36c873523b64e1c11a827905d6077c37e84ff22361a1439f940b00a6101c15686808043000404f826f007e008461f8f8b045e1d4a04fc00b26fa027a14bc00b270e476c1d4829705b5027e04f800b000211dc2e493950b760ba458a82110e4a1cac88686350c33106c30891b08b770aac15485bb22e1172604f85c9093a0004173826500160ba4109861908ee43ac10887630c4617542dd84d08c47135c1fe8e651e4e0a6469c4619a8621276319849c8b93002c23b809f00020aac15182a900461d4c3a786db0db2165c8e291b109aa18b40e4861907fa3c9415888211e2e172431185dd806a3e1a2e8d1d11dd112768ed874f0cea1aba1a9c5dd12fd0cee72a8eed04aa375a04fc09f26fa002a159c70119c10a5e15880f90e5d027e000809f05d20acc17382650a0a002c23b93950cae476c3a787370e561bb435782968567000404f82e704ca02dc059800b056611dc17491db0e9e1cdc27f85930b1a165c14b86b30d5e111c31784d3067615cc163433b8ba2421a163c53121ea089214bc00b052e50c2159c75d0002027c174874f0e6e0b1a0f4c3291e51027e005800104f20a840f48505089a027c0ef82dd270e08d424e82b30d0a1cfc30f921485670b7401086570caa1cec085409f800207a4280809f0eba0bac05b800b2542476c3a9874f0db61b642cb91c5221a0cec1599170867716bc8e380df06a61e4c19d409f813e14123d4c7a9287e387a3d4c7a903ca4b546eb47a99926078c669433b95ae254c7728e2706763b3a3aec477001507a6000800b054209e40f481df05ba00849c38235093a1ea434284770e7e1d723d4c00b23b61d3c39b87352236042a24ec04f00a61cbc86a868083d3000400582a103d2127430cd1db0ea6042c2b986db238a43ac23f449d80020a840f4809f8016476c085864b0046027a150c265075107a60f487a90496002c8ed87530e9e1cdc08593970db20a842e9800b02161bf413c849d05671aa4159449d8d5a0ff430c8e2b1e4a20847918e65093a199c9d542a1854225ec16041e98f5202dc059865f0ea61d3c8b187170e3e164c2c685970cba409c84585e30c563fc426881e905811ea617580008ec743ac52442958ec60a522e5c6850f521cfc22f92bb105621bc32186470c36172a35ac6bb0d021a143d4872f005a012c22f92bb104a20b442887a700f607fc6f78ded0cca22122e9c5d30d6a3bac0f18dea8f2f3b2c0c247019bd2079471546839bde0954735462390e621dc7e98fc10c461a0c6d88e6703fe069a341c683181e37bc43d8d128d073cbc43d8d3a8c47188c67345d580c646a2150c5d505421a0c78d8f1d163a337a341c5d5034e18043e687970e021724796845f0d0517262e48f751cd51ea620e8f1a8f1b1d8c78c829588c2337a148c29505211d8e22b845919c51d7637e940a8e7f17bc2fa8dec8d0b1a14796473d9e4637a40ff8ce0893b1e5c42986410c3e12748fe4295852a34841478d26852b0a6c14a8e0e8e5f324c672825519651c9e3848dcf06223562384c30f064e35e2148cd351c4e0a4473046b58d6a174a381cc3f01421cb405e803d14610ac61588f248e033394673887119c50a866f68def1bd6324c1508de68dcb1b946f58c93040e375a372c6e503f607f467146e59dd607fc66946e39e5e399c14c8d3a8d8303ac07980048d7739846f282551e1d1ad60f881e71bad1a1e29d93f28bab175454c4235846a38ba342cdeb04aa399a2eac5d503ce07cc64946839e6a3cb46f68e6919ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b417c8603082219d40118cf3108e128411b81c10579128601184b1105245c434684a08ceb18b417c86030cda09ac27f848682a715a404f8215042600040a980230a62042c4118631846e1cf4314c4b1105114c6011809f042a084c00086030c5a195c6798531108d054e2b4809f0002180c316866d02a517f61608cc08ad3027c10984168a6308dc267c4b10a0912863e9916088e316c404f91e90e6647dc2508479231644843b486b508e214ec100805d0df5128639991e9013e0004336826b20e21d948b186b50dee498410044878c5a19742b9862883af075c3b4415384d6054a213c4ff02d90b1624d84b3063e3c7469b82991cc50b06659824d19250a5e0168426852b1ed4679427f8ad207740db801910cd09ae31986ab17c1087e9f88b84835719b43199035141617aa0b6c7d30e49054e39f810a813f054c318800104ea027c23886b50cea08ba04fd071013d054e318816d0002087c1399451000205b404f8631043e09fc13987330b6219b40d5821d006a1fc43b2853b0a9e15042a5847f0e9a439c305905723aa05bc0a98090835700040b6809f0c62087c13f827301ca1ccc33687f105ce09e435586a720e2208c3b2853b0a961bdc41084870e9a182c0d5910b074212845b4826b13c109fe13984b10a021aac173426b89060a545bd8b990eea2e5a10fc00102da087c3138530843f087c04f80010d2618c4135917320e215a441182c504f73864720828f1d4109ae10f809f00021a3c111c0230e75087e000816d013e1ccc8be85b10f6645cc10f822304d64c640ae92db015909ae04f87330c6200040b6866d004609fc3ae421f800205b433687b30d6245cc318809f0e6645f437585b110c2133c10f8569104609ac98c815d015a300c616827b02f109ae0009173058217f210fc09f0b6205b40008657043e00d487a826b185a0a5c62a48618002180c3d9917302da19b4318802304fe1c042b447b3800245f43d9822090af09b429147b382da027c35580010cda1ccc3018bbf04da0adc05087650a9e47544ee80e28ebb2ffc2b446eb813e00040b684b10dd61a9428046eb800212c4318809f02da19b4280918f0a0a1aac8b9827f0ad2235c37593950cae47bc84d46b3a3ea2e5c5cf84dd174d17f62fe8ea48d03057c2ce4631a3d2027a084c10906050b1e5938b1f0ee62c4204fc2c7082e027a1fbc4b1288d027e0b68001013e0fdc16385310cda20d437a4531a2fa0882163c16d000219b429882ad0d5e18bc6a483f7013e3a748be8225006a0b1a298c09f0eba00040b685310cda1abc1718c090d6618c4340475d800214c4529473f89fe1c0237ac4ff223514c604f82e107ee0b740b686f500020b74170866d0f6a43ac88584ab0962134c356862f0e5614c429e817d03091bd6000866d043a189c5df86ad095612c4269854d02fa3ddc0c243f78dea0fda38bc1af05b51bd6085809f02da0b8c17090351fba05b404f810b05c2000417186b30cda1abc3188c090d02178c50590350dea0164050803526320094518810725ba1b7c6e68b428deb05b404f810b05c200046a482248d03124425884d2813f027c325841687533c8c670845f1e2d027e04f864b000245f434d804d00b20ea204fc64b082e027a30ec1af1245102e0118700813f192c000869b0816000413a800102da19b431386ad15d23e0c30188470d36192c02694470046027c30e464b88261a02250c49b096612c478b8ce110ae1282205c275045d102604b90ab0ae6017c23f42bb8e9216720b6c16d00020aec01187690e7a1bc437a8f69150e0ace339840882db4df415d8001004605b4339810b0f6a0aca204c6950c1633f2203c01922cd0ace203872482db00048be8413000205b413682ba84cf102c204409f813e13b438b416d8216099c000860305760acc2f1864d0d36192c60286030ce61a549ee8c2d02d9192e08580010576180c159864d05d518ae6308c5727762f3a291c0a52029099e29182670829148e133804d043e1a6a159c6730d2a20d427f8f6884cf148c0008603057619cc133920705ee008c41a85eb2236192c31582b3094a136428142b380020aec903935304ce4e1c17282b30f66248c62a8f271a723c2c3ab8a8709562b148b692828a47042c20a80010576042c8b982e10f5222fa268c73d1182237a264d17d00010aee000917d20fe0aea160c0fd04910aee15d82c1082d0aee26482ba852f102c14b44c982160b043ae80010d1620d4011911b04410aee000875d0582042c15d80a109921a44346821f04421cfc01a86570c9a008c04885770c51132605e8035043d0b06160937d14a60002160d07f0eba0b8408582c105ba000405084d1096214042829395017a132432b80412329134616080a10eba0b8408582dd0002148c2c0886109560894875805909a2038a430c0bd006a08922c0c0230b01215e1448f228a47008c05082dd05c2042c41a8001043a19347b4810b0a4602f401e814f0309148e0ae813713ba42e42914847a6ee25fa414d1711052165c83a48358daa3e4a291d3fd0a4520a634a867122e1208e4b389850eea25fa410c21d09024c9a3f8c88d0966010496780bc8fdb2fb4616824d02f11ed6305904a8f672b1c4658923243213bc9b58ab885671ecc159475da6fa1d72314c7d30c511ece2db897f076a03e464941a1816a) (ReplayFast.packedGroup 6 0x18263468f6719fe1c8a2fec10314dd01ce4fd89ff13ea01cc31e8acc8bc7040c4bb4435886a24422eed09d205635f22eacb41223a252a298c11f086214c21e9c2ef0dce0f4a2b7c18114b115a60c08a048a6749fc48945318ac23e2a181d08315fe0c0a1e9d18d06910f3e1e78a4707a62c0a1e7c3cf176913fe49c83df120913a6257861689b3139c5c044d1a2fa0322264c6ed215d10e681d8844850b07b4142403b80765052162c439058913062878680895b0c84384422d840a08b2252c5ef2459128610885dc891f0aa42ea448d841a123a244c4b30add121e39a86c288e307cc821445d8dda422a228c211262d10f61d588648867446c394442780464492000c0011d5d10363b6800085a713a44af42cb85960b4a01bc131006d09fe1df827e8817061c4bf43f38316244a0dad067246100a601481b48753060453f4229948608a21cdc6e10981017e02f8f7e829704ac0a08563029610f453442eb85d602421b0c033248d0c7e05e90e70142150c0be42f98d5246ea17ac3cb16890bae02d805f1f410076175801d27f50bae9fd8407002201642e742d386c21032164d19b03510b164e689d4856b15c488842959fe2277213fc3d707aa28d2135c7310735099e5068181135108a6114923d16a508de4b4897d0d9a2512114c48d23e229120e4c1c9140908560c1818d120d075e0eb8903031a263a0ebc183030e23b20eac18d129507360e981cd1339074e0c1818711ed07462b188dc839b060c0c689128393267420f89fa8383043c98e41b793ce264a0d5c18d030e26220bfc17f00de01cc4fb417f92e201d447c409f924a26ba033c9b11579005e3d28340801700040054007918e0e02000c09f002e104c00380010552294a00bc17f013e001c00b9157082e019c4ba92db006a48cc0d5813508a2425a0d5c97524964b7a0bfc09f002e001c0bf80632492105c8ab800103ae09d4100869a82ff027c003801722ae105c033809f02fe074400b800104ea105c003915723161a6c1008603055e1cfc346938727ba17f49068dbe82ff000400b8275013e001c20b806325be496c2eb85e304021cec34d4153802a00f485b4017802e054c04f800700c61cb4208810b0e660bd40e9853282db1ae486940518f1a0ea200bc09f000e054c0bf820d082e018c10a86230e4a000400b912109fe48cc01a80a126324b6c0288ff102da15cc244417f82a6001c26493232806027c0e682290002105c3da90711a920b1c423817f196a133c0119303111a099c07b93e716f505fe339881f0dea13fc1694153800e027c00082b50392054c10a8411246600d496d8067223e1c940b6c4ff0daa1d247b3861c82a7001c04f82b5082a019c04f8007056a447c20a8001099208a432b84cf108e3a5c6c08ce101ee3a92033d07f0215001e04f8067000e08440a9915b0001001e04f806702a600040b6817f000e18cc0eb8417038218520bfc16d02a6027c000817f0046105c08587330e7a1da4996863504fd05fe033809f041a08540a980010cda18cc1648f8d0d5d05b604f806700ba054c0b681d52492109a0b6c09f00ce01740a982150c46083422e80512806077200bc05d042a188c392820d0cda18cc16487d32806005c048406782a60004033915b0355019e0338153013e00040ef81ab042609cc173816d004618a40bf90650ed218d437881dd1ed230fa0bfd17318f2182437184330e0e0b146048baf05b631e461f817f03ba3ec42768a7f018234e20b6c27302da0b9a0d5c067036e06ac0d78822836f054c000917300ce008c0db8c790c6224fa0d5c1530002027c0b6c66d0c6647a4357406782a6027c000806702da0ba48388023058e06ac0e0d173036d05b603381530002294c0b6802300ce027c0008237108e4484399866d0c662ffa0b6c06702da0004258910d08361834981888c82db027c000862d0c0614c4336840a80cf054c000816d22b6000404f815302da019c14a416d8dfa054c04f800103be45f43da85690e4a43ac11486d50db60b8c446816d1142008c0e0912109ae09ac24d82f90f1a0bac5c98b9685f33c5c670831f1e450bae3c6896e84d70ff46708d391e4e03ac30c41c18cda18cc5a386a10d5d019e3168603249249cc32e8011003a019c8a38f650ae6121c6a4868b0d1a20a453a416d82da2a748768023095a06ac414416da1d61414281868b094a136431990710d5d054e0e0809f02a608443254153800207041398413013e0aac011815320fe0bac579810b039205b441a90eb0ec63da426b8f7b07fa3b4c7938f0b1dd20ce41f9416d8556008c0e482dd02da1a2c41441c182a6000417c82750382105c35a8201013e000408584710c1e49b4346826b09a10be604f82f9039207040008417021616c439980350942008c23c87690e7a1bc430ecf6921cd128608587330cda41d413542f98382000417c810b104608dc25885010d56008c39e882885f307048f487168383027c0a981c105f2017485590972496076a213d09721550be600081c102a60a5613a82010c3907060a9809f038243ac39280010f6a08340e4841705f2008c14a816d213e1b547b38f690ce64e4c9c388290c561fb4a1a42f98f6a19b413584268383105c83881af108d054e0a980010c06027c31682f90382008c20982eb0d1a1c0215ec4df12fd07060008153013e)) (q (ReplayFast.packedGroup 6 0x1da612f876919b2078c656476983f6079471247658eca380c1298e848ecb097c12b8db68ec72cf42ee475d8eba07f4594475d9b4607c46eb46f59dd61bd46f5473f849e323239dc2571c8907a639d81e91bd11cee19083251bfd0d6e4d3835b06da0dcc4eb427f84fe2db453547278aee1ca2391c5410a8e415a38bc0b501720a52384cc3118862f6214ac0230529009e50780268e0323bc1d7917a8bfb07ec65d44e197e62fd42ce44df8bfa29fa15ec4df057a13842738b9e89bf2e9c26f84ed1735116e84a845b07b1132601184c90fa51bde05d816a8dd71dc41d5837121424762295d1790b7d13fe27f872684ef09dc295816a8d2b37f46ff874b1c01169636c85a4816702cc0b541d58d2a274c0ea8b368bbb17742c08a408d2b177485c8a408bbb17748828b368bbb460c7ea9295168116963a490570d2915860c4894a8a33008c88780230496053c04381a121fd090e39c8242899b3edc7ff8fb285970eb41654421881a3c52165c7c7059506c62108e23084213343b7855d226e22444209099113621744498649066e008c03990bd146205c41818a5502c2057c28c928914ca136c0d880b9120e13b452841b18046166452a81b10bba4e9438b8a4f0e9612d2210c4cd0ede157489b8891108242644498649084214642b090bd146229522b0c4cd0ede157489b88911082426485e910714b1133608f855d0ede44dc4498649021e1bcc85c8a7688971c14760416582ca1b0a1ffc44b07fe12b62028eec88973aa41fd8e9a8867097c6e544018802103220dc40308190c3676e830d1de90f1e5b08b5d08462d7a1dec3bd14662c2c1e58b06877b0ef41e38b0c877b296c1e48a4c87770ef41dd8a3a82d705ac03f90b9274501fe0b5841b00fe112c9c38fb123d224dc571818f1386441c57a839515fa4d6c4c0416b80fe112c219818b03122bac49b816b159e24b20b5c16b089610cc0c4893500fe24dc0c58aeb08364e1c8a790650d8a1bac495443382d6106c03f844b270e23fc5178a2d03262bac2198a1d06be12b450f82ef0ef6178c76644ad889623fc0c98aeb00fe2b3c5174433889623fc0c98aeb00fe4194517416b8e0201fc225843311fe230c517819302d62baa219c07f0896062c0c48aeb126e22d40b5441b925201fc56e844b0312063c50d938b136505ae9438da919561df460e873322421b5433687de82ab15dc09a816b02aa00d47d441218ac21bda082c7330eee133203fc44b24a226fc0828af508964e1c2b58e23023e441c82890df083601fc0c48a1d143e4264457885d086628940908c2922721864891443388964e1c2d084ed0b4a15742938a2c80ff041457a90511256041457a90df20a210cc56f812d125a056c9c3892d213222ac40086e7020a2bd408f92b51ada1e4c49482ef00fe12b41a4443391fe04148838af485ff0bfc97284328df31b8482345e78df22052082c70902090cc637085550e62056c1eb8123115222ac406864910aa4b1c51f833122bd04162f3844b24a20414499844b031228ac95389be820b2b9c4a986e7089615542cf938707a2468408284e712650416499844b0312063c0828a27217226f2082c44b0b3e1554373938707a24684276818f031242644558855020a1c8c39d8f8311aa28ac87089be8e774e1c51188d3137244040988ad522824a5c40887e315dd1c8e51290b913751c5e70589311ac51c065f7844a820b23543808af90e1228ac38b8105137d1c5e928844a8e134dfc225470188961c04518937a8e03043c225938715b2429c27789328897112c57b46a98d524c0237bc0b903411bd60f18e2c84d70f5c13590768de31edc257929a8dd722743fe89188dc709741288e671cda1c1472a46c3a78e1b0c70482571b751b0e129825f1d1d1ad66998d3b0e0a3502358c4e516f51a9e1d883ad15291a8e12b8d0e8d1302ac93e8f9d0b3919d68a98e948c9714ac0528fdf048e4c1c35190f680cf019c4934635826a371c1a743538cea0d4a318ccf713b618c40f88ca884e309c406446338c9a4dc22f1c7931f260c1227fcd77095b12b4191830d1aa90f665498b5080e74df403943678b2616348c3909e85c713fc1ec42dfa13e46f2039c3950d1218d403983670bc616b49878fb916a21e142e082e305be14d429d853d2772025c0bf8cdb1a0607f41378ca08bc7160453d4367a52a42e453d40738c6a178c32585ad261e3ee45a892950f0a46fc2e082e305be14d429d853d277202ec04b912d00e60d9c1bf88db0c65192e1f2864a8c6b16043448a7f0b6a0f9405d85fc86330c6474845e38bc61a2448988db12fe4a543c285c10c6a23da344c3950d121a9c0c48baf252a15a2353c9850d131a2435386b1083e02ec0c089fa8d630f9494a864a8d4f1a2420f80bb12ed1a260c485e38b6a178a325c0bb0c95178e1f280bb0bc6261233ac6890ce91a4e2b8861910211a060b183a68ceb46d45cb464b82062e7a319c06f19ae06043304367828217041b386328c6b18d44b745318a6220c21b3c1df06ce01bc8b546358c664b641b3807522d518ce16f84168c63388477d81f319a918ae6e69083068d18a632693728c3302043fd44ff8c3224041ed84fe87b3255448b83d9128113262b984c88c471bb42b9936e879f0f3c52b83cf16120f645a4461d9346197a30cc3dd09fd18562d0859f1739) (ReplayFast.packedGroup 6 0x46fc5a88fb90a7a16b4039853503a201fc2a99295130e23dc4be89130a0e04a203fc07300fe4de481d84b102c904a637085a90182107c094812312ee22ac27a938d1091056e0ad80c084d71e142e0929512de27d40adc18104d502f606087850b824a54135815b017a06044fa40bd8182056c13591bf252a42b4060815b04d64a543c380bd0ad107469e490ee817b056c135818104d6056c0e8835710823ee42a98b510f0a4a5450381770dc2210c7d2883706922d4426d8fb90a7214d43c2929500e616b424d842307b243bc159849f13c605c42c283d7007a1d6c05e90ff1f090d5e41c8b5109b64a542bd85a3030227ec27a90cd13f907460ad826b105e07442d181810693056c7dc853516a21e1494a85ad140e27ec27a93c913fa278c1cd9073139245344d641d1907e3ee42a98b510f0a4a540c0817782ee1b143a98f5d02e212c408792ab13f505de6b0851d13f6043c9ff817082b709ac5a88fb90aa614d43c285c1237e4a543c380730b5a261c47b898512fa25bc37081290a0e0d24877897712b6168c398815b07ae05dc41f81d10bb905de2d587850f76210442681770eb6122c05f869708b50d2628381290dc216ac26d85ad09ea4f244bc895b087e169c398815b07ae21243c88891105e1ef445581770eb612ec425834906ae1c1c22a81430a2a11921abd08f0e1d0d262898462856732944da8f5c84d72d4426d8fb90aa61e142e091bf252a1e1c2ee8581122626745408a7f14ee29b42d486e106ee1b34088807108aa14bc2618a5904d629bc27a8a71073628e48a686610f3109ae0e887f515a508ae2068ef281830f14039807f056610340608b71075e1772060c3c500e60304135822b20d50ace1e280c1173e0f940818395175d09ae0608b9f078a0f943b68783121108ae81d82b3254103062ee83c500e601fc0608b71075e10342c091e914f22ec41eb815b08421e0c5d786e104d608ac58f82ed1d420b8444a8c1e85db09441268f0f22fa3792060c3c5159e2ec42c08a790182254c1ee812d0dce25fc39c81630bba0e9434082ed26da0d445d384df018608fc273835706920d7c2088783175d0d5e1ee812d100620043e088ab02ee161c20a876d103903061e2897f159e2ec42c08a790e72058c2ee807300fe1a04060823d047e0d5c1ef82e120ba47ac44a8ac7076a272c5d380c31a3a1d5c68f8783175e0dd46884357878a1ce434080c1047e25fc2c08a7906ae2e9c061840f09cf0f14039807f05c2417444a83b51a290f7e20783c486af03041e2873902c61244995840e81830f1439c868112fe2b3c5d8858114f2058c58f83df0182137c1a885430a822f44233835689bf25fc53c8b1f01822ec41ef8d47174d11e61d585dc884f1a44304440b876217721e2cb87081629e45c390b907890f2667e92a10c16442c23c90ee878b28040c6897e866b2d6c0c4894c836342e406cc33514ce03643c28a78834302e40d040d9866a299c3b685b50ef61e0c5408a7f09be0f144a98fd503621b1436680d8878b244c8288a77078a043c7ea859f0dc21b348c090a7209a0dd426d84ef09ce18ec50a8a6d10fa29c21e2c135029e048485490fc866b42e448980d31826064c53c40d9a56a29da069c0d31502261c88a8a31023a046421388d303262ec2069c0d90792034c46a41c18fa628c206cc3c90382034e88a8a3101a603643e941c18bba15f453b85710b120f243aa83e503822b5c1e2816312a605c401e8135021e046419a86ef216a235c9e5846d166a218219ac1630eda29fc7c0899f06e24f4c366816b05da224c1d8833491af15c495f86ef27c515f695a8e23023e14c4378939683831e043b68a7f06e24f4c448884123b246e452c857d038242f21e4d0b907921e0446aca791063064c48943c987ca075485c8a3907921db453f86e106e223540b190bd1062043c53b8fbd263923561b88a39079229641d58ee4874f058c85e8739074e267c8b986d31ef1234e88a8571023a046443f939d2221059e0b380248e5321cc39448cf82f2233c127824d17d9233e616825317c92336a0380a504ed230e24190d9112d23061259080917f35f42ee48bb862e36f245bc03d02de415c873417f8f06498a04fc17f013d22d677687051e59228e12b8e429137228c44d8ebe9147093c12e8e848897112c451825726ba4f4474a48a39c9a38fc3828e48914301cc172840e913b3d2473a82571e19226e12b8e48912b01cc7f3427d847609f2447c1ef247d222e2068f38910f3c946f4825b1d49055633c85ea8047008c0aa41218046048217fc02305fd179e01185e68d27008c3494531804614c21b3c02306cd22160118b2c9103008c99242df80460b7a304c0230c11035e01180d690ff008c8e14037804600da0d0c0230341076601181d88b9f008c2e748778046434239ec0230e79036e01180da90e7008c67f48718046305a435c02314c921960118fa290c3008c7d4482980464d82411c023274920860118fae903f008c97c4815804642ca408c02325b92036011888e8ffb008c87847fb80463e523f8c02322a11fb601191548fc7008c89146a180461a823efc023213d1f4e01188108f8f008c3e947b380463faa3c6c0231f151df60118f688eeb008c7b345eb804617aa012c02300490ece12783b288973afc2258e9a8edf32346ce81ef1b5d))) (q (q (ReplayFast.packedGroup 6 0x3bfa169cb7909da0b4a25fc4cd097e3602266d2f1018112fe060848726962dfa243c4d912cd11e63d98cc688e3243c4be8a6303122e0a22ec18f13a110fe33c8246884f109c21f8eb3049e39da21fc25d1145109e7878e6104a23a821dcc2fd00490db60c880e886cf05a44cf43598bbe124c3fe43458c7217aa198c93d096907562068c66825b17cc22f847081d304b44ce80e9140e1ccc0ea87791f6a1d3c165c4b10b8507560748a0723d207520e9c1d301d2281c8f4840b13d9092e0c980c083a704b44ce807313da03a450388f703261bdc7da80c0825b03a450381d323d227b2074c12d13da16044ce8755049616d4074424b825a07564f68581133504b63aa8581133a4ba403f40e9830e048a05ec0bd00e601fc94a824b01a603a486f92a70e7242f47ea810f023a103c20986810362116c05280e503424f2c0c48987130a25f44b786cd2302429c2718ec709b625e497e933481d3034c05e9295049601fc07481b103aa254c0968fd50312261c8cc898483ab177405e905101d206c40699295049601fc0c48987130a25f4198895a82ef04d408c94450c6a01cc172918503964a042668fb30342118a074c4130179034e1ca80bd81a6259c05e80c101a6062485c8a66817b034c5c785b5101e41f42c48571017a048c5c6876d09b605cc2be86e113de2e1438684f90ab22e045bd80c3087e05dc56b8b6501d241dc09688a9115a254c324883b097e07543ee857b0d9a42120bbc589101e02f42da907d0eda27bc27c8b7b0ae21c345c08b8d0afa2e1485e81d5016a1b347d38693156d034e06985b502ee048a0b5c6e90dda1f7c1ab875081a705ac069818b018105ae83e800b01b6092c060816b02061ef40b582cb08f22dd2165c2cb08f22daa165c5a10596441c5188fd5021e0eac5bb931d16dd0b2e0c5847914b1040e5bf8103171905ae7ea86f707620ebc3cd8b6481b7092c06085771faa1f0406d816b200204d484b86d50db20d9c35f82cb05df0ec41d78b648597319c635874f08ba1df20b5c16b05de05ac28e816b12a60ee47ea87ff03261bdc41882cb026244544918f770102146206dc0c102d603043e080db05df064c4ad40db81823f5412580db06da254c1ac85270a3a0eac17790990316064c4578345106225f442e893f222a4a2406f82bc86db15dc8008135212e1b641b3874e81b71f04060824b084e1474060824b0f82109c06d818b2172296206dc7c1090e1eec08780c10496109c2938fd5077e0eac0c580db14ee29bc8658a6d06da4f84770436da80628541b68ef281b7046408e8131222a036c28082bd1e5514760c98986890f1f0451880c10496109c0c58830884f149c30a8b7f084e28c497644278a4e2e147ea8577021e1eec865848716f61474362842708ca382a28ec5550a3a192442c92f125111f06060879b01821ef60c9818b254e244a125c24b26fa106c5c747bba1063edc800479ba54e4bb2125c0c126fa1dcc0b5d0b925d905960b2816a83a3092c0e843c984960f223ccc24b11851e1e12588b68eeb092c810475b8496400a1b7c24b06dd090e1258242863f092c18f45a584961692344c24b0d111d5e836816a8c97092c32546dd8dba05aa3a0c88102d509c6138816a884f109c0b5473d84961d02039c07302d51cc612590fe8873092c21c470f849630fa291c24b0a451c0e12587028b7716ec0b541d984960762383c73d02d51b9e12588668d7f465c0b5469184962ab2346c24b207519861258c088c13092c7e145ab84963f82057c24b015d16a61258aae8b4f092c6bf45a384961afa2cfc24b1fbd161e12594428483092c120458584964f722b7c24b1fb115a61258af28aa7092c9a2452f849621d228ac24b112d0bde12582f68a27092c88545078496506227ac24b20a9139e1259450876f092c1db44df84964c1a261c24b24f912ee1258aba893f092c806448b84964baa232c24b2611118e125905888b7092c834445584964b5a210c24b24dd105612592648823092c7eb43df849647aa0d9c24b03650f76125900e87b3092c86e43cb849641021e2c24b1ebd0ed6125905c8753092c7df43a384963eea1cdc24b1f390d5e3ba816a86931a340b542e784963d820dcc24b037109a6134816a84df09bc0b5427384e605aa136c26d02d502de05b816a84c7098c0b5426584ca05aa172c24b05c90b7e12582e6848f092c12342458496091216ec69102d509ae12583a283930b740b54177830e06c483e40bd817a299a0b2c7350e92109a0adc2df02d5048e03f80c10176259c4c38771101e261205dc0c1101e01fc0608967130e261405d895b23b222ac42a81230afa25f42ac86f90bb9048e4b388f70306160448940bb80fe259c4c389850176244c40f90bc817b06c483c40bb818242f401e873902c616b41e5841f12ee40cc05d896f02d6157c0e985890afa177455d84b1112e25f41b883b117da316c37c825b0f3501fe060878700e616b494a8785237e3ee45a885350a7a074405e807f024604a64c283a91409048e06087870f0a46fc5a88fb90a7a16b4039853503a202f403f92950246256c2b789e2824703043c38785237e2d447dc853d0b5a01cc29a81d1017a01fc26d8553252a09ac094815b0392281c4ff899d09ea048c4fe88a9115a10fc324883b097e15ec0bb4129818202f413587870f0a) (ReplayFast.packedGroup 6 0x2240d981db0bb6182c3c2868f0732070a0edc1db01121e14765917e83b701940ed80b92481076e03982e100ca06cc04480b908c61e143a5906b03872cf409dc58122f502263bd80bc80cb04ec032407f8b6a1dfc03f40658f0602243c282a505c219ec0328a8c81b337ec12f8f5281a3137c2ce409b8a8614fc287879a80d314e429e806880cb026c04482a5054e0194170827901a203643ae86f52616174206cc27905c2019404482a7054a1e1404d80d10cf601cc0e180d904be3bf4712930b03ce17a206ccdd91a2205d406c817e83870b8404482a50f0a03040bf81b103123b1c2b040d180e61ea433b8769261a03448164157a7960682068c0d117d6376c5f4815681a30e2c1f280d11b4e2f745ef8157894e4a72068c1ef192a327c63d8175067a188402981c3102e0f8204dc08900ca0b84039809b0a4619dc98683992059026e3c28089054a0b84973880302ad02263c28073040e0194170808901a2076c0ab833b0136025c23d801f0eba07c441741db80e60194103808901a204640a68175222a03620a6c81d0d75046668d865104be1142068c07305c20284283809b01a2200c0a78119102a035c7c485028137026c19d40d18e2e26aa044c073067601941708501096e0224398850701be200c4d5809b8f521da4250876f03de095c6d5408980e61c3c19d806505c219ec04489ab2156076c3d4825704be1dba044c0730676019413c8803132a026c0a680d10112398412a8de4811319ec0fd80891a2507ee12a80891a4d03463b28d1b1bda38bc0ba81e3067a014c06881ba829b0504039833b00ca09e41f2881d029a0c84129825f1c2a078c403414d80e6207433d8451011305d406c406580e60a8c15582a901121e1403281fb029a200c4ca80a710b645c4158c2bd040f0ac4103825704be36d2103ce8104a637f20a6c1fb05c205320fdc785055205fa0edc76503f6076c12985fc80cb47a403241fb8e5e07ec6f6417f8cf645fa032c065027700fc03982e10979019604482a905460b84039833b02fe2074032801f0a9211440ba813b1072128209dc2070275152603982a305520b84129825f03fa34ac0ba8839197604ee0a480eb11d2445447e406585460224039817f103a0cec3c282a905c218b4032813b1fea26ac0ed825304be17f20edc45102ea12840a481da8943323412b8c9c88a31a8c68d417f85460224039833b0f0a0aa4170817f003e18b409d80651fea26ac39781fb02923794689817503b703ac47340658c5a0a8c03980890d020b8441490e900ca14dc29e85770c3905fe3c282a905c218ec05e8ff50dca055e33d89aa829b1cf403940898a920aa4170807304ea055c330870f0f0a1d1c0bf813b03b6022437289ab1006019418e8537267902263308ff5094202240a6845082af0b8413a8549055201cc258883b0c6e1e0c3a586b51fea12842ba81568d6b1b9456486b50d82248a31bc83b05520b8413a8549027618dc372883f0f0a26aa41fc63705c201cc032814f063a14dc3a387868c6f3fd431b84a090770b840bf48399fea20a602e81a08c6f02249e582e100e6068433081db0f1a05340b8454990720b842a4817f279615d417080731006055c03281db08a206840a64549894220e40a7831d05c201cc01e85490cc226543a380650a6e3d8a2a4c839029e0c7403984ab0e8e1e1c29b8828829b118c1cc89950e8e04640a68309157d05360a681191ec60c2455441578cc218dc25884b308fd019618e815721d244c42a4806490731e1441c413ba16205f409d81da907320e4151807320d61c0241cc2a90cf520de7458f3504a638121bbc5dd06ee2632418c7f50b3d1d9640e8f0e818b2ac453980c514751a162cc878702e1007e3b28684802b007c00a8994905f07f46d582571b390bb617682591b65207640e825704a637d240ecdb304be39da401c035007a053a1e2c3c50bb63d6a121c2430e9d107e20f8b38900325241f293f70e2502c605891b704ed1ff602c93fa8feb058c3eec171007a116a381c7770b751be638790aa86b317641ac42ed849e0bb2375c7710df1054e01f815287b71c0c03943c187820f6a096c02d0259073e09f81ce833707c40cd4311877e1baa014c31100511f0635e85ea89bb1e342ce414b86d6052a235c1ed08d5108e21184dc8f7b3b8c647479582f21e54127825718791e56616825118b5185630a8cc489c7138c3ca47bb98fe095c63e479b80d200921dcc1cf07720e82386c75b075217645f346ed9c4a3c0c1448ef88dd3336412b8cb08d7f247c478433b86761afc6d7825f1cb91afe12982571bbd1a4e3498be517ee09745f646938d26096412f8c3c8d27316c12d8c2c8d034f040bc8c5b04aa2fb2018d145006119263248ebc8cf3204444f46779bba1d7433b876903e6081c6d046778ed2377464881f1191518e633b86790c72323a33cc25b04ba324a33bcccb193a0964672464984be371231cc25f198118d612c8df88c2b096464b45b784b237da2d0c21d05d115f6334809d25a515ee0508063004915c65dc8bb70b39155661993648a4f30e461d859c82ab189c0aa44dd89ba3d3a28ec6ef0e4d1466262867680bf4fec02c805e89db2fc4624830f18990f6e1e683db16cd138e05a881089b316dc060432b89b235746ff832b1bb5136626c8d990652360a26cc3270666)) (q (ReplayFast.packedGroup 6 0x1eec8038d36873308fc23c4395895e181a1c7ce5f04a6378a1bcc921031623f21bbc683106d0cd6950877486633b9477b825f1bb10c8e522818916990c7602182de85fb0bf42e184b123b50a2679682891e350bf62e188b300fe0b7c3558a9285cb03a41bc836312350b8e27f8d7685c33a8c6608ea70512386216dc05900490ac62ca849d0f190a4696186ea851f1d5414788470b6a1d54091428f872a1d5416d824d8b6a048a0f7c5bf0309079e1c883c683971424446879483872fec5fe859c82ff2fac5f4859c82f71ef412c817e82ef2fec12c8c44818b05ec0bb80c5028605fe39f8c8e82f705ec0bf81431c9505fe771824d196505ee6ac8143192505de12c8253235d03166a9824f1aa101fe2078043082501963b3833080c3402c9de874720ad010e8f4817b038605dc06285af0f0a010c032807303de0a3c03f80a10e5a4c64970940500c2079c22482250922430c3138d490d5e0cec0a68681096a3e3c53e843b02de43a40e5407f8b5e0ac40bf807f0e8e0a4426a417f89224d4c336817e85630534103811902ea03cc48b890107aa241a147c06505ca01ca0f7c67b0e2e079e03283da82f703140f381ef02ba05ec80b41efa3d2079c039806505ca070c0bb80c50b5e1e1402181ef016a12c419d814d0d0229f41a8816f02be21ac0e5c8ef03960a3c0c78145122e3084480428f93420f544c641ef8e1e1cb4158868103de0a3a158c07f22e20a462c88684851f1c3c396814d023229f40ba853283df200c99e41e78386010c3a287350ec5072e1eb88fa838705dc835417f89a6135422386ae82ef160403980a500ca0e6c06285af0986167c0b18de101ca1e140bb92ff26324b841b7831d024a42f20bbc9cb10b503168f480c481cf140415840c58f0a010c03280730f06039c33d81c3018a02e4401803d0a020af40bf8206818b05dc0328783038641ac03980e70cf622843c28043014605bc0af878d10d605fc19d814d0232031448a870102ea072c148837682ff1d2c1a3917a82ef01943c181c320d601cc073867b008605c40bb908303ce03160a681190a3e0314171417782e201943c181c320d601cc3c2817702fd079e3a58dcd0bb9070e4508073098602942cf80e122e60e6c41883a702c645d47bc80b905fa46740128de10a8e3e5a073c0e70a5d05fe0e1852f02fd070e0bf80e78e2e039a0dec481043a11fa0cdc7d30aee18620bdc599098e05ea03fd0350a25010e03981c3112a085c8be807f00861ba4669404380e601940e18895042e010c8be807f033632cc2ee83250b5632fa0cdc49b066a01cc10b820b0336187c0ef81e719ca33742f7833d051e06f43ec88530b5622c467441e780e6066c30f83e504ae33bc19e828f071e06f43ea881907c205cc0ba8c8501ce12dc248893d067a0e3c147861f037a1f5440c83e102ea32141f187550fb2206c25a8a171ee634120cdccad194e095c651407f83862254021849b22fa0cd410582170432077c032807300fe066c12b839903ce05240f78e3923920f3407580490646348a0f3c07304ae126c02781ef03ce0a3c1708289064a16ac7a841e783ce0f347a142e187ca0b821ccc2570936389477b828f127a1bb20cdc07f03862254021849b22fa0cd4105819b1dda3b9470f828f200e16e477387d9095e214c9b48ee8833745f40e188950086126c19a820b03be01940a4819b03de38a48e483cd01d6012469083238e2e1cb20cdc149093601cc02783cd127a01cc1f28f09067a066c3ea85ab10163c7c382838680ff070c44a8043093645f419a820b00e601fc72a8e0f1cc2013c0cd87d1127a209c95d8e6280ff45f40e188950086126c19a820b03be0c8c72e8e0d0732050403f871722fd0e66027849b078a396425783cd1cad0c8e8be81c3112a010c24d833503be05241cc804f064639dc1e28e73095e39c41e6c45f257600b4a0843c5a6d2464c5144399a2fa070c0a488950086126c19a820b03be01cc1f2893d0b56384470b92bb064a1c148b2432380e60f9430f804f067a48d400387d106460c94413893d257635bc1ee8e7c866b082c10b821903be01cc1f2889d066a0e647428e671c26396c0a4833d078a07ec1c0829b053a20246948e87104e113c73f86cf127a39ea1e2c3250b563a221ccc07307ca0e647758e2d02920cf4027828f037607ec01f87d10faa209c405893d037216ac1c38f190bda3cc401686cd08510e6603983e504ae3c0c71e828f03f60c942d58f56866b3404671825719710b8614781fb809e052419e8381118e06ea0f7c93d00e5001e19e80070335010e8be804283cf3bdc0a48cee808701cc02181db807e1c3c3f14043912a082c10b807307ba010c0ed834f11b2041c898893d178204920edc1c300e6076c1e283a083b747a4039804303b61cc43fd41db80ca076c0f38785079d079e03980430e622654053878500e6070c03281e683b7225410581c300ca01cc2da877b007e41ac2c0870f0e6226543c680a702e20f743a887351f660d3c0ed81e783ce40d481841e781ba45c47398f4504ae3c2a0edc5b50a3e0cd44ae8a4b079a28ea0e1c06500e603842ec903081bb136c15e847506a501963c2806509b603740e187170579070e06f915d02fa166486740dd8f0a03720d9c8cb018103763bd80bd22fd022622480dd09a50196170807300ca) (q (ReplayFast.packedGroup 6 0x1a2c99e8041007e00d40b7815d020201fc338866d0ce6179466681d7018a0ae41a5834f887603a21a5c03f06950ae6387807f101e133c8b88185221a1cb461188d124b60ae20ebc3410b2a163c33783490d164cf40208035020201fc49d81d7101e133c32b910c83af17941a08ccd0b2a163c33783490d164cf4020803f02de0574080807f06961794666815d0b6a10ec94d919d1eba35f43b681d7083d0d2e2678713086246746be434182e200f4337867102021a2c1a4866d002a475c3988de122e2079e21d8ede820319c43378101062a45f40f3431582de14aa0f3c1e7020219b43388bc50d1643ec1fe41e78cde19c408085ad0692079c0b180271d921772080c68b00fe19c41a4866d0bca1764080913320620af40f3815d02de3334764871283cf19c4339866f09c24d7c60d900a820345f4080417984a637dc0f38dd082031a2c33786710bb20d24339834106a612242f28179081a3cac78b8c550e96402c9488f29199a362c0808ed282f319bc33885d90ce60d241a0866d0bca0d3c1a5817920164a4466683150bb90d2e03f85e50cde19b41a48671069e122433f825309c20d2c0ae816f0a4a4a6c0c2434f86a62f141fe434b84a613846fb816302de33346ae8dd1072204041e384030d290d062d685af09f61acc8189284866f1514260902485e3380479582531d0506e62e48d2c829f00fc8be85ab097a159c0dc893d03be3cc479685d90bb617b478c834b123a082c7758ce31c5a013c016841902920d0469d80eb00ee03a43cf814f04763f4c9158f2f01ca399c73c8667013a1e2c0dd823305e20cdc1c590831da90d060168149009e0d04791834f105a106439883b5089e126c7338f2f0f7210a433382931b1a201491f86cb0d721b1c3ea8ed510160e147ad434f809e1f643d3807701d634ec1da844f1cce48a47974341805a1b3c8fc83408697159c8be8f2d1d4e094473380a5007e167c22a42318c3e08c43214331807a265217fc67d25210b6e01a80a105b50bae253851882ff067c1b9817e85c70f949a08800856f14ec89a423f9aea35cc12f8d52842b12bc020845a83df1bbc17f41d3869e04e635e81390f25063e31487c6828b357c6b882531b21033e9f58c9880b7176c2f0865c8093063c074400780b6103c003402fa5a20eb410a4007806a0294291817102c6163c2ca826b0fc610fc13c8a870b36016402e804914620adc49d821703be087404280cf095e08fc00393b5028a00bc91081bf0c3e3cba017c7d10f8a074c0f7802f1bae4ebc77541ef9bca4ebc78641d39a764ebc68941459c4e387c690802f87e25002003c00703de097c0178e251a46359c1f58175028a264a003c27903a6097c00392210fa21f543e2880b005e0fac1718f031df20b9e01993ae805f365c017841285c70cf4a008381028a342a003cf551e963c140038d9a847f141c17141ef9b42369468683fb2801074e0e98d151a0e3464688800787d6051400341d383a60cc41f5940083a70feca008d5b028a074a067c17102c62a1c518870d0de2061202dc523006a029420780cf1276087414a805b18a212c41a5853503dd016e0528035081e0a5402d818481a30ea4068405b814a05bc29185ad2066016c1d484df1bc2280a02dc0350a4640cc048805b019e103c16f80a502de24ec10e821704220f7c11f83cd206616b44ec87b7140508fe11f85350a82164c2df92c9068a0e942744245839e259a067c035014a148c2078295048a0bac0678090848b02948b9824505ce15de5fc869304d50bae0528035052a148c17584b1095605bc207874722f207ba175c577006a0294291829500b20adc02e82bf0bfa021411f840f030a4ac430386ad0bae17843178781119a0bac36f46078a46103c0528035052a061402c805d057e17f4042876105d61b422bbc035014a148c14a840f030a15dc36845fd881e025c067d033030903360668009019d17a604081a08ba300e424f43e781e20f9a2d2d16f0751167e2d58f788b232f0c12e8bba8ac30f3c02c81a08a9324f4241444b8ac215221d9c277007e127c2b383b2849f093c65d43b38896158437183b3116915de3db84af0c1115269ae85491d8115869ae825d049e3a322a4c2571c99103e021840e8a8f018c39642d582f20b5412787088a7323d4037896c8a672a1c1cf90568a5f1d1c2ce439d8b36163c2ca839d0b45147e6668171020e3b7a283c3a9004e1d6a27fc0390ecd003635c800c87ab0f544e28b04868b14fc2868344890f121c06044ed8a124d5a25ad24509d90e6667683988943195c3c443178322030218ac3151af60cb46e84315862e0c546ae43d5938e277c1ea89f088f3182c3a58222856f016402e82b7087e0afa04fc6bf013e1dc40334451a542058c4678be30e861692192c5770c5105963a981650e990c662de85ad1462170c84a801d0dee02d4258853503a21dd43a983dd07890c4e18c832506263a4a18cc3191d2910ee60980bc883f28f420f8b32882737d46a28f4b1e86393c71b423d910e192412e82591bf9073e3588b80804741ac11e87390dde073c3e9802287c7437c0c243e182e246cc3c643db8ef2476a1d3d0b10309019e03383a712e601bc4fc43d781ae41ba1e7c03f0e610f3639c84de878b1cbc250825f04a632ea1d3c06700ea03a21d2c6d302de0e921cdcd3b1a42) (ReplayFast.packedGroup 6 0x5a065cfe9001d02ae00780ab19ca077c0658fe91d51032e0ef82051ad23cb2055c00f03be005c75480cb01563cb2065c2031dd902ae6b4800e802f010c49d826e801f37b40078017019602ac672805903be25ac79681fd1dd902ae0ff81f703ca02aa065c00f01ba078c0658e2f034a02dc2bd41a5826e151a065c0cb01ba078c0078ea91e1e0fd40d28ce505b604dc98c41e381ba032c13b8ea9001e09e41578e2f1e1e0fd47fc8ea90c420a0c77641a581ee0d5206ec00f019609dc754801701ba0abc7178f0f07ea069467280f70705069602c82db0a4600d409b81a1243a13cc87a40dd84ee316c62f836e819706940658ce5002e003c6f6869703c201cc06e82650f861f34734885304fa38bc031908d091e151c79685f50c363bb423b8f3903c6191437e88b51e6e07e43c4874515061efa0fcceed00e6339427b82b50292273c4f241e38142113422f8f1b095e010421b86790a09078603f82de834b37b40658ce50056005c007819504f20aa41528e2f1cd2188491f866901421f443e280dd02d23c6c20c8601109e06a435b807f1c0e24ec776822527f20c9c3028d8f007a3d6c7db8ccd034720342f34169895e049e02087308197003c02c801701963cb410e896a8197003c776804500fe005c6f680cb127608447878e2f1442028401a89950fa212bc3e282e71e35032e6f685f5001e3bb4022807f034a1f0c06582e9042238bc13e812681970aa41528e2f04fa39a2055cea91e5a42347174017801e005c6728eed0bba01166f693f9064e363c08382da802f3c940078ded00d600ac0658ea9015605a48468e2f1dda1ea41fc85ed0c0217fc78d8f37002e068c9fc83270d7a363c7db878f1eb6041c022852105da04949ba9314802f013c6f6802b002e1f2a0b4cf251e5a17d48d2412784ca39a2055cf2501963aa40b481e118be003c1528c5b0b0e1a5c055812683c337b4007908d1c5e07940158e6906d60766149923f0fae1e94334804f00f601dc272823882d337b47928f2d0bea186c0ff84610c8621bc3d28eed029228a2093c4c3286605a434440cb8196003c1618277024e38bc23382410fe60f2a093cded03ee3c9407d80ff895a0e0a065c0731e4a03ec161804b87fe259a007cded1a7a003c7548277051a032c67281f700963c9425c80ff0b9a1fbc3f58fc110a2171c90540ff9d523c9469e84b901da1a5c4bc84d526a616643ee404b9a7a003c75480cb19ca03b46f681f70056012c13b80a518b6317c07f8141050e01dc71787a10f8a037410a8f1b1dda18041168a9b03523cb479b93f9064e18b43028d8f0682076417f40ff81960dcc67240dd981e069c796932f1e3503360e38006819700d40078ea91a7a1a5c0658f2501ea12e44bc847509ae4d4c1a984490b120242065c035001e34f4754828d1bda03340ef80cb00ba3bb406e86f700763c6c2ab81a681bb09dc0528c5b18be26542bb878d038a27640688f0f12a60e7c19c8ed6819703340ef8035001e09dc0528ea91a7a37b4717805306d218843e887c501ba265410a8f1b0c02032a06ecea9034e3c6c9978473129e3cb407491ff031a0a12066c00f1d5234f46f680cd1c5e014c0f083690fa21f1406e81a71e3611cc4a7809681bb003c13b80a50d2e0afc2bb40cd801e3aa469e8ded07123cb40fc8658801f34f46f6800f19ca00d406682651cd221ec3f08fc12032037479280ff1c5e0e247fe8f2d08e63bb42fa8f1b03fa00cc7ac40ffa45603860f18eec81bb003c67280cd1a7a12e41328e6910f61f9c40d82990cd21a5c34f86211c5e1bdc7fa843b01b903360078ce500fe0b0c69e8ded18b2317449d80cd03be084410e8eed1e4a38bc796912700a60a7c2fa86630cd2502c8c48e6904c2157c37f870508ae114c070875b0fd21e4479b8f1b02c6049c19f86110bce254a066c00f19ca34f46f68195082a24ec79681df04223bb42fa861b1c5e48ac3e88fef0196148c00a870f1cd200ec334857d1e360e2c20c8033109e491c35b830927f1032e0ef8d3d1c5e48ac3e888271dda00d46f6849b016a12bc78d8033084a4a4c923844d0a22381c19393f91b1e041c8308a03004a236430c400f80d634f403f8ce501d637b469e804b07020e1449d81df001e032c16f827905463c3c0668e2e819700ac02584b709723c941ca85030a023c6c226849b0195003e0ef8ded005634f40258e690722126c00784b709723c9425785031e361134065c60123f5003e14c809d03be22e46f6802b009606541a580cb1c5e1eb43d582131f82003c7f78f2d1dda4ebc07f83a4872334f47348299013a077c6f6802b009600541c8834b019638bc3d687ab04263f047f78f2d1dda4ebc1d2c57d27f2381c1c58fc6872312dc073438584ca1bdc73487e5096e12e42808f24870310ec1b9c0e906d705247764043808611bc445436380fe24ea14dc04b053605d43fb85b88697014c14f9354819b48ac0ba87d70f5e033216cc95308c20d2c1b2836b242e0b621a5c86d0c8e0d8c6dc43418c0a1f02143c1eb009e0a1c60842b7831606440d880e8808f3e4402382b715b50bb67768e0719864fe2096cf2d025a24f478d4183830629c215cc0c52779008e40f8fe5030a0f8c36986bd00461b7a0ebcbe3119e1e1a051c0a501462f8c467905682030bb46e140c5868216542c7866f0692))))) (q (q (q (ReplayFast.packedGroup 6 0x38603f82ee81bb01fc206876d02ca33f417740cb831a03a2063c07f0b620f2417740a38bb22eca03bc0c700ee028c6f9407780ee4c12063c00100ee3b0a055cd1704be3532051c25b0005026600a8ede811325d42e7407980f2093c665407984ae0974657407784ba10ca039cd2f04ae349202ac7df0efa1d3a022cf231cfe094c6fd4043946212c42558314806f177403f86f700e6015403b874f05be00dc25884ab016a02e417880430b8613040128089090e0ec40054037806e01cc03b86f700fe1d3c34585dd05961d34206810b05de01143e340778e72177403b80730dee1b0c2ee807f006e02f407482ef081a16d4091818d0b7a03a45bd818100e20c6453340778e6a1ce43a48b3c80ab01cc37b8055118a21142e184d880e71bdc039874b0e8e17741a38dcd00fe075c16f807718a201e203ed1f321121e2203cc03d0f0e150c2a08a0f26da02d41dc407780e61d2c2ee83471b9a041c03f86f71276087423487470f0e12cc01e80b5281e47cc0cd812480e7160401b86f700fe41ac56b814c805f0ec41d7802f13bd015e2d6929115e2049202ac4b104ed012e22382f8808b058c82486bd072e114449d83250a3d010e2c78c27038500de8f486f7006e09dc39981d7008a010c25888c5096612ac46785b1014602e494e84c125c60c0c0c287131afa208c3a58d81083610e2022c0430dee00dc13b84b1118a12cc25585b10e66028c0eb80b909824b8c0c2871320e24144411857908e23604366841b076221143a58b951be1010e01b82770dee233c2d88733279900de37b907100960114021873300aa015c01b813102fa14ec273876a80af15e4389894306e20d7c19140558dee0b7c025804500860cec40184791d961c4c97d862a8097011437b82df01721e5a022c6f70ef20bf2021c7330dee0b7c49d934320a64b041d340398f6648ba00bc39d0a65003e0bb81d480131f4c0864003800600242da812307b60026445840f00123c3c1f88eec8013259c001c0091d52003c2c0801700063cd426580091d52028450980f719c9005e00480551d51003e0788d3c801301fc004800f1a7a03ac672803505be3bb4787817507e23b2c533400f8012000c2738f348013002471780031e6a003c67280171e4a03cc69e80431e5a187c1378ded0bea0ab401c80590e5a05cc01a8eed008a477c3e688530096113427790f503624efc060404b8c863cb2021c2ad0b4100e60ef82e8802f09bc6f680031e6a039473480171a7a00e40218097129e3c6c0708698808711ec2398f2d11e63c6a01ccded03be218c8318eed0f86381c19381a71b1e3c6c2399270802f016415684cb2351003e0018f3518b6317c07c80eb1e4a34f437b918f182a02642e0400980063cd441e8ce500123a640758d3c8013000c79a883d0a163392001c0431e4a000c02b801701f23392001c0090006003c01c820b009500e6754803905163c3a01ccea9127e010c79280090156003c491820d041e07146728eed05b23cb2004c0ab1c5e00247548057007203fc67240399c5e00247548003001e00e42108f2d1dda01cc03e8d3c80e71a5c00780571d5201dc202896680af3aa402180548013000c004804b81ba24ea004c003001e002400b8ce5043204b2004c01719ca010c285400380863c94055800f04de09a47548e69000634f407a921e8007003c1378ea904d239a4140866900863c9401f80ab000633940048f2d0c36012c1068eed1c5e177413e93ab0fd621a440d82d710f23dcc1b884e50c8d012e8e386f70b1206ca004cba9001d000e007826f1d5209a4734828100863c9405580fb240a0b5c00180090fde1fac3d1827d00f238bc23080c71e59010e03980570086339475480f7009501ce021840f082d015e0218ea9001e015c1f2807308423cb40658d3d029212341f38e2e8293103c83e888a81971a5c007805700ef01cc01c80a1079e01dc9a58295142501de4bd85e921e9015e007803900863aa405580771cd20a0406581491c5e188402b821b1e5a3bb40d290f5129e3c6c2f981bf04fa1fac43485dd10f20dc432041bf801e032c01c81a50ac243d20d2c043001e015c10d8f2d029238bc0658ea900ee39a414086690156113423981a480af052471780cb00b2010c75480771cd20a04334800f007202ac02b896b089a11cc79681a59e3617cc118846b09360f3a0a4c00f008601dc06582db00b200e475480ab18b6317c106848d1f0e15d4097846d1dda1bec2a8834d1e1e0e8472983ef1555032e02180771cd2003c01c8ea9015634f404e80cb1c5e08347c38625089a11cc7968f1b0be648b44348fd30b4e204a065cd3d1d5239a433480ab001e18843ac8c890fb210844298f2d1dda17c42d58f3680ef003c134800f00863aa42108f2d0c3601dc1068eed1c5e032c79b85f110d208ec1418f0e81971744007407d801e23243ec88530be2127c79b40778d22003a021c00f00fa098c03b8ce5042e010c49d407780fe003c03e8fcd1c5e013c13180ab127608647768f2d0292032c13c82a5111e34f478787d701d60a6c3d2800300ed032e16f826280fb39a403e80ca81bb2254007407d801e00fc00b8ce5015608641058eed0cd638bc0a4804f052606fc3eb87a501ba03a403b807d222600b422688891e3503760758d3d014209bc4ca816909360a2200bc00f042e) (ReplayFast.packedGroup 6 0x19c518811d01a60eac20684350212062c4868b2f2072023a08ec0671462010c2ea406782fa03a4021806721721752033c04300ce015409e898502fa03a408f897d021e010c0df80110446429a033c13d130a05f4074811f12fa1b34008804301a6019c39985b1075604740ae80d50a020af47948c55233a45da08ec04301a60eac206813d130a00441f98434802304f4033817d01d2004408e81a48023068439982650dee00640088131006e1d9c24f8750826315bc123919d0ea104760be80e90342004408e86f700ce034c39985b1097a0d8c10783ad006e192c61685a2823b04f40be80e900862614069825d023a055c047865f0c7a0504775411d82fa03a402190b906f10426021817d01d204c402a8133027a26140d0843502121c2c0b2410980ce1ccc0be80e910ca0474021813d130a04c409a80550266068421a81090386069415b8d628387019c0be80e90e6600fc432417d834a064406080438086019a0a0c3ab05c504f6838806681a7034c07481c300ce010c13340d3838610ec4ac818b2172241a033c067130a09340d280d3062e03a2033c95b00ce098c130824d034a0644074855d05c60994148897c82574c844be4067849a25641318261034a04ac074826512fa019c171412b849a2524126814122fe05740b8803d04c20a3c0d28959077e41dc45588550dc21c4431d837d0ac6098c1488311025625f4161813d023605f42bd82db044d098e1318271049a0694134818b120e24142ea8303087909a60d2824d04e2098c1308951122225643ff826884e309340d282e304c6069485c82e501d20644095c1a525520984147824d12a2256409583d284c73ec4126826284d3093417181a484cf06444ac4261849a06944c1836d04c242e448b4261849a09844c14265823e15ac89783e084c703041f981a484c3062c0d2425d86f60d9448d425b9f6245fa021c1a50876010c0e6424fa74e023a111c223038909160d8800a80ff15b423f402f80fe00ba011c07f0045090603f824480fb01fc03e417980fe05e211cc07f094108de03f851a813f01fc04f41cf80fe073a118c07f08b908b603f82d2845301fc3cc422380fe1332081c07f0205087e03f8486843701fc25f421180fe11c2107c07f0b09083603f827e840b01fc1de414b80fe052a0fec07f046d07e603f822883ef01fc16241f380fe27320dbc07f036d07ae03f8ad683cb01fc16841e380fe4ca20ecc07f0ad1075603f940e83a701fc27341c980fe31420e2c07f16fd070e03f8956837f01fc4b241ad80fe25820d2c07f12cd066e03f8b80831f01fc4f4418580fe2a5a0bfc07f156d05ee03f8ab282ef01fc4f5417580fe2d8a0b2c07f1289056e03f8788829301fc533413980fe2e32096c07f1709048e03f8b8a822b01fc5a6410d8f7a05ec160410b814a0f32064c0c90906023a07fc07f0452109a07dc07f0af1023e2c09191069e16040478b25018103d622386a881bb1ce40b185ad02e200f499e404387b61ccc0218fb481ab44548808a3101aa1f4a06dc07f0a861a4c16f82a52089032646291e708c205ec02840c78eb609da05bc11504ed02b603f8266812b1ddc04a40759cc6076471440678ab20a4202ac07f0eda019c02a810b0e6616ec3a680750b5600da03ac07f0eda015408580670e66478c3a7822322e5015603386f720e2015429b85350bba1db40e880fe80ab0434060807f0eda0e5c5d68055081a17741d8808f00ce1ce4950868b19fa1b149ba8163017a03a408886f310863e9403f80bd01d21774033876d0e56063c31d84110d3601d40bf855b09224e4202ac0670eda20d42ee80dd0db2188c02a40a3a54233f436a862306ad019e20d80c1016e16c439980670eda1d348ed860b09da10342ee80c70e0e01fc05992ed02ba05c4056803d0b9d019e3b680b70e661d348ed860b00ce448436a8513014502de07d807f0eda019c085857302ca1b5436c80a38c46056a033c07f0eda019c8ed87330e9a1b1433f80c10146106c5c28b7b09462dfa051c0670e6616c4206876d23b61d3430585dd018e1d0438383490d4a01fc0599321093206140ae8de0812b448439991db0e9a182c36a86a080cf03ec033876d2542058c07a807f02161db40338cfd0daa0e5c06d851e80cf01fc07d810b0eda019c04a87530e9a0d2439a8870812b01fc03385dd01f6042c206876d0db21b540ad85df06a614140c783ed0a7a2cec2f1809503920c3403f82c707822d3a04ac07f01f6042c36c876d0daa056c03385df031e14f459d850506a60fb40478847064a1b6c2ee8095045205f43fe863305e601c41ea409580fe44b47588f410802087a047c07f16f5019e282876d09a201fc3b6810b01f6177434d806706a6023c8b1865d014621cc02d840d016e3ecc064871f03a612d404a9187189e0c845f9409580fe0254179812306b638840f28dda8247047405988148193016c3b140b7865604e4764408f819209c431882730ea61d3c36c85930b1a1cdc43980b7011d03260919093019236b40d64123824607ac1028e3a82473aec0f98e1a80cf03ec1a9850500fe1db4091810b00ce1c9436c86d502b5019e03f869b0bba042c03f876d2496025c179853900ce1dcc35f4123a2c63eaa07dc0fb021b177407fc07f05de103207dc07f0eda042c67e92a10db20ae207ac26d2091)) (q (ReplayFast.packedGroup 6 0x330410084b1018a4ef43058ead009a265401e82fb1ae5013600880a1035d012625886030571008e8be8001802206bc07680010092013401185a9020603c40478ea300063a9c2f78cc1007e05041e7857b1d32126c27c815f1d564aec00582290c3620ac37e863e820705040088169035d03b60008049009a008c2d48141002203740b484af042a06e40768132809b004461680f70b2101260008011185e159c49e80dc804700040088003009204fc0d780f70ace00041e7849b028205a4008827b00450126000814126ce129c081402381ba0b82000c0110c7203dc3498bf904ee0004052812f002100060a08277042a000404780f10c72386402680a517f21a4c011803d02de0f3428a40238022023c0388d73004635cc6e0802b04ee000c9a487c30f9208ec3d8811702264acc74986050d7a0554755923f053a474a000c6391c32013c02680031b8200ac13b80a5089a00044ca803d1ae6008c9a487cb0f4a4782011cdc1064e19d2000c14104ee08540528bf90d26126c253857709f209e400083cd05c2008c9488657024201220a1c58b00c9050602e8010827f33041288cb2827b398c22c8e64826b0f343a84109859e04e206ec2cf00a203dc5dd8bbd01ba12c425380030c7209446598103a53a029408480d081bb2eec028813301ba10340814133800618e412893671965037606280dd277a2a1c307810c825f09ac15781ae82074434081412b8e1e1cc421d803d01d228c4038921d266e023a08ec27903c1046e2d5875081fb12c48eb8747267903c6660811d1d4d038e733845f1cc502ce07c8010815b056c3998750812f14fc284888d08fd02263a58747267a0b740b587b302b501be0ad871b1199016e02d8d8c80cf33840798c7e80330064050806680bb03f4095405b9e32145c798404983aa45fc0ad815d27b5008e02e817f0022008c02d80e9009201bc09c837f19a50176008805b019501263c0805b00220124060405b802210ec02cc1350181008e04b80890876008c02d801100b242e454585d306c602cc01a805d004a1f4c0978aa080b3025c044843b0046016c00880ad151604f402c40ad811205cc0d84097811210ec09e8fe9011200d404b80930a62068480f843b015a1cc42a983b7222a4acc10840ad8f1a02cc07140978876020c2fb849504de14141a98ea4811342ac02e80ad0046016c2e98097006a4edc044917f20661be4855805d015a25d4011805b002209bc0788133023503c675380f11a7504ce10181f11c31046e7758e9503da387a02dc05b0236025a02dc0350876016c32f815b01061ccc3c6875102e24c7c099405b806a016c041878d1ad204ce0b887d3014a02cc1b1827680b71c6438d8721087600d46e9805b12f644e42e78ba90baa37349f18f5a823f03ac69f406399c603ac69d40238046047c03181af0021047622f8ea280c7047c13a80632156025c02e80ad045e046e23d847d276e00d404485bf22fd02b69db8011006a022405640638876008c88a827500222a2c09e8d2d00b203cc1fb8ea480b307d46e040238046047c050827500b225d4100804d00c6496c931862d04b62b947d893d721810166011811f002209d421d811d00b204f408d824b026504f600881e5026b06240d8411b82363a92099c43b0342088a08ec201009a018c92d90b524c5046e6e0805912d607d2011c0110142008c4ba80590876070454540e38fa605c2011c11f0022028413a80e3111a12cc020899504da008c056874b2569008e28485b302ba05c408d887f0045038e08f8011014209d407191d709620474136813301ee2eec3a3813502ba4bcc0114135802202b421d823703260792056c1ab015904ce07184b1023a09b48eb811f04ea37046608ea3034e1f243d88c2d1b8212c4050874b0e8e04cc0b79291098e008a099cead1d4600b46b992b302860ccc08b411d823e0044398820f007a1d2c0b88529256605740bd81871421038e08f80110142047404784830c06038c37b820f0257092475240e3802204740478483026612042218441088a196c07190c1222204aa099c0110ada15d4095c1b314120794752411f86c609ca08ed3e701fb03f407b8ce08213058401f816308a903866738f1d08be3cba069cca71c52117c71640b19d461cec75c40518906014404740a381c21772033cf6f02cd008e13b80b10a5d004600880230eae028a011c01102c605c401e873900ce028c0f08363133e041c369906b255a2184153813f26763e7c069815b23c6008a069c5ad08761b44a1c89d90f6d028e74b81a480cf028c0088f7919fa058c0b8873903aa1e1c2a085090a1a25f4069815b02121a3c05a8ae10dce07840334109802203140b18171007a1ce49de845b255a183c0f081d681a7028c008816302e23de439c8cfd03aa1e1c284850f03cd028e008880f034a3de4062816302e21ce405180d30f0e1504286943905421c9a069c0111ef2069440780a30e72058c0b884bb018a00f42a28c2b03c2267c0f78107091600dc05a84b3240e00948f981c70da1028e008873902c605c425d820f06c6075c3ee84ab05c60ec46168c2f0b39019e46781cb08ca0b52021c77701450046008810902fa03a4021813d00ce034c0df81ad264205c481c897d03fa023c11682b30eda2292069c17d01d20044095813d130a010c008817d01d2) (q (ReplayFast.packedGroup 6 0x23a005c2f507760812001ceb508be3aea000c001009a003494c802b009e184c016800b0006229c0564003805a003402786130002013494c805103c200ac001802906c6082c0ef803f011e141428180e101a6007c24d84b70cca00cc0189005020e035c63f402d801a0004026929900a2013c3098609005a126c27c808f003e00cc018843b255d00b6026800d0c1200fc00a802d0876049200fc04d0002003494c83630416078413c802b0006007c027814f0c26077c00880d300da117c52f87051e3d013e818800c806700ac001802900020034026929906c6082c0ef8cdf19ce334c6718ce9190e17e433587050f724d3432040318056000c0148001001a013494c83630416077c66f8ce719a6329c6718ce9199e10642fc866b0cca065c382816c805b076c006402b80020134006929900a2183c25882b880530134000800d25320144014860f0962144a014c001009a003494c805103c209e422780e506c6082c0ef8003073600a46598cd3194e338c333809d00a6486c3e88fef04660e2c1c983a319d21c1452f402980020034026929900a20d8c105844f03c209e4072800302260e6a00fceeb1dce401c70f400d8002003400f82ab03c1007e00f8001001a039401483c50022074c02e40298c0601ea00fc001001a03940268051089e00440f0801f09621984336807b20d6182c01486ad098a00ac7be843b0b02023c074807103d63372015c051001644340ad40298d56160c280401f809a000408e800d01ca000c1e2801f046a401c20e400d8052000400682a322e60c7412140298002018c00680a5009a00041b181df042600a466f8c9319ce334c65380330c0207841528c7f248e0c9c194830f190e33a4667803d0c0a1b4c7db816f034500a60008011001a01340f082a5023e07841528011005203ac689402986c6077c10981e104f20a94014804900060044052802d247e1f443e2934901d62f345e78d3300560ca4187803d1a8234c44ca8fb7094e4022016c0eb1a4100ae0158d371a4234cc6848601247e0c9c93d402981da0042006c04d000200b406e800d19ce3c7401486030c0200ac1b181e10572077c1098279093612c47778e311e4e013c22c8067084900a6026800d1e3a339c06e802d00a23cbc07084b103fe023c15c80fd0c1605140188f3a801b0374016804d000200a466f8cb30c0219a402d805119c612c40f0861b002a118c15c82790c1633a403a81d90552334c66e906b18fe0c2c04e8ccf07260ce4006407581ba000402d8063844a0d8a02dc603006e0ae2014c0dd005a0134000802900a2016c301802b06c607840ef821304f20ae424d80f100c60c9c78b8e2b0c02013c910905b2759018e01580f1064e051c03a802b0c021164164405b81ba01340148051005a000402d860100220d8c0f081df042609e403180f90056315c62a8e2b1dd234e46c5804f2442028401e87d1132a1f1424d84ab02de06a415d810280c7004405f80ec80b702cc78b402981ba00b40268001096207840248011002a118c15c82790c16016c78c80291b1200f439880eb1a6d00a678f836303be4ec43e187c904761ec42dc8e2903b23b9c18380291da1016e026802d01ba0004258804906c6077c15c860b01c619a42f681e104f2118c00a802b00c6043c02d808f00623cc430d8117275e1f0c3e6823b10a616e43228e330dfa076459581f71de1045e18d906b0611016e25882b92212182c0088049009a1134038845f099e016c21d8a31031e061c4cc4063802201242588117011e117c6c6803d0e62018a08bc4b10572182c02680fd1b260004024804d01fa363430d841909620ae42f6836303be078413c802b032a044c68482a91aca16e43e887c5104e213c0d486cb052d044e075801081fb12c400a870f009200f40128731014e45c42b685c1090a14fc07e40e38022398c0718e6d006235ac01e80eb0e62349a018c03127610376016804d0002000c1e2837704aa044c7378011063a017413c836303be00ac00182550bf60aa411a804f24421f443e2833b03522a6c193830f1cda35ac06e8e5082271db42068113027a093a089c40d0eda0044089808f09f204ac02e801082270044038834e805b324c6f78113002201746d88669009a379c08980030bf2045c0008c930242081c1b18213046a188420c819903be013c0f0827924421f4442786b70fae1e943ea880b0676004401680a1029a0cf49fa844d00e20fc40fd83870dfa1b246f886050dbe00dc387850510221592090c0030d9e13c44128d13047642341b181e1046a077c13c923e822f01346f38113000617e46d88c930002007c22f861b06c649340ef8da3094a21a47e988510cd207840ec82790552254c34e8119029a0f442be4113809a379c649811300a237ac258845f0022023c4c880eb0e1e344c398803d02a2160490e84f722fd044e05980491bd1040e19481e91e3e38cc1e18f3a81e33ba47738eef0786387a06ed06b1f6d01ee01b851280cf2094415882d04761f2c3d381bb03520d7403d404d800203740f084af00220134152806701db03e40758d38809b24f406e84af002201341e280f9040d037649e80410e62116c008804d00d30f1402ec0eb0231008e0128069085900060008023009b12cc30682b88047004402e80110002008c02480dd1d4600040248ea71b82) (ReplayFast.packedGroup 6 0xa8c15280210982007c012853f019a026a010c2150b5a16c42a285af03aa140c0f18b31000e125a00fc0090026005c05284b1066a0c7415284a7079a0a8c09a821506c602e4072929d09ba4a4481685d90bca007c407929b0dbd007e0108085251e172c4c8876b03c5005e0098009014a0f340118017066a1a340b185c300aa31d463b9056802f002400981e1054a0a8c1b181df017202941e680e50046007c339868f096612ac543874b0072058c7f2807d0e4645f42708029002e0d1410e809a805331cc5ea8c5718da301c6388c6f065e0d8200fc009002602e40528135093e00240f082a506c60044011801f043a00a4000401f803e002400980a503c202e415285cf079a008c01f917f005612a418a9033217a1edc386402b800e00ac000403f887603941b181e102b60a943b5854b038e068200fc0090026029409a836301721c6c0f0849f054608942f480068027002400985230002008c0089367003e07841528029800a03ac055401f801202944ca803d00820f340098751066a007c81683a900a6203c94d919c803f1fd40044013801202940268a868013002401183630052004c21d85ad06c6002400f80c505ee00ec01f803507b226542b680971ec61d1c2e2403f818a0bdc0048023007e018c244403f80020114241808f196e094c067403b8c1e0ae200fc0090046081c023805f042e019c0478f91003d004e1b180090046004c014c0370432085c02e808f22fa017c49e801f80520002009c0130e1e00ec39889950f1a029c02a8363002200240118049007e081c023805f033a085c0338c991f2203ac00f404986c600441788d4f033a085c0758c98807f031417b800900461d1c15c860f09c24d7c0e4917680771c3c0088009004600fc020803d006a081c0b880c505ee02a40f080450d82007a009c05506c6002401185af0092005401d805705e2081c062846305ee0ae43a381e100da0114306808f00ca0f5c8bf8013010e4c840268001196e0c242ea83b102f101960ae8cf5063d015e00a803f079e41ba024c009006e02e42488064807701541b18009004600ec06a804905e2081c3a584630baa41ac59e40498432085c01f849f09fa45f48748727015900ee8bf944f03c100261b18009009212c400a82b9007605bc305860d00ae10ec8448ede80af00f430684b1099e140421784411662049201dc00909620ae4305860d0c1e078406291d700920d8c01d84cf0a0211045988057272a443401a86530f6a1504044405780aa45fc45e939b02b607dc1c7822a807712c415c860b0c1e118c21d85290a3e22fa004c009127a0024257870f007605a40348010801301d43b68011001200dc34080150e1e01ec407843b00e201fc08c80eb078a00d44ca878d014e015c0b8407f8b024872038c43b0b6a078400884f7011e0f6400083c500e203ac08c80df103a0fac0db407b801200dc38780150d0201d40f083630a0a039c2d7844100f6056c11c9395221a00d416d878d267a220c3a286170e5101ee01b80e70b5e1a0439988bd267a200c8bf4009801200c6399811a80130d8c10b821900ea16ac84e807d0012229c0ad843b09f20262004c5ab0ea21cd403a807d1ef242741b182170002002421d8edf026e00be01785dc801300fc1b18217041607840ad85030a0a02d403f854f0dde00c403d8305004a00248bf407f86c60864393917f00f7037c2e740758ea601d402a807a80eb01d421d891d006e17041ec407b8b561b0a03ac0012542028a02fce7f1ea6095c7914047a532081a011c04700ea078401184db087601ec248805f000201fc83580a280ff0a9c15284d480f7008c047801100ea10ec07484e5033616040c140758046023c00884ef0181011e01183530046023c00884eb0876004406581c48047011c26d8363016a02e402e803701ca0f34011807500f6120c042878d011601fc23f85370a7615cc82b80d1066a331c0ad408b808e136c02e803701720d8c011807b090602143c684e3011a3fd40358075016a0f3424d844d0a9a152c2a2844306de415c1ac92c9026a0cd43e386c50eda07dc045840b12a617740748139025a04440a5408b9dce3bac6eb838d1c3d01ee1b18075016a017401b83cd01ca02e410e86550c9e1a1c3b5807b09020cdc81284930752169418085ea80f714dc2b6823903a21a3203ac5350a7e06f2011c04709b6017401b80b9016a0d8c25980230a1e036c0124023808e136c02e803703c20a9415180b509660cd409a84a9085603949a583cd06c6008c38d81d5253a04c2011c4db004616b4625821e804702e405a84c109ba0214011405d927a0172023c0470021019e94c854880c74ef417b9256808f078426d804721f60af2023c4db00ea136c03180470882019c398812703a6037c01a868720d6053491781ea80eb0d8c036c441002a0ae4301860d0906022c16d928b1329019e34085af09b6134c08c859701de4cf401a83c480c70a941538474808f11042d7836300ba085c10c80470a7a1fe202ec363042e08642414053863a140415282a710b5014602a812302ea05dc2bf8114809f07e4080400b80160402026c331217900ce0c4801080631124862402d82b601da014ccb704ae00a2015c483011e0364014825f019d00a667c8f4c803f120c0478c8308c2115c640400b80160834102400d88ae)))) (q (q (ReplayFast.packedGroup 5 0x30c5e9400b8a8a16bc0a1847f039e49da002c00100060294543816310ae12ac1e69179096612c400485550a4e00148be929d0a8a49dc23f800c800b025c002808e8007000400184ff006d00162ca8593186230d422b85268007000427f8001006a1c3c3c68171132a00240eb8747108a015421d85c1080d000600785ad001600543a38001087601940094001801600543a58747001e1e042d68005000200440048037096212cc2559173150e000c8448019011e4c9c07a929d062a009412084e5059e1c245d24025986a09645f94019802a12c487d800e802b00540058005001223343a286390d26003c2d68001002210ec07c823d094e276494e815d005d0056002800904ee029400588cd0e8a003c3c0845b008200f494d804d0261002e0028009016e003c00280010012009c3468439021a00dc3878015057210ec301860b0b060064027800b2672203c2e0809e803328c484a803d0a7a00640124027801e1ce43a6860b05960ae2007c0050012015401388450d1a01dc0078c470e721d3430583430571009e00280010012009c39c80290e9600ac016849b006e1a3c25884b3095645cc13c80030072056c01d803f24ee4894205821a807f2084030862d0c4e19341078be50ae2155461a8c010786310201dc163004d00e62d88aa307320e74410402d8572180c306802d22e6000c2808dd5221a14ec8d5815a805b0ae430686030192133c6ea910d0aea056c97b917e8057176434582b88053009c00280090d2609dc5fc8159000a002413b80a517f21a4c0138f790e7201540578029253a058c27a8003094e0bac6ea910d0a76331c016402997f21a4c13b80af03c62a8c1a0879c804f001400480270e6e1d1c0634027800a00240138a8700b600a2013c00100221a4c13b8bf90c72031c05283a92522034401380f702ba08fc2ea832d117500a6002800100121d2c5438be3006e233c99e870f0cc2118c15c80410192443426785011baa056c2ba917f02ba22f43af90f702a607748d6885f0d4e0612002c001002200240149367079e00ec03c80f7000900a601188c100020044004917d0ace17dc49e85ab00f2226c3a8919f005213e4047845f01ee02c2014c0090002226c03c8011015a03dc058845f218e023a011c0a5079a45f408d401f8e9e1d4c39b87390b56031a002c0eb00e5000e241808f0002000c00f800508b2332412c8c9a800b18d475b40038906023c0008005004611842db800280471854000400588ae117c002402187ba41ec2a9401f9bf6096475d401794fe1dc40a44013802203a40e681810291002600480a5079a004c05c8363002e129c2588335063a) (ReplayFast.packedGroup 4 0x1e0400688cd0d2609dc03787450e3a1b5438a86d90a46029424e82b10aee2764068835909ea21dc59f840901262194264400d8016001c0018c1d0012000421085ab0ea23de4085800d0a3a42e407f400d800616ac3a8810b0006167c0048001000a002c003878122fe30740088a31003a0f74010844b210604ec18982cf00a208c4074400b800600240068bf8800f002c05283cd0002148c0048003006a003c3498577000e05741a8835901a222141b392a700360c040da93b301220abc3f88220800f000c0058001014a04d436280050a461db40358011000e10ec0d080fb0baa02040418a8b011e0b341ba819f0a5a18f444c87db0411003e011800a801b000c2c6811a8017000c0048277006200140ad800b08761604094400b800600241d940058012007c001c001002200240018857150e12c4255800500164a7496d8c3501e62f1a005c4b1002248cc61b80f31791001600080050842000c0528a8702c6215c1e68723095612c4347867322e600d40088009059e083c3f6800b0b5a489410d9276801700041078011059e058c0048821253a193455192db1796042405e81f2800b000400180a5150e058c42b83cd0e4612ac8bc84b309621a3c3399173006a00440048005059e083c0058821253a1304025809725b622140e7819b0292)) (q (ReplayFast.packedGroup 2 0x29dc005805501824cc44c0400b8876004a001c009029232f439985b102c6378400086dd01820644074800323b641fc36b8832800f00241f48ff3000d002654080090eda01547b68016801302f40748149031a064405d40078006096a002c0010e05000e02c8010800300140008009000600d40058007183a) (q (ReplayFast.packedGroup 1 0xeac0c8824501d100060008a7f00061772000c0090e6600043e780050eee041404a805514de010c3a68a7714e2023c89d84fb0845000e00389530006) (ReplayFast.packedGroup 0 0xb020004009843b00660302000c00b0182000452c81490bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31306 : (runProg 6 (evenMask 217) (s31306,get4 s31306 0) p31306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h70 h72 h78 h81 h90 h92 h94 h95 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,(R (R Z5047 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨(R u49 Z2532 49),Z7478,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,Z3821,Z175,Z175⟩,⟨Z1152,(R (R Z5309 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1885,Z6741,Z1885,Z1885⟩,⟨(R (R Z2756 u56 56) u62 62),Z7619,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4770 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,Z5522,Z1299,Z1299⟩,⟨(R (R Z2099 u72 72) u120 120),Z6874,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z3063,(R Z7758 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z782 16),(R Z4895 u72 72),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1434,(R (R Z5770 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u45 Z2307 45),(R (R Z7248 u92 92) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u92 92),Z5212,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1731,Z6438,Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R Z7525 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3868,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1168,(R Z5351 u90 90),Z1168,Z1168⟩,⟨(R Z1967 u6 6),Z6792,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2827,(R (R Z7652 u94 94) u95 95),Z2827,Z2827⟩⟩,⟨⟨Z500,(R Z4794 u72 72),Z500,Z500⟩,⟨Z1318,Z5578,Z1318,Z1318⟩,⟨Z2201,(R Z7086 u94 94),Z2201,Z2201⟩,⟨Z3095,(R Z7781 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z898,Z4936,Z898,Z898⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5832 u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z7401 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1089 u81 81),(R (R (R Z5243 u56 56) u90 90) u120 120),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u107 Z1815 107),Z6482,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2650 u56 56),(R Z7569 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z308,(R (R Z4108 u56 56) u120 120),Z308,Z308⟩,⟨(R Z1200 u95 95),(R (R Z5393 u56 56) u120 120),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2021,(R Z6820 u94 94),Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7683,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,(R Z4825 u72 72),Z565,Z565⟩,⟨Z1371,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2233 107),(R Z7143 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3150 109),(R Z7797 u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z960,Z4963,Z960,Z960⟩,⟨Z1577,Z6008,Z1577,Z1577⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7425 u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u6 6),Z5270,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1856,(R Z6592 u94 94),Z1856,Z1856⟩,⟨(R Z2680 u120 120),(R (R Z7597 u94 94) u95 95),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4696 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1232,(R (R Z5450 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2053,(R Z6850 u94 94),Z2053,Z2053⟩,⟨(R u43 Z3005 43),(R Z7711 u95 95),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4860 u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1418,Z5711,Z1418,Z1418⟩,⟨(R u43 Z2251 43),Z7200,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3242⟩,⟨⟨Z990,Z5007,Z990,Z990⟩,⟨Z1593,Z6298,Z1593,Z1593⟩,⟨(R u113 Z2512 113),(R Z7451 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1015,Z5194,Z1015,Z1015⟩,⟨(R u16 Z1644 16),Z6402,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2552 113),Z7485,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z3843,Z182,Z182⟩,⟨Z1156,(R (R Z5323 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1889,Z6758,Z1889,Z1889⟩,⟨(R (R Z2760 u56 56) u62 62),Z7625,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4774 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5537,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7044 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3073,(R (R Z7769 u94 94) u95 95),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z786 16),Z4921,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1439,Z5780,Z1439,Z1439⟩,⟨(R u45 Z2312 45),(R Z7258 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u92 92),Z5216,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1756,(R Z6454 u92 92),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z7532 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3882,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1180,Z5362,Z1180,Z1180⟩,⟨(R u70 Z1976 70),Z6800,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2832,(R Z7656 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4800 u72 72) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1322,Z5585,Z1322,Z1322⟩,⟨(R Z2206 u110 110),Z7102,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3102 u92 92),(R Z7785 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z907,Z4942,Z907,Z907⟩,⟨(R Z1517 u94 94),(R (R Z5849 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7406,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,⟨(R Z1094 u81 81),(R (R Z5254 u56 56) u120 120),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u107 Z1828 107),(R Z6504 u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2654 u56 56),Z7573,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z321,(R Z4263 u90 90),Z321,Z321⟩,⟨Z1209,(R (R Z5412 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2029,Z6824,Z2029,Z2029⟩,⟨Z2950,(R Z7691 u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4833 u72 72) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,Z5658,Z1383,Z1383⟩,⟨(R u107 Z2237 107),Z7152,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3189 126),(R Z7808 u95 95),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z969,(R (R Z4975 u56 56) u120 120),Z969,Z969⟩,⟨Z1581,Z6124,Z1581,Z1581⟩,⟨(R u49 Z2491 49),Z7430,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R u70 Z1127 70),Z5274,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(R Z6599 u94 94),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R Z7601 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z351 u72 72),(R Z4735 u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5461,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2060,(R Z6854 u94 94),Z2060,Z2060⟩,⟨(R u107 Z3028 107),(R (R Z7735 u92 92) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4865 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1422,(R (R Z5721 u56 56) u120 120),Z1422,Z1422⟩,⟨(R u107 Z2271 107),Z7215,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z994,Z5015,Z994,Z994⟩,⟨Z1627,(R Z6310 u92 92),Z1627,Z1627⟩,⟨(R u113 Z2518 113),(R Z7455 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z5202,Z1021,Z1021⟩,⟨(R (R (R Z1673 u92 92) u94 94) u95 95),(R Z6414 u94 94),(R (R (R Z1673 u92 92) u94 94) u95 95),(R (R (R Z1673 u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2556 113),Z7494,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3858,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1160,(R (R Z5336 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z6783 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2778 126),(R Z7633 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z475,(R Z4779 u72 72),Z475,Z475⟩,⟨Z1310,(R (R Z5547 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2155,(R Z7072 u92 92),Z2155,Z2155⟩,⟨Z3077,(R (R Z7773 u94 94) u95 95),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z796 16),Z4926,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1471,(R (R Z5792 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u109 Z2322 109),(R Z7262 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,Z5223,Z1065,Z1065⟩,⟨Z1772,Z6466,Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z7536 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5373,Z1187,Z1187⟩,⟨(R u70 Z1985 70),(R Z6808 u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2836 u120 120),(R Z7661 u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4805 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1326,(R Z5595 u90 90),Z1326,Z1326⟩,⟨(R u43 Z2224 43),(R Z7119 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),(R Z7789 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4951,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1530,(R (R Z5865 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7414 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1099,Z5260,Z1099,Z1099⟩,⟨Z1841,(R (R Z6572 u94 94) u95 95),Z1841,Z1841⟩,⟨Z2668,(R Z7579 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z326,Z4332,Z326,Z326⟩,⟨Z1218,(R (R Z5427 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2043,Z6833,Z2043,Z2043⟩,⟨(R Z2971 u62 62),(R Z7698 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4844 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5669,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u107 Z2241 107),Z7189,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7828,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z980,(R Z4986 u90 90),Z980,Z980⟩,⟨Z1585,(R Z6138 u95 95),Z1585,Z1585⟩,⟨(R u49 Z2497 49),Z7438,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3800,Z159,Z159⟩,⟨Z1134,(R (R Z5294 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1875,Z6664,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7605 u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4741 u72 72),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1266,(R (R Z5484 u56 56) u120 120),Z1266,Z1266⟩,⟨(R Z2072 u56 56),(R Z6860 u95 95),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u107 Z3037 107),(R (R Z7739 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4873 u72 72),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1426,(R (R Z5743 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u107 Z2275 107),Z7224,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3271⟩,⟨⟨Z998,Z5020,Z998,Z998⟩,⟨(R u16 Z1631 16),(R Z6320 u95 95),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2524 49),(R Z7459 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3610,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5208,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6426,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,(R Z7503 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z193 u72 72),Z3862,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,(R Z5343 u90 90),Z1164,Z1164⟩,⟨Z1939,Z6787,Z1939,Z1939⟩,⟨Z2801,(R Z7647 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z486 78),(R Z4785 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1314,(R (R Z5562 u56 56) u120 120),Z1314,Z1314⟩,⟨Z2176,Z7077,Z2176,Z2176⟩,⟨Z3083,(R Z7777 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4931,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1489,(R (R Z5811 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u109 Z2326 109),Z7281,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5231 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1780,Z6474,Z1780,Z1780⟩,⟨Z2626,Z7548,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1196 u95 95),(R (R Z5386 u56 56) u120 120),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2006,Z6813,Z2006,Z2006⟩,⟨(R u49 Z2902 49),Z7669,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4814 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1361,(R Z5614 u90 90),Z1361,Z1361⟩,⟨(R u107 Z2228 107),(R Z7139 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7793 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z4957,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1573,Z5984,Z1573,Z1573⟩,⟨Z2456,Z7419,Z2456,Z2456⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,(R (R Z5264 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1850,(R Z6585 u94 94),Z1850,Z1850⟩,⟨(R Z2675 u120 120),(R Z7591 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z343,(R (R (R Z4456 u56 56) u90 90) u120 120),Z343,Z343⟩,⟨(R Z1226 u56 56),(R (R (R Z5439 u56 56) u90 90) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2048,(R Z6844 u92 92),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R Z7703 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4854 u72 72),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1414,(R (R Z5698 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u43 Z2245 43),(R Z7193 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3234⟩,⟨⟨(R Z985 u81 81),Z4997,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1589,Z6186,Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R (R Z7445 u92 92) u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨Z1148,(R (R Z5303 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1880,Z6696,Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z7612,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4748 u72 72),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1279,(R (R Z5503 u56 56) u120 120),Z1279,Z1279⟩,⟨Z2086,Z6870,Z2086,Z2086⟩,⟨(R u107 Z3045 107),(R Z7750 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R (R Z4885 u56 56) u72 72) u120 120),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1430,Z5756,Z1430,Z1430⟩,⟨(R u45 Z2297 45),(R Z7239 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z1002,Z5028,Z1002,Z1002⟩,⟨Z1636,Z6336,Z1636,Z1636⟩,⟨(R u49 Z2528 49),Z7469,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1007,Z5048,Z1007,Z1007⟩,⟨(R u16 Z1641 16),(R Z6366 u94 94),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2549 113),Z7479,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1153,(R Z5314 u90 90),Z1153,Z1153⟩,⟨Z1886,Z6742,Z1886,Z1886⟩,⟨(R Z2757 u56 56),Z7622,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4771 u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5527,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6877,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3065,(R Z7759 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z783 16),(R Z4897 u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1435,Z5774,Z1435,Z1435⟩,⟨(R u45 Z2308 45),(R Z7251 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z5213,Z1038,Z1038⟩,⟨Z1742,Z6442,Z1742,Z1742⟩,⟨(R u49 Z2590 49),(R Z7526 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3875,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1175,Z5352,Z1175,Z1175⟩,⟨(R Z1969 u6 6),Z6793,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2828,(R Z7653 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1319,Z5580,Z1319,Z1319⟩,⟨(R Z2202 u110 110),Z7091,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3099,(R Z7782 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z904,Z4938,Z904,Z904⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5834 u56 56) u120 120),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2334 45),(R Z7402 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u81 81),Z5247,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u107 Z1818 107),Z6486,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2651 u56 56),(R Z7570 u95 95),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,Z4196,Z309,Z309⟩,⟨Z1201,(R (R Z5399 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2023,(R Z6821 u95 95),Z2023,Z2023⟩,⟨Z2942,Z7684,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4826 u72 72) u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1377,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1377,Z1377⟩,⟨(R u107 Z2234 107),(R Z7144 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3151 109),(R Z7799 u95 95),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z962,Z4965,Z962,Z962⟩,⟨Z1578,Z6014,Z1578,Z1578⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7426 u95 95),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,Z5271,Z1122,Z1122⟩,⟨Z1858,(R Z6594 u94 94),Z1858,Z1858⟩,⟨Z2681,(R Z7598 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4712 u56 56) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1238,Z5453,Z1238,Z1238⟩,⟨Z2054,(R Z6851 u94 94),Z2054,Z2054⟩,⟨(R u43 Z3009 43),Z7732,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4861 u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,Z5712,Z1419,Z1419⟩,⟨(R u43 Z2252 43),Z7201,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3258⟩,⟨⟨Z991,(R (R Z5008 u56 56) u120 120),Z991,Z991⟩,⟨Z1594,Z6300,Z1594,Z1594⟩,⟨(R u113 Z2513 113),(R Z7452 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,Z5197,Z1016,Z1016⟩,⟨(R u16 Z1645 16),Z6404,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2553 113),Z7488,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z183,Z3847,Z183,Z183⟩,⟨Z1157,Z5328,Z1157,Z1157⟩,⟨Z1890,Z6779,Z1890,Z1890⟩,⟨(R u126 Z2768 126),Z7627,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4775 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1306 u81 81),Z5541,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7049,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3074,(R (R Z7770 u94 94) u95 95),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z787 16),Z4922,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1466,Z5782,Z1466,Z1466⟩,⟨(R u109 Z2319 109),(R Z7259 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5218 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1768,(R Z6456 u92 92),Z1768,Z1768⟩,⟨(R u113 Z2604 113),(R Z7533 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5363,Z1181,Z1181⟩,⟨(R u70 Z1979 70),Z6801,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2833,(R Z7657 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z522 43),(R Z4801 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1323,(R Z5588 u90 90),Z1323,Z1323⟩,⟨(R u43 Z2211 43),Z7103,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3103 u92 92),(R Z7786 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z908,Z4947,Z908,Z908⟩,⟨Z1520,(R (R Z5853 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7407,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5257,Z1095,Z1095⟩,⟨Z1833,(R (R Z6536 u92 92) u94 94),Z1833,Z1833⟩,⟨Z2662,Z7574,Z2662,Z2662⟩⟩,⟨⟨Z323,Z4268,Z323,Z323⟩,⟨Z1212,(R (R Z5414 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2032,Z6825,Z2032,Z2032⟩,⟨Z2956,(R Z7695 u92 92),Z2956,Z2956⟩⟩,⟨⟨Z589,(R (R (R (R Z4834 u56 56) u72 72) u90 90) u120 120),Z589,Z589⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u107 Z2238 107),Z7158,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),(R Z7812 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z970,(R Z4979 u90 90),Z970,Z970⟩,⟨Z1582,(R Z6130 u92 92),Z1582,Z1582⟩,⟨(R u49 Z2492 49),Z7433,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨Z1869,(R Z6600 u94 94),Z1869,Z1869⟩,⟨(R u49 Z2700 49),(R Z7602 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4736 u72 72),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5469 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2062,(R Z6855 u94 94),Z2062,Z2062⟩,⟨(R u107 Z3031 107),(R (R Z7736 u92 92) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4868 u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1423,(R (R Z5728 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2272 107),(R Z7218 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3263 u95 95)⟩,⟨⟨Z995,Z5016,Z995,Z995⟩,⟨(R u16 Z1628 16),(R Z6312 u92 92),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7456 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95),(R Z6416 u94 94),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2557 113),Z7496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3859,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R Z6784 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2780 126),(R Z7634 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z4780 u56 56) u72 72) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1311,Z5548,Z1311,Z1311⟩,⟨Z2172,(R Z7073 u94 94),Z2172,Z2172⟩,⟨Z3078,(R (R Z7774 u94 94) u95 95),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z797 16),Z4927,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1477,(R (R Z5798 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R Z7263 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,Z5224,Z1068,Z1068⟩,⟨Z1775,Z6468,Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z7537 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z3988 u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1190,Z5376,Z1190,Z1190⟩,⟨(R u70 Z1988 70),(R Z6809 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2837 u120 120),(R Z7663 u95 95),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1327,(R Z5609 u90 90),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R (R Z7128 u92 92) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7790 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z4953 u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1540 u14 14),(R (R Z5870 u56 56) u120 120),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7415 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1100,Z5261,Z1100,Z1100⟩,⟨Z1843,(R Z6574 u94 94),Z1843,Z1843⟩,⟨Z2669,Z7584,Z2669,Z2669⟩⟩,⟨⟨Z340,Z4336,Z340,Z340⟩,⟨Z1222,(R Z5433 u90 90),Z1222,Z1222⟩,⟨Z2044,(R (R Z6839 u92 92) u94 94),Z2044,Z2044⟩,⟨(R Z2972 u62 62),(R Z7699 u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z4845 u56 56) u72 72) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5671,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2242,Z7190,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7833,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z982,(R (R (R Z4987 u56 56) u90 90) u120 120),Z982,Z982⟩,⟨Z1586,Z6146,Z1586,Z1586⟩,⟨(R u49 Z2499 49),Z7442,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,⟨(R u70 Z1137 70),Z5297,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,Z6668,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z7606 u95 95),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4743 u72 72),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1275,(R (R Z5490 u56 56) u120 120),Z1275,Z1275⟩,⟨Z2076,Z6863,Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R (R Z7740 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R Z4875 u72 72),Z724,Z724⟩,⟨Z1427,Z5746,Z1427,Z1427⟩,⟨(R u107 Z2276 107),(R Z7229 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3274⟩,⟨⟨Z999,Z5024,Z999,Z999⟩,⟨Z1632,Z6326,Z1632,Z1632⟩,⟨(R u49 Z2525 49),(R Z7460 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R Z5209 u90 90),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6428,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z7506,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1165,(R Z5345 u90 90),Z1165,Z1165⟩,⟨Z1943,Z6788,Z1943,Z1943⟩,⟨Z2807,(R Z7648 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(R Z4787 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1315,(R (R Z5568 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2177,Z7078,Z2177,Z2177⟩,⟨Z3089,(R Z7778 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4932,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1490,(R (R Z5819 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2327 109),Z7287,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5234,Z1077,Z1077⟩,⟨Z1781,Z6476,Z1781,Z1781⟩,⟨Z2628,Z7552,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1197,Z5387,Z1197,Z1197⟩,⟨Z2012,Z6814,Z2012,Z2012⟩,⟨(R u113 Z2924 113),Z7673,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4816 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1362,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R Z7140 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R Z7794 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z957,Z4958,Z957,Z957⟩,⟨Z1574,(R Z5994 u94 94),Z1574,Z1574⟩,⟨Z2478,Z7422,Z2478,Z2478⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z5267,Z1108,Z1108⟩,⟨Z1851,(R Z6586 u94 94),Z1851,Z1851⟩,⟨(R Z2676 u120 120),(R Z7592 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z344,(R (R Z4500 u56 56) u120 120),Z344,Z344⟩,⟨(R Z1227 u56 56),(R Z5440 u90 90),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2049,(R Z6847 u92 92),Z2049,Z2049⟩,⟨(R u126 Z2984 126),(R Z7704 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1415,Z5701,Z1415,Z1415⟩,⟨(R u43 Z2247 43),(R Z7194 u95 95),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3237⟩,⟨⟨(R Z986 u81 81),(R (R Z4998 u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1590,(R Z6198 u94 94),Z1590,Z1590⟩,⟨(R u113 Z2508 113),(R Z7447 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3512⟩⟩,⟨⟨⟨Z165,Z3817,Z165,Z165⟩,⟨Z1149,Z5304,Z1149,Z1149⟩,⟨Z1882,Z6733,Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z7613,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,(R Z4750 u72 72),Z372,Z372⟩,⟨Z1280,(R (R Z5505 u56 56) u120 120),Z1280,Z1280⟩,⟨(R Z2096 u120 120),Z6871,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3047,(R Z7754 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z4889 u72 72),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1431,(R (R Z5757 u56 56) u120 120),Z1431,Z1431⟩,⟨(R u45 Z2299 45),Z7242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z1003,(R (R Z5032 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u16 Z1637 16),Z6346,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2529 49),Z7474,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R (R Z5051 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u16 Z1642 16),(R Z6368 u94 94),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2550 113),Z7483,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,Z3825,Z177,Z177⟩,⟨Z1154,Z5316,Z1154,Z1154⟩,⟨Z1887,Z6744,Z1887,Z1887⟩,⟨(R (R Z2758 u56 56) u62 62),Z7623,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4772 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5531,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6878,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z3067,(R Z7763 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1437,(R (R Z5775 u56 56) u120 120),Z1437,Z1437⟩,⟨(R u45 Z2309 45),(R Z7255 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1039 u92 92),Z5214,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1754,Z6446,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z7527 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3880,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1177,Z5353,Z1177,Z1177⟩,⟨Z1972,Z6794,Z1972,Z1972⟩,⟨Z2830,(R Z7654 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z509 u90 90),(R Z4796 u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1320,(R (R Z5581 u56 56) u120 120),Z1320,Z1320⟩,⟨(R Z2203 u110 110),Z7095,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3100 u92 92),(R Z7783 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z905,(R Z4939 u90 90),Z905,Z905⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5839 u56 56) u120 120),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7403 u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z5248,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u107 Z1819 107),Z6490,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2652,Z7571,Z2652,Z2652⟩⟩,⟨⟨Z310,Z4236,Z310,Z310⟩,⟨Z1204,Z5402,Z1204,Z1204⟩,⟨Z2025,Z6822,Z2025,Z2025⟩,⟨Z2946,(R (R Z7688 u92 92) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4828 u72 72) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1381,Z1381⟩,⟨(R u107 Z2235 107),(R Z7148 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3185 126),(R Z7804 u95 95),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z967,Z4967,Z967,Z967⟩,⟨Z1579,Z6118,Z1579,Z1579⟩,⟨(R Z2486 u80 80),Z7428,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1124 70),Z5272,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1859,(R Z6597 u94 94),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R Z7599 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4720 u56 56) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5454,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2056,(R Z6852 u94 94),Z2056,Z2056⟩,⟨(R u43 Z3015 43),(R (R (R Z7733 u92 92) u94 94) u95 95),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4863 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1420,(R (R Z5713 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2269 107),(R Z7206 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3260 u95 95)⟩,⟨⟨Z992,Z5012,Z992,Z992⟩,⟨Z1625,Z6302,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z7453 u94 94) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1647,Z6406,Z1647,Z1647⟩,⟨(R u113 Z2554 113),(R Z7491 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,Z3848,Z187,Z187⟩,⟨Z1158,Z5329,Z1158,Z1158⟩,⟨(R u45 Z1892 45),Z6780,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2769 126),Z7628,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z455,(R Z4776 u72 72),Z455,Z455⟩,⟨Z1308,Z5544,Z1308,Z1308⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7068,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3075,(R (R Z7771 u94 94) u95 95),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z794 16),Z4923,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1467,(R (R Z5783 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u109 Z2320 109),(R Z7260 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5219,Z1063,Z1063⟩,⟨Z1770,(R Z6458 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z7534 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5368,Z1184,Z1184⟩,⟨Z1981,Z6802,Z1981,Z1981⟩,⟨(R Z2834 u120 120),(R Z7658 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4802 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1324,(R Z5593 u90 90),Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R Z7109 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3104 u92 92),(R Z7787 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z921,(R (R Z4948 u56 56) u120 120),Z921,Z921⟩,⟨Z1521,(R (R Z5859 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7411,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1096,Z5258,Z1096,Z1096⟩,⟨Z1837,(R (R Z6540 u92 92) u95 95),Z1837,Z1837⟩,⟨Z2663,Z7576,Z2663,Z2663⟩⟩,⟨⟨Z324,Z4280,Z324,Z324⟩,⟨Z1213,Z5420,Z1213,Z1213⟩,⟨Z2038,Z6826,Z2038,Z2038⟩,⟨Z2962,(R Z7696 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z593,(R Z4838 u72 72),Z593,Z593⟩,⟨Z1401,Z5667,Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z7159,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7819,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z971,(R Z4981 u90 90),Z971,Z971⟩,⟨Z1583,(R Z6134 u94 94),Z1583,Z1583⟩,⟨(R u49 Z2495 49),(R Z7434 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3496⟩⟩,⟨⟨⟨Z148,Z3795,Z148,Z148⟩,⟨(R u70 Z1131 70),(R (R Z5281 u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1870,Z6632,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z7603 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z359,(R (R Z4738 u72 72) u90 90),Z359,Z359⟩,⟨Z1254,(R (R Z5477 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2064,(R Z6857 u95 95),Z2064,Z2064⟩,⟨(R u107 Z3033 107),(R (R Z7737 u92 92) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4871 u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1424,(R (R Z5734 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u107 Z2273 107),(R Z7219 u95 95),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3264⟩,⟨⟨Z996,(R (R Z5017 u56 56) u120 120),Z996,Z996⟩,⟨Z1629,(R Z6314 u94 94),Z1629,Z1629⟩,⟨Z2522,(R Z7457 u94 94),Z2522,Z2522⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z5204 u56 56) u120 120),Z1025,Z1025⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z6418 u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2558 113),Z7497,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3860,Z191,Z191⟩,⟨Z1162,(R Z5341 u90 90),Z1162,Z1162⟩,⟨(R u109 Z1930 109),(R Z6785 u95 95),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u120 120),(R (R Z7643 u92 92) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4781 u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1312,Z5550,Z1312,Z1312⟩,⟨Z2173,(R Z7074 u95 95),Z2173,Z2173⟩,⟨Z3079,(R (R Z7775 u94 94) u95 95),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4928,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1487,(R (R Z5803 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u109 Z2324 109),(R Z7264 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3672,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1070,Z5225,Z1070,Z1070⟩,⟨Z1778,Z6470,Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z7538 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z3992 u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1193,Z5377,Z1193,Z1193⟩,⟨(R Z1990 u110 110),(R Z6810 u95 95),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2838 u120 120),Z7667,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4810 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1330,(R Z5612 u90 90),Z1330,Z1330⟩,⟨(R u107 Z2226 107),(R (R Z7137 u94 94) u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7791 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z932 u81 81),Z4954,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1541 u62 62),Z5978,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨Z2435,Z7417,Z2435,Z2435⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,Z5262,Z1102,Z1102⟩,⟨Z1847,(R Z6578 u94 94),Z1847,Z1847⟩,⟨Z2670,(R (R Z7588 u92 92) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z341,(R (R Z4356 u56 56) u120 120),Z341,Z341⟩,⟨(R Z1223 u56 56),(R Z5434 u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2046,(R Z6842 u92 92),Z2046,Z2046⟩,⟨(R u126 Z2973 126),(R Z7700 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4848 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R (R Z5676 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),Z7191,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,Z7843,Z3211,Z3211⟩⟩,⟨⟨(R Z983 u81 81),(R Z4988 u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1587,Z6148,Z1587,Z1587⟩,⟨(R u49 Z2505 49),Z7443,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,⟨(R u70 Z1140 70),Z5298,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1877,Z6670,Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z7607 u95 95),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,(R Z4746 u72 72),Z363,Z363⟩,⟨Z1276,(R (R Z5495 u56 56) u120 120),Z1276,Z1276⟩,⟨Z2077,Z6864,Z2077,Z2077⟩,⟨(R u107 Z3042 107),(R (R Z7742 u92 92) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4878 u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1428,(R (R Z5747 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u107 Z2277 107),Z7234,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3283⟩,⟨⟨Z1000,(R (R Z5025 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u16 Z1633 16),Z6328,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2526 49),(R Z7464 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z5210,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6430,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2577 49),Z7507,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1166,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1166,Z1166⟩,⟨Z1955,Z6789,Z1955,Z1955⟩,⟨(R Z2809 u56 56),(R Z7649 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4788 u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1316,Z5571,Z1316,Z1316⟩,⟨Z2178,Z7079,Z2178,Z2178⟩,⟨Z3090,(R Z7779 u94 94),Z3090,Z3090⟩⟩,⟨⟨Z883,(R (R Z4933 u56 56) u120 120),Z883,Z883⟩,⟨Z1509,(R (R Z5824 u56 56) u120 120),Z1509,Z1509⟩,⟨(R (R u109 Z2328 109) u110 110),Z7398,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3691,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1082,(R Z5237 u90 90),Z1082,Z1082⟩,⟨Z1782,Z6478,Z1782,Z1782⟩,⟨Z2648,Z7557,Z2648,Z2648⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4060,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1198 u95 95),Z5389,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2017,Z6815,Z2017,Z2017⟩,⟨(R u113 Z2928 113),Z7674,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4821 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1365,(R Z5622 u90 90),Z1365,Z1365⟩,⟨(R u107 Z2230 107),(R Z7141 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7795 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z958,Z4959,Z958,Z958⟩,⟨Z1575,(R Z5996 u94 94),Z1575,Z1575⟩,⟨(R Z2482 u110 110),Z7423,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z5268,Z1110,Z1110⟩,⟨Z1852,(R Z6587 u94 94),Z1852,Z1852⟩,⟨(R Z2677 u120 120),(R Z7593 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z345,(R (R Z4540 u56 56) u120 120),Z345,Z345⟩,⟨Z1228,(R Z5442 u90 90),Z1228,Z1228⟩,⟨Z2050,(R (R Z6848 u94 94) u95 95),Z2050,Z2050⟩,⟨(R u126 Z2989 126),(R Z7706 u95 95),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4858 u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1416,Z5708,Z1416,Z1416⟩,⟨(R u43 Z2248 43),Z7196,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3238⟩,⟨⟨(R Z988 u81 81),Z4999,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1591,Z6294,Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R Z7448 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3517⟩⟩,⟨⟨⟨Z166,Z3818,Z166,Z166⟩,⟨Z1150,Z5306,Z1150,Z1150⟩,⟨Z1883,Z6735,Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z7616,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4768 u72 72),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1292,Z5507,Z1292,Z1292⟩,⟨(R Z2097 u72 72),Z6872,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z3052,(R Z7755 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R (R Z4890 u56 56) u72 72) u120 120),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1432,Z5763,Z1432,Z1432⟩,⟨(R u45 Z2300 45),Z7246,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3297⟩,⟨⟨Z1004,(R (R Z5038 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1638,Z6348,Z1638,Z1638⟩,⟨(R u49 Z2530 49),Z7475,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1009,(R (R Z5053 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1643,Z6380,Z1643,Z1643⟩,⟨(R u113 Z2551 113),Z7484,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,Z3830,Z181,Z181⟩,⟨Z1155,Z5317,Z1155,Z1155⟩,⟨Z1888,(R Z6755 u94 94),Z1888,Z1888⟩,⟨(R Z2759 u62 62),Z7624,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4773 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5532,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7038,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3070,(R Z7764 u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1438,(R (R Z5779 u56 56) u120 120),Z1438,Z1438⟩,⟨(R u45 Z2311 45),(R (R Z7257 u94 94) u95 95),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3309⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨(R Z1040 u92 92),Z5215,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1755,Z6448,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R (R Z7531 u94 94) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3881,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1178,Z5358,Z1178,Z1178⟩,⟨(R u70 Z1973 70),(R Z6797 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2831,(R Z7655 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z512,(R Z4798 u72 72),Z512,Z512⟩,⟨Z1321,(R (R Z5583 u56 56) u120 120),Z1321,Z1321⟩,⟨(R Z2204 u110 110),(R Z7098 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3101 u92 92),(R Z7784 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z906,Z4940,Z906,Z906⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5843 u56 56) u120 120),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7405,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u81 81),Z5253,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z1827 107),Z6492,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2653 u56 56),Z7572,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z320,(R (R Z4240 u56 56) u120 120),Z320,Z320⟩,⟨Z1207,(R (R Z5408 u56 56) u120 120),Z1207,Z1207⟩,⟨Z2026,Z6823,Z2026,Z2026⟩,⟨Z2949,(R (R Z7689 u92 92) u95 95),Z2949,Z2949⟩⟩,⟨⟨Z579,(R (R Z4831 u72 72) u90 90),Z579,Z579⟩,⟨Z1382,Z5653,Z1382,Z1382⟩,⟨(R u107 Z2236 107),(R Z7149 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3186 126),(R Z7807 u95 95),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z968,Z4969,Z968,Z968⟩,⟨Z1580,Z6122,Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z7429,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,(R (R Z5273 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1862,(R Z6598 u94 94),Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R Z7600 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4734 u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5460 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2058,(R Z6853 u94 94),Z2058,Z2058⟩,⟨(R u43 Z3018 43),(R (R Z7734 u92 92) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,Z5716,Z1421,Z1421⟩,⟨(R u107 Z2270 107),Z7211,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3261 u95 95)⟩,⟨⟨Z993,Z5013,Z993,Z993⟩,⟨Z1626,Z6304,Z1626,Z1626⟩,⟨(R u113 Z2516 113),(R Z7454 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,Z5201,Z1019,Z1019⟩,⟨(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95),(R Z6410 u92 92),(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95),(R (R (R (R Z1672 u80 80) u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2555 113),(R Z7492 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1159,Z5335,Z1159,Z1159⟩,⟨(R u45 Z1899 45),Z6781,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2777 126),Z7629,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z459,(R Z4778 u72 72),Z459,Z459⟩,⟨Z1309,Z5546,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7069,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,(R (R Z7772 u94 94) u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z795 16),(R Z4924 u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1468,(R (R Z5785 u56 56) u120 120),Z1468,Z1468⟩,⟨(R u109 Z2321 109),(R Z7261 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z5221,Z1064,Z1064⟩,⟨Z1771,(R Z6460 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2612 113),(R Z7535 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z5372,Z1186,Z1186⟩,⟨(R u70 Z1982 70),Z6806,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2835 u120 120),(R Z7659 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4804 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1325,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1325,Z1325⟩,⟨(R u43 Z2223 43),Z7114,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3117 45),(R Z7788 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z922,Z4949,Z922,Z922⟩,⟨Z1524,(R (R Z5863 u56 56) u120 120),Z1524,Z1524⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7413 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1097,Z5259,Z1097,Z1097⟩,⟨Z1840,(R Z6546 u92 92),Z1840,Z1840⟩,⟨Z2664,Z7577,Z2664,Z2664⟩⟩,⟨⟨Z325,(R (R Z4300 u56 56) u120 120),Z325,Z325⟩,⟨Z1215,Z5421,Z1215,Z1215⟩,⟨Z2041,(R Z6830 u94 94),Z2041,Z2041⟩,⟨(R Z2968 u62 62),(R (R Z7697 u94 94) u95 95),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4839 u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z5668 u56 56) u120 120),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u107 Z2240 107),Z7162,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7822,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z979,(R Z4982 u90 90),Z979,Z979⟩,⟨Z1584,(R Z6136 u94 94),Z1584,Z1584⟩,⟨(R u49 Z2496 49),(R Z7435 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3498⟩⟩,⟨⟨⟨Z158,Z3799,Z158,Z158⟩,⟨(R u70 Z1133 70),(R (R Z5288 u56 56) u120 120),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1873,Z6648,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R Z7604 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,(R Z4740 u72 72),Z360,Z360⟩,⟨Z1255,Z5478,Z1255,Z1255⟩,⟨Z2067,(R Z6859 u95 95),Z2067,Z2067⟩,⟨(R u107 Z3035 107),(R (R Z7738 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1425,(R (R Z5739 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u107 Z2274 107),Z7220,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3270⟩,⟨⟨Z997,Z5018,Z997,Z997⟩,⟨Z1630,(R Z6316 u94 94),Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z7458 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5207,Z1027,Z1027⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z6422,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2574,Z7499,Z2574,Z2574⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1163,(R Z5342 u90 90),Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z6786,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R Z7644 u92 92) u95 95),Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),(R Z4783 u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1313,(R (R Z5555 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2175,Z7076,Z2175,Z2175⟩,⟨Z3080,(R Z7776 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4929,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1488,(R (R Z5807 u56 56) u120 120),Z1488,Z1488⟩,⟨(R u109 Z2325 109),(R Z7268 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z5230,Z1072,Z1072⟩,⟨Z1779,Z6472,Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z7542 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4032 u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1195 u95 95),(R (R Z5378 u56 56) u120 120),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1996,Z6812,Z1996,Z1996⟩,⟨Z2893,Z7668,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z551 107),(R Z4812 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2227 107),(R Z7138 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7792 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z4955,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5982,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u16 Z2455 16),Z7418,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1104,Z5263,Z1104,Z1104⟩,⟨Z1849,(R Z6580 u94 94),Z1849,Z1849⟩,⟨Z2674,(R Z7590 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z342,(R (R Z4408 u56 56) u120 120),Z342,Z342⟩,⟨(R Z1224 u56 56),(R Z5435 u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2047,(R Z6843 u92 92),Z2047,Z2047⟩,⟨(R u126 Z2978 126),(R Z7701 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4849 u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5694 u56 56) u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u43 Z2244 43),(R Z7192 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3220,Z7844,Z3220,Z3220⟩⟩,⟨⟨(R Z984 u81 81),Z4992,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1588,Z6182,Z1588,Z1588⟩,⟨(R u113 Z2506 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩⟩,⟨⟨⟨Z162,Z3813,Z162,Z162⟩,⟨(R Z1143 u94 94),(R (R Z5299 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1879,Z6672,Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z7608 u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4747 u56 56) u72 72) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1278,(R (R Z5499 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2080,Z6869,Z2080,Z2080⟩,⟨(R u107 Z3044 107),(R (R Z7744 u92 92) u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z750,(R (R (R Z4879 u56 56) u72 72) u120 120),Z750,Z750⟩,⟨Z1429,(R (R Z5749 u56 56) u120 120),Z1429,Z1429⟩,⟨(R u107 Z2278 107),(R Z7238 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 Z3291 126)⟩,⟨⟨Z1001,Z5026,Z1001,Z1001⟩,⟨Z1634,Z6334,Z1634,Z1634⟩,⟨(R u49 Z2527 49),Z7468,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),Z5211,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6434,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7522 u92 92) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R Z5349 u90 90),Z1167,Z1167⟩,⟨(R Z1965 u6 6),Z6790,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2810 u56 56),(R Z7651 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4789 u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1317,(R (R Z5577 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2179,Z7081,Z2179,Z2179⟩,⟨Z3092,(R Z7780 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z894,Z4934,Z894,Z894⟩,⟨Z1510,(R (R Z5828 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z7399,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1083,(R Z5242 u90 90),Z1083,Z1083⟩,⟨(R u43 Z1789 43),Z6480,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u56 56),(R Z7568 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R Z1199 u95 95),Z5392,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2018,Z6816,Z2018,Z2018⟩,⟨(R u113 Z2934 113),Z7678,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1368,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1368,Z1368⟩,⟨(R u107 Z2232 107),(R Z7142 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3147 109),(R Z7796 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z959,(R (R Z4962 u56 56) u120 120),Z959,Z959⟩,⟨Z1576,Z6006,Z1576,Z1576⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7424 u92 92),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z5269,Z1113,Z1113⟩,⟨Z1853,(R Z6588 u94 94),Z1853,Z1853⟩,⟨(R Z2679 u120 120),(R Z7596 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z346,(R (R Z4576 u56 56) u120 120),Z346,Z346⟩,⟨Z1229,Z5443,Z1229,Z1229⟩,⟨Z2051,(R Z6849 u94 94),Z2051,Z2051⟩,⟨(R Z2996 u90 90),(R Z7708 u95 95),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4859 u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1417,Z5709,Z1417,Z1417⟩,⟨(R u43 Z2250 43),Z7199,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3239⟩,⟨⟨Z989,Z5002,Z989,Z989⟩,⟨Z1592,Z6296,Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z7449 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩⟩,⟨⟨⟨Z167,Z3820,Z167,Z167⟩,⟨Z1151,(R (R Z5307 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1884,(R Z6739 u94 94),Z1884,Z1884⟩,⟨Z2734,Z7618,Z2734,Z2734⟩⟩,⟨⟨Z406,(R Z4769 u72 72),Z406,Z406⟩,⟨Z1293,Z5521,Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u120 120),Z6873,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z3061,(R Z7757 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R Z776 u95 95),(R (R (R Z4894 u56 56) u72 72) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1433,(R (R Z5764 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u45 Z2306 45),Z7247,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3300⟩,⟨⟨Z1005,(R (R Z5043 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u16 Z1639 16),Z6350,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2531 49),Z7477,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31306 ok31306)
