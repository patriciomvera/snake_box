import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33537 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 66975475) (lf 16795503224912) (lf 3589)) (node (lf 24874667657) (lf 6766965536346142) (lf 24874667657) (lf 24874667657)) (node (lf 21723960600620) (lf 8741141899952182) (lf 21723960600620) (lf 21723960600620)) (node (lf 65385161) (lf 6204151675507732) (lf 65385161) (lf 65385161))) (node (node (lf 13766479907972) (lf 219439) (lf 13766479907972) (lf 13766479907972)) (node (lf 8468586023) (lf 8737566608087080) (lf 8468586023) (lf 8468586023)) (node (lf 33849917) (lf 16246152157192) (lf 33849917) (lf 33849917)) (node (lf 28625445) (lf 8175440747327524) (lf 28625445) (lf 28625445))) (node (node (lf 55913107) (lf 215393) (lf 55913107) (lf 55913107)) (node (lf 50684589) (lf 17065547163692) (lf 50684589) (lf 50684589)) (node (lf 31329718981) (lf 14525359225912) (lf 31329718981) (lf 31329718981)) (node (lf 62772907) (lf 6274935689863210) (lf 62772907) (lf 62772907))) (node (node (lf 13569905189) (lf 13424770706476) (lf 13569905189) (lf 13569905189)) (node (lf 33201942183) (lf 7261198164197422) (lf 33201942183) (lf 33201942183)) (node (lf 25469513) (lf 16236078462984) (lf 25469513) (lf 25469513)) (node (lf 64874163) (lf 8597655094587442) (lf 64874163) (lf 64874163)))) (node (node (node (lf 75403) (lf 6886012573489609790) (lf 75403) (lf 75403)) (node (lf 8175441434724488) (lf 8948671500015646) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 17062196783) (lf 7191381591232576) (lf 17062196783) (lf 17062196783)) (node (lf 128715) (lf 13488899520532) (lf 128715) (lf 128715))) (node (node (lf 53828229) (lf 219447) (lf 53828229) (lf 53828229)) (node (lf 5442533085787212814) (lf 15415736559656) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 102083) (lf 15348108648484) (lf 102083) (lf 102083)) (node (lf 27577895) (lf 8386959298296868) (lf 27577895) (lf 27577895))) (node (node (lf 48049799) (lf 203117) (lf 48049799) (lf 48049799)) (node (lf 32529540754) (lf 7894104281216044) (lf 32529540754) (lf 32529540754)) (node (lf 54368971) (lf 16385215880254) (lf 54368971) (lf 54368971)) (node (lf 62245581) (lf 13491852310570) (lf 62245581) (lf 62245581))) (node (node (lf 5298136284355380230) (lf 15419380908078) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16255314473) (lf 12806265531444) (lf 16255314473) (lf 16255314473)) (node (lf 108179) (lf 5992632319232014) (lf 108179) (lf 108179)) (node (lf 64342741) (lf 14318368225336) (lf 64342741) (lf 64342741)))) (node (node (node (lf 84613) (lf 207763) (lf 84613) (lf 84613)) (node (lf 12805221734026) (lf 17475986548766) (lf 12805221734026) (lf 12805221734026)) (node (lf 34276212383) (lf 8741143242129472) (lf 34276212383) (lf 34276212383)) (node (lf 33866321) (lf 11429478419492) (lf 33866321) (lf 33866321))) (node (node (lf 11978432910470) (lf 198981) (lf 11978432910470) (lf 11978432910470)) (node (lf 32123999911) (lf 7894516061208616) (lf 32123999911) (lf 32123999911)) (node (lf 8036632260609156) (lf 29974100006) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16267921993) (lf 6696735304340518) (lf 16267921993) (lf 16267921993))) (node (node (lf 15480331) (lf 215971) (lf 15480331) (lf 15480331)) (node (lf 15718443557) (lf 7895341231806508) (lf 15718443557) (lf 15718443557)) (node (lf 62233291) (lf 11288281368584) (lf 62233291) (lf 62233291)) (node (lf 66969319) (lf 15965769224234) (lf 66969319) (lf 66969319))) (node (node (lf 15828877659782) (lf 13770116599866) (lf 15828877659782) (lf 15828877659782)) (node (lf 8471737907) (lf 17068231524404) (lf 8471737907) (lf 8471737907)) (node (lf 36375) (lf 6696732083115022) (lf 36375) (lf 36375)) (node (lf 64868023) (lf 16380765699132) (lf 64868023) (lf 64868023)))) (node (node (node (lf 43848327) (lf 208165) (lf 43848327) (lf 43848327)) (node (lf 23801976485) (lf 8738939655454750) (lf 23801976485) (lf 23801976485)) (node (lf 8949980942916766) (lf 8741145121177678) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 124645) (lf 7330466055086116) (lf 124645) (lf 124645))) (node (node (lf 18702447680520) (lf 216399) (lf 18702447680520) (lf 18702447680520)) (node (lf 12869165) (lf 8952246255009832) (lf 12869165) (lf 12869165)) (node (lf 14116229701) (lf 16385210637354) (lf 14116229701) (lf 14116229701)) (node (lf 61196969) (lf 12254380581926) (lf 61196969) (lf 61196969))) (node (node (lf 25677344399) (lf 13423693290526) (lf 25677344399) (lf 25677344399)) (node (lf 5588619561984091174) (lf 14179586566190) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32132402831) (lf 8174887233413128) (lf 32132402831) (lf 32132402831)) (node (lf 62247633) (lf 13492657616944) (lf 62247633) (lf 62247633))) (node (node (lf 7661177353) (lf 14183643782220) (lf 7661177353) (lf 7661177353)) (node (lf 33738815147) (lf 17483234322484) (lf 33738815147) (lf 33738815147)) (node (lf 126615) (lf 15962004813838) (lf 126615) (lf 126615)) (node (lf 33484559033) (lf 16386939738172) (lf 33484559033) (lf 33484559033))))) (node (node (node (node (lf 5639) (lf 65918651) (lf 5639) (lf 5639)) (node (lf 23800924809) (lf 8948396622106654) (lf 23800924809) (lf 23800924809)) (node (lf 8740697631) (lf 7261199774810170) (lf 8740697631) (lf 8740697631)) (node (lf 63069) (lf 6486038971179028) (lf 63069) (lf 63069))) (node (node (lf 79499) (lf 203057) (lf 79499) (lf 79499)) (node (lf 14914708015) (lf 6556272961281064) (lf 14914708015) (lf 14914708015)) (node (lf 33849905) (lf 14522663851022) (lf 33849905) (lf 33849905)) (node (lf 62247653) (lf 12666429009956) (lf 62247653) (lf 62247653))) (node (node (lf 55913093) (lf 197987) (lf 55913093) (lf 55913093)) (node (lf 7933291059) (lf 7049404466883628) (lf 7933291059) (lf 7933291059)) (node (lf 29180138121) (lf 28371355708) (lf 29180138121) (lf 29180138121)) (node (lf 121453) (lf 7330466860392490) (lf 121453) (lf 121453))) (node (node (lf 5263726380768838660) (lf 14182429793324) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8668024526163094) (lf 7261747920015406) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 54894281) (lf 8175849306094600) (lf 54894281) (lf 54894281)) (node (lf 16271074901) (lf 16379155085362) (lf 16271074901) (lf 16271074901)))) (node (node (node (lf 68101) (lf 17557085600958) (lf 68101) (lf 68101)) (node (lf 7931189803) (lf 6767377853209630) (lf 7931189803) (lf 7931189803)) (node (lf 17062194719) (lf 8739493974675520) (lf 17062194719) (lf 17062194719)) (node (lf 25475669) (lf 13076598389780) (lf 25475669) (lf 25475669))) (node (node (lf 20717063) (lf 210235) (lf 20717063) (lf 20717063)) (node (lf 23802500775) (lf 6767928951204904) (lf 23802500775) (lf 23802500775)) (node (lf 5840188786643076100) (lf 29973575716) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62771943) (lf 8317827504185380) (lf 62771943) (lf 62771943))) (node (node (lf 48573065) (lf 201071) (lf 48573065) (lf 48573065)) (node (lf 7664330261) (lf 7190829151060012) (lf 7664330261) (lf 7664330261)) (node (lf 8247326714725514) (lf 7328125834763272) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122479) (lf 16378081343530) (lf 122479) (lf 122479))) (node (node (lf 5299825684776764422) (lf 27700010036) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25952612009) (lf 15417615608884) (lf 25952612009) (lf 25952612009)) (node (lf 6128138514200037396) (lf 6696319766251534) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31780407) (lf 16792278825016) (lf 31780407) (lf 31780407)))) (node (node (node (lf 51726981) (lf 206089) (lf 51726981) (lf 51726981)) (node (lf 16105367754378) (lf 8738252460682270) (lf 16105367754378) (lf 16105367754378)) (node (lf 25684696735) (lf 8950876160432200) (lf 25684696735) (lf 25684696735)) (node (lf 59096280) (lf 11704338502692) (lf 59096280) (lf 59096280))) (node (node (lf 14179607584390) (lf 209221) (lf 14179607584390) (lf 14179607584390)) (node (lf 25681546895) (lf 7261747114709032) (lf 25681546895) (lf 25681546895)) (node (lf 5876288089845695494) (lf 15348110221354) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12674634408839208) (lf 6486041387098150) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 95899) (lf 201607) (lf 95899) (lf 95899)) (node (lf 15719492117) (lf 7895478670761004) (lf 15719492117) (lf 15719492117)) (node (lf 16245767640260) (lf 7329775102217224) (lf 16245767640260) (lf 16245767640260)) (node (lf 66969263) (lf 6486180168229936) (lf 66969263) (lf 66969263))) (node (node (lf 6587436581) (lf 17480968371258) (lf 6587436581) (lf 6587436581)) (node (lf 16524801579) (lf 14595394670644) (lf 16524801579) (lf 16524801579)) (node (lf 114393) (lf 12113702576142) (lf 114393) (lf 114393)) (node (lf 17345866345) (lf 15969252575292) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 52240007) (lf 204071) (lf 52240007) (lf 52240007)) (node (lf 31855040165) (lf 7895339352758302) (lf 31855040165) (lf 31855040165)) (node (lf 17071677) (lf 8953901428043860) (lf 17071677) (lf 17071677)) (node (lf 118467) (lf 12116673191972) (lf 118467) (lf 118467))) (node (node (lf 40708755) (lf 212309) (lf 40708755) (lf 40708755)) (node (lf 8737020457) (lf 6556273498151980) (lf 8737020457) (lf 8737020457)) (node (lf 5911824443228325896) (lf 28366108720) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481396905) (lf 13078997006374) (lf 33481396905) (lf 33481396905))) (node (node (lf 15281266961550) (lf 13770109259806) (lf 15281266961550) (lf 15281266961550)) (node (lf 24878343847) (lf 17478134032430) (lf 24878343847) (lf 24878343847)) (node (lf 8389164252630158) (lf 12250336224264) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32005804240) (lf 16378886649904) (lf 32005804240) (lf 32005804240))) (node (node (lf 14107828777) (lf 15420862808142) (lf 14107828777) (lf 14107828777)) (node (lf 17205419664554) (lf 6768205708162102) (lf 17205419664554) (lf 17205419664554)) (node (lf 23374409) (lf 8175850111400974) (lf 23374409) (lf 23374409)) (node (lf 17144231350456) (lf 32782739516) (lf 17144231350456) (lf 17144231350456))))) (node (node (node (node (lf 4650039322884967428) (lf 128236) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31317117577) (lf 6556134180149278) (lf 31317117577) (lf 31317117577)) (node (lf 17062723127) (lf 8950049647657018) (lf 17062723127) (lf 17062723127)) (node (lf 63003) (lf 6697282644239380) (lf 63003) (lf 63003))) (node (node (lf 44899979) (lf 202035) (lf 44899979) (lf 44899979)) (node (lf 14910510631) (lf 7259960408300584) (lf 14910510631) (lf 14910510631)) (node (lf 25953923248) (lf 15349981936654) (lf 25953923248) (lf 25953923248)) (node (lf 64346853) (lf 15964957603876) (lf 64346853) (lf 64346853))) (node (node (lf 77459) (lf 199017) (lf 77459) (lf 77459)) (node (lf 5516420955310679586) (lf 7893829403307052) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 7614145052117128) (lf 31730751548) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 25028547090476) (lf 12117478498346) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 30780246661) (lf 15419380383788) (lf 30780246661) (lf 30780246661)) (node (lf 8739122741) (lf 7895341500241966) (lf 8739122741) (lf 8739122741)) (node (lf 59089613) (lf 8177086256685064) (lf 59089613) (lf 59089613)) (node (lf 15729994293) (lf 7331430006815794) (lf 15729994293) (lf 15729994293)))) (node (node (node (lf 9710085) (lf 17347441249) (lf 9710085) (lf 9710085)) (node (lf 5372023466279846922) (lf 12803044304926) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954186927) (lf 7895343916161088) (lf 25954186927) (lf 25954186927)) (node (lf 48719) (lf 6203878945082404) (lf 48719) (lf 48719))) (node (node (lf 10615537167) (lf 203069) (lf 10615537167) (lf 10615537167)) (node (lf 25682075303) (lf 6768203829113896) (lf 25682075303) (lf 25682075303)) (node (lf 30789702341) (lf 15972892200996) (lf 30789702341) (lf 30789702341)) (node (lf 64872167) (lf 8600951750447140) (lf 64872167) (lf 64872167))) (node (node (lf 24735459464) (lf 218023) (lf 24735459464) (lf 24735459464)) (node (lf 15719492147) (lf 8738941534502956) (lf 15719492147) (lf 15719492147)) (node (lf 5984586550283113540) (lf 5851894024521736) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12886153764588622) (lf 8316591358901290) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 24606232199) (lf 33337176116) (lf 24606232199) (lf 24606232199)) (node (lf 33468804777) (lf 14181197182004) (lf 33468804777) (lf 33468804777)) (node (lf 16796599297220) (lf 6274244736994318) (lf 16796599297220) (lf 16796599297220)) (node (lf 65400563) (lf 13081430228024) (lf 65400563) (lf 65400563)))) (node (node (node (lf 10228231) (lf 206101) (lf 10228231) (lf 10228231)) (node (lf 14642600491) (lf 7894102402167838) (lf 14642600491) (lf 14642600491)) (node (lf 34275684015) (lf 8952250549977160) (lf 34275684015) (lf 34275684015)) (node (lf 54885) (lf 8315216164049956) (lf 54885) (lf 54885))) (node (node (lf 21241353) (lf 214345) (lf 21241353) (lf 21241353)) (node (lf 8386960926004390) (lf 7262021992618024) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 60661447) (lf 29975148586) (lf 60661447) (lf 60661447)) (node (lf 12674634408300584) (lf 8385997494050854) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 49100435) (lf 213375) (lf 49100435) (lf 49100435)) (node (lf 93751) (lf 8740315924047916) (lf 93751) (lf 93751)) (node (lf 6020685853485732934) (lf 11700580406280) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32138698415) (lf 8597242509288496) (lf 32138698415) (lf 32138698415))) (node (node (lf 7663276583) (lf 14594751899712) (lf 7663276583) (lf 7663276583)) (node (lf 5660817894048293930) (lf 15420568410164) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 108231) (lf 6486175604827150) (lf 108231) (lf 108231)) (node (lf 6777925770117435480) (lf 15970863194172) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 70153) (lf 197931) (lf 70153) (lf 70153)) (node (lf 62218925) (lf 8741138678726686) (lf 62218925) (lf 62218925)) (node (lf 17331158585) (lf 15346759126024) (lf 17331158585) (lf 17331158585)) (node (lf 16661580728514) (lf 6908391025828900) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 7400970914441363) (lf 213335) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10700453750265896) (lf 8737704583912492) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 31325523653) (lf 15352406777904) (lf 31325523653) (lf 31325523653)) (node (lf 28628523) (lf 16240104994854) (lf 28628523) (lf 28628523))) (node (node (lf 25461279) (lf 15419376713758) (lf 25461279) (lf 25461279)) (node (lf 25684176535) (lf 7893829671742510) (lf 25684176535) (lf 25684176535)) (node (lf 13040393805) (lf 12662653087752) (lf 13040393805) (lf 13040393805)) (node (lf 32004743344) (lf 13080356486192) (lf 32004743344) (lf 32004743344))) (node (node (lf 5335924988247820296) (lf 17072546181216) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 8740173365) (lf 7894517940256822) (lf 8740173365) (lf 8740173365)) (node (lf 31765065) (lf 6203739358644244) (lf 31765065) (lf 31765065)) (node (lf 17143959761080) (lf 15968453578814) (lf 17143959761080) (lf 17143959761080))))) (node (node (node (node (lf 99973) (lf 17347436095) (lf 99973) (lf 99973)) (node (lf 31321313929) (lf 7259821627168798) (lf 31321313929) (lf 31321313929)) (node (lf 8471211567) (lf 7895892866672698) (lf 8471211567) (lf 8471211567)) (node (lf 114331) (lf 12664263700500) (lf 114331) (lf 114331))) (node (node (lf 105099) (lf 210231) (lf 105099) (lf 105099)) (node (lf 8468057615) (lf 12804386482216) (lf 8468057615) (lf 8468057615)) (node (lf 50688176) (lf 15346766466084) (lf 50688176) (lf 50688176)) (node (lf 64342693) (lf 22045292580) (lf 64342693) (lf 64342693))) (node (node (lf 41758355) (lf 207209) (lf 41758355) (lf 41758355)) (node (lf 32664022707) (lf 7049679344792620) (lf 32664022707) (lf 32664022707)) (node (lf 8177645701662856) (lf 33603132) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248653) (lf 12667216490538) (lf 62248653) (lf 62248653))) (node (node (lf 30645766788) (lf 13426113413166) (lf 30645766788) (lf 30645766788)) (node (lf 16257413687) (lf 7895891256059950) (lf 16257413687) (lf 16257413687)) (node (lf 58963) (lf 14311938367496) (lf 58963) (lf 58963)) (node (lf 65399539) (lf 8177091893829682) (lf 65399539) (lf 65399539)))) (node (node (node (lf 39129733) (lf 199555) (lf 39129733) (lf 39129733)) (node (lf 31587130027) (lf 14177439082526) (lf 31587130027) (lf 31587130027)) (node (lf 25954184863) (lf 8739906291539008) (lf 25954184863) (lf 25954184863)) (node (lf 114383) (lf 7329778860313636) (lf 114383) (lf 114383))) (node (node (lf 23529856647) (lf 213313) (lf 23529856647) (lf 23529856647)) (node (lf 32128197295) (lf 8949634914874408) (lf 32128197295) (lf 32128197295)) (node (lf 28642216581) (lf 14522670142502) (lf 28642216581) (lf 28642216581)) (node (lf 60657319) (lf 16789597644836) (lf 60657319) (lf 60657319))) (node (node (lf 29039340680) (lf 203659) (lf 29039340680) (lf 29039340680)) (node (lf 8202250789) (lf 7472853885685804) (lf 8202250789) (lf 8202250789)) (node (lf 28105348805) (lf 6696318960945160) (lf 28105348805) (lf 28105348805)) (node (lf 12886153763527726) (lf 8177090820087850) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 31050256007) (lf 14182432414774) (lf 31050256007) (lf 31050256007)) (node (lf 65372857) (lf 13769684058164) (lf 65372857) (lf 65372857)) (node (lf 61017) (lf 8385307078052878) (lf 61017) (lf 61017)) (node (lf 66973427) (lf 13494536666172) (lf 66973427) (lf 66973427)))) (node (node (node (lf 10235399) (lf 199973) (lf 10235399) (lf 10235399)) (node (lf 8200149541) (lf 7190827272011806) (lf 8200149541) (lf 8200149541)) (node (lf 8950050334534830) (lf 8951426453121100) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 58987) (lf 6274934884556836) (lf 58987) (lf 58987))) (node (node (lf 25097) (lf 216397) (lf 25097) (lf 25097)) (node (lf 8386960790473870) (lf 8739903070313512) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 102985) (lf 14527771484202) (lf 102985) (lf 102985)) (node (lf 33481412297) (lf 6697285060158502) (lf 33481412297) (lf 33481412297))) (node (node (lf 81439) (lf 221567) (lf 81439) (lf 81439)) (node (lf 8470160935) (lf 8953896059334700) (lf 8470160935) (lf 8470160935)) (node (lf 6020685853350202382) (lf 8174474916549640) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62773937) (lf 8175442357940272) (lf 62773937) (lf 62773937))) (node (node (lf 14103629321) (lf 14045667956808) (lf 14103629321) (lf 14103629321)) (node (lf 25684698795) (lf 17070110579764) (lf 25684698795) (lf 25684698795)) (node (lf 126687) (lf 8597650262749198) (lf 126687) (lf 126687)) (node (lf 6777925770114281528) (lf 16248963387452) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 52761223) (lf 208171) (lf 52761223) (lf 52761223)) (node (lf 6589011495) (lf 6556135522326568) (lf 6589011495) (lf 6589011495)) (node (lf 17070649) (lf 28355622920) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 8597240898675748) (lf 27576901) (lf 27576901))) (node (node (lf 9716666117399556) (lf 212315) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 46489257) (lf 13217241786412) (lf 46489257) (lf 46489257)) (node (lf 31325523593) (lf 29976756272) (lf 31325523593) (lf 31325523593)) (node (lf 62248651) (lf 8175853332626470) (lf 62248651) (lf 62248651))) (node (node (lf 22051) (lf 13426111840296) (lf 22051) (lf 22051)) (node (lf 25683650215) (lf 7471892081439790) (lf 25683650215) (lf 25683650215)) (node (lf 25469519) (lf 13074970474504) (lf 25469519) (lf 25469519)) (node (lf 6669628066400871474) (lf 16241452439600) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 31317118629) (lf 6133646834028574) (lf 31317118629) (lf 31317118629)) (node (lf 11122667829094444) (lf 8739492632498230) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 111317) (lf 6696320571557908) (lf 111317) (lf 111317)) (node (lf 130811) (lf 15969258885188) (lf 130811) (lf 130811)))))) (node (node (node (node (node (lf 5637) (lf 66975467) (lf 5637) (lf 5637)) (node (lf 31321313959) (lf 7259546749259806) (lf 31321313959) (lf 31321313959)) (node (lf 97855) (lf 8952248134058038) (lf 97855) (lf 97855)) (node (lf 111305) (lf 11702191019028) (lf 111305) (lf 111305))) (node (node (lf 71179) (lf 220463) (lf 71179) (lf 71179)) (node (lf 6589009423) (lf 8948672842192936) (lf 6589009423) (lf 6589009423)) (node (lf 17068593) (lf 29966270472) (lf 17068593) (lf 17068593)) (node (lf 30722629) (lf 8316178236731428) (lf 30722629) (lf 30722629))) (node (node (lf 76421) (lf 217441) (lf 76421) (lf 76421)) (node (lf 50684585) (lf 17477865596972) (lf 50684585) (lf 50684585)) (node (lf 29178038921) (lf 15349992946744) (lf 29178038921) (lf 29178038921)) (node (lf 65918635) (lf 6486041923969066) (lf 65918635) (lf 65918635))) (node (node (lf 5262036981152760836) (lf 13426112888876) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 6697699689188502) (lf 7894516866514990) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 28105874121) (lf 16373517940744) (lf 28105874121) (lf 28105874121)) (node (lf 65922739) (lf 12668308058162) (lf 65922739) (lf 65922739)))) (node (node (node (lf 99979) (lf 6885977045520137278) (lf 99979) (lf 99979)) (node (lf 8175442375036040) (lf 11978409008158) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17062196767) (lf 7261750335934528) (lf 17062196767) (lf 17062196767)) (node (lf 104091) (lf 14313536387092) (lf 104091) (lf 104091))) (node (node (lf 105133) (lf 220471) (lf 105133) (lf 105133)) (node (lf 5444222897855681550) (lf 17065010292776) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 104131) (lf 14524548673572) (lf 104131) (lf 104131)) (node (lf 29150759) (lf 13078745873444) (lf 29150759) (lf 29150759))) (node (node (lf 39660169) (lf 207213) (lf 39660169) (lf 39660169)) (node (lf 16655125669522) (lf 8738529217639468) (lf 16655125669522) (lf 16655125669522)) (node (lf 61710027) (lf 5780013451320328) (lf 61710027) (lf 61710027)) (node (lf 121549) (lf 14316489177130) (lf 121549) (lf 121549))) (node (node (lf 5299825684777029154) (lf 26221245492) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 16257413673) (lf 13218583964724) (lf 16257413673) (lf 16257413673)) (node (lf 109141) (lf 6203738553337870) (lf 109141) (lf 109141)) (node (lf 17075377129684) (lf 15967641958456) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 100997) (lf 209815) (lf 100997) (lf 100997)) (node (lf 16105367754923) (lf 6556821374921758) (lf 16105367754923) (lf 16105367754923)) (node (lf 25684700847) (lf 8952249476235328) (lf 25684700847) (lf 25684700847)) (node (lf 6345578553394901072) (lf 6204153822991396) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 14177456166022) (lf 200005) (lf 14177456166022) (lf 14177456166022)) (node (lf 25681548943) (lf 8738940997632040) (lf 25681548943) (lf 25681548943)) (node (lf 8036632797480068) (lf 15972892725286) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 16267921961) (lf 7330054006658086) (lf 16267921961) (lf 16267921961))) (node (node (lf 81563) (lf 217465) (lf 81563) (lf 81563)) (node (lf 15718443541) (lf 8739766168229932) (lf 15718443541) (lf 15718443541)) (node (lf 54893253) (lf 6203875186985992) (lf 54893253) (lf 54893253)) (node (lf 62770895) (lf 8390121199556650) (lf 62770895) (lf 62770895))) (node (node (lf 15829951401606) (lf 14182433463354) (lf 15829951401606) (lf 15829951401606)) (node (lf 8471737899) (lf 17480549957684) (lf 8471737899) (lf 8471737899)) (node (lf 60951) (lf 8174475721856014) (lf 60951) (lf 60951)) (node (lf 8953906156129462) (lf 16793084132412) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 52236935) (lf 197927) (lf 52236935) (lf 52236935)) (node (lf 46488235) (lf 8950045889560606) (lf 46488235) (lf 46488235)) (node (lf 98881) (lf 8952251355283534) (lf 98881) (lf 98881)) (node (lf 117443) (lf 8174890991509540) (lf 117443) (lf 117443))) (node (node (lf 75283) (lf 218447) (lf 75283) (lf 75283)) (node (lf 8737021481) (lf 8953895522463784) (lf 8737021481) (lf 8737021481)) (node (lf 14112033289) (lf 16795916888106) (lf 14112033289) (lf 14112033289)) (node (lf 65393353) (lf 12666679619622) (lf 65393353) (lf 65393353))) (node (node (lf 15277104901262) (lf 26213902366) (lf 15277104901262) (lf 15277104901262)) (node (lf 5588619561984091158) (lf 14591904999470) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8389164252632262) (lf 8597099701624840) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247601) (lf 14317294483504) (lf 62247601) (lf 62247601))) (node (node (lf 14107824677) (lf 14595960645708) (lf 14107824677) (lf 14107824677)) (node (lf 25145726619) (lf 17072526508084) (lf 25145726619) (lf 25145726619)) (node (lf 8670640303869078) (lf 16236883769358) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484550841) (lf 16799258171452) (lf 33484550841) (lf 33484550841))))) (node (node (node (node (lf 9735) (lf 65923821) (lf 9735) (lf 9735)) (node (lf 31319216805) (lf 6133921711937566) (lf 31319216805) (lf 31319216805)) (node (lf 17062723131) (lf 7472306008916026) (lf 17062723131) (lf 17062723131)) (node (lf 47643) (lf 12114507882516) (lf 47643) (lf 47643))) (node (node (lf 87691) (lf 208177) (lf 87691) (lf 87691)) (node (lf 14911036943) (lf 6767379195386920) (lf 14911036943) (lf 14911036943)) (node (lf 5769115597764849712) (lf 15347297571854) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 64344805) (lf 13078728570916) (lf 64344805) (lf 64344805))) (node (node (lf 14429715) (lf 200035) (lf 14429715) (lf 14429715)) (node (lf 15450532403) (lf 7190141956287532) (lf 15450532403) (lf 15450532403)) (node (lf 31327621769) (lf 29985120316) (lf 31327621769) (lf 31327621769)) (node (lf 25028547102796) (lf 8174891796815914) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 5263726381305709572) (lf 14594746656812) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8668436978551958) (lf 7472854154121262) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 59089615) (lf 7331836686534664) (lf 59089615) (lf 59089615)) (node (lf 15733664309) (lf 16791473518642) (lf 15733664309) (lf 15733664309)))) (node (node (node (lf 5509637) (lf 17557083503806) (lf 5509637) (lf 5509637)) (node (lf 7931188747) (lf 7893277768440862) (lf 7931188747) (lf 7931188747)) (node (lf 17062190623) (lf 8950600208781376) (lf 17062190623) (lf 17062190623)) (node (lf 25475661) (lf 8598475701782548) (lf 25475661) (lf 25475661))) (node (node (lf 12336655) (lf 212283) (lf 12336655) (lf 12336655)) (node (lf 25682075307) (lf 7893828866436136) (lf 25682075307) (lf 25682075307)) (node (lf 5840189336398889988) (lf 15349987703844) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64869095) (lf 8599302482993188) (lf 64869095) (lf 64869095))) (node (node (lf 56961673) (lf 203119) (lf 56961673) (lf 56961673)) (node (lf 15718443571) (lf 7261197895761964) (lf 15718443571) (lf 15718443571)) (node (lf 105037) (lf 8594763239398408) (lf 105037) (lf 105037)) (node (lf 17074804303) (lf 16790399776810) (lf 17074804303) (lf 17074804303))) (node (node (lf 24607806119) (lf 28505319476) (lf 24607806119) (lf 24607806119)) (node (lf 50688695) (lf 17066889342004) (lf 50688695) (lf 50688695)) (node (lf 6128983214411523092) (lf 8314800894396430) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353331) (lf 24729647160) (lf 33353331) (lf 33353331)))) (node (node (node (lf 69127) (lf 208137) (lf 69127) (lf 69127)) (node (lf 88621) (lf 8949358694788126) (lf 88621) (lf 88621)) (node (lf 34275686063) (lf 7895482428857416) (lf 34275686063) (lf 34275686063)) (node (lf 59096272) (lf 6696735035905060) (lf 59096272) (lf 59096272))) (node (node (lf 7259959083209862) (lf 201031) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196263) (lf 7895065817026600) (lf 32128196263) (lf 32128196263)) (node (lf 54366919) (lf 14523744937002) (lf 54366919) (lf 54366919)) (node (lf 12673603213496360) (lf 12116923801638) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 41760403) (lf 213919) (lf 41760403) (lf 41760403)) (node (lf 15717386773) (lf 8739903607184428) (lf 15717386773) (lf 15717386773)) (node (lf 106063) (lf 8174200038640648) (lf 106063) (lf 106063)) (node (lf 62758575) (lf 12255704933424) (lf 62758575) (lf 62758575))) (node (node (lf 7661178405) (lf 13770118172736) (lf 7661178405) (lf 7661178405)) (node (lf 8471209515) (lf 15420031537204) (lf 8471209515) (lf 8471209515)) (node (lf 111303) (lf 7330463102296078) (lf 111303) (lf 111303)) (node (lf 17345866297) (lf 16244131530812) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 43855495) (lf 207143) (lf 43855495) (lf 43855495)) (node (lf 62216875) (lf 7895476791712798) (lf 62216875) (lf 62216875)) (node (lf 17331158589) (lf 8953903038656608) (lf 17331158589) (lf 17331158589)) (node (lf 124651) (lf 6486178557617188) (lf 124651) (lf 124651))) (node (node (lf 47000211) (lf 217429) (lf 47000211) (lf 47000211)) (node (lf 12868137) (lf 6767379732257836) (lf 12868137) (lf 12868137)) (node (lf 5912387943877872648) (lf 29976721456) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 8741766846058664) (lf 13491315439654) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7824008685366414) (lf 14044987168798) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 24878343831) (lf 6556823522405422) (lf 24878343831) (lf 24878343831)) (node (lf 8389164117101710) (lf 7330599735944200) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32005804208) (lf 16791205083184) (lf 32005804208) (lf 32005804208))) (node (node (lf 14105727497) (lf 17070130262094) (lf 14105727497) (lf 14105727497)) (node (lf 17205419664538) (lf 7894105623393334) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765077) (lf 7331837491841038) (lf 31765077) (lf 31765077)) (node (lf 17144231342264) (lf 8177093504442430) (lf 17144231342264) (lf 17144231342264))))) (node (node (node (node (lf 69253) (lf 65661164) (lf 69253) (lf 69253)) (node (lf 24876765833) (lf 6767240414255134) (lf 24876765833) (lf 24876765833)) (node (lf 8740691487) (lf 7895068232945722) (lf 8740691487) (lf 8740691487)) (node (lf 6237280849675981850) (lf 7330601346556948) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 53288587) (lf 205107) (lf 53288587) (lf 53288587)) (node (lf 8468059663) (lf 7893279110618152) (lf 8468059663) (lf 8468059663)) (node (lf 50691256) (lf 16247764342798) (lf 50691256) (lf 50691256)) (node (lf 62245573) (lf 16239836559396) (lf 62245573) (lf 62245573))) (node (node (lf 81559) (lf 201065) (lf 81559) (lf 81559)) (node (lf 5516420680164066322) (lf 8738254339730476) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8177095005538440) (lf 31733897276) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12814616116631596) (lf 12254899627050) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23129574020) (lf 17068647837740) (lf 23129574020) (lf 23129574020)) (node (lf 7664855593) (lf 7473266470984750) (lf 7664855593) (lf 7664855593)) (node (lf 59089609) (lf 8317823746088968) (lf 59089609) (lf 59089609)) (node (lf 13096848487663668) (lf 8316592432643122) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 18098693) (lf 17347441217) (lf 18098693) (lf 18098693)) (node (lf 5372024290913567754) (lf 13215362738206) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954186911) (lf 8739768852584512) (lf 25954186911) (lf 25954186911)) (node (lf 65119) (lf 6485353923890212) (lf 65119) (lf 65119))) (node (node (lf 23529856651) (lf 201023) (lf 23529856651) (lf 23529856651)) (node (lf 23802498703) (lf 7260785042027560) (lf 23802498703) (lf 23802498703)) (node (lf 30791799493) (lf 16246159497252) (lf 30791799493) (lf 30791799493)) (node (lf 62770887) (lf 15964963917860) (lf 62770887) (lf 62770887))) (node (node (lf 29030426760) (lf 212339) (lf 29030426760) (lf 29030426760)) (node (lf 7126927893) (lf 8950047768608812) (lf 7126927893) (lf 7126927893)) (node (lf 11687544482993220) (lf 5992631513925640) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12886153764588590) (lf 13079551179818) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 31052354215) (lf 34142485556) (lf 31052354215) (lf 31052354215)) (node (lf 65368759) (lf 15418152481844) (lf 65368759) (lf 65368759)) (node (lf 14872050501780) (lf 11426507803662) (lf 14872050501780) (lf 14872050501780)) (node (lf 66974455) (lf 14318380818488) (lf 66974455) (lf 66974455)))) (node (node (node (lf 18616839) (lf 210207) (lf 18616839) (lf 18616839)) (node (lf 8199099941) (lf 8738527338591262) (lf 8199099941) (lf 8199099941)) (node (lf 34275683999) (lf 7473270497516620) (lf 34275683999) (lf 34275683999)) (node (lf 58981) (lf 8385584908751908) (lf 58981) (lf 58981))) (node (node (lf 25103) (lf 216393) (lf 25103) (lf 25103)) (node (lf 8385998717799566) (lf 7895340694935592) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 54365831) (lf 14525355555882) (lf 54365831) (lf 54365831)) (node (lf 65393383) (lf 8597103728156710) (lf 65393383) (lf 65393383))) (node (node (lf 49100427) (lf 215423) (lf 49100427) (lf 49100427)) (node (lf 8470687283) (lf 8951422158153772) (lf 8470687283) (lf 8470687283)) (node (lf 6020121941324106766) (lf 6696731277808648) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8953285932850350) (lf 12668021796912) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 6587436553) (lf 15419385626688) (lf 6587436553) (lf 6587436553)) (node (lf 5660817894048293914) (lf 17482160576564) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126675) (lf 8386131711779854) (lf 126675) (lf 126675)) (node (lf 6777925770117435448) (lf 16245742149692) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 19157513) (lf 199979) (lf 19157513) (lf 19157513)) (node (lf 62216869) (lf 8952244912832542) (lf 62216869) (lf 62216869)) (node (lf 17071665) (lf 14522662278152) (lf 17071665) (lf 17071665)) (node (lf 117349) (lf 7330603494040612) (lf 117349) (lf 117349))) (node (node (lf 76309) (lf 214359) (lf 76309) (lf 76309)) (node (lf 25950510765) (lf 8948810818018348) (lf 25950510765) (lf 25950510765)) (node (lf 27030030985) (lf 15972895346736) (lf 27030030985) (lf 27030030985)) (node (lf 29152811) (lf 16377544472614) (lf 29152811) (lf 29152811))) (node (node (lf 49729) (lf 17068644167710) (lf 49729) (lf 49729)) (node (lf 33201943223) (lf 8738254608165934) (lf 33201943223) (lf 33201943223)) (node (lf 21274189) (lf 7331012052807688) (lf 21274189) (lf 21274189)) (node (lf 31736307888) (lf 7331842055243824) (lf 31736307888) (lf 31736307888))) (node (node (lf 23800925861) (lf 17484863044704) (lf 23800925861) (lf 23800925861)) (node (lf 8740173357) (lf 8738942876680246) (lf 8740173357) (lf 8740173357)) (node (lf 59093717) (lf 6274108103346196) (lf 59093717) (lf 59093717)) (node (lf 128635) (lf 16380770442302) (lf 128635) (lf 128635))))) (node (node (node (node (lf 71303) (lf 6886012574028586078) (lf 71303) (lf 71303)) (node (lf 6486041818646664) (lf 7470927861274654) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8471211551) (lf 8741142436823098) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 8597651068055572) (lf 108235) (lf 108235))) (node (node (lf 53828235) (lf 213303) (lf 53828235) (lf 53828235)) (node (lf 14914706983) (lf 13216704915496) (lf 14914706983) (lf 14914706983)) (node (lf 99907) (lf 14522669618212) (lf 99907) (lf 99907)) (node (lf 60132005) (lf 7331428127767588) (lf 60132005) (lf 60132005))) (node (node (lf 48049811) (lf 209257) (lf 48049811) (lf 48049811)) (node (lf 25012299410) (lf 7190416834196524) (lf 25012299410) (lf 25012299410)) (node (lf 104011) (lf 58523708) (lf 104011) (lf 104011)) (node (lf 62248621) (lf 6697697913892906) (lf 62248621) (lf 62248621))) (node (node (lf 30646815364) (lf 14182430317614) (lf 30646815364) (lf 30646815364)) (node (lf 16255315497) (lf 8741140826210350) (lf 16255315497) (lf 16255315497)) (node (lf 109267) (lf 8319473013542920) (lf 109267) (lf 109267)) (node (lf 64349909) (lf 16791476693042) (lf 64349909) (lf 64349909)))) (node (node (node (lf 43324037) (lf 201607) (lf 43324037) (lf 43324037)) (node (lf 25144153739) (lf 14589757515806) (lf 25144153739) (lf 25144153739)) (node (lf 34276212407) (lf 7895893671979072) (lf 34276212407) (lf 34276212407)) (node (lf 130783) (lf 8174203796737060) (lf 130783) (lf 130783))) (node (node (lf 27824823943) (lf 215361) (lf 27824823943) (lf 27824823943)) (node (lf 32124526223) (lf 7050091124785192) (lf 32124526223) (lf 32124526223)) (node (lf 8036632798268098) (lf 14523475451942) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8671741968485542) (lf 6204154091426854) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 29039339656) (lf 211321) (lf 29039339656) (lf 29039339656)) (node (lf 8202250773) (lf 7895066353897516) (lf 8202250773) (lf 8202250773)) (node (lf 54893259) (lf 7329637663262728) (lf 54893259) (lf 54893259)) (node (lf 66969323) (lf 8317828309491754) (lf 66969323) (lf 66969323))) (node (node (lf 31052353159) (lf 15419383005238) (lf 31052353159) (lf 31052353159)) (node (lf 65368745) (lf 14182002491444) (lf 65368745) (lf 65368745)) (node (lf 45591) (lf 6204150870201358) (lf 45591) (lf 45591)) (node (lf 64874167) (lf 14319173532732) (lf 64874167) (lf 64874167)))) (node (node (node (lf 18632199) (lf 202021) (lf 18632199) (lf 18632199)) (node (lf 14642600485) (lf 7261196016713758) (lf 14642600485) (lf 14642600485)) (node (lf 8950050334534814) (lf 8741144852742220) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 6381115388755739682) (lf 6486041118662692) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 41481) (lf 210255) (lf 41481) (lf 41481)) (node (lf 90673) (lf 8951009304419368) (lf 90673) (lf 90673)) (node (lf 14112034373) (lf 15971283161130) (lf 14112034373) (lf 14112034373)) (node (lf 31333388969) (lf 7330603762476070) (lf 31333388969) (lf 31333388969))) (node (node (lf 16530959) (lf 30115938339) (lf 16530959) (lf 16530959)) (node (lf 7395364375) (lf 12530312833070) (lf 7395364375) (lf 7395364375)) (node (lf 32132931215) (lf 8315212405953544) (lf 32132931215) (lf 32132931215)) (node (lf 62771921) (lf 8316179847344176) (lf 62771921) (lf 62771921))) (node (node (lf 7663276581) (lf 14183106911304) (lf 7663276581) (lf 7663276581)) (node (lf 25684698779) (lf 17482429013044) (lf 25684698779) (lf 25684698779)) (node (lf 114327) (lf 13075775780878) (lf 114327) (lf 114327)) (node (lf 6777925769845846072) (lf 16386402865212) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 27022135943) (lf 210223) (lf 27022135943) (lf 27022135943)) (node (lf 8468586027) (lf 6767241756432424) (lf 8468586027) (lf 8468586027)) (node (lf 17331157561) (lf 29966235656) (lf 17331157561) (lf 17331157561)) (node (lf 27576869) (lf 12254112146468) (lf 27576869) (lf 27576869))) (node (node (lf 18977863510532) (lf 207763) (lf 18977863510532) (lf 18977863510532)) (node (lf 50684591) (lf 13766999697452) (lf 50684591) (lf 50684591)) (node (lf 29180138181) (lf 14524552343602) (lf 29180138181) (lf 29180138181)) (node (lf 62248619) (lf 8598065800838182) (lf 62248619) (lf 62248619))) (node (node (lf 26147) (lf 14182428744744) (lf 26147) (lf 26147)) (node (lf 25683650199) (lf 7894104549651502) (lf 25683650199) (lf 25683650199)) (node (lf 13040392777) (lf 13487288907784) (lf 13040392777) (lf 13040392777)) (node (lf 64875251) (lf 12668290232370) (lf 64875251) (lf 64875251))) (node (node (lf 24876765863) (lf 11566092144670) (lf 24876765863) (lf 24876765863)) (node (lf 11122667829094444) (lf 7895342573983798) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 59093705) (lf 7329639273875476) (lf 59093705) (lf 59093705)) (node (lf 128755) (lf 8319482677219408) (lf 128755) (lf 128755)))))) (node (node (node (node (node (lf 9733) (lf 66975419) (lf 9733) (lf 9733)) (node (lf 31317118601) (lf 7892865451577374) (lf 31317118601) (lf 31317118601)) (node (lf 8740697655) (lf 7050093540704314) (lf 8740697655) (lf 8740697655)) (node (lf 127705) (lf 11702208844820) (lf 127705) (lf 127705))) (node (node (lf 11279883) (lf 198961) (lf 11279883) (lf 11279883)) (node (lf 14911036967) (lf 11979751185448) (lf 14911036967) (lf 14911036967)) (node (lf 17331155505) (lf 14521858541582) (lf 17331155505) (lf 17331155505)) (node (lf 30722597) (lf 8386546981433380) (lf 30722597) (lf 30722597))) (node (node (lf 109205) (lf 218465) (lf 109205) (lf 109205)) (node (lf 13217941772456) (lf 6556823253969964) (lf 13217941772456) (lf 13217941772456)) (node (lf 31325522569) (lf 15972897443896) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 12117460672554) (lf 61707947) (lf 61707947))) (node (node (lf 5263726381306497570) (lf 13770112929836) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8668436978558118) (lf 8738941802938414) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 30253883085) (lf 18287196168) (lf 30253883085) (lf 30253883085)) (node (lf 8813030826419378) (lf 13080607619122) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 99987) (lf 34290392767) (lf 99987) (lf 99987)) (node (lf 8175442375035016) (lf 6415534129699870) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8470158879) (lf 7472856570040384) (lf 8470158879) (lf 8470158879)) (node (lf 128667) (lf 16787446986772) (lf 128667) (lf 128667))) (node (node (lf 27425576068) (lf 201017) (lf 27425576068) (lf 27425576068)) (node (lf 5444222897855679502) (lf 17477328726056) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 100933) (lf 15349182394404) (lf 100933) (lf 100933)) (node (lf 31247911) (lf 8598477849266212) (lf 31247911) (lf 31247911))) (node (node (lf 48574101) (lf 209261) (lf 48574101) (lf 48574101)) (node (lf 8202250803) (lf 8949635451745324) (lf 8202250803) (lf 8202250803)) (node (lf 54367883) (lf 5991119685426184) (lf 54367883) (lf 54367883)) (node (lf 121517) (lf 15965762910250) (lf 121517) (lf 121517))) (node (node (lf 5299825134215644166) (lf 26222821428) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 10981929802819624) (lf 13768341875764) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 15725791765) (lf 6274107298039822) (lf 15725791765) (lf 15725791765)) (node (lf 126583) (lf 16242520913976) (lf 126583) (lf 126583)))) (node (node (node (lf 43330181) (lf 220075) (lf 43330181) (lf 43330181)) (node (lf 16103756617354) (lf 6767927609027614) (lf 16103756617354) (lf 16103756617354)) (node (lf 25684700831) (lf 8953898743689280) (lf 25684700831) (lf 25684700831)) (node (lf 30257295568) (lf 6274522567693348) (lf 30257295568) (lf 30257295568))) (node (node (lf 14179603649670) (lf 202053) (lf 14179603649670) (lf 14179603649670)) (node (lf 32128196267) (lf 8950047231737896) (lf 32128196267) (lf 32128196267)) (node (lf 101959) (lf 29974134822) (lf 101959) (lf 101959)) (node (lf 16267907625) (lf 8174478943081510) (lf 16267907625) (lf 16267907625))) (node (node (lf 79507) (lf 219513) (lf 79507) (lf 79507)) (node (lf 8201194005) (lf 8950872402335788) (lf 8201194005) (lf 8201194005)) (node (lf 62235341) (lf 11425702497288) (lf 62235341) (lf 62235341)) (node (lf 62770863) (lf 16240647133226) (lf 62770863) (lf 62770863))) (node (node (lf 15829952974470) (lf 15419384053818) (lf 15829952974470) (lf 15829952974470)) (node (lf 8471737883) (lf 14045636759604) (lf 8471737883) (lf 8471737883)) (node (lf 6165082517612825622) (lf 8315213211259918) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 127609) (lf 25534954556) (lf 127609) (lf 127609)))) (node (node (node (lf 39657095) (lf 200999) (lf 39657095) (lf 39657095)) (node (lf 31856089771) (lf 7895064474849310) (lf 31856089771) (lf 31856089771)) (node (lf 8740698681) (lf 8741145926484052) (lf 8740698681) (lf 8740698681)) (node (lf 120551) (lf 8315628480913444) (lf 120551) (lf 120551))) (node (node (lf 13380115) (lf 221519) (lf 13380115) (lf 13380115)) (node (lf 12869161) (lf 11980288056364) (lf 12869161) (lf 12869161)) (node (lf 14114132489) (lf 28364570666) (lf 14114132489) (lf 14114132489)) (node (lf 65393321) (lf 8175441015762982) (lf 65393321) (lf 65393321))) (node (node (lf 15281266963606) (lf 13425303909406) (lf 15281266963606) (lf 15281266963606)) (node (lf 5588619561984085014) (lf 15416541866030) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 7825252091006094) (lf 12112915095560) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62235313) (lf 15966568216624) (lf 62235313) (lf 62235313))) (node (node (lf 14103628297) (lf 15420594372684) (lf 14103628297) (lf 14103628297)) (node (lf 33737762475) (lf 17484844941364) (lf 33737762475) (lf 33737762475)) (node (lf 111193) (lf 16374323247118) (lf 111193) (lf 111193)) (node (lf 33481405113) (lf 31708993596) (lf 33481405113) (lf 33481405113))))) (node (node (node (node (lf 34315) (lf 65661164) (lf 34315) (lf 34315)) (node (lf 24874666633) (lf 11840970053662) (lf 24874666633) (lf 24874666633)) (node (lf 8740695599) (lf 7894518477127738) (lf 8740695599) (lf 8740695599)) (node (lf 63051) (lf 6486176410133524) (lf 63051) (lf 63051))) (node (node (lf 104075) (lf 197939) (lf 104075) (lf 104075)) (node (lf 8468059687) (lf 7048854174194728) (lf 8468059687) (lf 8468059687)) (node (lf 25954185905) (lf 28357195790) (lf 25954185905) (lf 25954185905)) (node (lf 61196997) (lf 13491047004196) (lf 61196997) (lf 61196997))) (node (node (lf 14433815) (lf 202083) (lf 14433815) (lf 14433815)) (node (lf 15450533427) (lf 7260510700989484) (lf 15450533427) (lf 15450533427)) (node (lf 31329718921) (lf 31193878588) (lf 31329718921) (lf 31329718921)) (node (lf 25028547102764) (lf 8315629286219818) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 23264053893) (lf 15416273426467) (lf 23264053893) (lf 23264053893)) (node (lf 8668436843023510) (lf 7895066622332974) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 30253882057) (lf 8176261622958088) (lf 30253882057) (lf 30253882057)) (node (lf 16271067733) (lf 23924340786) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 9703941) (lf 17556546632894) (lf 9703941) (lf 9703941)) (node (lf 5370334616419582986) (lf 8948808938970142) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5730834862954798110) (lf 7262025213843520) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 24422989) (lf 14313548980244) (lf 24422989) (lf 24422989))) (node (node (lf 20725263) (lf 198973) (lf 20725263) (lf 20725263)) (node (lf 23802500751) (lf 8738253802859560) (lf 23802500751) (lf 23802500751)) (node (lf 5840189336935760900) (lf 14527769911332) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61198023) (lf 14315696463908) (lf 61198023) (lf 61198023))) (node (node (lf 56980117) (lf 205711) (lf 56980117) (lf 56980117)) (node (lf 8201201189) (lf 7472304129867820) (lf 8201201189) (lf 8201201189)) (node (lf 10891859525) (lf 9776452869128) (lf 10891859525) (lf 10891859525)) (node (lf 17074802255) (lf 22850598954) (lf 17074802255) (lf 17074802255))) (node (node (lf 23532490375) (lf 30089971252) (lf 23532490375) (lf 23532490375)) (node (lf 33470902967) (lf 17479207775284) (lf 33470902967) (lf 33470902967)) (node (lf 6128982939130169364) (lf 5992769758186510) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31254071) (lf 7331430812122168) (lf 31254071) (lf 31254071)))) (node (node (node (lf 3936775) (lf 216337) (lf 3936775) (lf 3936775)) (node (lf 6588487205) (lf 6768202486936606) (lf 6588487205) (lf 6588487205)) (node (lf 34275686047) (lf 7895894745720904) (lf 34275686047) (lf 34275686047)) (node (lf 30257295568) (lf 7330053738222628) (lf 30257295568) (lf 30257295568))) (node (node (lf 7689) (lf 211273) (lf 7689) (lf 7689)) (node (lf 32123997839) (lf 8739490753450024) (lf 32123997839) (lf 32123997839)) (node (lf 60658375) (lf 14524550246442) (lf 60658375) (lf 60658375)) (node (lf 6489412817325690920) (lf 7330466323521574) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 41760395) (lf 210303) (lf 41760395) (lf 41760395)) (node (lf 5552520258781471780) (lf 8951009841290284) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 14919441935) (lf 11425720323080) (lf 14919441935) (lf 14919441935)) (node (lf 34288293551) (lf 8175030041076784) (lf 34288293551) (lf 34288293551))) (node (node (lf 5513169417) (lf 14044996081728) (lf 5513169417) (lf 5513169417)) (node (lf 8471209499) (lf 17481623703604) (lf 8471209499) (lf 8471209499)) (node (lf 126681) (lf 8597100506931214) (lf 126681) (lf 126681)) (node (lf 16271069753) (lf 16381571008572) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 52252295) (lf 208167) (lf 52252295) (lf 52252295)) (node (lf 46488229) (lf 8951007962242078) (lf 46488229) (lf 46488229)) (node (lf 8740696625) (lf 14521856968712) (lf 8740696625) (lf 8740696625)) (node (lf 120515) (lf 12254094320676) (lf 120515) (lf 120515))) (node (node (lf 47001235) (lf 218453) (lf 47001235) (lf 47001235)) (node (lf 17064493) (lf 7259960945171500) (lf 17064493) (lf 17064493)) (node (lf 5912387943877871624) (lf 14525357128752) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 120427) (lf 14315952306214) (lf 120427) (lf 120427))) (node (node (lf 33311) (lf 14182426123294) (lf 33311) (lf 33311)) (node (lf 33200369331) (lf 6767929756511278) (lf 33200369331) (lf 33200369331)) (node (lf 107089) (lf 8597237140579336) (lf 107089) (lf 107089)) (node (lf 16386971771056) (lf 23655905328) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 14107824649) (lf 17482447125582) (lf 14107824649) (lf 14107824649)) (node (lf 17205419660442) (lf 8949636793922614) (lf 17205419660442) (lf 17205419660442)) (node (lf 25473609) (lf 14312743673870) (lf 25473609) (lf 25473609)) (node (lf 8777846451450040) (lf 8388199738548286) (lf 8777846451450040) (lf 8777846451450040))))) (node (node (node (node (lf 71301) (lf 125164) (lf 71301) (lf 71301)) (node (lf 31321318057) (lf 7048715393062942) (lf 31321318057) (lf 31321318057)) (node (lf 17062723119) (lf 7895343110854714) (lf 17062723119) (lf 17062723119)) (node (lf 114379) (lf 8597238751192084) (lf 114379) (lf 114379))) (node (node (lf 53302923) (lf 212277) (lf 53302923) (lf 53302923)) (node (lf 14914706987) (lf 8737704047041576) (lf 14914706987) (lf 14914706987)) (node (lf 50691248) (lf 16385203297294) (lf 50691248) (lf 50691248)) (node (lf 62245541) (lf 16377276037156) (lf 62245541) (lf 62245541))) (node (node (lf 77447) (lf 202089) (lf 77447) (lf 77447)) (node (lf 5516420955041973266) (lf 8949360573836332) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8177644761352328) (lf 33596988) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 25028545517612) (lf 6697285597029418) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 30646816933) (lf 17480964701228) (lf 30646816933) (lf 30646816933)) (node (lf 16255315509) (lf 7895478939196462) (lf 16255315509) (lf 16255315509)) (node (lf 15421268400328) (lf 8388192490790920) (lf 15421268400328) (lf 15421268400328)) (node (lf 13096641922902068) (lf 8598067411450930) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 18106885) (lf 17347428929) (lf 18106885) (lf 18106885)) (node (lf 5372024291182003210) (lf 13765120649246) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212411) (lf 8950875086690368) (lf 34276212411) (lf 34276212411)) (node (lf 48671) (lf 11429460593700) (lf 48671) (lf 48671))) (node (node (lf 27824823947) (lf 209815) (lf 27824823947) (lf 27824823947)) (node (lf 32124526247) (lf 7894103744345128) (lf 32124526247) (lf 32124526247)) (node (lf 28641168005) (lf 16247770109988) (lf 28641168005) (lf 28641168005)) (node (lf 62770855) (lf 8390120394250276) (lf 62770855) (lf 62770855))) (node (node (lf 29039340692) (lf 200053) (lf 29039340692) (lf 29039340692)) (node (lf 15717393957) (lf 7191378906877996) (lf 15717393957) (lf 15717393957)) (node (lf 11688645606021706) (lf 6203737748031496) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12885122300288046) (lf 7331841249937450) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 24607805063) (lf 13425310200886) (lf 24607805063) (lf 24607805063)) (node (lf 50688681) (lf 17067426214964) (lf 50688681) (lf 50688681)) (node (lf 16796599297172) (lf 6696457205206030) (lf 16796599297172) (lf 16796599297172)) (node (lf 65400551) (lf 15967648272440) (lf 65400551) (lf 65400551)))) (node (node (node (lf 10231303) (lf 218399) (lf 10231303) (lf 10231303)) (node (lf 14641550885) (lf 8949633572697118) (lf 14641550885) (lf 14641550885)) (node (lf 34275679903) (lf 7895895282591820) (lf 34275679903) (lf 34275679903)) (node (lf 54887) (lf 8596691142857764) (lf 54887) (lf 54887))) (node (node (lf 41487) (lf 211277) (lf 41487) (lf 41487)) (node (lf 8386960926004366) (lf 8950871865464872) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 60657287) (lf 15349989276714) (lf 60657287) (lf 60657287)) (node (lf 61198025) (lf 12116941627430) (lf 61198025) (lf 61198025))) (node (node (lf 79509) (lf 217471) (lf 79509) (lf 79509)) (node (lf 7664854567) (lf 8741140557774892) (lf 7664854567) (lf 7664854567)) (node (lf 6020685853485732878) (lf 6907837511914504) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62773993) (lf 6697698719199280) (lf 62773993) (lf 62773993))) (node (node (lf 14105727527) (lf 17068653080640) (lf 14105727527) (lf 14105727527)) (node (lf 5660817894048289818) (lf 14596199980084) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108183) (lf 12663458394126) (lf 108183) (lf 108183)) (node (lf 6777925770117427256) (lf 16383181627452) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 9293627404848132) (lf 203051) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 16241464267940) (lf 11842312230952) (lf 16241464267940) (lf 16241464267940)) (node (lf 17331158577) (lf 15348101308424) (lf 17331158577) (lf 17331158577)) (node (lf 28627557) (lf 8315765919867940) (lf 28627557) (lf 28627557))) (node (node (lf 11422411269) (lf 218455) (lf 11422411269) (lf 11422411269)) (node (lf 46489261) (lf 12530044397612) (lf 46489261) (lf 46489261)) (node (lf 31327621831) (lf 16246162642992) (lf 31327621831) (lf 31327621831)) (node (lf 62773995) (lf 22313728038) (lf 62773995) (lf 62773995))) (node (node (lf 18979) (lf 17480961031198) (lf 18979) (lf 18979)) (node (lf 24878337687) (lf 8949360842271790) (lf 24878337687) (lf 24878337687)) (node (lf 13040393801) (lf 8597649457442824) (lf 13040393801) (lf 13040393801)) (node (lf 124531) (lf 8319478382252080) (lf 124531) (lf 124531))) (node (node (lf 24874667685) (lf 17488084270200) (lf 24874667685) (lf 24874667685)) (node (lf 8202775085) (lf 8950049110786102) (lf 8202775085) (lf 8202775085)) (node (lf 56994505) (lf 6485214337452052) (lf 56994505) (lf 56994505)) (node (lf 33355379) (lf 8317831799152708) (lf 33355379) (lf 33355379))))) (node (node (node (node (lf 75399) (lf 6886012574028577854) (lf 75399) (lf 75399)) (node (lf 8175442375036068) (lf 7893140329486366) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17062196791) (lf 8952248670928954) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 12664281526292) (lf 128723) (lf 128723))) (node (node (lf 88709) (lf 214327) (lf 88709) (lf 88709)) (node (lf 14910508559) (lf 13766462826536) (lf 14910508559) (lf 14910508559)) (node (lf 35395) (lf 15347303339044) (lf 35395) (lf 35395)) (node (lf 118375) (lf 8175853064191012) (lf 118375) (lf 118375))) (node (node (lf 41758343) (lf 199021) (lf 41758343) (lf 41758343)) (node (lf 32529542323) (lf 7260785578898476) (lf 32529542323) (lf 32529542323)) (node (lf 20748875) (lf 15971288404030) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 8316179042037802) (lf 62248621) (lf 62248621))) (node (node (lf 85543) (lf 15416541862947) (lf 85543) (lf 85543)) (node (lf 8739121705) (lf 8952247060316206) (lf 8739121705) (lf 8739121705)) (node (lf 108227) (lf 15961205821448) (lf 108227) (lf 108227)) (node (lf 65399525) (lf 13081412925496) (lf 65399525) (lf 65399525)))) (node (node (node (lf 51712645) (lf 203659) (lf 51712645) (lf 51712645)) (node (lf 31590275755) (lf 15414394382366) (lf 31590275755) (lf 31590275755)) (node (lf 25954180767) (lf 8740318608402496) (lf 25954180767) (lf 25954180767)) (node (lf 114335) (lf 8314941286140964) (lf 114335) (lf 114335))) (node (node (lf 27829018247) (lf 220481) (lf 27829018247) (lf 27829018247)) (node (lf 25681548967) (lf 7190828614189096) (lf 25681548967) (lf 25681548967)) (node (lf 7473132551373956) (lf 15348109172774) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 6485629070234662) (lf 119401) (lf 119401))) (node (node (lf 79387) (lf 213369) (lf 79387) (lf 79387)) (node (lf 15719494197) (lf 8739491290320940) (lf 15719494197) (lf 15719494197)) (node (lf 31863445189) (lf 8174062599686152) (lf 31863445189) (lf 31863445189)) (node (lf 62772943) (lf 14316501770282) (lf 62772943) (lf 62772943))) (node (node (lf 12530342776454) (lf 17480967322678) (lf 12530342776454) (lf 12530342776454)) (node (lf 17068248624296) (lf 14594320924724) (lf 17068248624296) (lf 17068248624296)) (node (lf 42567) (lf 6485625849009166) (lf 42567) (lf 42567)) (node (lf 66973415) (lf 15968447265852) (lf 66973415) (lf 66973415)))) (node (node (node (lf 37556871) (lf 204069) (lf 37556871) (lf 37556871)) (node (lf 14645748269) (lf 7472302250819614) (lf 14645748269) (lf 14645748269)) (node (lf 8950050334530718) (lf 8952251086848076) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 118501) (lf 12116655366180) (lf 118501) (lf 118501))) (node (node (lf 21258761) (lf 213327) (lf 21258761) (lf 21258761)) (node (lf 6589012521) (lf 7895890450753576) (lf 6589012521) (lf 6589012521)) (node (lf 14114132549) (lf 16246161070122) (lf 14114132549) (lf 14114132549)) (node (lf 65393381) (lf 8175028698899494) (lf 65393381) (lf 65393381))) (node (node (lf 5155429569463331854) (lf 13422887981086) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8470154775) (lf 12805191788590) (lf 8470154775) (lf 8470154775)) (node (lf 27836386959) (lf 12112897269768) (lf 27836386959) (lf 27836386959)) (node (lf 62771889) (lf 12668039622704) (lf 62771889) (lf 62771889))) (node (node (lf 6587435529) (lf 15420057501768) (lf 6587435529) (lf 6587435529)) (node (lf 33738815155) (lf 15421642156084) (lf 33738815155) (lf 33738815155)) (node (lf 126663) (lf 13488094214158) (lf 126663) (lf 126663)) (node (lf 33485089465) (lf 16798721298492) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 52761221) (lf 215343) (lf 52761221) (lf 52761221)) (node (lf 6589011471) (lf 7470929203451944) (lf 6589011471) (lf 6589011471)) (node (lf 17070641) (lf 14527762571272) (lf 17070641) (lf 17070641)) (node (lf 30726757) (lf 12666411184164) (lf 30726757) (lf 30726757))) (node (node (lf 76435) (lf 211297) (lf 76435) (lf 76435)) (node (lf 25950509737) (lf 14591636564012) (lf 25950509737) (lf 25950509737)) (node (lf 31327621829) (lf 29977245746) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 8177090283216934) (lf 65920747) (lf 65920747))) (node (node (lf 84517) (lf 15419379335208) (lf 84517) (lf 84517)) (node (lf 24608853655) (lf 8738529486074926) (lf 24608853655) (lf 24608853655)) (node (lf 21273161) (lf 14311925774344) (lf 21273161) (lf 21273161)) (node (lf 65923827) (lf 6908805221740594) (lf 65923827) (lf 65923827))) (node (node (lf 23800925833) (lf 6415121812836382) (lf 23800925833) (lf 23800925833)) (node (lf 21723960603692) (lf 7895480012938294) (lf 21723960603692) (lf 21723960603692)) (node (lf 65389273) (lf 8596276678510612) (lf 65389273) (lf 65389273)) (node (lf 128747) (lf 8600957656027216) (lf 128747) (lf 128747)))))) (node (node (node (node (node (lf 34309) (lf 65922747) (lf 34309) (lf 34309)) (node (lf 24876765861) (lf 8737290388000798) (lf 24876765861) (lf 24876765861)) (node (lf 8740697647) (lf 7190831030108218) (lf 8740697647) (lf 8740697647)) (node (lf 47691) (lf 6274932737073172) (lf 47691) (lf 47691))) (node (node (lf 73355) (lf 201009) (lf 73355) (lf 73355)) (node (lf 8468585999) (lf 6415535471877160) (lf 8468585999) (lf 8468585999)) (node (lf 33849913) (lf 15346492262414) (lf 33849913) (lf 33849913)) (node (lf 26511909) (lf 8597653215539236) (lf 26511909) (lf 26511909))) (node (node (lf 55913093) (lf 220075) (lf 55913093) (lf 55913093)) (node (lf 91699) (lf 6767929488075820) (lf 91699) (lf 91699)) (node (lf 31329723081) (lf 29980392508) (lf 31329723081) (lf 31329723081)) (node (lf 8812479994762410) (lf 6697148158074922) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 5263725831013024772) (lf 14044990838828) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8668436978558102) (lf 8950048037044270) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 54894285) (lf 7331424369671176) (lf 54894285) (lf 54894285)) (node (lf 125557) (lf 14317562918962) (lf 125557) (lf 125557)))) (node (node (node (lf 13351210519684) (lf 17557085609182) (lf 13351210519684) (lf 13351210519684)) (node (lf 87595) (lf 6556271619103774) (lf 87595) (lf 87595)) (node (lf 17062194735) (lf 7895069038252096) (lf 17062194735) (lf 17062194735)) (node (lf 17209720673434) (lf 19897808916) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 73231) (lf 205113) (lf 73231) (lf 73231)) (node (lf 5444222897720151054) (lf 6556822717099048) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 11428729413) (lf 28362962980) (lf 11428729413) (lf 11428729413)) (node (lf 27037223) (lf 8177090014781476) (lf 27037223) (lf 27037223))) (node (node (lf 48574089) (lf 197999) (lf 48574089) (lf 48574089)) (node (lf 7664330277) (lf 7050091661656108) (lf 7664330277) (lf 7664330277)) (node (lf 61707915) (lf 9776435043336) (lf 61707915) (lf 61707915)) (node (lf 62245549) (lf 16240641865770) (lf 62245549) (lf 62245549))) (node (node (lf 5299825683971458054) (lf 26894700596) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 10985779033827368) (lf 14180660309044) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 6128983214411523140) (lf 11289068849166) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33354359) (lf 16379960391736) (lf 33354359) (lf 33354359)))) (node (node (node (lf 51718789) (lf 198921) (lf 51718789) (lf 51718789)) (node (lf 16105367230090) (lf 7893827524258846) (lf 16105367230090) (lf 16105367230090)) (node (lf 34275686071) (lf 7895344989902920) (lf 34275686071) (lf 34275686071)) (node (lf 30257295568) (lf 6485628801799204) (lf 30257295568) (lf 30257295568))) (node (node (lf 14179607584394) (lf 206149) (lf 14179607584394) (lf 14179607584394)) (node (lf 32123999887) (lf 7191378370007080) (lf 32123999887) (lf 32123999887)) (node (lf 20746823) (lf 14523476500522) (lf 20746823) (lf 20746823)) (node (lf 12674634408839240) (lf 11704624763942) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 79499) (lf 199555) (lf 79499) (lf 79499)) (node (lf 15719492133) (lf 7473266202549292) (lf 15719492133) (lf 15719492133)) (node (lf 62233285) (lf 6696456399899656) (lf 62233285) (lf 62233285)) (node (lf 66969295) (lf 16378086087722) (lf 66969295) (lf 66969295))) (node (node (lf 86569) (lf 17068651507770) (lf 86569) (lf 86569)) (node (lf 8202774059) (lf 14183076237364) (lf 8202774059) (lf 8202774059)) (node (lf 111315) (lf 6274931931766798) (lf 111315) (lf 111315)) (node (lf 17345867369) (lf 14319978842172) (lf 17345867369) (lf 17345867369)))) (node (node (node (lf 43851399) (lf 202023) (lf 43851399) (lf 43851399)) (node (lf 45438629) (lf 7473126884546590) (lf 45438629) (lf 45438629)) (node (lf 8740698673) (lf 8952252160589908) (lf 8740698673) (lf 8740698673)) (node (lf 124647) (lf 8597103459721252) (lf 124647) (lf 124647))) (node (node (lf 39660179) (lf 211285) (lf 39660179) (lf 39660179)) (node (lf 17064495) (lf 6415536008748076) (lf 17064495) (lf 17064495)) (node (lf 5912387943877872708) (lf 15349185540144) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61182633) (lf 8316178505166886) (lf 61182633) (lf 61182633))) (node (node (lf 15281266963598) (lf 13426109218846) (lf 15281266963598) (lf 15281266963598)) (node (lf 25684176563) (lf 17065815599150) (lf 25684176563) (lf 25684176563)) (node (lf 8389164252632206) (lf 6486174799520776) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 61186737) (lf 16241447172144) (lf 61186737) (lf 61186737))) (node (node (lf 7663276553) (lf 14596229081166) (lf 7663276553) (lf 7663276553)) (node (lf 13081846043802) (lf 17488066179124) (lf 13081846043802) (lf 13081846043802)) (node (lf 25473621) (lf 19092502542) (lf 25473621) (lf 25473621)) (node (lf 17144231350488) (lf 31977430076) (lf 17144231350488) (lf 17144231350488))))) (node (node (node (node (lf 34323) (lf 128244) (lf 34323) (lf 34323)) (node (lf 31321313957) (lf 6415396690745374) (lf 31321313957) (lf 31321313957)) (node (lf 8740695583) (lf 8738943413551162) (lf 8740695583) (lf 8740695583)) (node (lf 38427) (lf 12251946837012) (lf 38427) (lf 38427))) (node (node (lf 40705675) (lf 199987) (lf 40705675) (lf 40705675)) (node (lf 6319525391) (lf 7189591663598632) (lf 6319525391) (lf 6319525391)) (node (lf 25953923248) (lf 29967808526) (lf 25953923248) (lf 25953923248)) (node (lf 61196965) (lf 14315683870756) (lf 61196965) (lf 61196965))) (node (node (lf 14429703) (lf 209251) (lf 14429703) (lf 14429703)) (node (lf 5514450355327091730) (lf 7471616935095340) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8177645701663940) (lf 31197024316) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12814616116631596) (lf 8597104265027626) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 30781297317) (lf 15416273438252) (lf 30781297317) (lf 30781297317)) (node (lf 94777) (lf 7262022797924398) (lf 94777) (lf 94777)) (node (lf 54893257) (lf 8316999112361992) (lf 54893257) (lf 54893257)) (node (lf 16271059509) (lf 6909217538604082) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 18092549) (lf 8989227831901374) (lf 18092549) (lf 18092549)) (node (lf 5372024291182269986) (lf 12528165349406) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954186935) (lf 7473131447949376) (lf 25954186935) (lf 25954186935)) (node (lf 49759) (lf 5992772710976548) (lf 49759) (lf 49759))) (node (node (lf 20733455) (lf 199997) (lf 20733455) (lf 20733455)) (node (lf 32124526251) (lf 8949360036965416) (lf 32124526251) (lf 32124526251)) (node (lf 28642218693) (lf 15352403632164) (lf 28642218693) (lf 28642218693)) (node (lf 61197991) (lf 8319476771639332) (lf 61197991) (lf 61197991))) (node (node (lf 56980105) (lf 209263) (lf 56980105) (lf 56980105)) (node (lf 8201201173) (lf 7894516598079532) (lf 8201201173) (lf 8201201173)) (node (lf 14651005509) (lf 7328538151626760) (lf 14651005509) (lf 14651005509)) (node (lf 17074789935) (lf 7331428933073962) (lf 17074789935) (lf 17074789935))) (node (node (lf 31050257063) (lf 30115938356) (lf 31050257063) (lf 31050257063)) (node (lf 48590505) (lf 13219120837684) (lf 48590505) (lf 48590505)) (node (lf 32939281045) (lf 6203875992292366) (lf 32939281045) (lf 32939281045)) (node (lf 33353271) (lf 8316593237949496) (lf 33353271) (lf 33353271)))) (node (node (node (lf 6033927) (lf 205077) (lf 6033927) (lf 6033927)) (node (lf 8200149547) (lf 7190414955148318) (lf 8200149547) (lf 8200149547)) (node (lf 25683648159) (lf 8741144315871304) (lf 25683648159) (lf 25683648159)) (node (lf 52837) (lf 8174478674646052) (lf 52837) (lf 52837))) (node (node (lf 12852745) (lf 213321) (lf 12852745) (lf 12852745)) (node (lf 32128196239) (lf 8950596987555880) (lf 32128196239) (lf 32128196239)) (node (lf 52792967) (lf 28364535850) (lf 52792967) (lf 52792967)) (node (lf 12674634408824872) (lf 8174891259944998) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 49102491) (lf 211867) (lf 49102491) (lf 49102491)) (node (lf 5552520258781471764) (lf 7895890987624492) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 14918915655) (lf 6204150064894984) (lf 14918915655) (lf 14918915655)) (node (lf 34288291503) (lf 8315767530480688) (lf 34288291503) (lf 34288291503))) (node (node (lf 14103629349) (lf 14182435036224) (lf 14103629349) (lf 14103629349)) (node (lf 5658706694147429402) (lf 14183613110324) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 111255) (lf 12113720401934) (lf 111255) (lf 111255)) (node (lf 17345860153) (lf 26340263996) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 6977933276680327) (lf 216361) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31856089765) (lf 7895889108576286) (lf 31856089765) (lf 31856089765)) (node (lf 17071673) (lf 15346490689544) (lf 17071673) (lf 17071673)) (node (lf 124611) (lf 6697284791723044) (lf 124611) (lf 124611))) (node (node (lf 47003283) (lf 210263) (lf 47003283) (lf 47003283)) (node (lf 17064489) (lf 7893279647489068) (lf 17064489) (lf 17064489)) (node (lf 28104298181) (lf 15349990849584) (lf 28104298181) (lf 28104298181)) (node (lf 29153899) (lf 15965226039334) (lf 29153899) (lf 29153899))) (node (node (lf 49695) (lf 14594742986782) (lf 49695) (lf 49695)) (node (lf 25684176551) (lf 7260510969424942) (lf 25684176551) (lf 25684176551)) (node (lf 10892384841) (lf 12250354050056) (lf 10892384841) (lf 10892384841)) (node (lf 32005791920) (lf 8316592164207664) (lf 32005791920) (lf 32005791920))) (node (node (lf 5335924988247821320) (lf 15421668114516) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17205014647962) (lf 7050093003833398) (lf 17205014647962) (lf 17205014647962)) (node (lf 31769177) (lf 5992633124538388) (lf 31769177) (lf 31769177)) (node (lf 17144228196536) (lf 8599305972654142) (lf 17144228196536) (lf 17144228196536))))) (node (node (node (node (lf 75397) (lf 130687) (lf 75397) (lf 75397)) (node (lf 31319216777) (lf 7189452882466846) (lf 31319216777) (lf 31319216777)) (node (lf 17062723103) (lf 7895480549809210) (lf 17062723103) (lf 17062723103)) (node (lf 128735) (lf 12251964662804) (lf 128735) (lf 128735))) (node (node (lf 88715) (lf 219445) (lf 88715) (lf 88715)) (node (lf 14910510607) (lf 8948810281147432) (lf 14910510607) (lf 14910510607)) (node (lf 25953923248) (lf 14522665423892) (lf 25953923248) (lf 25953923248)) (node (lf 64342725) (lf 16789594470436) (lf 64342725) (lf 64342725))) (node (node (lf 93847) (lf 204137) (lf 93847) (lf 93847)) (node (lf 25146779283) (lf 6768204365984812) (lf 25146779283) (lf 25146779283)) (node (lf 8177645701663880) (lf 55377980) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121579) (lf 8315766725174314) (lf 121579) (lf 121579))) (node (node (lf 15691170269828) (lf 26218096686) (lf 15691170269828) (lf 15691170269828)) (node (lf 8739122729) (lf 8951010109725742) (lf 8739122729) (lf 8739122729)) (node (lf 43603) (lf 8599298724896776) (lf 43603) (lf 43603)) (node (lf 13096848483985460) (lf 8176267260102706) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 70277) (lf 17345856065) (lf 70277) (lf 70277)) (node (lf 25144679083) (lf 14039999604766) (lf 25144679083) (lf 25144679083)) (node (lf 25954184879) (lf 7895481355115584) (lf 25954184879) (lf 25954184879)) (node (lf 115423) (lf 6696460157996068) (lf 115423) (lf 115423))) (node (node (lf 27829018251) (lf 211265) (lf 27829018251) (lf 27829018251)) (node (lf 25682075279) (lf 8738528680768552) (lf 25682075279) (lf 25682075279)) (node (lf 30788651653) (lf 29973610532) (lf 30788651653) (lf 30788651653)) (node (lf 64868007) (lf 16239841826852) (lf 64868007) (lf 64868007))) (node (node (lf 14868142434440) (lf 205173) (lf 14868142434440) (lf 14868142434440)) (node (lf 15717393941) (lf 7261747651579948) (lf 15717393941) (lf 15717393941)) (node (lf 11688645606021700) (lf 11288263542792) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12886153764576302) (lf 8176266186360874) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 31052357287) (lf 13426115510326) (lf 31052357287) (lf 31052357287)) (node (lf 33470902953) (lf 17479744648244) (lf 33470902953) (lf 33470902953)) (node (lf 45639) (lf 8174200843947022) (lf 45639) (lf 45639)) (node (lf 65400503) (lf 16792281999416) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18619911) (lf 198949) (lf 18619911) (lf 18619911)) (node (lf 14645746219) (lf 7050089782607902) (lf 14645746219) (lf 14645746219)) (node (lf 6768549873409182) (lf 8740320219015244) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 58983) (lf 11704356328484) (lf 58983) (lf 58983))) (node (node (lf 21258767) (lf 212301) (lf 21258767) (lf 21258767)) (node (lf 8386960926002318) (lf 7895478133890088) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8106588688450694) (lf 14526160865322) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197993) (lf 6486178826052646) (lf 61197993) (lf 61197993))) (node (node (lf 78996) (lf 219519) (lf 78996) (lf 78996)) (node (lf 8470687271) (lf 8952246791880748) (lf 8470687271) (lf 8470687271)) (node (lf 6020685853485730830) (lf 7330049980126216) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62773969) (lf 7331017421516848) (lf 62773969) (lf 62773969))) (node (node (lf 14107824679) (lf 17480969944128) (lf 14107824679) (lf 14107824679)) (node (lf 5660817893911712794) (lf 15420836846644) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 114375) (lf 8386544028643342) (lf 114375) (lf 114375)) (node (lf 6777679273082794040) (lf 27950882876) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 44372615) (lf 204075) (lf 44372615) (lf 44372615)) (node (lf 89647) (lf 6415398032922664) (lf 89647) (lf 89647)) (node (lf 8740172337) (lf 15349175054344) (lf 8740172337) (lf 8740172337)) (node (lf 30724709) (lf 8386134664569892) (lf 30724709) (lf 30724709))) (node (node (lf 18973560415236) (lf 210267) (lf 18973560415236) (lf 18973560415236)) (node (lf 25950510761) (lf 12804923353132) (lf 25950510761) (lf 25950510761)) (node (lf 28104298121) (lf 16247773255728) (lf 28104298121) (lf 28104298121)) (node (lf 65919723) (lf 7331428396203046) (lf 65919723) (lf 65919723))) (node (node (lf 20003) (lf 13423427475496) (lf 20003) (lf 20003)) (node (lf 33200369319) (lf 6768204634420270) (lf 33200369319) (lf 33200369319)) (node (lf 21274185) (lf 12662670913544) (lf 21274185) (lf 21274185)) (node (lf 30729779) (lf 8601228238968880) (lf 30729779) (lf 30729779))) (node (node (lf 22726658697) (lf 6063278089326622) (lf 22726658697) (lf 22726658697)) (node (lf 8740170285) (lf 7895067696074806) (lf 8740170285) (lf 8740170285)) (node (lf 65385173) (lf 11289874155540) (lf 65385173) (lf 65385173)) (node (lf 33355323) (lf 8319481066606660) (lf 33355323) (lf 33355323))))) (node (node (node (node (lf 99975) (lf 6886012574026480702) (lf 99975) (lf 99975)) (node (lf 8174891678910600) (lf 8737565265909790) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8471207455) (lf 8953897938382906) (lf 8471207455) (lf 8471207455)) (node (lf 108187) (lf 13076581087252) (lf 108187) (lf 108187))) (node (node (lf 105093) (lf 217399) (lf 105093) (lf 105093)) (node (lf 14914706959) (lf 14041341782056) (lf 14914706959) (lf 14914706959)) (node (lf 101059) (lf 14523474927652) (lf 101059) (lf 101059)) (node (lf 29151847) (lf 8316590553594916) (lf 29151847) (lf 29151847))) (node (node (lf 48053911) (lf 200045) (lf 48053911) (lf 48053911)) (node (lf 32528492178) (lf 7471891813004332) (lf 32528492178) (lf 32528492178)) (node (lf 28088907) (lf 15972899016766) (lf 28088907) (lf 28088907)) (node (lf 121573) (lf 13079533877290) (lf 121573) (lf 121573))) (node (node (lf 7394316839) (lf 15416541873710) (lf 7394316839) (lf 7394316839)) (node (lf 16257413685) (lf 8953896327770158) (lf 16257413685) (lf 16257413685)) (node (lf 124627) (lf 5851894829828110) (lf 124627) (lf 124627)) (node (lf 65399509) (lf 13493731358776) (lf 65399509) (lf 65399509)))) (node (node (node (lf 76421) (lf 206083) (lf 76421) (lf 76421)) (node (lf 31590276779) (lf 17063668115486) (lf 31590276779) (lf 31590276779)) (node (lf 34276212399) (lf 8951424842508352) (lf 34276212399) (lf 34276212399)) (node (lf 115297) (lf 8385310030842916) (lf 115297) (lf 115297))) (node (node (lf 27829026447) (lf 222127) (lf 27829026447) (lf 27829026447)) (node (lf 23533014671) (lf 7261197358891048) (lf 23533014671) (lf 23533014671)) (node (lf 8036082504795268) (lf 15349182918694) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267922985) (lf 11704606938150) (lf 16267922985) (lf 16267922985))) (node (node (lf 15482395) (lf 214393) (lf 15482395) (lf 15482395)) (node (lf 7664323093) (lf 8950597524426796) (lf 7664323093) (lf 7664323093)) (node (lf 53843653) (lf 8314800089090056) (lf 53843653) (lf 53843653)) (node (lf 62772911) (lf 8319477576945706) (lf 62772911) (lf 62772911))) (node (node (lf 15829952975015) (lf 13426116558906) (lf 15829952975015) (lf 15829952975015)) (node (lf 95803) (lf 15418957791284) (lf 95803) (lf 95803)) (node (lf 60999) (lf 11701385712654) (lf 60999) (lf 60999)) (node (lf 66973367) (lf 16243326221372) (lf 66973367) (lf 66973367)))) (node (node (node (lf 39654023) (lf 207141) (lf 39654023) (lf 39654023)) (node (lf 14645746213) (lf 7894514719031326) (lf 14645746213) (lf 14645746213)) (node (lf 8950050333482142) (lf 7895895551027278) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120549) (lf 6697147352768548) (lf 120549) (lf 120549))) (node (node (lf 41521) (lf 215375) (lf 41521) (lf 41521)) (node (lf 8737021485) (lf 8741140020903976) (lf 8737021485) (lf 8737021485)) (node (lf 10890807817) (lf 16383600024618) (lf 10890807817) (lf 10890807817)) (node (lf 61197001) (lf 8597241167111206) (lf 61197001) (lf 61197001))) (node (node (lf 25677346447) (lf 13423424854046) (lf 25677346447) (lf 25677346447)) (node (lf 5586648824694721558) (lf 13217510221870) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32132404879) (lf 7330462296989704) (lf 32132404879) (lf 32132404879)) (node (lf 62759601) (lf 13080339183664) (lf 62759601) (lf 62759601))) (node (node (lf 14105727525) (lf 17069324955720) (lf 14105727525) (lf 14105727525)) (node (lf 25684694683) (lf 17070915889204) (lf 25684694683) (lf 25684694683)) (node (lf 102039) (lf 14312731080718) (lf 102039) (lf 102039)) (node (lf 33485083321) (lf 31172120636) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 52777609) (lf 216367) (lf 52777609) (lf 52777609)) (node (lf 14911036971) (lf 7893141671663656) (lf 14911036971) (lf 14911036971)) (node (lf 17331157553) (lf 15352396292104) (lf 17331157553) (lf 17331157553)) (node (lf 28625477) (lf 6697697108586532) (lf 28625477) (lf 28625477))) (node (node (lf 55913107) (lf 213345) (lf 55913107) (lf 55913107)) (node (lf 46488233) (lf 15416273430572) (lf 46488233) (lf 46488233)) (node (lf 28104297097) (lf 29977280562) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 15965232353318) (lf 62772939) (lf 62772939))) (node (node (lf 7125357093) (lf 17068646789160) (lf 7125357093) (lf 7125357093)) (node (lf 25683644055) (lf 8949635720180782) (lf 25683644055) (lf 25683644055)) (node (lf 25469517) (lf 15961199507464) (lf 25469517) (lf 25469517)) (node (lf 64349875) (lf 8386548860481586) (lf 64349875) (lf 64349875))) (node (node (lf 31319216807) (lf 6555859302240286) (lf 31319216807) (lf 31319216807)) (node (lf 21723557161004) (lf 7895892329801782) (lf 21723557161004) (lf 21723557161004)) (node (lf 115417) (lf 11289891981332) (lf 115417) (lf 115417)) (node (lf 128699) (lf 15970869497936) (lf 128699) (lf 128699)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8867a6b983ea10786ce6a49b22444db0e350850244485e1865d28e43161730bb82f20bd9a926ab9ad686e83ea6b9a1960c79afa19d867a6979b2e075a1123bf847611e87b21f287c685c61970bb9a9286e83ea6b9a16e697808a0cd8d3286561bb0bc9aae33ec4ce85543230c88cfa859c4968554cfb0c88f2e6af8cfa34a832a0cc84d200b808a6be9aae69786921979b2e6b58efe18fa192859a16133ec32223f83228619b2e85584ce6ab9b2633e8f2e3309afa19886926b59a5e810a00a48ea19241c90e285861b70248d360cc618734c88ff02083310c8c322133a1860c89aae85890e241c915e3cb9abe23f9af90c8c0820c89ad60cd8d326cb86626be5113444834641ed07a433521f43c8cb6421921d457c4963cb9abe020833634a915e6c961b31948656697a0966cb61870c89ad63cba1b282a83ea8619ae586cc4ee3cb9abe8619ae60fa9a9214285066ca9a523808122868c4ce12261871929af9825c08a2b0cd320cd47fb25080d22b08d6626b43233cb9abe0c89a5e02281d6861a0160cd8cc234aa00a6c9a1a245787fa13ba192122a0960489b0e1439a51457c4ba6be47fb0e385e2443907645787fa6be61af378845d868c322697808a8618336330a00a34c9b2e3cb9abe6be867a2339ae61b39b0d861c38e3cb9abe125a1866aba1a26b983ea82aa16243890724429afa23e85e1868c322697a1a28028efe865e1966cb61ab37ba1a737c8c4d868e1866ab8f2e864a16243890724429afa125a19f0e38f2e6afa19b23b85e1858c49685861936aba1926af619719e9af9864e0aa13d86f26c3618f6c388da17861870c89a5e07584d2861a112190a18b3c19025861dafa0c78496075808a0e38f2e6af87b21f287c611d847a6c388ce85c8cde3bf804e6cb809619e9ae60fa841e6a49b221408d420d2a183178a17f431928e442617380281d602298fa63fa17285da17b2518c4d85dcce20138376338804e3e082421c561731d7a0090c8c3226ab84ce85be14234c9b2e1a49af9848c642010848d0c8cf2e6afa1220c884a2842db26837c08284b432384286a2848a16a6cb86866b9844e3cb83ea82aa1423308322837863e2958042052616b34c8efe0cd802e18f61231138f2e125a1226b983ea107a0aa6c884e66c98de233a845e438907248ea041859d0e241c88ff45687fa23f9b31842c44e0e38f2e84284968489ae60fa841e6a4a0aa6c88d420d190ca41d90e6858c45e853cde21399b25848c6766be610b842a14e6b9610b113838e3cb9abe0fa841e6a4a0aa6c88d420d190ca41d90e6020833634a9b2637884a21174f2f136a10a6b9a1226978f2e853c6868534f2f3cba15b0f9a159847c3e6154a1620cb8cba32fa11d858c02600a8382857ccca122615b136a1570208325854c1ca18760e71469aae13b853614ca0e5853db2e852cd3285061471fc845a84c91593cbcf2e6cb8d32136a14302083353cbda921368f2e6c8a13f105a1353cbc4da8429ae63e68cee0eb8d423cb8d9181fc93e0248d3625f526b24f809234d89813cbc4da8429ae63e68cee8489a5e489907649a8f2e2d2a07d84ecdf6123607f6c590a3024a07d420d0824286137347832984cd28e4386123136808a8489b2684bcd2a0cd612b4329292447612302284da0cd8d3284861272fc8271848ce1240a611f0e08036122611b2678c0628b611749c9189844cefe190610b020a109843c556120610b1038325841c09234d832d1efc7be3136103490a0ff49c90b583ece0a04a848d83dcd323bf864200b833583cc1d619060ef41e921a32d60eb141850a839da526ca8122838ce0212260df3398d2a6c98de2117a0db387a0d7438928e48e60d318d863a00b8cc20cd60cf2f98c8d429c2f202a851e0d241934a790a5063c18e00d8191832cefe3d160c769d9afa1a29a5d7ffdfd67ff88d67e860c30a2829219060bf0288d420d260bb04a8c4d82dc12237d849182cd27e4a0917582bcfb62769286469d26246960ab6a49abe13c9aad69ec3aa0e49a79829cc6e828cbfa324609f0a182c5815cc72815609b28089e22f160971ec86423358485824ce06122608f1f7a08b404900e338603b80e82d6821c29a0134a33350834d289ca322e58a25820c93e2d78d2e261607f34d833537fcdfe37e8c4d81ecc0609b60770a2828e0136073301827181bd1fe368d2964744d9f3688c9e367606b28e8a65422d08a471606760988925c6606331c89962908b062b2605f3ffa05b11b87d9815c9962b460534029055813cffe409604b2908a91811ce0212447d31d98c0a09c4277120848a0a48e063828c4d098c2762e782611f3c7d231287cd810cde2386603f34f8de639a603b08c82960b54e4f166838938ece3a3938ce180dc29e0b260331c8880a80bc6121b1602b03f8a29809c6121f8869d808e0220b982da538602353082de620601f0a182c9806c1120468c4d805ccbe804c08a0cd600f0bc852a1e1845d802c1d618f60070ba830d) (ReplayFast.packedGroup 6 0x125849a1239aad864c09669da192866c4b26be61931df809669d9a5e01882ea1179aae1ec9b0e6bea0c6233a18e0c155330259a760759a5e01890e24319a926af82ea3288caa0d1834a00480aa69495321dfa1426ab87b26c39afa83184b22338312863d0b6858d272853d1621fc61430ba849a11655333288dda0259a760759a5e01881da07780426af82ea63f863a3c18f023bf9b2e1a5831242d9272458a1426c9a16210f950a54ca14e6ab8de66ca859e6c388360b293f5850cdda378a14285bc4926ab61630259a761a58dda85884926ab8de63aa9b29858c09669d80620ba8ca20c490b649c916237698fe8539aae379849a6ca845a1679b0e20d883a41482ca520614f161848e6c384966be88ce20061433788dde6ab858e6ca610b0259a760ba86a21b49a920e48345837c03a18d60d31b581da18f55cb346877a1b586da096915f8268bc63568dd5442cbea2f1507703683853f8c08e8204f2f0259a766bea0c6196868e6b59b2e1b483233bfa009025cf2e6afa1d602583ea6b99afa23b83223f883f26c8a0de6ab915e0e384e66c98de233aa16d0d8cefe18e43238379aae3cb910a8649ad686e90768379aae3cb9abe13d9b0e8758096442836213e9a5213b8322572975e21c95ef0438181572d076875809644283620d98f2e837a1926ab9abe13e9a5213d9b0e3f8831a0c78322217934a04395ee82350773cb9abe87580960fa89066b94fe38379aae41d95c93f4cfd22e68fe1572d5ca6be401b118801a32d522b49c9229442c0968379aae3cb910a6af42a70a995ef0a8804d572cf2e6afa1d602583ea6b988ee8379aae457832257ca0d26b5878e57b87ce217886244295c9834cf2e6afa1d602583ea6b988ee8379aae0bc915e0c8a0d26c384f61e1a1c611760d3025a0de6ab915e0c88f2e6afa0d21bc910b13f84fa6ca9a5241ccd6a0338e4d025cf2e6af9afa23ea1d60e3915e8379aae6a48f2e82a80961079b22350a10a8679072442a18d842e0de6ab8de26c98d2a850a0de8539aad41dcde284240978378f2e82a9a926ab82f2875838e6b9844634780968669ad61aa83464329076439a1428379aae0bca1ba85860d383495f1866e19a884619f0bc90c6438834a0048461834d5ca21b8862834619b87580963cb9ae6837a0aa6a49aae0bc838e86786a20d190c641c910a875a0de3cba0aa457838e866619f3cba0de82aa1ea3cb9ae6837a0aa867619b6af890617840973cb9ae6837a0aa6a49abe88480961a886aa6b5a1ea4389072442a19a23b9af987ae0de6ab82f2858877e18e8efe1399029866e1d68378f2e82a915e0e3a18f1789abd025e1d66a48f2e6b9a0de82a9aae0bc915e0e39abe02580120d090c641c9afa442a199025e1d66a48d466ca8caa6b9a0de3cba0aa6ab82f2457838e6af846243890e641c907644290ca0d0809602a9a52863a1ea8378f2e82a83226af859e5ad89065af887206062130208f2e87584463478335883db2a1679a51882d29e49d620743a907a42961eb3cba1ea6af62033ff87dd87fcde66ca619f43890724429afa457a19e87561f714485e1837c4ce837a0eb347a141837e0ea837a1d63cb84461608ee183ac4ce8758f2e83a9a920fc81161228df63808ed9874c4ee87c80aa6c3a1f60d260df133a1fe380a1d283761ff875841e3cba0de1df84ce3b68d2a37d833600a848d868cefe6cb60df875a1a21078f2e83784d23b660df875841e3cba1a28378ed9868e1d61079b220fa9a9235082ee457838e0c88f2e6afa1a269480aa141834a4319072456a1fe1629b0e6be88ce1fd61a33808122163a1a187fc4ce83ad15e0c88f2e6afa0ea57242c30b0818187ec2ee13b83460d286b202a9b0e1619a5187dcd461629b2987cc4ee0bb86ae0d1834235180aa6ca858e69461ef49c924187ac10e879c1a669461e324fa1df2a38985341c93a3418b4a2564a7b29e8c4d875c08287561b34a391193cacf2a295a1b1876cd1e0cc61d73cb83323478d2a3b961cb1659b0d871d0e241c915a1fc61b32d18b4a2619b1585cc93e261616f38685e2805923d83dc0ce0e060174a4910d444db2a6948cfb048a04523fcd5e6c8461734c83290c8c61623f861685c832234c8cfa6cb9aae6be878e19e9ad68719ae5185e1720c8877e44486166b9a1b26b5a0f66cb86868724617444a14a6cb861685b9ad5185c41e6c88cee0fa9a9235091120e3a1720c88f2e185861219b9a5e022833634a8d366c99b1624ea0166aba0aa378834632d90ca4a49215805e01685c8322874c77e873c116123616f444a1720c8877e85ba1cb697808a07583363308641871c77e1e19b0e1b3863a18d8efe0759b2e1a49a5d870da5e6cba1bf075a111444e1be6b584964449af986fe17213383226aba1bb1e39af938ace2a421d086492511385c83221f8838e1df8f2e6afa1ba0759a5e1a486766cb9ae63bf83ea107863a6a49b221a886ce44461bb85c83221f8838e1df8f2e6afa11218d9b2e)) (q (ReplayFast.packedGroup 6 0xe39b226cb95cb3f095c9894cc8e6be81de1b49a921b39b0e1a8801a0259a760ba806a8949aae129a25e42b928e871d0c6438a1c5897e23a896cec66c862570259a7612982ea803845a6ca810a15d9a51894cc8e07198fa63f87c61f2a23601fa189323cc8e6c9624f32a8351323c1de07186ce1b5801a6be8c8e131a1a30a48ffe1f64c8f0259a7612f9b0e63fa03623494260b7965e0968c8d862c116052515f01f814a0439a52234885b0ad8859427cd1642741df0259a764579b2607784be6be41df45781de892809669da1a20189a5e862a009868c1de893a1a26be624f0259a76077a24a6cb8d0a071877e0ba831642d9272458a24e6ab87b26be9b0e23487f5893d0b649c92424579b260259a76077a24a6cb8d0a810624784c90ad457c1c68918292457624b3bf863d891c1de3c1863d457d8fa63fa236457518f47d918d890c55a122515f00684e245761a30259a761a3a1a218f515f63e98fe4578df6890a0ba12262430719afa1ec801a154855e2359a9188fe19642b48d76ca9b0e0259a7663f8ec617d85f26c89b32814839e2359032562515f0259a766aba21a88f80520099aae071877e006809669d82ea3b18eb26c89b2a88e8de642b928e438845e13b8522457623b0259a7633d82ea88e623f05298fa63fa01988ec3160c38f2e88962372a08c4d88cc99a28b47ff42d927245887fd889c39e6a4515f6a483f60de509f10a8fc245741c7889809669d82ea07186a21b386d26c39a92427a23288d9b2233d8d420e7830e42b928e431834e0d180aa13b851a14d9a526ab8cfa6ca623707186da1b5801a63e98fe10aa2366cb8efe8448fc234581d6457cf462fc915e2d96237427809669d868e6be62330259a760189a5e075a1126be868e6cb509f07186d26a486ce6c386da1b586a2889801a0259a760ba98fa63f81de190a1123308cde3c19b2e342909e0c5830a014806a018839e6c59a5e6c8a09a0aa897e88bca7e313509f335809669d82ea42b928e431909e6c88d420e78a320d180aa13b851a6949aae88ac122124509f42b928e4938eba3b19b2a6c99b323518dde14d81ef40c8e65077c1de07582ad071e2260259a760ba863a18d8efe07181d66cb9a5e34280621a5831642e925a42781ed889c01a888c09669da2126aba21b1299af9884dafa0259a7612fa211885c4a612f9aae884db260458df639361d702a8351871c51a1e1845e1168caa0048351837cde23894fcb3558ce1393c4c612341f3267804d006dabe0259a7600683926a4838e1b483be6c88d5e0e180d6036803a63e98fe18f8cc23c08bc63f28c06375401b6af81f21b4801a1dfa1c613ba1d66aba0de8848e4e6be62130259a763338d6a3579b2a6c88cf688660df1df80ce8379a51875dabe07c801a87184ee88561c71df86d20259a76871a1d60de838a1018d6a6c89b2a33da21a6ab87b26be9b0e12c8512884621b0259a760ba849a13f8de611790ea49c90b60c380628029a5d875c6d2872c03a18f61c71df86d263f8cce0e280d60339a528379aae1ec87c63cb9b0e0b5850e0ad9445837c09669d82ea13e849a042845a43a927242da1d5006c1f21b4801a8718cce8378389871c6d218e614340b88b13baccca335838a00e8645006c1f21b48eea83780193bac1f21b48cce18e401b6af81f21b485020259a760ba98fe0e184066c88cf68869aae126863a18d8eea3bf81de07681d66cb9a5e01886960c190ae42c928e4a490e2484910e0069b2a165859a6c382d6694810a85085e2204880a517401b3798d3e0064e4f0259a7612686d287190ae4a390e2872810a6948e4e164a21f6ca9b0e803cde6803621b6af81f21b48502885c09669d857a6c39afa12ca21387188ce87ad0b280585e1872c09669d84b20ba84628508de61e1a1ca6ca450313b850285bc036010838a3338645140c4ee140838a00e80ce1919a5233584fa85b450313b8cca35a84926ca84fe6ab41f36af9a9207c84ee141a0aa14285026949b2a6c38122877ce021ec849107cdabe07c928e42ba1d76bea1c70259a760ba84b23ca9b2e3bfa0d28719b26340830a0c3a0c601aa00a6c58d2e2d787d23d161c73bfa0d20259a760ba98fa63f8d2286483060c3a0c63438cf68029b166c886da24f808e2d7a09a2606193348809669d805201a80626c59a5e24f8b5e8774f2b0ba8d0a1a3830907cda926af8f2a07c610b6c99b2a54ccdde3864f2b431809669d82ea1a8a10a1b383423279b0e00089860c390b24a4910e6be88ce1784987025a19a69d41f36a49abe0259a7607c863618f8efe6cba19a0259a76342877e0ba89866ab87b26c39afa233868e8638309261d0e2431845e1168caa004834907cd0e26af809669d82ea010802e01281c607781d6697806254ca19218e8cc23358eea3c18efe6cb8d0a1a5831242d90ba49c925a490909e49ba1c60259a761a58d0a07c9b263ca8e2507cc09669d869601898fa63f81f22d18b4a6c58a7a26161c70259a76) (ReplayFast.packedGroup 6 0x12347bb29e84ee0069ae60149abe2368306427809669d83b612687b929ec01a6b980526af88da0c1909e0259a760ed850e6ab849a13d87b9143c01a6b980526af88da14381160c1909e0069ae60259a760149abe0ed8a79444c306427801a6b9809669d80526af83b60488a7b12084961eee1ea200451380590b1143c3060149abe144850e44443070069ae60259a760149abe1df87ba6c388da6be867212ca18e0c147c71ab8d461f148ff357a21d216d10e17848030069ae60259a760149abe0eda0c50c1c01a6b9809669d80526af83b619c83051eec77e1ec801a6b9809669d9afa19c80526af9aae12688ee0eda18e0c141df37d8485014c05288881de6be47b7045a10d116c57287f809669d82ea13b856e118810a69441df00688fe014909e0c190b649c91626b988f2200405323f8052077801a6b9809669d82ea1df87b26ab9afa19c84a60c190ae42d928e49c90e2490845a6c98d023788466041885a2958e25116c0521ec9aae0259a766be84a61df801a6b9867223f830642b928e43887b61ee81de0ba98fa63fa23629e845a041885923fc0520069ae60259a760e583c66a488fe6c84a7b63f98fa01487ba1eda2361ec9aae077801a13b885a00d810e694852e1479b2a6a48d6a1bc8389216c14a1bec07e09846d70458489014c85a1be809669d98fa63f82926be84be1299b266ab87ca88d86fa077801a6b9809669d82ea0459afa052867212f80520219b266c58df6343848a15486d66a490c60e58a791bec01a6b9809669d91661be47f313b85528959aad1bec85a80ea00e231877e6c381de0069ae60259a7663f82926be87f2458927242da0c60e583c66a49b221bea1c669482d60ad941980ee00e216a19e0e388c61dfa03a83190b649ca14e6be603b0069ae6025a03a69d619f80381de867801a6b9809669da03a53a619f0069ae60259a760e583c66a49b2235785f60df60c70c19af980ec67e1a0a0c6697600f0259a766c381de0069ae623795f2459c6726be514b3808485216d09e6c39afa87c914a2169aae88581de0069ae60259a760e583c66a49b22357a19d216e1f20069ae623281de0259a760ba98fa63f878653c83960f19a926c88d5e8719a52149810a11690e64a4916680386a2216600f53c960a0e1873600e80da03596461918c0a3c08bc5452e1c26bea1f20069ae66c388ca42781de0e385ee0c190ae42c928e4a490c6438914a1d2a03a1a886ae6ab9a921e1a00e5749b2a1498d6a694a21f0338389870dafa87c801a6b99b0e232909e077962e1e19aae870838e885c30642b90b24a39292431914a80e61c30069ae623281de87c962e1e19aae0259a7653da1c20e584866a48cca86761f3025a21669d61c3232809669d94f658b83961e19a921549aad867c55212080360e06147045848180ed09e6c381de0069ae663f86d6120848600d802a01080460488cd638086466949b2a1a8822e14f874a80e95d22049415427c01a6b9809669d867e1a0a1c123fc6f235783fe158837d077c8fe0774f273e58f25323cde642748ff1259afa0069ae60259a7619c88fe6a483960c190b24a4914a85185226ca9b320259a7619c88f61d38f9e32361471259afa6b9809669d86720e5830642b928e851909e8679b2a839cd42323ceba6c848ff0069ae60259a766be867212582ea17f88fe0f19b22357a1c63239a526c3810a149a0e523fc01a6b9809669d8672125830642b90b24a39292438914a87c88fe158856a88748ff0259a760ba88fe0df803a0338cce35a86466949b2a1df810a379852e11a62436ca9a5288ecde614b810a11861f30069ae60259a7619c86a21bc874a2329b0d23fc8fe0069ae60259a7619c830642b928e43883820de8d6a1bca21d871c56635783fe83d48ff0069ae60259a760e383c623f8381851cde23799b263ac9b290c1c09669d82ea0c160e723287868514f2b02a851e0ba8f2a0d28c9e32a830a891915d3cac2ea43190ca4a3929242b90e60c28ca245743070c28f2a0c18d026cba1926c960c70c89b2d572c1d618d515f042851e118509f1488d468674c8f15886f20df48d73008dd23f647ff03683811f1c2ea0e585360d146d70259a7615485566a49b0e0e5a1f1077c4c66ab401b077875600641c7048a241006dafa07786d26a486ce6c381c618c86da1b586a2006809669d87c63239aae1ff849612f9b260458df6122855e2354a7b4a390ae0c447ff025a0c66be877e1ff809669d9a5e018a0c60ba98fa63f8a79323c09669d9a5e018a0c66be82ea63e98fe129a1c64a390ae29ec31688e8d0a6c8909e6cb47c70068c8e1388c8e6be81c60259a7663e98fe8949b161f19aae12998fe63e801a0718c8e8949b161f19aae07786d26a486ce6c3a0e66be86a21df809669d82ea871928e42b8a7a897a23a3429b226cb842a5724a7b0259a760ba800611690e62a39292459915d1f1c08e1f187ca29ea082407625f6be809669d82ea63e98fe0c5830e88e868e))) (q (q (ReplayFast.packedGroup 6 0xab4eeb11f8ce1376c36e1c64caf08181fa0134ca72658a2d323c9da29ed1d2293d2964674a3330287722334987222823e80d48cf0898269200cf6631d8da6338900639d904d1ffc22e09a47f33cc8f3a33847bb48390a91acd20a48392891a9d29e45b4627089a035188ca4e313461f31ba0cd0c3c06a0c3450f2fa8b65140c116160a0e111acd7235b8bc5117d00a116cf7e41443538928efe0128ce1072cd7241d40532f18d721ff401f33280170308381003c09669d801e6afa19a0079abe014846a0039b0e6be88ce0059a9207284ee0069ad60259a760ba85020d487f6456928e438845e11643530ba8ca232c8351140c01e6af80520039b0e6be88ce072a162448446b014800e6c3801e6af9afa23381ca863445b6ab857e87940530069ad6025805269d40170079abe0259a760e4801a6b5800e6c386b207284ee0baa0c642b928e431911a0d0801618743530c5800a18a4307346a09a375430342d92724908e19072c00e6c3801a1409ad5007c00e6c384ee0069ad60259a760ba83026cb866a3428eee007877e1e59aae15685521579a526a49b2a02a86b2351835243190ca4a3929242b911e189800a8848315007c01a6b583026cb8eee0259a76342866a13b82ea0c19aae0729a9215a85661169b2a694810a11a90ea49c90b6448921a18a800a007831632d84aa34f850d072c3066ab801a6b583026cb8eee0259a7619a800e6c384ee0ba86b2188912649690d243b86a669485766ca8de635181c91a9c10a02aa24e11a43070069ad60c09b2e3bb809669d866a0039b0e13b82ea15685521579a526a49b2a1ac80aa351862284a83510c0c09669d83060c08d0233d850f8969b250c1c00e6c384ee0069ad60259a760ba8caa1169a921ac83066ca855e15d9aae694879602a83524329292439a2566be43070069ad60039b0e0c185031e09af90c1c4ee0259a760ba845a6a48caa0069ad60039b0e1ac8de66ab855a69480aa0d490ca4a4911e32c8305116c55215aa1fe6ab43030039b0e0069ad60c0845a1a886b21a99a926b9856a0fd9b2a34f9b2217d8501116c45a6ca856a8399a91116ccae0039b0e13b801a6b5809669d82ea3519a9215485666ab9a521e5810a11a90ea49c91220c1c05218843030c09b2611683066ca445b0039b0e13b801a6b5809669d82ea157856a15d9aae6a49a5214386b202a90ea41e83510c1c3026c9800e6c384ee0069ad60259a760ba845a4a490e61439aae15685526949a9202a86b20d490ce49c92560c1450f0ba879612aa1ad116c00e6c384ee494830707b9b310c0e1923b19b226be800e6c3801a6b5809669d82ea19683021299aae15685526949a9202a86b20e78a3288f83110c0c01a6b5809669d865a0039b0e1e084ee0ba831642b928e43190e211787f26ab9a9215686b28759a51072c3520048469003c09669d81ca6aba21a00341cb0c1809669d855615e9abe0e49a91003c3060259a760ba800e49c90ea1169abe0e49a921658592890400f0c1838e13b801a6b5809669d82ea42d90ce48681ca0c0856215b85726a49a526ca83960e780aa3798d466b99b220d4891a1a8800e1409b2d003c2ea19a8eee0038315140cfc21de4303072912242d83060259a760ba9abe0ed83926b99a9216585926ca9a5288e90f245a924a842801a6b5809669d82ea0c09b2e19a8eee0c5800a14343030259a760baa1923cb8315072d1220c1801a6b5809669d82ea32983021409a5e072850f86e8629140c09669d8d0a6cb8d026c98d0e6c5808e2a3a0810c1c01a6b5809669d82ea1409a92158857a16585926af9aae6ca9a52126a23a43a927242d8305140dafa1409aae0069ad60259a7619684a61409aae0259a768318f2a42b9a524a3859e3239b29003c00e32d45030069ad60259a76155858a6af9b2a351a1fa431928e42ba19a0069ad60259a760c1e0c6014c65a6be401b0259a760ba801a6b980526af83b60c1909e261880242b928e43185026a4850e1ee9b0e29e9aae161a1d26944a7b1ee9b0e14385026a48306427898620090ae4a3801a6b9809669d80526af83b63238f2a883450f0069ae60259a760149abe0ed850210d850e82a83064279509143ca7a69485026a48306427898620090ae4a3924e431801a6b9809669d80526af83b60ba850e0489b0e124a0463769b2a1428d46444834639988c61a8a14129ec5026a48306427898620090ae4a390c60069ae60259a760149abe0ed82ea1418f2a02a9aae0d28d466ca811681145030c1909e261880242e925a49b90ae4a390e20149abe0069ae60259a760ba87ba6c386f214098fa3baa16e29e84926949aae042a23a1189b2a3288cb235a838a00e86463bf9b323c99b2d63ec7ba6c38306427898620090ae4a390e20259a760ba857a16585928909aad29ec0ce23f844a0de498701489866af47bb0069ae60149abe2368306427809669d83b60ba8a7a13b87ba6ab91666c98d0212d85e21448309459cdf604584d6) (ReplayFast.packedGroup 6 0x467523733a95311edc4c61ed515f0bb915d485c3a669e520f0bda151321c3b282f43430bb834118ac2f618a434b0bb83490d1c2ee0d144630bc8461119c2f2119495324e8951255c93a255495b24e89592d6cb2e2d6430b0ba83090c5c2ea0c54aa73188aa52d5cb2e2d54b4f2cb8b4d317cc5e321503b31990390aecc6a0ae503f319903d40dcc6640d504731990452accc622ac4aaf3188aad2a8cc622a84aab3188aa90c4c2ea0c451e348391e147ad29247a51874a4918542cd29242c52134a4923d46cd26246c509b4989099437d2624374b8b4a08b8947dd28249f4ef34a58ef1479d29647951af4a591ad44ad29644a4c274a78c25454d29e45450f74a790f545ad16a49751f345a9235464d16a464509347d9091453d25a4534cb74a38cb547bd28e4934ef34998ef132dd21232d51eb4858cb5309d1ee30951e747c8c252e2d1e62e251e347a8b89465d1e22e2499346589918a1cd420d3c2ee0d362831ec848633584820108641834cefe834623b0a1a1d708982c9410cc664106163302a1d5832cff285847ff1d987fd143cb361434c9331d8c91341c066341609f0bca239814cc7a8275ad734ca0c969dcc76814497724f8975260c93e2604f0b2cf8f09078cb420784c9731b8c952d9cb362d94a532518a5125ec93e25e497f24f897d2b2cc722b24c9b31b8c9926bc94226b4acf31c8acd2b1cc722b14ad331c8ad12b5cc722b5505f31d905d413cc76413505731d9055025c09669d401b0069ad51f4c22e1f442d331e82d10b1cc7a0b142cb31e82c9414cc76414505b31d905980dcff280d627f21d9505494cf72494611f130a11d89ec04e32b822209961c32bea1c16c3cfd63f49b5e3d89b0d89dc28608f889e0b5cc7a0b5601f31ea01d89cc99a2f1550b2b68af62ba9652542965589bcc023718fcd0b3cc7a0b362232b68b1e2c4a22259449672cd8f4225950ef3d08f3643b626b3d38f52599960e899cff211662633c795f1897ce2e839625b2f08269895cc722658bc5894c6861a59cf9893c9f22f161ef222823e1c3518b87b9189293c98e81a89d229391ad891c33e77a6243184960d888e06a595621f1cd8f523ea621b2c28a9182ce0b224546a71a98915885cffa3fd8ce1884c33e76451a34a091a1883cce21fc8f623f361ff38fa1fd882ce5216861ff38b8ce187ecff222aa16187cceb63af9d9d4a6cfb249d92734a78c664a69039448d27244861eb3919029879cfee319883a3d79039875cf6e1d98fdd874c7363d48fb1870cd8a039894e276445b31e88a61164b532cb8b5186ecc6e3244b6b2fb8b6941fd316444402300891f641f61af3ffa1ad828cb3682861af225a161117cc76117619f0f69a81866c262099822e1de52ef26592ed864cbbe09951db48391d946dd29e46d618f213a141858cc768584b6b2cd8b6985bcd8a2f880e62638aee27561633a49055853ce464065b5f3da8da63f34b6375d9b5e14b9da1259c9662d8603731d8f6641446272268c761894b6b3cf8b69471cc7a80d517f3aa8fcd441d17e441513b319914244e920e4a091c64a98aaa3069045850c33e1b2612b2c4a055843d2aa43fd26243f60e34318fa9833c5f624860c72908c4d1c2c1fe01347071c18bc21c255073df89854fbc20a447c22e2fc8269261cc76447488f31e8985117c88e1174f273c9a0e1431cda249e4f274fb90c68038f25540c73e53fcf1e3ea54fb09f86c61e99136455d29645554f72cb894e2d354f301b814944cd29e44c54eb3a6a0e5431d0c631d8ff240894ea53f8c963248b9a3ab904d53bcfaa882913153ad4f683190c783895064fb90c65408bde53d828631e8c6683390c654094ee3d482263bba01e6af94fa53a880653c872a3c78fee3ea903a842d09e49d51df4a791de2e260e73dc8f7a33860cf833a0e353fa03b31ba039833d4f643195024189506831cff282a93ef0b793ed82acc764a288822f09051828cbf22da4c8b31b8b262fd8c8945ed17e45e54f753d8f260b693ed826d2aa470d2624704f273c994fe820cc7a80ecbfe324602f3d4872a80b4eeb8228ee9805c85e247600f0a190e16cccb3e3134eeb22187d61f686323ba5b2b806804d6c5cf6e3f55b0f36e8ce26b9ce2e3fe90196afcc7a219a0356a4c68e73d5a5f4a09139694cf6a3d88ce163fcffe40758fb4a791321b146a71a99299542ca424bbce8e2b1528b31d8882807526f401900233852532cf90023c2524b14b9ed1486cb362da520b2cd8b61474d20e482519f08e899e2f1480336e8801451ce9a3a78ce1444cf6631d8f323ce8ff244451273d98c76220911f3fc9051446c6127c2511341390ef39d8e8233850e73028269431d0c64bb8c7a0a1a0a20ab94fe0b994f631e8c0a1dc8226827827204380ba32b50e331e887208f82c91ffcc0a1ff50d345f9145433cc023718fdd431d3ee82982de53f50b737d848942ad1fa427d29e4a650773ff8f2f39190213cacc663d7882240e4f270b994f53bbc20a)) (q (ReplayFast.packedGroup 6 0x45491323c98af68a2962e4c187fe57c960e1c986122988f323ce911218e832a25d96667be9ce220e8f5e3f086c20e79f2d298e28a58b95f21ff960e1848c0a596964e594894e45f902a5998e1238f8fee20e8a620ca89763079d4a715868a1e9401b596a34e3c39ae63c9964e596a26a5948af68a2962e4c18c0a1ff9b5e57c960e18480e640a8e3e338a2163d88f0a3f386363b0803a00b8102006635f021897989ae26a8cc966241896668d6cff23cb633330287768969add89ace462c08c522f38f26039a332598906236296663fc901a3c395f28b18742252a04a595a16e46992863eb82de89a94258cce28a4c18c0a1ffa1ea3cc863a8cc82260a1a05209981e202e810e04f804d8d5cc0a1dd9b0d8d4c08634b89818d2ce523a3965626392ed6b7cc0a37287763f742433a7964e597965a3148bce09081e66b796628d28b5636891fe2c08c5d8d2e26259662a33148bce2bd894e8a85adf079964e5968c522f39ade3c38f3a2d58da247f8c5e2ba8af65959652391a04a02389816b7cc0a4c181fa63f9b0e57c962e1dd82521d98f26583863618480e66b7633f059817201342433a7964e597965a3148bce09096522bd894e31791fe3688b4e8d3965a3a7964e0909652253965e3148bce2bd8c5e47f8da22d38f0e47e909e30287fe583a28a58ba1e6599917f3fc8f66413917e40642433a7964e5978b023918e9e593965e5968c522f38c5e47e91fe480909e36891f6468a3522d3894a8129656263a34a598a33e09880e22758d8a3c980ee2f38c5231791fa427a33604c82de509a23a8148242062634b4c187fe8d2960e4449666879a28a58b6353597965a2f38c5231791fa4278f0e8d2a34f8989661874cd8a874634b39187fe406960e3ff8ff258ba1e6599634781d82ad812cb0e812633f1c78fb63ea8d8a3d48f261d7960d070c0e207063233fca2233d9904d884cf525835b2f34da1713a7d65e59693066cb80fa03f80f23c9a07688896628cf82460948cae57c874204c96522bf8e9e41882de599942687ea322575860a0de960e172a2118cfe3464c1a07630181320138222078826a1de86ce88ea331888c0fa03c80fe8cf8252888633f4c1a28a8cfa347052810e8cca343089a0518cfcdc6858a0763918b1e04c8ed23b9804e18282220788e8a39f863a1fc8f0289b62234c18dc63f490ce3cc8f3a3daa216338a11b38b90216cbd65a3148bce4c19b2e373a33e07995f284696528888ada2c4965628ea3425988f1e3a78b5641891ce599913246d82de5098286089a23a81486268c88806053962e5839ffa80b63433018776433a3272f08271888d3066cb8dce596a33e846965208181e63018c522f38a2e289898a265894a85c96562d48e3e2b88a3a47391b62a88e523b4611b2c7a119481d1c24815d5708982716cbcc065968c522f38f268c9a33e08195f20c99b2e2b69d565988e9e41896660b794260a182268c8877a09c5d570798c063148bce4c18dc67558a2a2528b5247591b28885ffb2e08aa5755c2062ee8ba22eb899e266a26e32ba0763ce87f288586216cbc1e65948c065968c522f393068d096621d08f1e2d591ce36891b649e9b2e35e8dbe36a8fae85ca2163d28b7e3d38a22599899641396563948ae24bb5b2f5948c0628b8a262658fe25958ae26cb9d560f29ff98d0cdc628b8a262ee8fe289b633f301a33b8cd82658c9cf2659693062c7a33a07995f28468d7a36f8daa371a2165988f1e1d08b564738da2064927a3eb8f4a2e18f4e3d49666583a26a413845e4148e925098e8e58b8806575965609f81620ae611b846a3258cecb1e30182662ef8a2e371a1998cdc2268ccc2de509632f0438cad8cac16a05d8cad8c9c13232b627b08aa2793a7cbce079a25257c4e9b3a78e9a1fc632322982c98c7cb363138b660218a7e8b6631b47092aa410631732e8cce3d14c8f2538c5a3238b518c4e0e22d5630f01fa2d98c2c08625f63073c1a0098b2e2ca4aa630305da0518bfc10e05262fb4a8a2f73688b558aecb128ae62f308fa0518bbc3663e08d758bae21631362e72e18fa98b8cbba3f762df30690358b6e01a05262d72918e7a2b162d33778cea3658e1e8b3d21248962cb4708aa98b1c9da29eca7a2d362c32e089d18afcfee3d3906240e4abf37f8abe29462bb2658ac98ade21640762b32638aa5090c8aa2278892599960e879962d08dc24208d606f81b8b4d8abe09a2a862ab46c91d5894cc523c7a2518a9caae826903d870e1c281462a32d4a29f36891fe317629b08c804d8a5cd2e25f50c74318b4d8a4ca422b1628f2fe8c998a2c2920ab6253317a06e2d561c30538aa5863cfee40e6153346897d82fc3561c560273fc904d69ed0ee41352ef28e8aa14a7c08e25f52970d587054a4cd1a25d528f2658a1d4a0c07201e8b6549fc242499c0c62f1423708d804d46ad1b646a52632f4a1c1497cf5e86341ef34f81ed496c722809524f1a4a25148fcb124bb430f343830d467cc7a) (ReplayFast.packedGroup 6 0x927c55e452638b8e28fb1926d6ca1149765925c3b2718648b16e9c857a7c4120c95e2f09fa3ea20da489780de0278b9e9e1269ce978bc4a212a9cb1780de2e78084b672254a70b794a5924cd2a0ca648f00ca0e5922d136455879d921ce3e3d09019920c60624a636b373a369863cf4e863647f3158c5d91ec17605a804d91dcb2a91ccee62ad8ed591bc08a0248b6591acb1e3918ee5261c9864158e768394a6b29a91fd919cbe686e49db25289d9918c2d23118bbe2b54e3b38e9021917c63a3c18f02414645b11b84e9915c35e35d64532fa8a2d913c07e0218b65912c07e8fb62af397898e28ea2ae41164478859021910cff25999a7b4088ff25949a7990fcdce28b63071f6a3061f3608790682d20b3823a821643b83990598e9c0828e96437043818953ad05253a905590ccd9690bd1f2430642b3fb9271909e36e40764232e78bbe28a641f3358f45434e1e6434a3718edc0828ed641b0a582320b2641758b8951904de261269e95903c836086a3ea09f91421ee82b9902ca3a2aa640739290218a6c23a8a65c231969c21900c88241463ff05f82cd8fac21a8fa63fb0a28a5231363f73fc904e3ab90218fcc28a0ab63ef0a182ad29bcc5a2538a6d8fac83680b637b2d5a37a1a763e75bd90625bf63e3408902a8f7cff63d163db12684b612c9e4d8f5c4a612a9ecd8f4e3d2215884252163d351288465b563cf8f2883a214944d8f2c84a20c884e52a63c7023a1718f0d0428428fb142ad04242a8c5d356cc5a2d54d573568d562f163bb8ee8ac98efcc522d563bb1678ac58ede3a6408902a3fda3b334c8f4529ad1ae29a62c3345a2c18ebc2f2126830d7cdc4a612c9e216a4df368eb9a927c663af198866a74c5f3775c9f367f4639f391a39d8eacf5e49cd27231763a734a84e60cd63a331e8c76230639f39281498e6cc528c463972f58f1e316a3118e4cffe1f5638f2538b518e2c6b231763873d38f5260160931f5a0921f363832c58c958dfc4d642d59ff65b9a3619699fd7cdc65a7cd50d343492b18ded1da44b63772c88c958dcc83a80b636f31282ad8dac9962c48a2d25ac0fe1d7822e81c450f25a821214363674218e1d8d8ce92416634f391a0498d2c75a8cecf6e433527349c91f98cdce462a4632b3008dc6287402300890be8015b171d69b158b0cd1240a62ab3fb884240e626b8849029833c86e833626319487a55a2d68a4189685897ce96890cb0e2b362133b18fd159acafe2c0966982bc63e010802e0525f2f5998ff24088d2231d829221a9a762618dea2e9a17a8395b5f17d886224851eb3a38ac5264cf4e3ea40af47a80ae26456673fc901d598cd223d1565f3488dea338447f11f87d9593c3ba7ae562f46490c1583cdca3f455f33d4872a3eb55d70a6816a0b1401b80e8019542c15a8ac4a6f2d3a2aa29b5307316a06a8aa8b4d46ad1aa29a50ef2e292a5006c01a5428bf259793060828b6a4869662418966631d8ff243b904e2f08f7e099826a4a0877a8c7824281d550b0068bf2597820a542a33609a550b0068bf2082921a3c38b66252a28a58ba0ae593965e4c19f2e6d796622f795f21c7875e575960e49d92863d4861244c909e469a1e65998c763fc90ee41390562f08bba201826654286c6038a2c182bdf2e03f965e0068bf2082a3397cbc01a57c8bf25978f260828b6a2d9921a598a19a2528f0e2f787420389f2e5938d8a2c0a0ad7cbc01a2fc820a2daa19a4a0930603c9efb81d8eed752c22a0405ce33919c5738f897d6d7cf3e8d5565b1ca8fa9575c71e1d7a2123ea54272658ac53a7c22e09c424303b822a099401b00681e60908e9e593965e5968c522f393066d78b5647391b67159426188966241896663fc95d66b6d04e595d022594ce3e89746230818c0a8d587766b78f3a2f08ba62ec8f6a09c87f288580ee32ba0761885427715965a31481e62f39b5e2d58da249e91ce46d95f25938f2650996624188d8a1d096663eb8ff25758f4a41354273c9965a31481e62f39b5e2d59c5647591a657c81fa5939306302965630e8c2e3fd8ffa3ff962e1909426594894e039a3366b689d21fc898a3da8bc5309ca3a30954273fd81fa3ff864258b8ffa30b8c3a30295f24c180e60b7a336509a0526b687f23da81322f180d232b5adb30293066c382521d9a2426b65c572c0964d595d65a31481e62f39b5e2d591d6469964e4c18f2e594894e03982de27494262638226814a32a5955b5f57c965a4c18f0e3c798fe5988c0a6c39b5e1d995ca715a21638f9029715dae64068e3e3388f623c255d73948e8e3a49656575898e45fc15e2ab401b0908e9e006965d298cb9a2f08265006d64e5968c522f3a28a58ba26a5948af6253801a8cc966241896663fca2622d391ce475913246d91a68d2904e4158b9a2f08f7e201826657c960e038a2c280b401b596964e89a96522538c522f38f260068b4e47591a629892625984a63596964e89a96522538c522f3801a2d391d646c91ce)))) (q (q (q (ReplayFast.packedGroup 6 0x48fcc7648f430f0ba830d6afc2266af49672fa8965983cfee205a60b3d39039442cb3644260e38388b4d2a8caea2638aa12afcc4e0498abd981c29e0b166032ce89423028f662f165ff2e6871197ee3e24af621b24f894688665f70e1921597cc7723d9a4e9978cf4e90a63e3978893e925a3e197bc4120cb63e300c8046331a39e8f85ac331290216a5cc5249c52176989ac24859c760ee9a95978e5e297ac77224c65e30aca5e24088c2e3ff8ff21dc9b62249a5e717d88c1978c032011a39d29bcafa29b65df00c80463ffa39e40865db8df8929975e4b613a65d33ff902180acc0624f8942373a029973c60624c65cb1808931971c9462cea5c30a48ffe31353c37b09bba13e9e414edcb0e8cd53b32b69b8e8cd93b22b88af64ed53b34f08aea4ec633724f89468cd64972fca49596fcff231da5bb2518b3a96dc286313632b3018a214fae32a41b906a4fa632b4ea90624eb51eb251894247a5ac36989ac2731839a7675b8f24f89428ca5b633028b3a2508f6e08b8bc56d2db8e6d883926d265b30aa8c4d96bd0227c4c7d6742e37e1f75cef73b9f12742865a7d35f13193864a74a5cef73b9efe19c9f1196ac86224a65a74e6894e4e8658b12d84aa7a99e32393c11639364db2f38c5d4a3cb124a34c230d588861c547a32d789811e7c7a2308879d668cd5237e8ce1324cbfe32455db056815657659930488e02936593b664a58a66884b264e658b127a589664d9d665084a6664637f045a37e2189165689c02667bc036052596b689996a12c84be67b596b65084ba65a61e30218d2687865a361899f32be984d65bd96e68d84b267c5a0f6559a0e12c99dd678d9e2657659f3a28e7e338659b22e83561c4659731c8c7a009802a06565935c1970e4189709690c52e690657b397987164ac1623979929662c1168df4c870bb8c85641d98a65b839a6415a1730c8c2e31d8c7a1f587de1b7a579678d9e212c9a1590be42e364658f1238cda013658b1269951961e58623e890267c6587675891268d5a2768999d612d9951960c6de95fcd5e0df656b347a56995ec57a22f656b10880760cb6523102a569673cbb231d8bb631ea52163bd1ee48858eb35a8385637d8ee63799420f098e9637c3ce0ed98dd63bd9ce65283ba63b657728581010dcccd20dc804d95ccd5e0e1656f03080ba169597f94a94c565ec8465f4593364c99ce650839665e593395b99320ed997d95bc3a20e4994995acd5e0308385959cde2118656331e96fe95888562109499958cc7631e94c620f9821835e0d6827655f35a837d947c0ce0de56ff94796fd638d8e265e98ea0e69941638d8e20e483a663758e363883ba64c57030569701956cdde38756ff31d8c7a95696fe20b944d956cc7631e88122059459955ca9a80f598365499d60e49981954c07204046c31b0a55a95599ce0e583c2954655b1b0838e650994a0e883ce64c99e663765570e383920ed83ba65f99e663b65530e386c265e99e663a654f0308379679c0c2661cd5e0e05963679996264c83be66159630ea839265859e765099e60e79979670cc2e90153fb4fe9412212955d4fec85621393f9501c15e0559405645e54e645853e670654f14a852664a654b31d8c7a1ec88b9951c82e2088816521654311b87dd94fc38200f8ce194ec3761c46537214883a526653331d8c7a5bb9452211970d94bc0a2941652b20d9821949cd6a0e0652322e88b61588711947cc7631e882a209880e52a651b028834d945c9ca36564ef31c8c7a043a4ed90cccf634fa4320c2651334f8d95943c0aa14ea505465cef2465650b544952e21193f1941cd460d2650356595922b8958d93fc10e06164fb0d2a4f7365a4f347c90d993bc0ba0615a0b35aa0f51b0c6c268299ce0ef994993acc0a3f74b8719d867e74b46c31b099e60f199411b0c3b60f499611afc6c22e186bd939c12215f8489938c05a80140db03680ce2b244cb37d84ca07164df8408e1d936c58e1224c9f3278caa3875c1b9369c1a1a29cd5936c65e1969be9935ce5e40f64d32638aea2a964cf19f865272c46f707686f618f4bef2fb8f3e48264cb3a189a22b164c72828d1a01e898129bcbd229b64c33448d223f364bf2f68aea31741d3074811e01364bb4aa92ae47091d22a88b6e31764b7045849192cc07a3468a0a25f515b3fc915a40864af1578489456cff24569055925c20a2d95a873498d2e40a5a636a183be0ea83d66985a8792583ca0e79a85925e49669a64ab92a9e4a748849a7b264ab92a849e12c9c9d92adcc61299e15929ce021b55cbf0758645458ddde71d84a6762515b3ac8929448c39e0ea9cb932ccff24084ca30cf8f251fdde0e72f84a67af462b18a87f674f84ba74547f712c84b67df462b72f9ede12f9ebd002ccf6002446777485266d9400b1e387f60029162456a0fe84c83160018465002ccb2328878e1fd916283f91220c5800a18a5647580861259164a320d88325115dcf719a3a6773648b114a489) (ReplayFast.packedGroup 6 0x63f51e33fca64659490193eccff29014f1b47091d531acc6a606882e60e4c6b20488466214a5b7d4868a7434a3f7069cfa7bd866670c40af80e80ad239c46a0e1461b3348cde3e1a66d0bcc28e30f822e99b927e32b40af29688e607e80ae0a498fe3ffa24a96b40af239820608281e62968f8a02b96664568ff221f90223488e4a0cd8f463338ef64138eb23aa89321da82520df9216805954102bcc6a0aca3869bfa68a241871e1daa75a9d5827e3fba60a4a892a64ab915647d9a5e1ee82f27db89b289697ba4d697522cb8bd629e821a1b1a21e3ec8a3a28f91e20ae861a3c68d7e02b625b8e5a3ea5ff5f6f8e1a6da3ea8fb29c88c8f3629795241c9269798931239c2ae312901e4088d220a38a563928e2e7db8906301814a01b808692388e64138eae2884907295a25a7db915a246887e0ab8c4a4088e4a8e9901e348876a0a3a28a2968f8a8c2a4963d18cce3758c8e5ee95422419795323c14a323a01755a952655581569035f6f0ab8c4a4088e4a8a291668e9901e3488a56896876a0a3828a296a3e29bfa756805891a7db8c06986804e01b80862398a2a3b08a217dbca563e2a30a9258f463338dd67db60177999d469bea7197dbcc4a30c8c3e295a2da323c02601ba5f5296e75e29587568968206079893216d892621ba0164fba27e08b8c6a18083267db97ba5f295425d996ca3168f4e09f8fee055a2aa3238bd64a892aa5e58da229e909a81c8b5229681c1323c0e62be8d8a3235f6f079a2fa1d09f56744868e1969f6e86f9f059d7c756973625b24c82620aba25a01b8c32312a2da13890219d6d7668e598319a2e68a5f262fb57095ba55a8bd6316a2f99d5d56a555821a55095c243495559c8cf1e9c8821a5ff66179258bf20828eee985893e143a61a81d6753550a74f1cd97519d2cbd68c4674700981499d0c10e9cc673f104a6e59cec22201367371369e9d9a2e386633a68a601673302e81818d8c87e8d8672f1c587063dd86419bcc20a925876a09880fe01ea6656cbc76a9bc40930249b2d9cac1e68a267273ab904d0bdcf4e3fb88464a642f30bc82f61eb67233c798ce60c90d25ff671f022a12d9c6df8a12995fd9c5d93a80667133fe848d9c3c37a0df80d611a670b3ffa5ad9c1c12a124670312c9d6d85dc62e85d66ff9bf884620d98059bfd83a21497d59bedf8a714868a75166f71979f05854c9fa854601334da01117bc5ee24766f317e89319bbc99e03d8a299bac15a2a966e734c84da0ca66e334b808685c505b3df90599b7cb9231366db2f58be262666d7397815e902647f2b8a47d064c1920ae66d311d87d99b3cd320cc66cb9b2884621596f59b2d83a20f97399b1e01a8e766c37969e2212c9cad9afc9a62b566bb18089299adde9e74c636f8db9021431cd8a316894e431417b05e804d69dc86a69d66b331182ad9abce3e8c266ab2f78c563c7a06d9a9c45279665632c4a5619a8c99a35d669f21092719a6c5f624a5adb3a38ff26b6662b2c4a6299a5cafe49c41cf0a1a01e0b3810e07366930db8d75596cf52596668f030810181bcaf6253a06e317626335694fe19da2618bec8463d38fee3c7a2fa40e54ef1ca94ed9a2c72a8e560171d582923ffa28a217a01608187da9a1c11613181499a0cf0e99fcbf2984667b3c78b5599dc87e45647ab11487a9951c84690a54f73c794f5950d282099627b89e82715f6c81e20497d9525e54652594a9817c02600a8181084c2923ffa541080c202084804d816c292221a05d541c8a25415e1b732a3ce7865b8b0a4a0596d5dbc66d584a66e266731238cbe0cd666f2508b3a2f163fb0108b428fe50c72f590c599ac56a158905d999e4962fca296984627b2e7a279998c5561548715997ccbe3328dd597fc222078625b2e38baa09a61932e6a2597aec22a0375eab924832a34c9019241c94e3629ff123ec22e97f8271239cb9686448df23788f22419ed9237deba23e9f55234c8d223c88de2419ebd234c8d27aa88fa7ce48d323988d27a954972049495996ca2e2888d1a85c66572fca615994c2e65ee664f02ea64b01b8101991cff23a4904d990cc06099826a03f877998fc2da0b994dd53fcbd653f663b0b682e651e6637301a49608289fe0996633301a49608289e6099662f9838fee1f886124a891561e94a7b2cb8c5a47949cf29e89cd3e9cfa62dc8fb598ace96509662749d909e9836623410a09a90250c74318fb553bcf5253ba3e9987c75e09c60bf2288f7e08b875e82f661b08a80f20996617925a6123d0a309838cbe2316894e3c7a0e1984c20a486489322491c5907ccbe90765633a5a05594dc23e227a01d94cc5da1f989158e3cc5a8e341cf08e81ce0135497202881652564330efa43178bc61278b62532f7a251323cbd232363d7208a5358f4e56294c423308c82c52e1c6862e163cf126a3d53bce3d240ba3cd2cccb323bc660f419a60d980cc7698064db314a4d91e8cd2e1e8656313ba56192bce0292b5e9f01d9e9d)) (q (ReplayFast.packedGroup 6 0x3fca5f23b190219f9c77224c85f618089269f7a5d29f967ef8fb8226081a7d99eac86e217a7a99dfc26209c82062ea8bb608aa77d742c29274265bb31ea5b976bc7260cf861276b54ab0b794a99fac7ea18482fe73667e79ea88c19f8c7722498932302876e17da7de974a7aa2308226814a64e09c67df1dc893289a90163918ec69eb8ba62eca30e86467b746d909e9ed53ef1d593ed0a2cc4a0a2a7199f6c2868bf82c59f5c33e15256633da8f6233887f259867d33a3a3212b3cac62b389a60604fd73028fd59f3c0aa14183499f2dcb674083aa71967c70a182cd9f0cf5e1b267bf38184859eec5ea9678ed5850c22681c51e73d7906a49c4b7b3d487368504a9f2de8a9e479505f3df905d9edcaae2aa8b7e8b7445f1178f7e1248e0641367b32718951134c4d284b5c3718d863a00e8cce0e2476f1dba5cd6fadc3270d868e6fa67af1dca4e99eac772302822e1f487fe3dba1626c5a1be10b99e61c467a73d99add122ce0a12267a341895e59c1c2de50566db22091598efc96a3c960930a48132051a0915f6cb1e3718e463b454975f6949518bcbce8ef42a30a8862d986cbde9b6638f2f4a38d8f4cc0698656ff5bfa3d108cc29608c6333382a705188c6228cc400b19680098abcade8ab639b2f5a3998b1cbd28b14a4f2b78a4d8d8cf668d862e32e5a2e188bcffe0a4a22d9e7c20a2da4c232218c221c5836a040679b3448d523384db336c8fdd85dc63285d67832f3a7819e5ce529ca679300f804625081822b2566336e8fd1478cf0e478527f0a48ff231da5c649f966199ecbde99e6763221a7623ba678f2ef87159e1cdbe9e1678b02082b15f4c83e5f4678736a8ce185ecb3a85e67833c3a3bd9dfe076313677b2bc98457f1dfc679584a27b567773318cde3d167731d78c219dbce462c78a919dacb3e3d1462f18ba5fd596cf1e596667b314a6799d9c5da1778f2588bcb3688ba495890cdce2874a43290a241831cc72831497325c8b6598aca4298a625f290a25d05eca8a2a08ac505bc16e05e67630db85ad9d6d18648967572e08aad9caca422c194258b5e2c23b5604b2c38a429328c72265a2d69ca8e42258a0499cacce28229b317dbc452151566363fa5c63ec90223e98e3e3338b3e3bf9f6e8234fa7408966240746b33c7a4da1ac8fa59c8db22753839a77e5ebb0da9eb99c6cbaa08a9b299bfc9a22f163272e6a325376c88637664873fca48626166fb349a17194ad4ee94a97e99a2c05a34083111e8c08e1e8482720788255e9d7a68a897c18a5d16a436521b2d9a296486665702b95a54a6cf4e4a6663702283258bdcf1e8bd610b84294fd5f6c82e5f666330e9a52d984da8685c65f7022a6cd853cff2853659b0338385850c21a212a1413e9c7423e965630bf9cf98c4c0ba01361d32f8a1d18b9ca868d76263966870d838ccc6013482720996d5294e01a2945efb033818165ec2923bb4fa73628fa5542c95e92554f745a90c12ddcb768b954ef214997902be03a02b50c728ea25902bc2da02b4fb72f58c5a2d34fab1d79541259ce8e3a497291e9c0fe8da42f73e0a2710acc4ce86240af02b82f61e989663ff93a60aca1ae3ec90c64089ada5c1818e00696521709b9e3ac904d259c0ae1e982922598fb5276c4968b649673ea82f625a8c5a2f580ae6218f4e0bd8c065df89661e995821d089d9431c14e055815a5c1a56261b4fab02b98860bd8c065df89661e982925f88faa3edceee61d4fab1ca8f4e2f58c5a276e72a8c447a702b82f630193a61e99efa61d47a702b82f6301977e259981a2f587a653b97e11e9c0ae5df87a60bd896a02b977e5608fb200682fe1758f7e3fc90527aa88a21829cd11e9c0ae0bd8c06259981a6218c6a1e949673c38f1e98498751e9cfee98292a647d92a236891563d3827e0bd80ae1e998762f5a2611e9cfee98292a6697a3ea5f8822e4ab87ba47d8f4e09f8c064e9820a984896681e8f3656087423ea8b760ae814e055815a98ca6365c1986e9678ad10bdc0ae6138be24e98a565df82f69959876316894e3c78b4e47391b65429ada61b42f702b984e2be8be229598863d382f60a48ffe9959876316894e3c787a68388b4e276986e1c7872a47391d65608c725f8909e46c822e2998c1a28da60a31388562e98c225c142f702b98866138be2295981a31a8fee0bda60a36292a24a995823689a5e8fa97e297d987631694f5276cafa2f887420398d8a4318fb661d928692591a627665f72fc820a999928297949773498975979c22e1d7826d96bceaa406648f99188ae41462fb56087425df607b08b80fe1d7a0797bec20a143a61a7be47a73168ae628e894e54291ba46b8a650bdcf4e09f88463fb82f698292a24a9915647d8fa219e86561e9606b2b9a069896cae62a9550b2be8a3a54241f325081f1887c12e08d60bb3df904d805c49a74c5f6f82e8275706cf521cc8fa963ed27618398f969ec82e2099739595cf7a417535b3fc9656991527f3ff9a7a) (ReplayFast.packedGroup 6 0x3ffa2d90f8c3e25b88f52086a86a17e8f0e24688064d092865cc8bd63eb927644c86c618392fe5db52872fc820a8a2a4963bb826209aa3a201e82890f8e86a17e8f0e21d973a3d383e23eb8bd64fb97310f8e86a18095de181952608b891a16d92864379bea5c6a07203883e16fad28643786025778606549a86a16d80e60f8c3e20bf96c90a6c29a0b1524f4938f9e3e59fb9493dfd23e69fbd17ec91a5b29c32a1d9cd617e8a5b6fa924e29645fb17ea86d735e3a640a5c332469c3240a84de9c79e9e0985c335b2891a8baa83a198867a1bdc68e73545fb5b2891a3f49ef657785fa5499c321bda7aa3f596e28c9872603890fa89aa863198a2e989adf026b3868e43e9cd51bdc91a89aa8761bd90e570cd6ca2469c327bd95de1379029a0ed6ca2468656a1e5ef72468fd25b28496a0ea13e70ce872a1e9c32a1d86577bd86561a09cd97bddcfa19a9ef570cc91aa189c31a1ec91a5b2a872712a2eaa1de26aa1968732e1924e7d4683b1fa98fe5bd626b18095de89aa83a5bd87ea5b2683b3bf98fd89acefe89aa83aa1bd736a1ad6ca1d08606549683b5cd891a20185b6a0e9f523e4a86a7d1626b2468efe89a686b3b19029a19c1d6802885e190686324682621ffa1925b8a4ea1c9842e549685f013a6d30a9a6d18b1c94e8b1685b1428e69981c22698162cb397815e8b29035a15d1b642792ee2df9035a14c75a3db870da13c07e073684b21789257c4c2923ffa5d263f8f328029f11a11c87a9a6684321ba699a0fd6523aca025a0edf567b6891a7e261c32638a3a87068371028101200c802400a221235c776235683344498fda0bc56e1678ee1a0ae7b647e68277c69d3219387727d5682308a80f281c65b77f29d3212a9e59881cff231da0264158ba63dfa5b622b52834a09219050cd123f4413704d814201342cb08f82c9457e206457681f15f8d5e83d49833468981a06ca5e26f8951072cb9e1ba81c97c5cd027c5624f286a24d072c1ca0e180d62f168175f3978641b97c97c5c4be54ca1020c55d2f6138aee61b5c2b00d802a040466f19b9f16a05868e1969c2919be81aa079d2e19b9cd9a07c65e1a49cf1a06dbe66fb86626fe68177c59c1e19a9c497c5c6961a286667c55c43a05806201a9c41a05dbee0199d199ffc6ee94867fb02ea23a06167df09482ad9d5cd0a1a580620c4675333d83119c2c3960c450db43690f2004c34a0048461417c23e417a3ff31282d556ccbf6326559b30181f201380f2288556f21ea3fd503ccae8fb52ff0a4a70944ec0ba90d42970a595860b9a7510a5d2fe80e95be0b7940e803a23a0a1a3ee0899abe556880621e88820b181fa081810e55b952a571814e551804e3fb8f5e184829605d95b22bc8e5e411913a4aa86c6470a75546bc0ba9544297089871e4a295c63d78fee88e887a54a82264a295c64bfa08256fa052053a3ee07e8206043804e02e817681c95b25668af2397898e9fe904501cc87208fa1d61d5829601ca72e2e6a0f61c38cce1904a6746b8a65752c26a75282619d4e03a56f63eb08b820a2fc8286233a23a0b186ce227826695080ba9f760df12aa0dd2afcff22af904d76ac39a0ee9da9519e63a51982de5df5bff8faa7526ff865e73d67531a2865a70b63eb74c9c4e1999f198e2db0a2719f9d87cc99a28a61b7011803205260e334ba309773ca462b55da39039569766cbde8e25d7b86d83323478a295dbd6f68fa96c95d6cbd62f797b9074cf4e3d4975901cc27209a80ba01c81d1552e0e20cc50fb01da1d9153e23a9ffa00e6af887a220854e2468606180a80a43e976e4409d7a418975a5b4833e5525d7b5d496ca65dc33e550576f5db90629d4576f5d6873655251037719d7a12b84a677350fb57f86cb4189605153c88221e88069ff814e8039abe5db8e5215397ca5d696d23d49da265d854a44090fa320908a6979d9a2ada1f25ed8f9e2ab8b821b259770cf99765525da324c887a22096d21da85ca552454f3d390625d997525b28fee41192aa43f9da2153844e11495fe392a81324c902aa01c4ea1daa185768c33e55099771da89315dbc88221e88069ffa00e6af822631e89321c7876a5db90625d997525b295420cf85ca768997639797aea04a0b6392a80675d681340a8ed63b7a2c22c48dd63338d56a03cbf23d1576f05397ca5d6954a5db96d22f78f520cfa80e392902a3b58f0e35e8fae49d90f644c86be1729d961e38541a03d6d25db960611485ba75da80b0488481a01c45257f67ff803a7fea00c76a97367ff033837a164a2396a5d6c65ae8fee6a565432fc820e9504a672538a659fee09a2ab67f709f821a20d82b99fce1ae49f578b2bf8b025e2651733a8d4294567e333c8c86254918643267df043804e9cc829697f67079c195dd8bae2ea73c9f1619c9f018bae2ea74b864e7d462eb192865a74361431dc893218085f689a8f3a9fca7de9f8a7e640890ce8508c7a0a18226814a7ee30e8c423da80f290d93b68ba67f3))) (q (q (ReplayFast.packedGroup 6 0x473909e0b997768039abe5d397623d78fee87990464188e525f697b1566c1c25b1a2394d3c1fa08181325664bdb070a23a4d38bda5ed96c72208fa94d8c77609c4bdb070934e8fb8b0208297aa3148bda88e88060b997764d5e00e6af974e5d88f5e3fb9272418a1425ec534f8fb81fa0818226814814e88e88064d396c641a932e4d593624d2a33e5af536388e887a85096cd4d5d6c64d58aea263a3ee0798226814814e39793622ab8fe646e8da218b8f0e40756c74d3936743da2de80e8226814a14215397cd4d8d3564d38aea263a3ee0798226814814e88e880641a932e3978aae46e91c236892aa18b90463c38f4a3d793625e0a00e5d553638508fd61d997454d5d34e43da3ee0828226814814e88e88065f0906a4cb977a85097bd4d3d0f62baa3ee08281fa0818226814814e88e88064d3a4be9368c1230397c24d5a4d28cf91c25b192aa935534f43da3ee08281fa08181e6089a05288e82e605391fa46da4d23068aea47f8da24278bda201934e4d8887a4d2a33d4d3e4d64d3a7825f053633038c1a5af96d280392723d796b54d3e4d687a97a543de3ee081822681488033eca35a8bf454b47e91fe43d8da2152862e3948f0e20053475b38e5e5f348033028f662008fcd4cbd0622f78aea4a6a4d246d91c247e92aa3178c12982529b2f78f4e3068c0e49c52633c3a14d3eac2e65dd41c380e8226814a26a05a81c24d7940d070d366089a05205aa26a070906a418a3ee3eaa1424d28cad3ead36232b41c3070936640b8226814817e88e8faa49890e61dc9299498cfaa302932e89a8226814816a082936688e880632b93562f38c520b9934a49892722b68b026e3934d4cbc226814816a89a8c7a3d2a66e32b4fab32382e63ea529b8a288b13eac1c24d9902e089a05205aa26a05fa23a3ea88b24d28cae8a24fab089a05205aa26a3ea93625034fab3ea936688e8806498a60a4ab91d2089a05205aa26a936935650352636af9366089a05205aa26a3fb92993eac226814816a89a817e06f8faa4cb940d3eacb024d181c2498974a3018fa94d1dabe089a05205aa26a4a6d34650352632c08ada4d98226814814e88e880687992aa43f8faa2e58c065e281468a49f6e57d4fab4d981c240b8226814816a89a8c7a186940d323c20a8fb41c3a1d9366089a05205aa26a80e81c241a909a4d78cae1ff41c3070888e4d98226814816a89aa03a88e88060a192624d7976632b8fee1ff88ce09997c61c786ce3eaa3ea97f975a013929a03e8c8d498c2e6a1d41c3a1d9366089a05205aa26a80e8c0a42681c232b82e64d7509b41a90665f141c3302a87680e81c20b997c5070cc06a1da03a07082e65e541c3a1d888e4d9a03a0708fee0b99765070d36688e880698292aa43f8bf22e5a876223a23a089a05205a817e80e814e20182e65b297665ee85cea1e81c2a1f97a1070e03a4aa909a4a991a2089a05205392623ea81c2098687f5d996ca0518b0e57f84821149e79a1ecada2be97a2051a29257f9f6f3949f6da1dc88e88e88724d98226814816a89aa03a201934a5df975e32b8fee1ff9782418a60a4ab91d2a1d8bf2301977a5dc8b0293668774d9a23a21ca03a5df8226814816a89a934a32b87fe5e090622f7888e5d78fee201828623382661c7875e1b3929a54da5fe362804e03e97714d9cb9a80ea23a4d9935e22082e64d24b9b089a0522afc16a89a940d18ee266189a23a2208226814816a89a8cae0a18c7a3fc863a2e38b9a8318abd8b7c2e65e14f1b28e8f1a8964aa392f8e5e47e91b6427a2de2a84dd33749b858accaee8ac687339790453a6ce9a8c861a70a4a1a6974632f089a32e814686f08890e59ecc8423978fee4115b873008a2d4ffd3fe20f884250453ff4ff885655c5b5b54982de88e93f1692ccf29ec59e70e383960f183c26d69b866799a49004cd463798522004686b7929dde1479bc171ce86a71c83b29c8686b0be83ca9c85e6b0d2a4f23645aaf79a89c66ab63c320a8e5e4198f4e8f056570dfa55e595683b392a5d19f5c95e2a4671f7f39e5a1489de99c6c73e3d390663c7a7498f3c0fe81c631f172a7d58c0c0ce15f837918ec26601b804e2d081e218ea6424008f722f187fa413626b08aa3017eed06245694417c4c20a8c75ef7316a749735c22e1c5827209a9487030a551512c2260b152670498189204c81249994862039449499c80a206944d209c22a49948132048825294ca523135c330e1824e11a49af27b80c626b56db5bb945220d96d96fac22e08988ad652c2229c659473d394fd577e03a577576f5dba3da8f39e095dbdcba74984a272452ff7c4a2890a2c28a85097351b1df5674c839677a45fb3ae88010f8c1e68fb428b0a2945621996f6a1a85fa2468606180952657796ca0bf87ea8fba09673e428ba1a85fa24683e218186025498d8a5c695de4d0828a5b282fe1b1428b301826209a82ae03e8bb60a246c7a0895de4d0a0960818cae651994a73e81321fa96f6) (ReplayFast.packedGroup 6 0x261e7a257848d717da5a9226c806213892a17d95dd085c21658848970a1a7da207c07e0ab44571d58455206d4424189439115c456006906e80e82be899869b0b69439115c756006a03a0af96aa3fc845a5ea41eb80e81e9087cf5e086881e1f88fee18494f907ac1ea0e3821e00684561a68ff24148f7e588a0ca577881a4c8a486594898680d8f72415a7f25aa969e57f8f1e33996229179642452861278a9f267caa0428ec8d2e4909cde7c7a0fe0c3469b11581ea80d821e006906e88e97a9115c21e00687760af421f07aa481085d626418962907ac76a80e875e00682e61dd801a0af889620197b622696425ee969e5aa95fe3c78bd608996224c8801a814863a0a181ea59d9692053931a4c784ee0e3871e00880ee90d41eb0898dce99081e6235925a252912e4768b59008cc623c78bd62cb86121f88f523fc8c762638aee28da0263948aae46e91be44a915647d8b8a496869a1e795f2085821e07a8456360802128dcba62988c4e0798a364968aa6422912d5eecff231d8bf20a19f115edc4ee9fc88ad5ece00a8a2507f3cf907d5ebd32244448971dd889657795e231f906e418801a579a6da9c1489780e97ae1da801a0af906e22888aa22595fe4c8962250e964217c8e9299187e2903965278b814e3b5844e10185a55ebd7ae1da80195ebd6aa0af88aa5eac2e250f42bf0af96b241b96ad0afd06641a96a9047c2be0478ace06357a72a1a1515e7cd1a8c2579b47c8d9d5e4c56a949578f01580e95e2cbc61bb88e5429cd42429577b34f8d96488a1961488c85429cd9693c90a55ddd1ee39a576b2fc92095d5c3b25d5576301b810e99385765d3975b9ca81495d5cd422718cfe93d8c855d3c56e9fe574b0e78d4202aa4f95d1c9fe44156d348c909342480e95afcd4279a562f01da5ed4d9c07a715536333b8f9236353573c186414a2e03a0b998b9472c22e9dc47ab1f987a9441e66625e4bdb1599ef92d4d62e0c34803209a5511e4e29a2f1454b3029361070e23a089a052201814e80e81c28fb820607e81d24d797ae8cf96ca152977e8039abe4a297525d997ca3d78fee39790464aa91c243fa31e550876a8f39796188c98e2bb8aad152c226814a3ee081880215288c68fba03a074935e089a05207e82068cfa23a5f2909a18896c622c87d21d98f6e02e90ce040454b074a03a8fb935e089a05207e82068cf820a07097ae15297961e48ada2b997a243d97ca04c8c065b297ae06281f202ea82228b871e35e8dc65f1975a8f04793089a03a074854a5e5a05288e8806070a3ee079820a5ee935e07e82068cf87922db8b7e4d596ca5eb814e397a7b641091ce4aa91c29028aaa5e88c0e28d8b52252a76d1e4c1d280ea3ee4d7822681481fa081a33e5b285ce07097ae053a23a2018bda4d98aae47291c245e91064aa8546074a03a4d78226814a3ee07e82068cf976615297965b285ce070a23a201a436a08871e43d89165f2879240f536780e81d2089a05207097ae4d7a3ee07e82068cf96ca397935743d97c9152c1d280ea3ee4d7822681481fa081a33e5b281c25eb814e88e88062638aee2f685494d1ce5e8a94bdb189888e5f297523978f5e8c68aad152e03a07081d25eba3ee4d78aee26388c6089a05207e82068cf96ca053a23a201976615291c24aa90f65f28e5e3fb903d152d6ca2ab8aa63948e5e28da2065f241d32f681d215282e65dc454b4d1a1fa074854a3eac2e65af454b152a5be4d1454b074a3ee082a03a152a6525de48d73019365152cc522f3a3ee4d181d24d58faa0798af293691fe3688b5225282e615285ca54d80fe9e996d1152d34689981d2089a23a201a05205393563ea8af293682e65d18bce8fb81e631491fe3688b52252a1fa070854a44e96d1152d1fe368862e3c38f6615288d654d454b0cf85495b4c22681c871e4d1a266074974630193568fb97821de8f527668d7a4d9e6ee8cb534707493468b741d34d593463ea8bda8fb820a07e820607981c2089a05288ea00e4a2887a5f0979a2f38c523018af231791fe3688b5218b894a3c393665f381d2043a43607c80baa088a2a1c78d7a76653671dc8dc63f453574d993473ea8bda8fb820a07e8206089a052053a23a40b82e62bc93464d2977a5dca33e5af8e5e4d590625e08dc685896cf22c96c7974959b043a39d4d5e82a93653473ea8af22f6a3ee082a23a201a00e6af887a4d196c64d597925d28bce314a3a94d1e23a21e9abe803902e3eaa3ee08282060798806089a052418a1425ef93465da97563fb8f5e411810e8e792a240a8da29e0535788e887a6afa00e3ea8af28fb820a0708806089a0524d5959a1dca82290d56c73068fee5ae97423d7934d566d7be5da97562f38c523fba3a94d5caf240b8bde074929a6a5934f2bc8e5e8b29042304a4b93eac1c23ea934e070959a5eda3ee08297aa3148bce88e88064d5534f070959a5eda3ee4d4820a5ea8c522f38bda5e381e688e88062b68afe5e7934e2528b52)) (q (ReplayFast.packedGroup 6 0x1eb8a363fc845a00896aa8c8836218ee5ae3f4402328da6da00680d61eb8ff211696221cc93225ee969e57f89120899642184a1fa5778f8a202931a4c78c760a1863a8149692298814e0d899f67a48c4e049818a182a82202e838e0089675298cff231d9ae6853901a8fea83e18d9e9128dca365aa95fe50e87ae59093220358a625888836086a40e80b913644a8aae394a02686481e605595de99d801a47892592abca365aa95fe1eb8a62588872a590861250ea40e0358156577a6463a48f72864a0f27bf4a6389f8a4f1a6801928dd7ae599498b0179a49206e83e24c47af4c8a1aea0c927d0ceddca0ef9d9107add966e4851e78241632538a4d035c0d6058a3223d98c0a1d987723fc8c7607a8fce0cea5c6444433b3d9a6463fca03622ba5ba44441eb3f0a5ad058c16282980d5058c0d6058801a07a906a4ca876608582e251041eb05881ea00680d63c9871e4c896ae319a79e1d98c0a57f969e5888b2e2088f5e085943a087821a590907697498fe5a08e3e38b8f0e3f08fba3cc8c5a1fc845659d8bd22538b4e4739132477925e9f0898a577833a9678d75115c99a8a283df0948fe228a42178fb81cf089a05288e81fa08196c68cf88b1058c772035c1ea3c9845680e83de2ab81625aa96224c7931a3618d7e3e48f8e03581ce5ab88d65908fee20e821621e943a086827e57f86128dca40e44d9a5e4558b324a987ae4118de6487a09d085caae9a680d5073caae99d80d7058a03a07a8f265aa84565888aae577833e035943a2de884a45087ba42281ea3c9a03a115816258896aa57780d650e8b7a44f90fe45087ba212821a0cf8aae073892a16d81569fd82ba150964209e844e8c1a289073c16280e81ea3c9845603593222ab88c253e98fd035caae9b681ea3c9816257785ca80e8456588833e0f796aa36296763e493222ab8d7a8fb807e073891a53ea46a76988960358379058c2160b7943e0588aae206889a11581ea3c9a3ee01f81ce53e902a391a7ed206caae17d881a21e8929206cb8a085c1622ab906208582de6af9441085d06205883de07a8f26362967e80e8aae35e821657985f691aa7ee20642172ba81ea3c9816241883de362967e2ab8d7a085891a91aa7ed085caea07a8f26115a03a05882160cf9062592883213b83de3e4a41a2989df68928a352bac16280e881b0b78819058caae058a6da97e416344b8aae9b6845680ea6769c19f2e0f78aea07a8f2636290de58496322de91421eea7f60589ada59b50df2ab845607a83de4378f2544bcaae9b683de2ba81ea3c98d8a115942a437d15a910891a99d8ce63fc8c7632c9eaa3e99a622cf80fa9b14aeb2ab845607a96263c9a67633995e20cfa35a5a1a4427cb8ff25998cb26b68fa659196525a58efe8fd8ae276d4aaf11581ea1de43df11581ea1dea03a44b83de4c8889b4ca90624c943df80e912e11582160f781ea3c98aae5ab95de226833e2ba90de24691da53e98fe40a901e590a3a22308e3e39181de30e8ff688595da72f8ee29579dde76e878e76250df77ca54e9479b120669bd12bacf262ba8ec23b3902a53e89292bae57e57796aa8e196ae3c98aea53e892a77b8ec606d90226a38c4a9f74aeb8b0902a4079ae63918fe63108ff688596829e1a4ca59da2ae5a44aaf80e912e11582160f781ea3c995ea63f902a4079ae638f8e460778c3a30b8fe63108c4a3fda2165a282ae72f8aae201891a23089860cf90de95f8ec29e1a4ca2ba90623d796968ab96792bad64a59f969a2ba9dda76d878e76150df43795db3ab88962e78bbe2f0a70e35d50df3b8a55e4374aaf4078c4a0ab807e40a8e3e8858c423918f2624a81ce0528eca3b1a7062ab8036043a4ca0cf837a5769b6d57ae03a44b845608583de07a8f2653e892a57aa28a0aba3ee312a706408a3ca3b28ec63209fd557ae03a44b81ea3c984560f794fa24a821688e825a07ea7062aba24a0cf884a57aa57e3b1a5d228d55eb68f9a3a9c39df153ec91a476a156081825a082825207e824a53e81f23b59216405837e3338fa507ce57e8b098e23d18cce2cf8ff63bd8dd62f1a01a07c54fb95792168b08d523aaa445476e28a8fb88c144be03a11581ea3fca35a44b93025889616910966632c9ada1858fa657a96525868efe809a3f62b88eaa7e89d4e1969f3144bc3de115a03a9b6a70607a8ce697e8f260cfa6da476912e50e51db7cb91da5aa9642055a40e57f51db3c9833e44bccb2594a0268fd8eaa437cc8277e508b055a7f6590900a69d886a5958e8e0639b69414c25a360c24a2f14ce70dfa55e3dea0250f7c5f624a887a17da03a0f796aa2e2c2de50f43df07a845621e8862201a03a99d82163c9871e3d4881a08682de5ab964257f8fee09fa02e184a40e44d913e697814e45590de4a987ae411844e39485a60ce81a606683dd2abd43e7ee94390b3c2d20b38bc2312a401298c37e947837a33480268214a370cf8a36418884e5919db128dd64a581861220c9db1) (ReplayFast.packedGroup 6 0x15b814e24fa4964f793e63fb92b6302a66e3d2804a3378646318893628e8ae6444903a4118e5a395869e3c88f1632da0ee48890ea0a091ba44d90f90a0cc5a4558a7a299879e0a093ba4d8846237185da7a6469f24fa4964f78c5a28e8226814814e4d78b6e2a991ba44a83e21a74b6f24fa4964f78b6e0f8a379444d2a64aa9a5e47090fb7fea0312fec816202908a2fe50df0b9a0a64b8508b089a60141fc23e011803e94d901b062a0512fed3e64de823e2fe4faf24f89462a44f8f0a4a1792fecf6e2fe429f3ff829d3dccb228cd45e7179a03a4f44d870a488b5179c5e64e78d863e393d9361c5e64e78f723eb93d63d38d8624fa4964f385e64e7a23a96e88063f9935240e873e8424faf24fa4964f38c522f385e64e793b23eb93da0b792da31ea23a96e9b622018fe647993713ebc5e64e78f8f96f8f730b892d9361c5e64e7906a41b93da4f58c763d9a5be3fc9b62971a48d0a7cc7a0a7a179179c5e63ffa5ba3614e7331ba5c5179d352179863a4f345e70128cde190938639c93d600c8cd2331803e2d18f1e9dd8f724dc872a1849f021da92f60e1833276f9cf20cf83920bf93367a885e64c44f738038d852fecc6e2fea66d3a7c42243e4e73011803e82993d20b792da0898e6f88ea05221e8189361e3e24b64d7f1d58921319cc3a30b8bc5303cdde3408e1a840a4e12eccdf69394b83056972d2ded73a20398392d6ce6e32a8e712acc56683d49cf45a90f1261c4c258b492f106a6cd21cdaba219c1a669341f380e81f1215c10e9d1a43507cc86621e888285081f25bd96fa8f98c8e21e88665be96f221e886621c96d68fb81e611396b907ce14207c81c2089a0520538c8e219887221e88822018c7a8fb81e6572807e07e810e8eda39e40a90229dd8c3a3fe8ff63d18cba3458f8601380ba03380d205d8bc63a98c060968ed23b584422b6860224b88565b9952a9fa95e124bd6ea54ba7ea5794857418a252215932e5c541f3089a052323a14221c887a0a2a3ee24c825a01f81fa1da8252043a3b6549a51e8e7921607c9029241e39e3b5489b73d86727c148933728ed5215d6de5c9844e5b047bb69b83a671a478f0cf9dc2763878e77a47633d78f525ac41633168161183c3967ac454f3138a768b645433db8dca1d88fdd113cf1e3d4872a8e643631d58e9d0afc82298b42bb03f854909ec226224421f88fa4e1008e03a00842170b68019073c8a6416412791b8ac101ccbd22538ade26389cd008c02201ca142035c2e6006402301c8c8201c81ce4188022049968a39182be006889a0358f2e40a89323128ff63c385f63bb82ae04c89865a88f460798cae34b862ea08a34e473967a5a591b62638e5e45f41cf0088072049968a39182be006836222680d65ac8f2e40a89323128ff61818eee0ab81323c996a63d181e632b8d2e99ea8228d391d659f969a469a16d049ca5601c812641882de9fb943d049c0720088a560b7a7ee5104073049807258880225ab932203581ce5aa82163ff9abe6d7943a57788560868156249893216d86063c98b7a0cf914244f87ba43f82ba150827a113928663f87de3bf8fa5085c1260088072035890659081ce5aa812601c9622035822620695de8fba05224c95ca15386063c9a51e76b41cf8508127006807258880220af96ae07395fe1c880d64c89ade5988ffa2ec8ba6049a1a688e96420879439073c0d6008801a0af96ae3028aea01c962220893223c9872e04982166c395fe6809a0650e8f3a1fc821e885a1a659041273028aea6c387f238ba5d222d81ce23340730089322035807200682be3028f6e8588fd62ba8dba1fca216846407301c95de035a0cd01cc0d601ca84a0089322035801a0af8c0a3db8fd62ba87f238ba5d101cc4ee08b8022035807200682be3028f6e8588fd62ba8dca1f487fe005a1be1c4407324b860e59084ee01c943a09f815600896ae210822e03593ee850969e24c96aa2f586063c995fe85587423c78a3e07981264a892aa4ab8da247087ba2d58b5a0ae8c0e5a48b823978ab1049cf4e2f588423fb84ee411a7b239496922d68da249e8fae36296762c4a12a81c9426049a7312d6cd5a2d69682252a34d24bc4ee08b80d601c943a05593ee850969e24c96aa1818f2657f8f1e1d0892e81c826259d81fa0399ace8449ae924bc92e01ba7420529bb26e88042844492f3cb8e46312902a0aba1be9d09ba101cc22e4c880d621c892e0b4860601c4b8b08b8712217a1bd2d3c22e09ca0ce0054b3308a82712bacf6a3698fdd2abc86e0054a633da8f623b9965e3b8481b17d887a24b46cb213883a57443631b29601008c0220068362599a1422d1a7763fc80d62064a37840830d008c2e6008436300880d63fc83621eb96a24c5906e006881b20690211ebe44218ec93e92543633fc80d68c8907e18e402300896aa8c88ff228d845a588a6da00687ae590932231d80d657f872218482860d899f637f97ae8c88ff23f4901a494a7990d8c0d6))))) (q (q (q (ReplayFast.packedGroup 5 0x1e285fe0e29b761488b610cdc2824f8804600f89d24d0818a20383361cc937608b82da81492e1274caa24f889d2205a5364dd87320cde5320cd415b053815a8d092e10cdc1464c840730a093e2179898e0b4893e2958ade2ca8a9e01c83362718b22057819e4d085f27b94b231798a3a0a093e224f804600fa25a6f591c2061818a4aaa60e274e1fa4f9433717982824f88ade28e898e0cda6ea2c892e10cdcbe224f91be46883362744b230898ade870407324fa4964f78c5a01c8f1e4d7433725383352a7d3e200c8cd2331803e37592fa0408d8a0399b211e6c2d20a08a9e1e6906e419a5be4f94a9f0a082d22a7906e2a8c2da4b84a9f4f882de4b9479b2f993e10b4c282179893e00c8cd2331803e4ea82d24bc8a9e1e68aa24e581023758aee36280e66c89b1a2c893a62f9e5be4fa4b232c8a4669694aa32a7a5be1e682824fa8c8a4e9479b2a782824ea85e62a893a62bc8be64eb879a47e909e863880688e4be72a7804600f822687e90192a8c2d24bc82824ea893e3348cc6322a1ba4e58dd63dc8be6362a5a67fc4a9f4b3a03a299479b24fa4da396478b229905d0b4c2824ea85e639582d22fd93962f88aee1e28146392a1ba4e6902a2f98f0e4e8a5a64c1478b00c80463dc81490b4d3aa4eb8f4e4e98bde4fa8af24eb8fee1df8c62337804a2a8939a28e8c5691f927295191fa47f880620e92ce46da8564db823e0b4814e2a98a9e1e6878a1909f192a8d3ae051a02a1df8cda011848e2bc893e4e58aa23148e5b92593a12a8cfee49ca4be2a8880620e91fa4cc936e42785f20d5a20a40d4bf724f89422fd4e57395a03a4e94bf72fd8b268904e5796f89352aac15e2aa4bfb08f82d12e2c8a6116823e8ff4b6f16681892d3cbce81b49071798cda0118cd200f81f221e815e3978ea6062838a2414a7b8f892e1241dba66eb86aa6dc459f089859d1bde2ea24186f619549078ba867a195489b184889aa0942838508281167c04600f8e6d0a0cc0a829828200c804600f8a664b38c7a089a66e814a23a062856e1678906302803200f8fbe3728dc60408271299c2de4e949370b792cd206c04600f8226206818a0b4469f1dc8c0a3db87fe2d38b8a6c5433792593dd0a0c2820b690dd0a0c2e61798bfa31e9b6282993761df804a337864642282262318032331a23a81488b24d7858615b86120a093ca39181464c88336780428382982268148c7a6d888c61df908a88e88b24dd935e18487221f884ee) (ReplayFast.packedGroup 4 0x1f587de22f855696141972a893420658ea664a4aa33db88866d891ca1d99a064be873a4d74a9f8298281274c0720a08646829829e4e249072b88c562dc8b7e31792064bb48ab1d6a849206c2d24ba464719180720b7a5de4b246470a0829e01c864644988a9191c0724e48c7a337804a6d886464da88aa31e9b621dc8906206498f3008a2922ac2e64df479b0b792c90b4d00a31d8f8d0a0c2824b982da8f893a90a0c0724e3804600fa60609e818901cc0728f8879a0a082d24b947ab3d38bde3fb90629a7479b01ca3e20b480720a085e624fa4964b78bd680e92e22bc8c521ea879a4ba47ab3fb8f4e4189272201884224a85f64b0479b24fa4961e2ccde3318f46599459f7919e1212c9c990cdd0623d3929a4d342d316780730b482e60cd80720b48c8a0b6907e4b8433701c82d20a083363018c8a2a8861b011803e31e822688ea05218688aa062407380e82d201c82e64ee43370b982d101cc2d20b98071056de5a7b684a27f240731e680724f282824f88be2179898e0b48aee056833645b917645491b642791f64688aa6188a60e85b8c1e30693e64be878a82f93764989c191e2ce521df8cda0118cd200f84924d0818a20385ce0b687aa4b89322)) (q (ReplayFast.packedGroup 3 0x658f8a24f8cde9258fa501cc0720a0a03a4e2428301c829e4df82e20a0429f8f882830a0829e0a085e601c938a3248cd20658f8a0898c7a2ffa66e337907e3e145e701c82820a78196179822688ea052201814e18693824cba5be4e4461b0a08c060658f8a41f86190b4ce5e20a90410a0c1960a080724b285e64b88af220692e22f79062974907638492d628e8c5629aa47d0a0c07239c92c9065ca9e19180724e281960b493e5065c64606593a62748a79065d02e19189d24b880724e282821798cda0118cd200f882e231819697148c70128cde18f8292231902e3ffa5c6) (ReplayFast.packedGroup 1 0xf49c75183c3920e7860d206cd0293846471638cf9186c5e285f8345179cff2415429f2ee9b850a0c7723029d55065e83a4c8407301c8ffe))) (ReplayFast.packedGroup 0 0xcec33a183a7ca0e883ae731433b231833a0ed83c676748c77199c62)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,1893767842054034981),(3,14317174956040),(4,5378642594998538279),(5,15828877659785),(6,25814925356),(7,16172475043465),(8,45154860),(20,2272956331814239162006),(28,105667),(36,28507736741),(37,14311925762056),(43,8812358572575),(53,25814942252),(54,14321487269511),(71,4294759101666768527),(73,16865318754469),(77,14113576395910),(80,17143961078456),(86,8315629291468845),(88,3102076522762760),(91,7296520127323780),(94,16387099433670),(99,27694546063),(100,14535410447821838),(101,15419384315948),(112,81460),(113,16104159270543),(114,2273100658110023945879),(115,34288004767),(116,41730612),(119,16311526185131),(120,12252775786643),(122,3176526907431739439),(123,6597816280586419758),(124,25954172462),(128,14663325914246),(132,25145466541),(133,25814915103),(135,10386267629963785),(140,41756302),(141,13356179985540),(144,29035407495),(152,48310408),(157,7825385092896394),(158,49110687),(160,33470889608),(162,4042028999159365678),(165,33330098216),(166,21380013195),(167,8777913554014856),(168,25146763411),(169,13356717902980),(172,27425327748),(174,33472991894),(175,2292090394426239514),(176,6732192562353286),(177,21381065870),(178,25549422234),(179,17549420478094),(180,6886012573481468463),(181,13078081645710),(188,4439367831945816713),(189,4169151857939541654),(192,20149464254508),(193,1173420042735280538865814),(194,10280715588489253),(195,20075359784997),(196,10280715587439108),(197,10280715588487684),(200,32931145365),(205,2292092596274363439),(206,8175442374248489),(208,10347922430381574),(209,10351222040580135),(210,10351220965264902),(211,10351222039006726),(212,8636282449259699),(216,29041716872),(220,8139638313653380),(247,2263913103353794097813),(248,81429),(275,2310106995448637972),(277,2263913631944412591801),(278,34291150495),(279,8988394725660298),(280,10492233332577802),(281,3428586088799426086),(282,8142874722520726),(287,8812267649719962),(290,13973452838538),(306,31856088719),(308,31854512772),(320,32123213479),(323,55939717),(324,156453),(336,33476931241),(338,33464593544),(339,4511425017161004164),(359,3753199043803634218),(377,66968766),(379,13288408702633),(382,17556947961009),(389,32928518309),(390,941938772593326706727),(391,59091664),(392,22967089926670),(393,66942623),(394,8316592178887725),(395,23380216818196),(398,109251),(401,32126883471),(405,6486178573613109),(411,16791486146613),(422,7893140329497132),(423,8776740083953320),(425,6904022703862214704),(428,1182774781673063344681),(431,10911423485731878),(432,7858783027546153),(433,6485353942775849),(434,3356812040319299116),(437,31452649643),(445,8597655107168818),(446,48304261),(449,13081444705446),(450,7507622868094084),(472,8953896057466412),(475,65372841),(482,34290641091),(483,1644828519716555087401),(484,1163753641890543205946500),(486,13425303929402),(487,11052161512006698),(488,32935873173),(489,29045396137),(490,2292092597885236783),(491,130773),(493,25684435627),(494,2996169743511343652),(495,4511425016226477739),(497,10351841726713381),(499,25550480554),(500,65367688),(508,17144094510274),(509,3428939870628241453),(510,32130567823),(511,65367700),(512,2272956331817728813705),(516,6556823548625471),(518,10281332988987913),(519,78981),(521,8670640303837831),(533,14183638325391),(534,13796678494083112),(537,9776435061256),(540,12113722505224),(547,49114783),(548,17143155482793),(549,27425586838),(550,1177652685961085795986997),(554,33470903991),(563,29039345300),(564,25549692993),(565,50689711),(567,24742264897),(569,2051487103507484191878),(574,12668992310408),(575,16036111404687),(577,4511792034520653),(587,16861145404036),(589,13426109235776),(596,11406618723912196),(597,11406619797654020),(598,11406619798702596),(601,8988468927568942),(602,52784809),(604,14872049166469),(605,16315023724741),(606,14595962014340),(607,15695473642116),(608,16040144767620),(609,15691842144905),(610,22279223282185),(611,8776878598490248),(612,6777926182836940856),(619,15833585258121),(627,188203),(630,8811376985311277),(649,15970888681608),(652,33470889620),(653,25091881586725),(655,6486178581737525),(656,31998188174),(659,7894516614348844),(660,4511848054402947226),(662,8597653223927861),(664,4494292636231894192),(665,15419385610271),(667,7985977137737),(682,11759150178276399),(683,4150115391020027529),(684,15829280312975),(687,27834007183),(688,32928516740),(689,16383207118022),(690,14321487285390),(691,4294759446740548746),(692,16383207115918),(693,16383071587470),(698,33480880312),(716,29039333511),(723,2309931074535594569),(724,22343102517285),(725,11970670340647444),(726,25168269057070),(729,29046966420),(730,65383060),(731,8423243593356422),(733,13238136269205527),(734,2346778278894571127359),(736,4582917176171183631),(737,16789579000341),(738,34273574542),(742,54363295),(748,16309646347919),(758,12185803234954),(763,65383108),(766,25549422222),(771,3912961640909321),(776,1163550204372348606943876),(777,3811453721503374023194),(791,12393708111573072),(793,17281662946454),(794,4583551739885551135),(801,20217631100425),(802,115401),(803,109215),(805,115408),(806,59093200),(807,25028546304044),(808,6063264265689127),(809,8177645703238280),(811,26077369478),(812,130796),(813,7011619336587609122),(825,17547939893415),(833,22280833894933),(853,8213862748890262),(854,11970669802986004),(863,25953922736),(864,4439367835580986005),(865,8950050333473947),(871,24755145314344),(872,213845),(876,8777844702417592),(884,8775229331034760),(886,4439682498435833494),(895,16455554409626),(906,27983483017260),(910,17212410266797),(915,31455797931),(934,17556951106735),(935,61164169),(954,4151347050742374042),(955,109210),(956,6556823548657215),(962,17212950832818),(966,23443964988430),(969,23129511976),(970,13449243308622391),(971,128205),(1001,33619567828),(1002,13217518872622),(1003,31730014915),(1004,130733),(1005,11971017158466116),(1010,8707201487456450),(1012,33484296376),(1013,33484826808),(1016,32936921749),(1037,13449243308649582),(1039,13449243308645438),(1040,13449243307596862),(1041,13449173917031486),(1043,34291182830),(1044,8670639495410325),(1046,34288008375),(1052,32125832847),(1053,105147),(1054,203559),(1056,207637),(1057,208749),(1060,14254623869373444),(1062,8741134788231732),(1063,211839),(1064,51730597),(1065,1895035234288684559),(1066,605636407631978352910398),(1068,201509),(1069,16309915047562),(1073,22962928651278),(1075,33484804792),(1076,2310319747458951702),(1078,3746602165178009931815),(1080,25952075418),(1081,33468525716),(1083,6903672856501586966),(1085,130719),(1087,217903),(1088,6485629070236198),(1089,27432946308),(1090,8670639898856598),(1094,3429002803709505077),(1095,28636704404),(1096,6203733590430247),(1100,211767),(1102,27694538377),(1105,8988677133927599),(1106,16448965138603),(1107,204601),(1108,211771),(1110,66945726),(1111,1913118077396995599),(1112,4185333226927053350),(1113,62223531),(1114,208751),(1118,222017),(1121,201541),(1122,187205),(1123,207685),(1124,208709),(1125,295536211217073629822477334),(1127,8670227179323015),(1130,11794198722288202),(1131,13766483058313),(1132,217933),(1133,211791),(1136,217935),(1137,25550470806),(1138,16930138054313),(1140,220001),(1143,7444104811786046486),(1146,34280152771),(1147,199535),(1148,208745),(1149,215929),(1154,32805857988),(1155,10770410850248213),(1156,201581),(1157,8174891275718697),(1158,7614489052653700),(1162,203625),(1165,25028816327212),(1167,34279888073),(1170,4293623424367744527),(1171,16798722586681),(1177,14183504092806),(1178,28506688165),(1179,17557215627458),(1184,7614489052653705),(1186,17482160576577),(1187,15971963998916),(1188,16040145817797),(1189,6697699689193129),(1191,15695473642133),(1215,33470903990),(1233,605636478632801317969422),(1237,33737500306),(1238,66946223),(1241,16313948932745),(1261,54368963),(1264,3537026258733922351),(1274,8953899163648609),(1275,55935671),(1278,4582072343223623208),(1279,4582213080711978536),(1281,7259546741133327),(1283,26079990918),(1289,16383207118025),(1298,41759886),(1305,30115183668),(1313,13766487779977),(1317,8949636802314815),(1321,8738527338611258),(1322,8949633572717114),(1338,8989225404431535),(1339,3465321331036290591),(1340,27425576073),(1341,188197),(1343,6777925770109284405),(1344,3470297994296363876917),(1345,66940591),(1346,55941833),(1356,25028816324652),(1362,5922332856618116),(1371,14250881662618),(1382,62201476),(1388,59089097),(1394,25012299413),(1397,27824827531),(1399,11980299590700),(1403,23395376774),(1411,33484271785),(1419,15691842407049),(1427,3320850578852301321),(1428,34290391746),(1430,6777925766082752053),(1432,17144362927288),(1433,130804),(1434,7191378912387628),(1455,2165429058339360262),(1459,4582425770742849156),(1460,12706511497464836),(1462,1774244524733012934190),(1471,15350261963839),(1472,3717733458185305615),(1489,14389802766980),(1490,1895035234691074575),(1491,7260167523341449),(1493,3842321375841801),(1494,8388132511749252),(1496,6239682897714825),(1498,64072388),(1499,8315629300906029),(1501,13694362858331182),(1502,1025689331325168799241),(1506,1050361397559950229449862),(1507,9293627407995398),(1508,16447755603590),(1510,27984960720936),(1511,31326310597),(1513,31327619716),(1516,32529804467),(1524,1774244517161117179423),(1591,7858783024910377),(1592,7858231926919209),(1594,16448426692230),(1595,188265),(1598,6797734357913071126),(1599,125115),(1601,7857544456372265),(1605,8389227854724655),(1612,7858783025449001),(1614,15348110280749),(1617,6777926182828798005),(1618,17209716452996),(1624,8178122433841193),(1626,16247773284397),(1627,15348108689453),(1629,4041142845100285479),(1630,109243),(1631,2346201817042747686455),(1632,7858231926880297),(1633,16035036089990),(1634,62217387),(1636,32123213455),(1640,8847939646900418),(1648,114349),(1651,4023979417488417969),(1656,7860432292323373),(1657,1607934182262837627406),(1659,27425574532),(1660,4042275347587439168),(1663,15348377124917),(1666,16447352950415),(1667,7859195341732909),(1669,7859334262645927),(1673,53565575),(1680,4295286025266943503),(1684,17144362944706),(1687,215863),(1688,6203878968185385),(1694,4583550490847247903),(1697,117445),(1700,16791486136373),(1707,1921998196476869644842),(1711,50689695),(1712,120987),(1717,17075369240229),(1718,66952898),(1719,65399977),(1721,125163),(1733,17143955554999),(1738,4511425015140912260),(1739,50682537),(1740,17212542391450),(1746,1644936608592651899406),(1749,4257390680574286350),(1750,7894379446426664),(1752,33478510263),(1761,8776879538801800),(1762,17205419663021),(1786,13219823967383),(1791,12254117429301),(1798,6777925769841639991),(1800,1755652461492973095444),(1802,26887657097),(1804,1050361397102347233858182),(1805,12806297312423),(1808,13491067975685),(1813,16313948932740),(1820,2143575159334315774473),(1845,4439155627148799656),(1848,31862131332),(1851,8386548874665013),(1858,8812405492381362),(1867,4042487016464622144),(1874,7613593006712964),(1877,29039345288),(1886,3898195765886259332),(1896,542478679062793521943559694),(1898,6203874111408649),(1907,16386830994574),(1926,4257602202076471341),(1946,1108699751950153960966),(1959,23801711241),(1966,6979104863228039),(1981,1182775522675853127700),(1982,11979644804746),(1989,3912963925756420),(1995,66945723),(1997,6204148994562597),(2033,4403828865601927213),(2047,8177093504442433),(2049,10280714513697284),(2050,32528492181),(2051,50687647),(2052,26486065813),(2053,5779041181522475),(2054,33612735627),(2055,49888918),(2056,17072545414264),(2057,66972910),(2059,5588725115503012374),(2061,66974398),(2062,225),(2063,12885122159762475),(2064,25028545501227),(2065,16448965138058),(2066,7297279543834266),(2067,64084155),(2068,41757838),(2069,16383207117454),(2070,25146777261),(2071,23395376773),(2072,27836912270),(2073,2069644947111735751726),(2074,22827235056196),(2076,27026074760),(2077,26078940292),(2078,27025822356),(2079,27432946341),(2080,115359),(2082,17279518606523),(2083,4151347050741060762),(2084,14113043211438),(2085,32928516757),(2086,196431),(2087,20493313791503),(2088,64072340),(2089,127713),(2090,34291155615),(2091,16657541588652),(2092,6795936312805322800),(2093,16311526184591),(2094,34291178679),(2096,63530651),(2097,17208109275802),(2098,66944175),(2099,25952349871),(2100,32931931799),(2101,25097518732815),(2102,10527631930857516),(2103,12814615305016869),(2104,32936923333),(2105,17556679805122),(2106,61167781),(2107,7155734524663464994),(2108,32529540757),(2109,15828877659791),(2110,27295045803),(2111,203557),(2113,26486067365),(2115,196399),(2116,32932193938),(2117,203589),(2119,23801450149),(2120,8530723414562987),(2121,28636687496),(2122,31998186126),(2123,31854774916),(2124,199467),(2125,31317905573),(2126,16311525660298),(2127,31319218341),(2128,127681),(2129,25010198699),(2130,64313509),(2132,16039743163012),(2133,45174949),(2134,46485157),(2135,15897598187146),(2136,65392823),(2137,44124717),(2138,16860746438821),(2140,15696548432516),(2141,566855775901243746072466564),(2143,156455),(2144,10383794401466408),(2145,64311461),(2146,27425592964),(2147,13449243308358715),(2148,64843924),(2149,199463),(2150,8740593498925192),(2151,2959155240359973412),(2152,49903274),(2154,16318115456154),(2156,199475),(2157,53577388),(2158,115416),(2159,32932193941),(2161,31319215759),(2162,32528492167),(2163,31455795371),(2164,13238136257932841),(2165,49888922),(2166,31316855428),(2167,8422214419961482),(2168,62236869),(2169,26268053304887),(2171,8668230820127903),(2172,8178677567555720),(2173,5480287018699479080),(2174,66936479),(2175,32542936258),(2176,25145463962),(2179,4493834345778360514),(2180,17143961055409),(2181,33749059778),(2182,16248049867459),(2183,13356185759364),(2184,34291184366),(2185,1921456566119264700936),(2186,16105367754383),(2187,29852277435),(2188,8178677569393288),(2189,8812409389685402),(2190,97439),(2191,151333),(2193,5849409927274025),(2194,32931145362),(2195,4439755275991592073),(2196,2310106995455191572),(2197,8670227180917398),(2199,27836898958),(2200,615297792763613276417637526),(2201,66940575),(2202,54345351),(2203,33484826825),(2204,4439684908055106198),(2205,24607800974),(2206,7613180681982084),(2207,66945719),(2208,13149490731179),(2209,10351428197436934),(2210,95892),(2211,65389264),(2213,188199),(2214,13352958760068),(2215,12006680018595920),(2216,4510276845343252),(2218,13449243307570735),(2220,22962927866382),(2221,32809535682),(2222,27836125838),(2223,13449173777284155),(2224,119525),(2225,1071787896534285455880),(2227,187241),(2228,1025761566907089049640),(2229,32005802672),(2230,8811376985331844),(2232,33481133752),(2233,28509049029),(2234,8597655107201077),(2235,8389854532038313),(2236,48053902),(2237,7516267821502065172),(2238,4041992226702655545),(2239,27425578628),(2240,12529940123279),(2243,8811376985331861),(2244,6835820458218116),(2245,33350340308),(2247,5444222898795205134),(2248,66974446),(2249,64843912),(2250,14320680929416),(2252,27295046827),(2254,33472999607),(2255,6837815472627332),(2256,81550),(2257,26077105284),(2258,33473004215),(2259,54368964),(2260,32939020485),(2261,33484276905),(2262,130765),(2263,28507738309),(2264,34290893487),(2265,14327544116451372),(2266,14871242822280),(2267,120980),(2269,115405),(2271,31860293291),(2272,115407),(2274,6905499985678908),(2275,23376050819604),(2276,25550480538),(2277,1182775520544470100500),(2279,62198916),(2281,121509),(2283,10278584881795109),(2285,65120421),(2286,7332601490144943),(2287,13837221779496),(2289,15696548432533),(2291,27026084502),(2292,52766855),(2293,6768202503454263),(2294,16240626391589),(2295,17281938999508),(2296,51216927),(2299,81556),(2300,75923),(2305,128173),(2307,4261370867760654),(2308,3212767074552666661),(2309,10315903189158404),(2311,33350342356),(2312,15969947823752),(2313,125076),(2314,605636407174237379394619),(2315,10317281478887464),(2316,2003297548416342053),(2317,27694538374),(2318,8988401584932030),(2319,7614145052103304),(2320,66955970),(2321,31735793858),(2322,81541),(2323,56732293),(2324,8177439543233672),(2325,4439931887864602281),(2326,8316386023398052),(2328,8388131031955086),(2329,115413),(2332,16248989376655),(2333,2180903036841078382735),(2334,7296517979840132),(2338,1626381700530844226084),(2340,31854776485),(2341,109252),(2342,4041781529419995691),(2343,16448965925035),(2344,6132946891992628),(2345,32123738283),(2346,8174891812573229),(2347,16447756654218),(2348,31326309001),(2349,31455796395),(2350,3534861210083680886346),(2352,17144229513944),(2353,31328406153),(2354,31058927306),(2355,3212766661833941013),(2357,6886012574018337839),(2358,24206461151824),(2359,10316525698324524),(2360,10280714513697289),(2362,33484820664),(2363,58531465),(2364,185127),(2367,27690344070),(2368,2069753493726794387496),(2369,10351839440555526),(2370,2346093309130715192360),(2371,20218434833935),(2372,12674015933009960),(2373,6489025786398395913),(2374,10351222039006729),(2375,12530342776463),(2376,31320526473),(2378,4582425427116588575),(2379,10351839440555529),(2381,48062111),(2382,4439682292277390471),(2383,4367733418490417319),(2384,55913605),(2386,7859334797941931),(2387,12530342776457),(2389,6597182546201040399),(2390,12814753958238252),(2391,16448428265639),(2392,3320423693465967145),(2393,10492439491008010),(2394,31317904009),(2395,8385998717784711),(2396,16036109831814),(2397,8212343651896452),(2398,2291113995375887548463),(2399,16036111405223),(2400,8211108992733351),(2402,2161626216169736264229),(2403,3356741605425482884),(2404,2347211962708339753006),(2405,29976239749),(2406,15829951401615),(2407,16662251275439),(2408,4042416647720444480),(2412,17209720673429),(2413,8315216169302061),(2414,65635999),(2415,66946719),(2416,29851489467),(2418,50688173),(2419,50688169),(2420,121019),(2421,4259643996797229732),(2422,31860285611),(2423,100027),(2424,605636461217432907840571),(2425,14868013197448),(2426,65372848),(2428,34290913473),(2429,32927468181),(2432,34290894486),(2434,13449243308651070),(2435,26267917517371),(2436,28507736708),(2437,109260),(2438,15421669438041),(2439,14868013198472),(2440,605636407630808374082574),(2441,25924320133691),(2442,27836912303),(2444,10351839844781577),(2445,23129574037),(2446,30106223156),(2447,15421658409025),(2448,8739562710445204),(2449,66972847),(2450,26887656070),(2451,26887659145),(2453,2069716193338273583135),(2454,1996074744839839223940),(2455,17074032578728),(2456,4438028557263656598),(2457,28641955972),(2458,8989227815886503),(2460,6556135953077380),(2461,66945711),(2462,11971014608316948),(2463,125141),(2464,109173),(2465,27426903684),(2466,10281334062729737),(2467,13766487773828),(2468,4439931887864606383),(2469,605636479971047367547454),(2470,50691247),(2472,8671741968487078),(2473,5990147416677933),(2474,2310106995454415413),(2475,31863181509),(2476,104084),(2477,6239472031135780),(2478,50691245),(2479,16383071558791),(2480,6204153843964458),(2481,17211737089156),(2482,4583551325958077983),(2483,32927468164),(2484,2309344500429028658308),(2485,11760318409382447),(2486,66945695),(2487,17209049584794),(2488,32939022533),(2489,32929829029),(2492,28641952425),(2493,3320920948271507989),(2494,16315023723140),(2495,4439684908055109270),(2496,4257177095864869421),(2497,7893279663741996),(2498,5263726725977360900),(2499,4006810749039628455),(2500,17273598334602),(2501,4511000462997132845),(2502,2292092253344393748),(2503,8385585181915183),(2504,2143575159334322085929),(2505,17557085608657),(2506,31998188233),(2507,3429292678999256210),(2508,11978432910473),(2509,46484105),(2510,13351881608324),(2511,32929827465),(2512,23395376777),(2514,1182775522676794748948),(2515,4041637149800687657),(2516,10281059184822788),(2517,20081801185813),(2518,185157),(2519,50687657),(2520,1126029653132766202377358),(2521,23129522737),(2522,17075373451475),(2523,27567690436),(2526,3718016174550978624),(2527,8810963592114312),(2529,16661581501122),(2530,53565093),(2531,8669056259419814),(2532,7332601489349790),(2533,27836912239),(2535,127701),(2537,66974377),(2538,17137103892145),(2539,33484820673),(2540,13449173369910831),(2542,4367803924678794925),(2543,17273598859435),(2545,49888910),(2547,10351221367918095),(2548,66974415),(2549,8318177032639689),(2551,48575625),(2552,969825696179090625028),(2553,34156675742),(2559,17005032066697),(2560,98985),(2561,4421844434371566250),(2562,12805221734031),(2563,17075377129689),(2564,16243746757290),(2565,4584398364652928052),(2566,5840507096467247620),(2567,16034633436815),(2568,52785287),(2571,15970886049423),(2573,8211725042388100),(2574,95917),(2575,34287748273),(2576,50687663),(2577,50683551),(2578,25953136823),(2579,26088128149),(2580,8774197058561174),(2582,6597182617747481127),(2583,2309344500429030493316),(2584,4401999414872533555),(2585,16656067552917),(2586,4185333223974271023),(2587,33468524691),(2588,6885977045511994415)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33537,get4 s33537 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33537 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63981f664d8316825992e015838e0f9840e105997266699b60288d421d299ae27180ea423a1960d386a21aaa16a665474b07d90a264d43170ad81f664d99c60c5874a0e383e6103841665c999a66d8cee3e6a01266d8d4263980a266b805e27196d2366474b07da63664d43170ad8baa2e382650adc1f664d9e9e07d84da64d41f70ad999a23281f6094992d07dcf1664481f6069998d07dc2b666688ca1098f16644806207d99b633d874a180831665c839e35080aa32a90b243292268a18d921a88f8a1de43171d285ea0ad999a232842695386de669806207d99b633d874a12582b666686a21b49996199831642ba1b248387826675057350a7cd3c5d07e2324b4b01ea6f923dccf60e7908907dc8ca1d284960ad999a2cda4c666b806a3438f1664b88f66718b4a1a5831642f908207d4f1723282b6094999930dcc3e0ab48cb639905666c88ca0689911232d8e62328f16663a1c665c839a0168caa430908642f918e41599b21d2849630e8c362cf8b3a2cd8ec63ae99ba66f8e0e3408e72956a78666b8a564a450573c5998e3b388cb63999b623299b6639805a0f28caa43091f233d90ba66c90de41550bb639805a0f28caa43091f233d8f16663874a0ad999a068991213899ba94590b9437cf163af998d42ed9720fd8ab234e8d953c5d8e63c581ba66c4f1763990ba23299b63ad98e642e88ca0678f1664450bb639819e64490ba66d8eb63c5d9b663999be3c599c942ec3ba0168caa067991243091f233da51266f8b6e65c908b3508d95415e51266f4f1701683ba32a90b244390ae865874a12582b66668d0a2a9997266985923964d0b142a63132ac74a12582b6666a0063428cf667188f666d48cb2cd90dd1d3c9c63c5474b1d28f0e30e901d1d2ccaa0ad999a6718b363488b3e3d187721d28caa1d382b666699c623d8b363488b3e3d18f8a67280228788ba22e388ca01b84263b2a39e2879c29232d9ae66d8cf62e88b8e6398a2a0f289c623283125e690c1232d99e30f8c3a1fb87ea23287da6024cab415908923dcb3e2cd8d163f08f451d2c74a66348cb0ad999a2d0865a1a3999667186ce892474b66784b242242b71d299720ad88ca66388f664481b241f98e523dc19e06b98e666c88f301b80c2102a575232c2b666383b666784b21c782fa23284ea3c988f211248cb0ad998e23298e623cd07e06999111d3cb3601a874d232d9b60ad998e66784b21c782fa2cd80e211290ba271874f87899ad0b5ccaa38642b70ad99be30e8eb240842b71d299721c78baa2e399ca0ad9032669874e0b58aae09c42d7672999e23d88f20b542b766799ca23d8e5230e8ba6413871e2e382b666d8fde2328f9e62242b7394874a65c8c362e883fe8718ad60ad48cb3948c3a2e9904e672871e2e399b63f783c63e7860657142b739482b61d299721c78c3a2e98b8e672904e232801635799b63f783c63e795c5232d99e3948c3a2e9904e23c8ba22e398e601683c27c595b666e8eca3b199b23268a2e2bb8af2565474f0ad999e1d2997223d874e2328d5e0ff801663983c25458e5e55f48cb1c78ba62e399b63f78f9e95e97091d3d99e23d8e5223c874a65c8c362e88ad687182d766d8cf60f18f9e34f8d9248b914e1d342b717d999e1d2997215899a62328c3e30e8baa15982d6644856a66f8ba699a82b6531903267250df26c89c627299ae8b999b142ec8f21d2997290c819e66f89d26444fdb66d871e2e98b8e6718fda3e69545074c2e20749419422c022672474b1d288f319c999d1d2c74a1aa99962cf86a2422474b66790de42e914e0e588f21d250df0e58b364378b363438d0266ba1e266e50df9c2830a01a99ae8789057415999d422cb4218f507f01b8b3a2d0810e8c4505f415996612b9935415c4be12999b940ecb8e9b7501b351a50e8a58e69402d28a61a4b8700f804606046e31b886e63194abb31c8ba22ae8c4d19edf667eb867a8004a5b22ba0ba22e46f7296900a2e19bee1a09c49195c6f6195a2e91bde8621bd500b2968b8619c867a6fe47c30c388c67e547bf1f087bd2a7c3fa2a74fcb3dd8fc9279c9ba2a849af26689e626b8a913e1d00a4d08f860b993313e1cf86402e38201c4f8f2719b253e1d3420b792c23dcc1f288e4b6f0438ab60338b6d3d2ccea34f92368b38d95072cbc20724f2320496d93c5c05e9f84aa301a8aa10b3c8820b34e7333fa81939bcd028374b4f3158b4d256cd0e256410b1288109396c4069604e57162a1dd2fdc9462fd492f01d892d376c4da84f448b139a49104ac12a1224cfb47a8071337e21a01c4cdb4ed8071324c5ce17080190bccc320bc4c1b12fa589002c4a60024bff2f596592fde79201c4be73e08dd92f8c82e53b495b01a89592dce09a1884aaf357840a2aba5212d8cf6a357a4e92c8c36e1c54aa723aa1f52a8cd0e905830d2a7c0c25e44a7b22c81f22304a6b021a1e22a3a45271549d31669a09231cd02801410b13e810a959460f7449d023e49d0d) (ReplayFast.packedGroup 6 0x553e32239d8e829f480721fc44573018455551c0625b4553f0ec97790f7c25a0f7553b2ed9949454cffe74242f309582f12ded1522de551333d9749543c52e955411f311811d53ec0e271c54ef34fa2d153aca9a14e90190a8c1fe0a846233978621291d06a60f447b39e847a29154cf31c8f829bf544fa0f8eca33e53ff25089464d3500740194e94fec4525aa538f7d39e3214b9ba94b6c46e4e0497322d94967e2420f0838971431d1b64314bef397938d2dacbee24f8b6a3cf9ae64b688914f6cebe7eb53d792d90714f4caca01c53cf3698ee14f1d83a5ce84525ab4c632539f9d309cc62309447711e8476338804e3e0a5394eec90a7ce47a730187a54edc82a20b9455209c22631e95d64dc882601353b317785ce54953a3371928d4e7dfa2747839e7765393371937b300928d454c82a20596f5227c0521c448274de88250b2c89e0b2479f44c91521e748db7e288da7d5524b6e4924a782538f057a31d4e1d33613a538386184e92e1c9462e1479f1af84f21e7537b30f82c54ddd9765d4537357581760134e0f632906663346230578621291ca4638353434d0a04d4dbc99a3a9400f2be800d4dacc424075363997848d4d7cb0e8d39a8647a4b739ec8e5e0578b7117ec77297c85fa24c46877d59c4e36686868449fd14d4c7663db8fd54d1c02a12452678858f2d1a7e16237287723028aea1a751bb4d1926641898791a7c69e46e534f2b580714d1d06a49953436b584e917bc76a17b526761f906e63443374999346533a23a201a3423dc82264d098b280e98aa4f1a3ee225812e32b817602e98a60a08af20cd98ad19ec67a7eb9f6619c8676756a5f671653434d094ce4d1e03a0b798a94d0e6da499d85e80e82e662a4b5308b8766998429f2c7829d2aec0d22e88c4e2ae9265256cb522565337020a1d94ccdb0a74c83ca7ef532f1fc90294c9c23e0b153130a593124c6509ba05909a5df90625e0531f4c7906e41a973d4c7d73a41997354c6d5865609062562531341b90665705307608981a418981d487d21e0e4839a4b052f74a69ed61269e554bbdbe21a49ccd4a0cbf24a052934a48f454a0c2524a05293838a4954a2d54254e8af654f459f167929212992894a4d2927474d9b4bb864a36652ef7c6867670b52db38f8e462fb9a52023a26e71552d70208ac384b8ac240a52c36ae84a66a752b74ad866690452b7705849a701529b12984b21a29c014a5de521459b7d0f3d2967449cd20f39a814a5d2966bb83b66b252970f0964d4a4c59e1279cc14a2de461269ec54a1e6c24a1a0167b652877cd849e734527f25089462b1807149ed76e49e927e12784ba728527f73284ae721527b5dba3da12f9e1949ccdae9115263045925f459a712408525b3338da63d152532d28a1d452d20e452522f483a045354cede3548ee5487d21e75f849a765521f12c84a675d520f3a58072967520b392a459469d1a69b2945621094e5481cdae88551eb310a4ca88551e71419d7d478cbae28751db3028aea1fc96623f551bf01da12d46ecc0a6c5822e1ffa1bea1451a79b294a1049cbf204951a308b92960d5a72e1c581d686441274288126482517f45f96ba20e96b545fc8422139741455cafe56a514f453915670486667a4515719f864e703514f72da4ce6f8514736987f1450c0760c9513f1da844944dc2de549512f4fd82de80e95411a0df3a745912e1a0867e7e1a1be70f512f7ce9d161939f0944ad3fe9425127444950e544883a54b5113444884220c955d444d54e21395711e0d3fa1e0950d43ec15e4d150df550955676894090a7d0ce371829d42ec2de5134f230898265389d18a38948132048f2242e8832212949942ed7d25224aef2bb95ad171c73a1718915423cba637f9a512adc58e02e8ab6048c122062508b33d83ca801446337985221185083610988e41a989141fccae09842c303282c141cc4ea5db8021401d002401914690e483792888365175057350915d20fc6f683c865520dc83620f96b5232c8ca6a24fdb0d987152e1c94201c8b863a38ad53c5c0aa350850679a4d9b1949c4d232c8ca7774cef41c9de932adc921939e25327c51e14b9de523bdaba0ec9ec9232c3ca71a478354b88524fc42b714282b51d2d94e0ef9a19198c3aa415461b10e833a3c946171b78592947434f35a85960e243470fb80150adcd460d14273463924648c8c9e36541f79d68d95015d99e30f8c3a2cf8b420ad87da1f7863e1a886f21b39972015998e66688ee0e881f664da3a666e84ba09c8e9e41f99b66448d42141861909ccbaa2e382710adcb3e2d086420ad99950c5c41e87642b7015998e0ad81b263942b7015998e66781f664da3a666e84ba0208e9e41f99b664482b60c5999a23b83d20d383ee65c8d4214186aa186434f015998e66d83d207d99369b38fd90c5c1f664d8c3a24b90250adc1f664d864a0ad841a666405707d993613680550adc1f664d865e198992e97d99c5015c1f664d831618582b6)) (q (ReplayFast.packedGroup 6 0x7e780861ab838e4cc839a0f0979e28089e277a9f569968d5e072910a1bba70e23985ea67b46af0218d026c2881a43090862bfa6861ab8e1d203dd323409b0a26f8a5e39c8aa24639332491a55a3ae9fcd1edc4fa13c9bce77a83ee274473312590a1137cd2a137962d1b9c9ba25446c701d80ba91c842204046af3789e59172c9ca26f9fbe5e79f9d16dc6ae8a145430439bcd13dc11609d445b77a8dde40642cf26c8b29048c2ce04840b735380b60d2431f1989de90b3da2e68d8ffe8a2a83a8c3412380e812108ec1a67b6412317281228d0816605f817201c940d073c49605241778d0856e88e412305d85ca07381227b6823a4ec875e237423b0b381ce80398861169705048c5ca05d831e13d8b7a7e285b608e81ce0a18eee68d9a2e15081228d79f9e5a887b61b1875e7d5873e07046c73bba35e7e796a21b99fae06d86c51b9cebe9c786de57c9f55048c23e68b9a3625a8c060bd81c22ac87327d586e6895919e36381227eb8ebe9c747331cf873a56f44f716d823a073a00e621845b618981a210a00e4e99a2e68d85426208f4e5808abe61b431f17281760b3e2f2073423b073a00e68b9a365bd973a5c188161508c625cd92b245e89161cf96c9073c7320739eda24a81f233b9e5a08ea0b61918ed67f388fe3de423b6f3823a81441cf1cc860218181cea02a51e7969dea4f182ce5788ca258842cf5bd828a5b8883a7e241cf68b9a366f3a0529f18b9e07ca70e77a851e2964177172817680395062298b8a073845a7e28e8e19190027968e760b384f67eb8ebe3ab9eda05693b217395de0c784e913dc4f6203982a2b9982d13dd7222b989650b3d706618986e13d8ae64f69ed905dc5ca87e85ca0a182ce22781767b693b22208eee8d79f9e173948d220deda03f834f06c9b0908ec23a14585067f3834e77a41778d081762208b2a7eb8d8f06d913a6c2488326c81760b3889e8d0902e0a19a2e88e82263bb8c0620188823638f1217fa3cea0283f69c74f13947a71e4508122888877aa084d8f412919e90d488316d97224cf933a5b897325ca8ae67eb8ebe3b28ece7f39fca7ef8cea3778d3e399925648aa0ee3638f122f595c505de3423a3816a05d88820a1a23a0898eee8d79f9e52387b69c795da0e283fa0fd8cd241f548f5c8971a2539731220c8823e18abd227d7062279eda33b81b20699e5a6c29bce88a864602e8cca7f3838a3dec50a77a489f606a3423de85fea02889d3ded7e25c1a51e8919581220ce8e05d923e310a332413a71e3de83890b3c2860b388820ab892a01f810e18081494fee38a7ef5143381a229318d73a5bda60e5cd473322c9f8a2de87325929705296c7b6796473360e980620c9739172c5ca1cc497325c81565c0497352d815e514489f2969e59200d8ba02b98d51cce03a1cc889e2009a2e68d8541200c9725a294bd150cc0a3dba1621ff87d21508dc6200489f1cc8f66991873268b9a36227966d296d7061148019227cf669e98c0a4d4822e1d987fe86f889d1ccc732527a0211ccc73259594be53994e25288972205a60e4ac917a2969eda23794be177875e5024a5b16d85f2245874650247331cc949e4f8935a4fe473353494e252f8a5a1cc94ca2be9fae3189eda1768fb250e4c6317c8ece5028d8a7ef473353894be541948e1cc9f563189eda17781b250280fe6c24c6317c8779296d4d252894be515880e7e2967e3a38a5a3108c4a48f8eee8d78c6253246c79939b09172d5e617286c617da5e91b1e0a64699f8a1a788c1172e03a57985ca17d892a7b681a606c9bce6c28586043806e5858149172c5ca4699f8a23087564fb893218086061b1a6560a546c77d586c68d79f9e5a880ae59646c708b9a2e68d8c06a0882f681c838245086c5172d1a67e288c253894567e285ca9d79409172c5ca7b6891a7d5874251e55e7579a3622e185f9318cc6253755e780ea67659793fb3ec93fa85180ae5799e59597e6763ec965e32c567f51594d6063967d5a8d8b6632894e627568b22da52a7e2567f0579bcd33bc4f213e84fe33b566f20488ae7e2549f02b949d4fee1464fe9e59579d5e65a053fb60d93fa5cd565f51594a250e81de9a9565b1d097a1527c2da618482f402882e527881652c482f20b8846603565722e91a67e2564f125a04e409a71249e42630e99c81022d1420c9808a09846c31b080512c8cf822c84b830558b81592c84221397d5591cf7618ca1ed585ce4a180a811580ce5e2b9815e988556f21e956e05fa461446c8b25c397865fa982220c91193f6cf823f653b769e93b65394cef7f38cee6f355f31cf874655052db39292da392a04d57ac34a8a58e65579d7221149829578c4525f5833e55a55db957837e9478f7a0b18c4a41355d33e69ec91e7c79e49d55c71cca0b270649af26589ad56dcd46a16525b32e92592d4cf6e2d455ab33aa559072cbaa072555f0eca515422c05a4224e730178e71083cbf2083555702197a539dce8239d8e8e01c8ce1) (ReplayFast.packedGroup 6 0x13b9dea1d3a0ea7ef481b7e78cfe6c2809e295a0ea7ef83d61b1e38a26284e39d6a51109cc27208e8ee683a80a509cdfca0299b0a7b6809e2958a867e78cfe08ea0ea7ef83d68e2827226243137b688da2488019048cde233fa4dd029db0a02781227b68a8a02941237b69b0a029809e2959eda7f29d3234084b66c2805a0ee88c6430908642f918e2a19f9e26281227ef423b051809d048ceb63878dde7f3409f048809e0c484e208e806e052810e1b19fae06a9bcd1b1ceca0c4e3a608e83127eb9eda01b86c6052810e1bbc1ae6f346c708e812e108454333d8d4223d9222489a19642c834a000a005108c06e8e7431f8eb90ae865a132004a09e77a9bce102a64d0c4dd327b6806e31f831e86283110c7cc7e1358313796831e3b09fbe33d83be0c489b227fa5127e7922642ca3ad0c4c4fe3b09fbe0ef8b2a4d98a967e7a03e53da3ad08ee3a674c84227ef8cf64cc83127eb9b0a08e84e268b9a3686d854228980863498a6a8b6899a8854543272a6ae3ac9f9e7f38d3e36592264618afe26244233b182390c4ceca08ee3a608e9eda0299b0908edb0a7b69d320ee805a3b09fbe33d823a26c842242283121259286862a1b6045998a84e802e01f82927139bfe19fa7567d59fd28928d223bf86d21b68eea483a6a1108ccf60ee90c247ca5120c7ceae7f3423b74c8cf66c29eda0ee8eae7f3a6ae7e7a38a9449222489a19642c830e06784964a19bce2ec8d0a77a409f048809e08ea7367f29d320c784221509fbe0e79dea2a78ed1150dd321089fae0e3806e9a19e5a12a8d02378a4b27e7806a297854226c8e26254454392c9f9e297806e9a19e5a378a64e3ae9bce387a0d67f344230e3806e68b9a363b39fbe0f1839e1b1431f7f2806e9a19e5a12a8d020c79fae2279fbe10889b23b48a9e77a88f6489921281044237ef9fae7f2806e9a19e5a378966a17f8ed29938a9e2069bcd0c7c06e9a19e5a12a8d023788ece7ef831e26c89fe7e78ebe0c39fce43091f2944431f3b39fbe01ba6867968ebe7f38d3e0c7a64e0409bce030915e77a431f01ba68679683fa17f9dea052915e150423b0279fca0488c7e7b6823a0c7842206f9fad019c9520199c4d108c38e01b9a2e68d82b279684227ef83aa0f486c777a9f56030845b093810227b8a125e244233788a160b58b2a99380c23ad8a966f39dea7f3810a27395b50c7cc7e0c7806e0ac9e5a3b99fae7b69fca92c84227e78a5e3b787b62bc951e3a595a10c7deda01b82b2056831e26c8a161bb81a66f3431f01b82b27969eda7f28b2a2a586c66f3845a0429fbe3b590ea3a18e9641e83460c7445b108a56a0b58eb613380c27f3a71e116423b7b6809e68b9a3674c823a0e383b60ef83927d59fbe77a80c2948a7fe1baa24e99242d701ba57508edfca7b69d3212d809e048823a26c82d67eb88de7e7a4b23b948df2978aa10b5c9b212d8d0227f8a167e79fbe0c390c242191f20b58d9508edfca7b69d3212d823a7eb8ee6227cd0292c9f9e0c38a5e0bace2a430423b31f8b2a7f2806e7b69d322a582ea91d823a6f342eb12da4b23ad9f9e7f3830e37790ae47b95b677a80c2a0d409f027889e0ba48a70e38325227db0a7f28dda7ef84da020a6860529e5a0439bce8569dea1479756220d0a27e7481b4159de90bac09e0209b0a0489eda0ba838e0f5a1da7ef42eb0ba880f125833205646af125a0e90cce5d249842eb31f82ea3b99eda6c2833226c86ae1bbdfca7ef8cea7b68082043814a1339e5a37885ca77a8b6e3b545cb13c8d4236591f243643337b686ee6c242eb7b69b0a7f280a67b68c7e6c282ea28389ea26c95567e7805e0208eb67f3833277a83f275e43330288d0a42490d50bacd1e0208b2a3ad8a967f38dde0719dea0fc8331071cd0a8a595b5027db0a7f2812274c8d020279eda0ee84b620690c247c81c626c819e6f382ea7efa51223d9fce77a8b6e3b942eb02984b60ee82e9071db0a048809e31f81c61729eda1bbcb2a91c86af0679bcd172dd327b683ba7f284b607182eb3ad8c0e7f341c77b680a706e9fad027dd326c29fca68b9a361ab849612a9e5a045809e0e681c5027dfca74c86ae12a9e5a045849692b9fce3409b0a02789b20299fae9a1807e0219c4e3b39fbe908a512489954642c809a028a68a6f39dea6ff8bda156a28280740a712a9e5a1258ada02981a26f341c777a855209d40a7045a4ae071855a3829426215409f7f2811692b9fce3778d0201682ea31f9a2a68c85ca7eba6862ca807e0218ece2a59c4e7e79fbe24e86ee2718d3e48892265518cb647b90b2461809e0298e629a2a7562558f563fa86662f39195172c11692b8ada1729f9e5e78ed1172c5ca7f28ada2978e7256391923b490969a1880e01f9c4d1abdd323409b0a1ab9fae227881a22090c202190869a1a042796489f3b39331220df9e7eb8d026c2830e43091f21bb480f0ff9dea028978d1bbcece3af9fbe7f389c694446af74c9b0a68b9a362b6880e))) (q (q (ReplayFast.packedGroup 6 0x7968a8a2a39fae7e7806a26e8952460918e47b92325438d966f3815a4cc407701d801102cc0123b1800501dc0061549989004c0067f2801212580760299e5a12aa6b5029c4960cc407700484967f39fca001809e2959b0a01d80b279680823769fbe33a821e22980a5087cdda7efa1062a183e67eb9dea041c9ca54f40b36c29fca37780060278a568479dea0419fbe33a83b20299a2e68d80b1041e13e00140776c280121259fce7f28dde001809e2959a2e68d9d3234084aa796807677a839a0419fbe02980b32a180b27eb94ea6f341077f2801212a9e5a12580060419bce0688ece7eb41070019a3668b80b315684f501ddfca0049d3212a9e5a045849601d40a76c286c67e74077001855268b9a3609d40137f39fca37780060278a560299fbe34f95aa48e924284c91ee845801202c9b0a01d9dea0879e5a9c7a09e1188e6a6f381062a580ba5d3a435087c41226184c234c8d367f49f9e341a636713407701d841268b9a3684780c2796a09e6f38ab21598102953822e048cc0611a40b30049fce0278a5656a9242845922a48ea1960019a2e68d898a7e7812277a83b25578c869439fae13ba71e14d9bce29c84c202c9f89048c0060f984da84140137f3809e29595aa490a0fe48ea132865800674c908a6c28122796a09e6f3815a77a839e004415b15983fa02ea4369caa64d048c09e29595aa490a0fe74c908a6c2923a865812277a839e231a50e0c380626f39f9e0459c4e02e893e32b412374c908a6c280060fe855200780e313186d5029c0a63768005029dfca7f3800602780a66c2842e74c8d023778a560389e5a0489bce836a09d048cd0299389b22829f9e956806a4628951038dd323408dde2959a2e68d84c6045827613b855a1549bce77a8d463b39fae9568a9a5dd9239029dd323409fce001809e0299e5a0389dea9c780a20e68d460878349038ca568719bce82790f24218e6d029cd020019a2e68d84c60299dea0e6a4e23c990ae10aa1967d5a52e94387c613b9bce7e2812a02cc7bea0240a70458006131809e0ff85523c9848295f83c27d586de1b4a091001c09e2959eda029800602c9fae038823a01d8d2a0569fbe04884960cb838e0fb9dea09c8a8e7e742733508cf226e8d964889226865918619889526f380026648819048c0b27eb815a7ef823a0388006029809e7b68a562a3848a7e7838e0fb841a33c89ba77a81223509e5a36587b6488922686591860d28002254423b03880b27eb80060279d320569fbe08e84964a185026648a8e6629dea6f39f9e13b89ba544423b74c9eda0569fbe0ef80b27eb80060278a5608e415b0018eaa038c0b27eb8006029809e49f80e212591be7f39eda2959a2e68d9d324a18a8e7e7806a343815a7ef83be26e84e2254415b2a091661ef998a01b810a16b80ba0a98ffe88d410b344998a030a5220198159038c0b27eb9eda7f38006029809e04280e27ef82727968de62a3848a7e7838e0fb89ba33c85ca77a427304280060298076134410b02c9fae0019eda0278a5674c810a7ef83be08eca8e2799f9d042dd3202c9fae7b6810a1bb415b01b91660a9a761042deda7f38006029809e295810a77a83922a3815a7e79e5a2a889b20c7415b135998a3c9858610c8311042c0b249f8006029809e68b9a36102a52201b810e993823627c8a1a2f18e323dda78502cc74e0014067102a81d001c10a3b9810a00180a60279fca7ef8cea7b680762959a2e68d8a867e7806602c8496056811614099929298e0277a9bce12383aa1988f160a490ca1539186403823a24b841a98d9fd23419c4d08edf5649380b734c920d02cccea7b68a5602c9dea0ea8d4202d9e5a13381221068f25048c4ce929858a0c440b301d80c20fb8b1e04040677e79fca7ef9eda68a9a327f3806677a880e14283aa0bb8d3e377893a33a94ee56a89c226d923a490908686591ee32d922a44582b60d28e663d68fea36485e220880b243ba609019c0767f29eda03083ee04089b201984960c9406733a94ee56a83d24909f568458252019410b00180e33a780a502dcde213ca366436400700180b63b940077f29eda02d9fae0279d3212d8d0229580e277a83920429fce06b9bce0489e5a37884f2387923a490a13283fa56600188c5048c23a664410b0e484b6340a55a142923a490a19683fa50600088c5038dfca7b69d3212d8d02029809e2958d5e102801603889d21609bce7968de28368109038cede02ddfca7b69d3212d8d02029809e2958a867e7806a02d9fbe0ef82ea23140b774c806a7f29eda12d8d0235e88f277a83922318aa225690ae4308bd286590869569fce02d812279640b72b680e268a9a320458ab66f3850602aa7ce02d834235289d646691de1ae86b67e28e567c640a709ca3a6029481b0d284f2796474f2a2809d09cdfca0299b0a7b68272125815a1d39fae206a4a614084ee77aa0ea7ef8c8693c955d206dfce42888191d3db0a0278a562a19f9e2069fce9298502) (ReplayFast.packedGroup 6 0x1e444d38a6a051133d5820b794010adc2b641c44c31309b7e13c9b65131dbc26df9bc66d98de233a85c9130c4fa479448369384fa6a842b7162892906bc2b66be81ae69344631258ac108dc4ce49841c708d8711000c1c60008ed6117cdca4cd41c707180023b593360acc41e24c41c73b58ede00081c62c382b2051a1350acc0723478dae49941c700081c6001a03a3b58d1e3b79ece7b48dde117902284d95563fd8ffa12584ce7b082b22ca9e0a33f8dd62a5a04234e8d5e48e9d9647b852239a445f3b58d1e36b8cb2116e44610cd3ea4f993a641993e110acd4657a41c700081c6101c1464b543f32e98c3a41343d722890590f4c24e24c434323a93b9071c1c63b542a71fc9a523f78b9635d41c70718e9e00041c70a9800200181c60d083ba6bf83aa6a243bb0f583a6777434300180020a9834207140cb0328185071c082071a1da3b541c73b58d1e07193fe49c41c70718ed50ede4668ed43a32718f490d2cb963f341c707180820c541c73b5810e24c81c50accb1201ca785071c0820ac814a12581c60d2a1d9071c90a6b89f4e7d29dc678c8dde1428d4643681c64218e1a3888cfe2b99f3e8549f410d2c0820528d1e3b78dae3728fb291180724fa8b164e94343020838e87642a700082a60c3431f06c88650c3c0829b390290b5d1364fc42a70fc8ed509cdae20679ba9027d29613f84fa6f2401f6bf819e6f040030019072000838e0079cba0c382720279d9644883967b29ea63b799d267581460a9409f0c3827200180020e3809e41c42733b7830e0079cba000838e09c9d9644883967b29ea60b580ba0c74273007830e67499d672e80020e382720c09eca0f19ea50c3c01e6ae8006007907272e80020e69d960f29eca0e3a81e0bbc19a6e442a70458276093825e29d82d628580c602e8bc616b8fbe1ef9361027c0c201b8116040a72a01c806732ba345007c2a6001802205180020e3809e019801e71a91220e89d2273e834202e82d63b7401f001809e019994e65480020e3907209c9d220f49cfa0c09d1e00781ae6d3401f045857e8c082ee007888e124406700180020e390720ef83b60e480660c39dde77183433b7831f0b58a16031a03a0948b2a9ac8ad50c3c2723b54303030806e116427323c8edd019c3920ed83be0e3811699380667778a163b74067019a3020bb9f461b7a239087c21e69b83d6748421f0ef83ba6bf409f08782720279a6d09cc21e00083ba219421f00080b2001838e41c811615f82ee8c080ce0e0823e332849222291c502cc7ba0ee83926a2400300182723b780027b39ed23779cba02c8d022958a863878a367b040b308780026ae806e7b39cba34097467b0830e430908602c42a709c8005000c0023b741f73109021018c40224c40133e79f4d000c00609c80060c7800200481a66f2401308780026c180ba001907204582a674a8ed655582d67e684320c39f4e42c890a44385e213b80629748491000c00608790720008022862806e69b84b66c0400308780027499a6e37780126d38ed614588f22859c6a4068a9680e8b29004c21e0009a6e02e9d26377800612590723b5801228582d671a8432351850a80e9cfa2ca890a2a585e239a916a4454003125800608790720008ed655581f60d083026f19f96943a23e0c343035558d020c0830e0699bb90d0ddd66d9830e14590b2443891217841f755588f26bd9a4e0c3851642c910e2a985e26bc890a15e8e5a6b84003000821e6c080ba125800641c8ed600495560b59de27e58432142830e7d290b22428859000cd02125800608790723b59556004834213b858607d83020c388c67dc80022a9a17e9414303377830107dddd607d9dd10d0d55641c81160d09af6775a73202e850a3e1940d0d0cd0237784960c0830d004ced61258116357857e0bb80cea0788fe101818a3728dc2004431f051802109cc49609c4313250934d0c2c9b225f42ef15f9ef90baca5e7b042b706e819e6ef42a77f084b674a421f00190720cc849606c821d09cc33241c421f0879cb908ee2c2911421f7b38c0e7b441f70c385122a941973f0902902cdece54c9ed1027c19e6d340131178b1600480633819021004e4b622296462488ce24fa8195001c0120018eb2018406b0938bc5018c012001809e7f2806a7ef806274c84da02c9e9e6c240b30189d321368a5602c9dea3af9fae5579226461898a22040b30f989d26f381a24f6406301d9e5a3788a5612a80b26c28a9e77a839e2a79dea350807679684aa3788cea387923a490a19683f922a231830a3648002018a286713872a0949f5502cccea295a4de42240771578e02038406b0048eba0014013001809e7f3801201a84de6c280b27ef807677a83b234f9b0a2958a8e7e7a38a33c815b07d898901dc006004806a0f9848901ac0120279d3202c9fbe01d9dea2a28a8e01a9fae7e7918e26e923223d406b33d8a562a28a8e7eb9f9e01a86e501ddfce02c9fbe34f9d3233d8012001809e2958076)) (q (ReplayFast.packedGroup 6 0x45f903273b45e317f80220fd85f217884de1ad45e313887ba17887c622c86f24269cee14b8ca9178c53e1499e51142e1b6408a5d29ef8ffa32c9ac214a84e24cb850a3da8d76268885514ac482137c10e1ae43a38b092050c0c01e001880e3b4830217a84964088ff63fe8c4230e8cb2974902a393813a04b881a3e28f3a3cfa6e2222885a94f8cd234e8f6a35c85129478bda1378fc60f688220e88882a139c421f090c2421889e1789fb6792852a7de489f6c09b0648d9afd220c6f222043a37499d2a7489a6e0e89d19220c88222785e27ed8c0e7ec489f6b4864e2439535220df461789ae10f6c8827489a6e0f69cf9220c8820f083c66bf488b40aa5d232c90223fd830217a8ed23fe8e4e04e812e206850a1538536208851a85888b1208d51654b906a549450b40a8f3a4ff8509206cc3a4c484e2206885a208a51e033a0f62f6a43608f8cbaa0394cd220df460f29ae1208c4e22088792219dfb6792852e6f0485b30b8c3a9538016030810208b8a120bd482310c84d222e481b14d854e120480f00790223fd8ffa40a9ac28b08ece49f91460ab8fe21efe4963d143034088ff63fe902a86d83028b0a78645192911eedcfa3069f490c0c60a86d90223fe8c4230b8c3a40a8ed21ee85661ef8f3e4cba6e235c85120c091d91efc60a159a34232c9312008a5d249886b61ef909a808874295847bf4088c2e30e83021ef47c778f9d1612a9f7d1efccb24c4946606682fe69b47bb689a1b6974926200890223fe8cb240a87ba4c48f3a142c50a4cb47bb08d860a13b85365d8806e04085b21ad89b227b8a128d086e622d86ee1b887b70eb839e73e47931e483ca6c19a4e14f9af11e4dd2a6d3853e745453714d88c91d6c75a8d2a2e22b58b291d3c37a0df8036857423708d9de11bbdd2212a9e491b9dfb27499512778453714d839e0ec9a6d1b5dfc27ec9d267939b027788cf654f46c7803837a9f1848207c46bb20781491addbc6191db4e12a9b7d178ccf60f2a42e42245cb6a89b0614b9a4d160c5226a245377489afe0e69ddd146c58214d9de61469e51160de3e7e08522774454f9938b1244e45437779c6a0f19dc514dc53614a9d7d145ccf627180a25518d95144cad62638b29142da5235d899a140c9a22ca428b3208289131ddda6a281a26d944831209de675f852e6d944831208c9e1489bc9120de5214e9b7d117d71e2bc97210eddd1a12a9e410d1de4612a9d1d0c3cafe2b998950adda26310a43604381822b18bbe225423771a84aa75f40cb82582ad007e03a000c0ca007800202dce7e0ad401f001800200780ca0ed9ece7b28cea02d8f8a020902a3cf8ac20c38496051838e08d80924909ec248a8d9e36489c634e8d426ae8346765445b02a96bd0edc002032800611780b741c80b638082b73a28e9601c932d0acd1225af42730e69ab9032c00609c80020ac80ca0c382b5032c272007800600082b213b8e8a3a58e92116a5d28b0830e03286467b28ee672e85826e49262765951205182cd0acc27200080060c380b797480b509cc00200182b209c42eb0689b910acce9601c8e8a40aa5d2911a2c234c8ee641c8582498843e05184c509cc01e00080060ba8cb267499d66b0a5d237f80b60ac82723a98d3a35a848109ce5d202d902a34c82b23b99eca67599d26b08dfe3a18b1291c8b0e911827281f8f8607a9ec20fb83ea6ae9ea627183b513fc66670542eb32c801e7b38006000902a97480b64088d320ba84329118d3a35a8e86120dd967b28ee697480b640a838e120814685244837b38cea4088ff640aa5d202d8d322ca89b236592264848236125914a78290a62159b9108de5d27b3a04208d9e090bacff63ad99a27b1893e33693ea0ba93c9032c0ca40a441b9b393464e04273408a5d2885804612440cb41c938285540b741c8e024f5401f000800640a801e05183328529071007c0ca40aa5d24088ff63ce84fe0c3a14a6cb902a032a5d24088ff63ce84fe9e2830e3728ee63cf809202d8dfa32c801e3a1841a8298b29007cdca3b9932e3a98f8691c8b1213093c20fb83ea007827212089c6242939513fd072045922d0ced70a4189705032d0223fda5d240a80ca02d90720ce9262162a6b90d0c3420e483aa748434371a83be777433b0328e9613b90223fd8cb29749ac241c9262162858248384968b08ee6140a03a2ca89b20ce83429f780b10d0d31a23a84fd0cec33a0d045033b9843e80e84c703f8b29032d02237ea5d24f5830e4088dfa97493d6032a6f28ed43b73e793bd032d02237ea5d24f583b640a902237ea5d24f58d329e28ff632c850291199a23548d6a3a18d623598b2a13180ca0c344e34c7a5910d0c3424c644c721584e2130a591032c38e26c8cb214080824088c2e30e849604ba3b62fa910a13780ca13084c64c78971140d3ea3e185ce4e94487125848513fdd167de854277444fb7c39d1e1999c4513cdfa27769f8e33c96bd138c5da008441b300a1f21068ae9137cc7a) (ReplayFast.packedGroup 6 0x26c01e0008012181814604f832600781460cc8002007813e04c801217d805e2c780760268ed22c78fae3cb8c429db89ae28184063588c6602fa739026c0060078146008823601d846635084de0178b1e3b483463eb89b2000801217d813228985e214d8a7e258895e36592228658c8694683021a8809a48f8e82063926e82a409b00781460018022000801201785f61818f2e41d902a3fd91261f1891a0a78f4501dc01e0178daa2c78fae08e405f0008012181801e04f81460c9801e0008012181805e17d814614f8076851874e217a0921b4892501dc14604c8006008813e181a68e17d85e201d8ebe274834606886b501dc46613785f61818a563b48b0e2a185260ed86b626289c6463924602683ca01d409b546815e56440777499c923788e15017c0020368002007801217d8606001814600881320cc902a6b0a6e60178ed22a1807699382ae09482b603a4077295853602685e1017d02a3cb8c426b08ece017401300780020048ebe3eb807635a856a1014077007814604f8ac200781ee00080123af8f2e3108a92258a7d63fd8ffa40a8fae01d8eba0018146008920e182a3de116842659890cd116cc023e2838e0d18dd2116a36a034a435142cd6a101cf2e32c8ffa4d78ea501ac06a14241ef0008012036cebe0078f2e40a9ac2310805f2a487a20ab401300780122c78ed236a8dbe3eba445004c00600781460088132295800214f8ed22a1805e0e385f203683e60fd83fa178833211983b613789c6262918e48c8d963678d3e00440db0078406036415b6a885826c140db000805e17c838e007853e3b48b0e036913a10980eb0018146008833203a86b602a823503ac00605180223cb90760cc8ffa1ee846608d84823e784de5af40db000805e17c838e007853e3b48a860018146008813229585e20cc809b11982360ed84de35089c6056405f007853e3b48a860018146008813e295800218284ee036856215485669a383261f186b611983b60b0805e02689c6262918246491ee42580ea0f29d2a7498dde07b40db007853e04f80da040a64e03186410adc5420ad9f460e59d21190e3420078146000860a00180223cb907632c833240a85b29cf88b6119a1624c482b609786e1036c01e051800218284ee14f8ed22a18006008833240aa6e603683b5178d8f663c82760b0453f007813e0008ece07d8a92260902a6b08b5e0ab453374a84aa794452b1e49fb66f0853e7de4527033a435036c46608d80da1b589c66c040db5d580da69b43b70ed9f95147c06a7e4850b2729af5048e50201ac9ba26f9afd007c006007806a048445b08d846613786b60c08459137ccea33d9d25119c6ee7ec430308d86b614781a26a840cb7e89d1e0f29af901adac240a806a13680c901ad0223fd8dfa3108cb2974902a6b0806a18080229278ebe0d185f6181a14200882d61ad9a260c0806e040a2ba3bb8ea632e8f450c0c1a20b0da6e6c080db12a9aa101ad0223fd8dfa3108cb29748ebe01d806a17f85f2008a1b668980da2a78d6a0fd8ea60e2932e1ee909a0b0810e052802e01f86420b1c28a73686526fb42c30d186b62b28bbe2ee82c6052802e01f86420b042c701086428d0a2610b0c28a0689a6d0a2c64e19f9c1d036c06a17f85f201d902237e9ac2137802286d8cb2974902a03684e23ce824f6949add036c2361ad85321f1a34222e406b4088dfa3108cb23af828a17a80da0a2812e17a902230b8c3a32ca5d240a9ac23ae8ebe01a824e3cfa6e20b1853628988221fe82c20aba1be0c08fc63ee8d810c0c7064449f761a092890b0c8b20b082ae3dba1be2f18fc61c442c7993937a44e424f10c931214da74202e940d01ac28a17a807632ca5d26b08eba09382c601a88220c091122fe91290c0dbb6774851e78f406b01d8eba14d806aa1a83020e7846675f406b40a8f3a4088dfa30b8c3a6b08f86423932e35991da3f180690b1ccb29749ac222c932622e424f4c484e214da86a0ad8302093839e75f9b661499dd20b188b90c0dc9271a851e6d342b71ed8541036cd6a3a980da0e0428b01d8ebe00883464088ff637e8cb2974860a86d857215d8e8a48387c64cb9a864c4909a0bf9d267468a5e8d0882d048c01e001902a048a6e61818dda3b4902a136a6e60f985f214241234088ff63108c2e40a801e0018302181860217d8022689828a3b482d60ad837a0e0875a32e8d6e35c8ad62ca812224986ea4428f45048cc2e30e86fe04842b718085f6408a5d29ef82d63fe8cb240a9ac20ad42d7689810e57ba44a05242b7180852a68985f618186b61b182b61f1912a14d82ae09489250adc2361809a2617d86062468a7a1ee82ae01fa1be23e810226c86e60b583ae1bb428b1808022408a5d217da7be689a1b61818cb26b0a2c23b3998647a82b614a86c60d1845e0a287c62bf91a50d1c3467e943034088ffa32ca5d26b0801e001830217f85f2008a7be86d83a23b4850a0fd87ba178932e0d988b270d87c6238911a)))) (q (q (q (ReplayFast.packedGroup 6 0x116c002108c10e10844270a580020048eb23aa81ee3a580723a28dea10f931238f83a502cc0028e980020048eae03880b10eec28636143131269e41038c94225193d102cc0020048eaa3ac80b210e80e266281ea1dd84e1038c0020048eaa3ac80b20388e4a39183b9038c0120008eaa3ac80b2038843d06bce3e37a83a5038c0023918e4a0088eb2041993a3a28e3e885806e8b640b300480023aa8eb203a80b26628e9601c800238f8dea4c48e8a0e940b300080123aa8eb203a8e3e4c48dea07a88223a58e8a01c83a5004c00200480b21378e4a1798046251831216190b502cc0028e980b1036c0da402906641a98b502cc00239180e202c81ae000801239283bb0d2843d0a9c046694a7ad06bc00206b80120008e4a0d280b203880ea00493129e78ee20008e4a86d8df638f9a52459a1e20a998fe1fc8fc635da1f214040e3000801237d80e2000801237d8426000801202c83ba9e78f8a1328eca392998a0d2a1e213b855614d83aa0ed84c66be80a213c43bb37d83ba038c5f203843bb37d83ba109c5f603843bb39293120d2853502cc0028e980b106bc1ae00440b302c80023928e46004834b04594f102cc0b2004800237d8ec249f8d120d041af45988d666240b30008ec602ca5da00440b3000801210c8ec23b180b24c48dae0e8800210ca1fe407909a3bf8e4a3919166662a18a0a4807e1f582ee16181ad0cccdca371810107bc1ee76581ee0ee9a890a5e3a600041f30209599004c0028e98011047d84e2b7986d004c00239180020048e4a809a1b65944013000801204781f23918e4a0cc802286d802a64e81068b683a21da843907cc29604780120008e4639281f2008a1b600a810e64e81068b681ea405a3561384297000801204785a604382960cce39e01b876a10d429704785a604381f304780120008e46392a39e86d802201f806e10f8dae3728ec20e8a1fe167901e3bf909a0bb92b606e9a6d056c34a35d411f04781f20008eca3b1801217c85fe043927e3918e2e38fa39e6948856965a05e47a82864078aba35d87f1047c1f204380120008eca17c8606056851a047881e8e741f30008eca3b1801217c8606120815a49f80021dd82a5056d44e138410765399d2126805502ace4a000401302a8106004815a850800207c8e4a00841f307ca6da07c80022e184dd07cc23a1708459056c0aa041801216885a605384ee07c887e21b886297a8159050cd22050415b0a590de0b79062504401304180aa05680110add44e08e415b18085f6000806e0ad815a120a64e44e810e5d6415b0008eca49f85f63b18159004c0aa04180023b2801249f85f63b182b6056c2a62469b59004c01206d81590a9cfd23488e2e0a942b718085f6391944e0b5848208e406704c8065041c0aa0008e4638b8e4a38f810666080b203aa1b6689806e81d81028e78daa9e1811a8859b31041ce4a3918ec63b285f60ad83324e7891a14685e6320973a06a90320b59bb502ac0aa10981060008e4638b8e4a38fa1b6130a3222088c9211644c34c4a0e608d410700080aa03a8ec249f8d121098e2e04181ea13084df594a025130d27e0d084e1116dd9678285227b4442b0b69409109c0aa169842604380023918e2e3928e3e8e7a1b6008808601f806e4d693120d0a4aa10aa7667659cba7b49ec26ae9c16351851510ad5820ab82de0a194010d0cda6451a2b503ac34276591227b240b303a80b2765442700080aa16981073918e4a008810e53c80ea4879c6902ac00202a8105101cafe55e43a71fca2b502ac0aa15b84ee0008ec63b285ea0e98e4683293123e283aa0ed9fa27769d1e33d96be5d880a26be43b739183b6569a79e2be8ae656595ae2659b863008b4a4a343b741a91550ead58255e958a2bf9f7640c9fa90e9c5ea0008ec65d8853502ac0aa0008107392860902ac4824ff80023b18eca17a80aa6479b666469b7e6f29b4e6ef9bc23518cf60e783a60ea8106693806e0ed902e4c48e4638b8e3e694a2da30283db4058fcd0edd44e57043ab41a906e2bc8b5a63b8d910e9c3aa56040ab0008eca3b184820e983b602a9de67ed9d2a7ea95122c08afa39195a502ac4820f69dda7479e467e880aa3798cf65af906610a43db2a683da56ba25e84a95a62be95950f6ca9a41a906e2c08b5a495922a41e8d9e9439ddd0edc48256083aa7769d1e7919fa202a8cf65af90627ea8de610a43ab2bf8af255e8a4255f43a70008ec63b281aa4e743337799fb60e79d29027c09e492421f0879cba6ae83ca7b242eb06b82ea6ae43270f686de14a431f1d5a54d0c0cf7e339429f0a788710bac2ea7b142ef7a584fe72e429f0c782ed09cc506860866107ac4c207a423b54a9526418952d08de0264c441ef23b83aa0e99afd03ac0b209c9cb9036d86a618906261940bf2ca8ed1026e32215ca03501dcc026e18ca64db405f01ba68d007de327d284aa73e40137769e461489fa9000c09a007805e2c78fae000801217d80761428ed1) (ReplayFast.packedGroup 6 0x17997e5fa405f2f8a3d65224027316a719005c22e987401326c8dd5001c006000c002009801200585660174027009845a00540270048026005806a83d8d6e033998601889d20008296122998a0878236392a79e3b8802287880ea90d8b12120406b004801600989d201a83d6000848a164857e018809e4c4821e3928ec2008859e42682fe72e9d2a74585d240c8c82621409f004806a0db80023918e4a38b8e3e86d83a501ac002009848a0048016164857e01889d2033a59a95c8cba3348d6e087900608da79e392a1e200880ea0a98481018c012005802624c861624a402700980120058002017c0ce57b810e912a39d016c51e07b4027005800210880120d783560058592166857e009805a01783ea005810e00085e638f8e4a38ba39e10c802201fa216407909a0d482ee4ad87ce73685da7249d161e59305017c016004859a1648026016835e15f8002017844a3448ec2043927e4018e4a8e7a1fe0e8802201f901e42681521678efe06e914d017c00207c8015016c0120d78016000810e8e78e3e38b80320e9402700480161648929005c01201680c2009800201883fa005a54e6618d723918e4a3b2860a0fe805e4fb8c064944063004805a009800202c80620058d6a0a5806a0c78931018c0b2009800202793fe137806201ac06a138409f0008e3e01680120fb8d6a3ab80e28858e4a391834a01b8105018c05a0188011016c026004800202c8e46392805a0278ec63ac860a3b2998a1229a260e0837a8038d722b48a6a28980ca0c981ea50181226ef40cb3b18eca28982b6032851e0c0845d027c05a0008e2e3928e4638f80b20098012027848a86d9a2666183820878d6a130409f01680023928e4602c8026004998a1229a2666183820de821e35aa27e0278239016c0b20098012000838e662829e0ff8eb20f983f63b2944e18184e217288660ac938e33d805a3e7824e34e8d720d98d9229a922628981ea42c89c69d498521c897f1093c0023918e4a86d8e3e87fa2162cf901e4268efe193828a67e810b01f84c902cc02600480023918e4a02c9a26661a1620de40b30008e2e3928e4638fa1b6093406b662809d009c012009856a01a83fa4ff80c2000810a3b285ea38f8e46017806e301a07602c8a1e3bb8b4902ccba22eb8d72885a2d901ac00200985f21228eca01a801215a810a5138e4602c931203680ca2be8ae62bf827284a98c661b9066630427362798a2419984d02cc0020098e4638b8e3e004944e17c848a3b2806a15a93fe158810a9e783a68788d722898ad202c80ca147830e42040b3289800239183aa12083b602c9ffd01ac5f6009c10a00082ea122801200983120ee821e01b834209ca39e38f8e4a0ae84ca01181163ff8ff6885a342483836e01a43bb0ae93110c4c2ea0428012000829e030848a01ba68e0f483123018ee22a289ee10985aa21b838635b8c66041ce4a8e78022046811264e810631343431d299d10c4c59635f98e90bac0120d78026000829e0fb840238f8e4639282ba00882ea248843287fa2162cf806e0d2993a13242eb392802238f859615e93fe64e8106885806e13242bb3a493fe137427368799d60ef995106bc14269490cd009c01204281ae0a782720ae93fe0008e4638b80268508426858825216a83ba0ab42730ae8c760fc83d63d9827293a40272d880250aec0c285898e903ac15292a89c603a41af042801200081ae10081428b882ea4ff8ee22a29ade2f09a5277382ba2ca42eb1008fd23ab80e22989add06bc002004810a0d781ae3b893fe38f8e4638b8b6a0c4a20e2e58c0225d851106bc0120d780023ab80e206b410b00480023578d121028ec63aa8ec24ff834237582ea122810a9488a1a27c85aa1bf8702392a1fe0088b3e64e8bc50d0c0023aa93fe0d0440b00480020ff840a3b082e9054c1526ae43433448e2e0d043131fc93690c0d71a2b897110acdd2a6d3852e72442970c0a02509cc0c23029c3107adf9a6ee852e790411f0478af62b89845054daa21269a6d03add1a0c49ec102ad856418985101ac8b616a40271fc8fd1004c06a0048e8e3a480aa000a43604380268e740ab00480023aa8eb20a580ea01a8e926628e8e3ab81ea02a95265488af27b19bbe7e89d1e1679dda0548cf609c906e0ac40ab00080123ac806a3a4998a0a58eaa10f806e02a80220418e3e3ab8cfa3a08c7649b84cb391a2d9131cae62bf986d109c4d60d241db07686350a9cc0287c41ef7e880b36be89c67e3406b0008e4a00080b246f80b201b80120008eaa3ac80ea008806a37a8e3e391a39e0d2810e046811264e810697081ea3138ff648381ee10e875229e892907bc2a608e40b30a5806a0008e460048eaa3ac843e07b80223ab9a2602c82d666281ea16795262bf951d02cc0023ac8e96a11807793f829d01ac00239280b200084220048426000802202c99928e98eb23aa81ee3ab8dea92a859e10f931239180769ab806a120d576567906a565442702c8426)) (q (ReplayFast.packedGroup 6 0x57f821a0a480221389f2e3ff96aa1d896ae1f5872a2ff885263e41ff078885e1d58925078c01a1a6a3428a28206043907605241371cf95fd048c1220ae9691049e31e3c940d7035a03a5a740d703581260b79abe50d412758f80d60b7943688e880608980228038f729b6961e5a995fa87986124a992aa69791c2049967204d8f260cf842104dc76a8f341274c582de50da6da5a98f728d086222af968d014e5b60149d6e12b9cad014c4a612f9e8900ac22e2fc8b3600a80520bd93ee049875e6708daa333899a182836e3e08cba4838d75049d3ee04d82a22cd8bf208b80520bd8c2e00a8526078888607f8126182836603f8db611041ff0148b362fc822e67082f5078cf82334822e3f687162c88376a17860904dd3ee014899a2cd8bf208b82f600a8f823348cce332a786542a67e04da0f20f799ce1c34137014899a3338cd2332a7862cd8bf208b82f600aa07a04d8f823928eb29a4860904dcc2e40840cb6ce839a77f40531498052738a495014c02a0328136078860a3338cba483822e33485262fc90221408ed22fc820a01441e3149853504dc0ca3e08cce149822e2fc875607881360d8850e75241e31d580ca2fc8f827354137a199d49032cf82333822e1d783663f68712032a86644740cb1d78f8208b83661c48cce2fc8136472a0f203241371d7822e3f68bf2149820a486813630b8f2d04dccd29108bf2233a22e22e40eb03a9c5e14b9b3d03ac53a1489b41014c0ea486402b3e08cce332852608b8bf22cd802a049805204d87161c481e20bd8d562f1861a26a81fe1eca12107fccd22fc8b3649e82ea5da8b6640581fe6ca41e33e0822e2cd8bf204d87121c599320788f2636b8619078d96a64e87b245941373e0846a0db83661b08f2665a998a64e405300a81263e0822e2fc8b361d5875e04d846a0db8d5e1b786d230b8c321f596fe65580526839a3e0ef8f2504dc75e1d9875600a81262fc8136078847615098e265882522828b65150c02a049875e04d81e21498f2664e853f045a39d11dcc7631b812611d8f264c4996d11dd8e23919281078cc3265a80223c9a7de641413704d8b362fc822e3558f822f18d663b541371498b362fc822e0bd8f822f189aa99f8cd240582ea806870a2d9402b3e08cd232e822e2fc8b36392802a828976a40981fe30b8c660bd89aa04d929d00ace4a149853e00a875e078847693b8f3e0fc8bf22cd822e53385664b6a1be866447707886d21b3875e4e081162fc8b3608b94ce332854216b847610645430458bf22cd822e5338cce32e920e48b84770a88561078c75e4e0811630c8bf22cd822e5338f8211d871a0788542158456731e818d158ccd20138c7a0638c322eba7de03745430458cd20138bae1619eba03c8bae334804e7ae81464a044770fc8cca0db9a16106402b14f8c7631e8e4a0fc8f823348cce32e852608b802a1c387120db836622e93820a8847500ac53e30b8e4a3348cca32e8526150836e0d986f2106802a85d45433928f8208b87161508dae4e187b286f911d150cf8208b871614f83f23928bae3338cba1498d76483a54a4e0844603f853514fc5262cd8bf208b82f614dc146999452b53ea7228898095149c22e950451b12b9b410adc86e0ad4517851a4a9144e14649e450f5218711142d2c6013428b28f828a19d864a6f945072c58bf647a43f30fca5c9140cc3a30b8d56885445f1a18d9a11744ff8858e3913cc8aa1a744e322a92fd132c2921f644c304ea21d124c84e58043eb0fa8eed120c2de517447f11f87421c9949111fd45e1cd947d102c40a5f18726600447b19595ca1bd445f9bd9c3903bc0ee2cc41e307f81e1116c1e6894441b106a5d50d5cc020d5444b3da8c0236c405367799da01444277599f6a0f09b390ace10e0ac44231c986bd102c7429d34403a0895ee81843ff20094e50fcc3f204ba83a1808e4a901a84640a8ffa124a8050fecc5631483350fce83a1dc876a1d58fb21808e4a901a6ba6b0902a4e08ff62308eee162a2d63d143ef6b281a669643eb082850e8f4a0750f5d5ca8fc86350f4c0027ef43b70009f190e4c2de51f42630e483b676a82610eecec248543930ed9a820e49a990eddaca76a9cd10dec37e0de8cce872402b011803600aa6d10eadd161999f090e9c63e19543a36628a910e5ce5e42a43831dd91d90d7c7668ce43573daa2710d4d2624a143433a18e7a4cb43274939f550c7d63a58da72a58c4313316a2c50aec2ba3cb428b19c82890c3ccea944430340484790bbc5ea48241cb2ed81c90baca8e9ab42bb336935d0adc75e46842b32138bed0a9c17e01ca33d0a5d01211f42730009ed9093ce9655b423b307a2b108dcaf261641f335a8ee107bcc0a23341eb2c08afe61041bb11485ba9229e060e59d75058cbd205841530e79a99017d49601741233d38b71041c14a8b6810e2eaa05103aca8692540cb08b875e09a40c33a8a45502cc5de1cb8915027c776439406b1f488b1018e29a807405f) (ReplayFast.packedGroup 6 0x5e812202c93ae4ea937e4e9939a3d388422f783fa9a5420f20aa609052c0320118cda052417b02c8789048c0728e0817a083a5be05e81fe048420f02c8431078c03201183f2052417f12f9cd105ec93e01c83f28d3a1b5038c0722508a8a05e8576038413707892cd02cc0b204d80722c38e9649f413702c818200c804605283f205f813507fc2da078c2e64b8417f02c818205f804600c814a0fc807231c9b62829a5de8c8805e22d81220649f8a1f8879a4e241932408001060c03201282a68d0417f02c8e9601c41374d282da4b140b333680b1035c0722c38bf502cc032011814a0fc80b2980a5de6faa03502cc04600c814a0fc807231c9b6204d80d602c8bf504dc0720118032052a03a0fc8c726d88cd200f838a1dd8dca17f843a8e9a83a91c88b28d088d2048c9364e940d701c8c0a24f804600c814a4e8a03a0fc8cd200f8c726d8838a012954a02c803e00c810201c894625080460608ad63af8eb648592f24be82e24ae40b301c8c722518b3a88ea5c222c409f006817d008c72218487e23c78bfe1e795c5006c01a06481220278022803813658a8c8e03580b25ac83e211340b3027801a048813632380d62f38c52089a3424ca81920088a3207981fa081937202c969a18b8af28a741379b6801b02782de04d8192048809e31f8022510943e0b9801a078941e1ca81fe508861299da1460f5a7067c1876a3c98ce61e341ff02782e600681227cb9441078c09e0b9801a048a27e5104137048809e04d92be51082e617e8019074cff2553901d064c1920068122581809e0b7a6da5064193074809d05acbde978412305a801a04880d602780222fca4960828c8e4fb997a24f82de507942287992a64ab91f6474819250b820e54281e21da80ee8d141e350a80223c99d4a874877250f419302780223158afe3178bde9e7943d048c12205fc01a05ac2e602741673d39501049c8862c88ee9048c136049a00e048942a8d2943e05991fe368a00e027875608b8c0609a81e699e9419059e00e02780229368afe2bc942e50c875698a8401049c09e0b7819205f920247d816a0498022138816650f41936af812505fc1220498022027a4da02782de2bf8af26af829250c942a4afa04a50b416b049809e6af8169049c122027802205f8f5e06496320b79422078963a2c4824e1b281fe2bf96360c7a062394814e41092aa43f812507fc09e2f38c5200890aa394a72a0b5a055078cf5e0278bce31480222bc81e22138395078c09e0b78f72508419305f8f5e0278bce314802220ea42a2bc802287992a647d92a2368809e3148bce0b7819250c81c28fb8bfe07982065a580b22d541930278c522f38f5e008883a90a8afe0b7a1e64a991f604881e2064802250a930a89a822657d95d62ff8cae28c9679078c0224c3942e89a822607095d62ff8cae28c9685064c09e3148bce3d7802220ea42a06a82de87992aa43fa72a394a62a1e981263c9a31e50541273dc87a6049417f02780224c0960a0b7941e05fa4da2bc8b9a586417f3fb81225848b4600891fa427817e573a2aa210a4d63d3903e58696263948b123008dc64e8a72a3b48b4a329417f02782dea11941d05ac2de507412304881370b7809d048d02e04881369f9943d04dc1220278c520088bce2c08c5e04d941e48091f6059cbfe5064137048809e3148b021d5a84a02794221a7943e1eaa84250541230278c520088bce2c08c5e47e909e46d82864389abe88ea3423dc887a18881224c0961a582a26a05a87aa32b8a325894123008a1e658e82ba0b540b31dc8f0e13884f22b08479027e03a57f812202c809e04da1fa5778c928999622006819259080221f88722184891645b917644c91f61af833e3c981669e996a9059c02280b8bfe2dda6820354137048801a0649642202962202ca26602740b30488a4d027c122006869a0a196ae06496420088136588a1e64ac917a048801a20593228d08226875814e22c816605c817e32b969257f87e202c81e23c9809e5aa41e357f96ae06496420088136588a1e64aa91c2048801a3e2a6420af823a59d41370649642048801a5ab881600881fe50e82860b281e2577a60e04d8c924ac917a24587e257f41ff0488215078c122006819259096aa57f87e23db87fe1f482f207e820630288163fb932200882ca20995de5a4a4d64aa92b2470917a18885c68ef9675048c1925909322008812250e8c8e803a6da8d0822657f80d658896ae87992a647d8bfe5aaa3ee0a0889608180ba0194123008819207896aa02b968257f964207f96224fba27e03596ae211a18e3d392a647d94fe1d08f2625a82b659d812257741ff0649642008821a90390d205596ae99d95dd078d5fe59080221dc81e208184f20f58ac22269621078c77257f80221ff90e608881da11741930789abe50e81fe58882a2201886221a95de5ab815657f8f5e6af943a086997a0358022138a28a5aa81e63c7872a2ffa74a49d8c1606442a36af943a65e80d6))) (q (q (ReplayFast.packedGroup 6 0x1d585bd06ec5be1d585be0fc81ba17d849a077885e518845221d948220186da4fd85d64fba7aa51d947e314a2be05a92aa06a8b022bf8af243f946a51b94729e58545077c92616f41bb16f83f21b693f61758d7e4fd83f2217886e51881fe859849a11481de781a48a06e83c20f192c22ab85151b6e80216f46d74e48dc62c48c02329807a9e782ba98445bf1a185be80e977d07cc6d61a98da63a281f205646d73cc8f3a1a8920e4f346cb02983f11aeccca1ae46c71dc84251b0c7661af46a740786a640a45bf31f85bd1a1e03a1a146bf30284262ba8cbe1aeccd61a8437705e902a4088f3a3cc8ffa10e837516fc1c2519452716f87e611485251a1c1c298e449b80e849918cc4fe8e98685126c49a5b245b70ab807e166449b1268fa915ac17a1598891126c2de3dc9445056cf6a05643af127849905ad06205a416741981650b5c2d60fc43030eb85b5083d066083412f205812d0adc56a0c0429722182b61f5829618c82891adcefe0a246b347591b22538c5a81a46a73fd83dd1a8c3de0b890211a7cd5688c469b5bb815e6044687015868612784ae67a468767484a2688439f0e79a8d037c0de01341f335781f1007c01e1a19c8e12f9e391a1c4a612b9d051a0c68264f996612e994d1a0c68212c84be67a468368884b6674467f417805668884aa653466f1bd86da19b400f039800d19acdae8bb466704380ce013466346e98750c7c8ae0c788b50c8e24a0c8a86d194cc0a3f3446b092825a11a464f7f79d3619a9f21190c2a6117463f2bf99f118ee63e52e82de61d463715685569f1462b1c8873e52446233b1a161186c23a0cd46172bc8e5e2aa448f380848d137c6161379ede1279e61137c4ba13746177df9e3e1289ebd184c4ea0fc460b35d8289180c00268b41c784481c5171c3f208985c5144c88e0a4827a144a3ed125c322880410b125810917fc49649744f7125a1cd130c49613d40471258045085c49608541071258105027c4c2027441b106809d145c496145408b12580890fcc3f202745fb125a2fd17bc496689434b12583490b5c4960b543030c0809d17ad34202742ef0bb809d179c49649845e3125a149176c49685145d31258855172c4965d845c7125889516ee83a02745af125a7110ddc376027412b1258129077c496077459b125a189084c212027458b125a671161e05a0274583670809d15fc496825457b125a0ad15dc4968a04573125a0f9139c4e6027431b0c6809d136c4da02744d7135809d04ec13a027447311c809d0cac4960ca456f125860915ace36027456717f809d158c5ea027448f125848d09dc49609d446f11b809d134c4d2027426b0e58269150c0027d5449b128849a7dfa3a674545373979fd9149c4968519e09144c322662a201019c13e01940232f58021143c1720b2450b0a4a28a3ff87da8e4998a0c8a04d140cae65808b7e43e429b0a6804d13fc05613f849e126994d13fd9d2129993d13cd64e04580e113ac4964b544e318a91661fd44df12b9e0d00cc03213784ae7f195d27a944df7879e063e69e15006e5d21da83f2006a156498927907fc3f285581fd049c0027f2402700981250fac0260fa44c300984c1134c02613f416f009816d124c02691e438300983810d0c0260d041af00981ad11ec026883447700984dd019c02601941c700981c5117c026134444f009932d10ec026451443300991e9109c02647644230099a51100c0263f243df009a1fd0efc02689e43bb009a2990e5c02654e4377009a7b90dbc0269df4367009a7850d8c0264d643530099ad90cbc026a13420300982010c7c0263a642f7009a3450bcc02659442e3009a2150b2c02632b42c700987f10afc02681d42b7009a0890a8c026823428b0098ce1013c02601340337ba80327ad42830a09d5e1299e7d0a0c4be12b9c9d093c42609383c60f29aed093e19e744423b53780ae632421b4bb9cb9085c38e92483b907fc3f21448019078c7261d097e5018c13204f8026018418364599aa690992105ece4a027414b3ec809d051c14602741370828f4504bd0661f8873e1a9a60d048c28a0b140e313a927a02740d712b9ce902cc12e02740736e2809d012cf5e12440473ffa7bd00fc0027e2402718e802500ccf9a7bb402700980e231f80d604880b201c80324ea80ae4e68b0a32540330b68027035a5de009817a04880b200c804a011803e4b992ce4b792ca4baa60e2f592a647d816614240e3035802604d80d6299802607f40d7977802600c8cc60fc81e203580e23378fae2b6814a0cb85ee201a3e2009817a04880b24b992de4b292ea4b88c5205a414b01c8122009803e012a5de01180320fca58e07880e23eb8b062b68cde00680b249e86068f892e64b792e24ae92d21ac92c5038c02607880d6038812297783f2006835201c894600981e203589422a2a3ba17b8489009c14a05180728e081820528f860fc82160a182ae079817a02c82e607093e24f793e600993c9085e5ba3f9a5de) (ReplayFast.packedGroup 6 0x22d9a026819f3a1219f5e3b18eca38f9f627d680da18f84c6301899628b80fa10c89d9121c4be12b9cfe9e29e35120c36205d81e215885f617c8e4641d805e22d9f3a7d784be8599cfd078c5f617c81e2002447f17c85f60f541e31af81e21ce873e1c89559078c1e2561872a554446707aa5a110bd8860b794c5107dd6672083b26a0440b74b8b029de440710195810f5c17613343c717285b10f0d8860b7a23a53141230488a3d0ebce9e24b8fdd02ec0ba013439398981650d1c2863db9ade0d194490e2d07663f82928a285ba16d84950e1c6ca038437b39180550dbc7ea002435f974907601543471f487fe0d791ad0cfc22689a95d60b2a3ed0c9d1ba3838661075c1d61cc81d62cd8146024424b02c804d075cc362e88baa2e381d603fa3ce1078a29075c0822e88b8e8599d7a02c80f20b24183183818275c8f9e75841833e68f96759411b06a81d6040c65600240570c9a3a60fc81020928b8e30fa1ba16d82ae001805601f84a617e98da0669909040c3f217b8102046891a31e8c6e30b8c3231c800616da4fe1328eb217d800a06087ea42e96f5092e03a04083460fc810a3ff8ff683c9016046891a3b182aa86a83268e9860617d8eca1b183f21a98006456832e17b800a1fa9a921d5824a09683861a7833e193852a44a434704686060fc85ee040811a0ab82be021a4263ac828e311a28a246915a8fb802e0c9a3a617d8ec63b28a263258ace001800a84487ea6ff87561dc83860cf852a1e09b5a55c8536559433f320982a2be98250c9c1020fc806e17b82be9f7411b040a3a60c9807e0fc859a1d584fe073993a806811a17e85ee24a85c61da824a09688e69708ff240588c21698e8a1a943270c9a28a4594327909a3a60fc802e8a2a03a0fc8006002a1124a683221979cb21279c890c8dbe21279bdd040c10263f901e3fd832220f80090c8e5ce1224103040893107fcf829e38d75040c3f240581020c882ae30f81fe27643230fc807e04089268df90163488eca2768c962cd8b3e0c88f45040d0160fc8b922eb8c2a30c82ae01f8fe23b1a5ce3b285ee28781020db43232e38ba618080563f7849e1298ec6372848a64f41ab1bd8009022c1aa0558ef20224063018818d0c4ca2210b8a1d03bc2ca30280ed0a0db366bf84ae6ac41df16b8c4d037cbaa2e88b4203741ab11487c5055db5619184be05541630d1816212b84be726416379d84a6754415f69984ae69f41571469b5503ade867f084a675a408b2e094da0579459010c28211940336d1819a69a401b0c9924e7d18f927d4400b80e808a002801a07085be0fc804203886ae85985e21da876e247886212685c200c83925f1404300285be0fc801a022a3a664e84fe8a28ffe042402f010802e073408b002801a02287ce03a8f0613240eb002801a02287ce05597b1022c5be18183f2246808a16f860617d815603a837a00285be454a5d103ac0ea16f891a002801a055a3260a48162302a7ae3f58aea36e83220a8416300685be24683f2070860644b81aa44081560c4816103ac5be17d8156181a54e246849a001801a07083f244b81aa07780ea44041df0028ec697440eb03a91623ac83c671e84ae71741ab16f85f6126860607081564dd833e12040eb45883c671fa74203a400b00185be05583ae00681c2077838a23085f60f083d60fc8e4617b928618c993a1a18932850876a44b838606a859e0028c823aa97a21698afa043818617e9796265808601ba3290e1c386333846a0ab8c4a0af8fa6085c08692541ab3ab8216169806e17e400b92a85d61678ee2a0b81aa1659b4a6dd800a6d1438b0eb81de0f0801a070815616f83f231d887e11d944e3918ff23aa8e8218c85ee9b1a4aa0e2806e44f9a6244b43af8e983c1077c3c28e981de0eb803d077c1c205581de9a685bd0ebc01a16f83f20eb87f618185be00683f20eb87f617d84090ebc3ae12c9c95102c3c2006815616f83f212685c21388eca3ac840a1299e66797847e7608c824dd447f953a51e6a981a26e0440b7259d4214b85226d4a51e71b43c300681c205585be0fc83c210281de1378606859803e114c45212b84a674f445372584be798440b0f0801a16f83f217d80e2859876a24743c300685be0f0861203843c316f81c2055801a0fc8606246a166007912e850840a0c4c2de11f41df1268836518884a5d0401b16f83f2077801a9a685d9077c5be07785f60068311077c01a24a85bd006c5be0f081de24680190f0c3c28df85bd0f0c5be0fc8df60f0a69a12143c316f88d60c4c15614241df16f83f207785f60b5d98a06e41ff01b86f9077c93216f41bb0119021058c40a550415716fa00e80e85be055a842126415716f86c205883f213b81564fb8756973a84a8ed85da0b7954292681ba06382ba0b585bd06edb7a6799b41058c1ba51ea0a606e947a32281ba51e946a91986da4fd80e651f8d8a06e947a8dd946e2be81de16f94760c481623c39472407902a8338e3e14141df)) (q (ReplayFast.packedGroup 6 0x228fc62e5a4561a9413f3d88f6a0f7408b0038dca3b5a4c23f38ee204fa0a63cb8e2e3cc86a207f808a2668b2904fc00e37283da3b5411b007811a2bf823504cc00212085b9035cbd60e44063007a021015c25e015401f007835e058401f184816e80e801d015c062035805674c40d704ca701018c27204c9ef1007e5d2007405712d811d007c612007817e4598385007c3f213a8056007a36d015c0564598061007c37a0fc800e176800a078813e40a800286f80d60078cb2246a23a4698451078c3f217981e20fc8612006805601490220008ff6086a23a8fb891aa19801e0358009086c3f2184801a01580520008cb2850800a1fa94aa41894a5078c162184817f038816f0068055058c5e60fc413f176805104cc4ba05f401b3cb8ffe04c800a018a35a0518e46014a37600380021fb87ea10c981a60896ee2bc8e5e0588ebe006413339180e1030c21a4bd929a05b408b26880c1018e03a39181460388052000902a04f81323cb8c4a3ffa35a0aba1be003800a0ae80d6078891a88e80621d58089035c64a19c80d672242970a583aa70f42ab00a87790a5c2966fc865e73742971a29c21097d28645998fe042a289049c40e03784d9048ca8602185f9047e03a049410b348857e042811e048993a097857e64e8d22042811e0a28efa01fa6c5048c07e14f411f2cf84fe37d8289042c57e348812204284fe03e81f2662410b048800a39190160de857e0a584763b88daa369925a187810a31c99e265b80da00087ee047410b40581090a5ce463328e8a3a1998a64e82aa2944123391901601f857e3488eae3b0812208581169c541233328ba62d084fe04881160dc9989097cdee37ca5b103ac0ea13e42537569fae1299e7908bc07e17ea341085c07e07340bb2fca44e0e5406f01b810e02e41ff48384229158289077c0b20808039071ceca18741ab15c81dd060d90212e98f105bc69670541232e88b3e182411b131986103ecb369da40eb03a9c261a29ce503ac65e1969bf500acf423cd802a0a240df003856d026c2c602640c760682de526405f05ba6be013403b0aba44e0af402702085f9003c5f2158a166003401b03a842612b84be729400f00e8e46002802603e950600e862208b801a3b28ec6031a03a15885f617c85ee00b805e849a1e2289800e093867a0b084061fb851d003c0024c480da1fb800e0c7405f01780021fa87ee4c18886868405f01780de0469bfe67f82ca082a76a806411b84486ce868405f63f9a924d5901d009ce3e00e401b00e85f617c81c6006805e3308d220508119006c03a38f812200282aa17c8562172a27600e862208b81c63b28ec680e85f6009a02206a801a06087ea1fb82fe55841ab082a1e2095806e3d1a39e0378b3e70a91e2042412300e822e071806e15881aa348812239185ee00b82be009a111048c12200241c717c8562172803a3ac80c680e85f609480fa188950600281c66ff800206487ea8a29305071c6ce1b485b100ec0fa158a03a031805207f819201b85f608b9506085a1621d993523db83323718c2200d803a0da81c5085c002974821507fe03a0318562014800217d80fa54181fe974848200082170db930507fc7d203e40df3be839e0b840c70e9855e15880fa08b8ec6031855215680de166821604580fa4598b5238f82921588296333839a3e940df45982920458e4204f82960378f822f98d761f28bae88d40c71548556157856217c834a0e98ec64598e422a3829201782969258b5207f822e094825e01982ae00280c630f8c320a48bc613da41e19b43a702985610e7c02a3d1439b3ff85ad0b0d5962bf958d057c2c205784be1299ab5046c77a046434b0d283c5046c11a0e9800903ec05e17d85f203e8cba33083de32f844e1de432b0009fca0f49f9e77a97566c2405f01785f617c877a03e431f02a984d0b1c2c677c839a6c442c70f2839d026c09a74e405f17c85620ca800a829805e1fb847e0bfa0a610a41770b682e6502405f17d85f2829800a158805e0bf83d5017c5f617ca0a60f5856217c832a17da0a611f81760b18eca017409b71b83b269c405f026902a974805e0c785e611442c715885f20ca82c603ea0a611f8c0a1ae848611e8e8a11a44873b1843a40a446b1ae8422656995e302800a3f3847a3b48f32391857a739865e6fd825211a852911fc00274c42c717c85620ca800a0b1847d101c5f617c95822bc8b02101957e98a957511fcada158a28e0009d320bf847e2b6a28e10ac5f20b9817610a447f2b6a28e11f42c700285f603e85621fa87ee1ae84862b6a28e606907697498fe6188ec60b1845618f44872bf8af210c985a1b581e910cd0760ae9811109c53203a41e38e7801d03ec56217c81e285980fa029801d0e2e5d217f40fb03e8e2e10940fb0e28eca03e81e21588c9612085410e2c0fa078856217ca166158801e155a0ca10c86360e29495120c7ee00244337ce9f5e12f9cfd03ec1e215885f680e81760d884820e2805e) (ReplayFast.packedGroup 6 0x19412338b80e1029daae12b8f8e7fa40a36cd89be7fb407727289ba6c784ae6aa405b08f8279010c07601080a6376805a03783e60e3812605580a22c99ae27cf842a7d14043048807601085520b5412301d80a6048805a010814201d80a6016811600381820ca8c6e2c982760a38065048c42e01d404306080420298076047815e12a9e5a00081220c38405048c00204881872c98065048cece0a64043060804201d9a6e3b39d1e01481a200081226d340430299d1a0609a6e016804227180662c9847d060c0a601d8eca3b18059055c38e0f9840e05540a701d80f61cc80a5055c0a215040a702185fa16680a6057819a05540a701d80a63b28ec629a40a787882ea01d899e26589de00381c690d80026f39fae0689b0901dc0a601d82ea32280028e9825d01dc07606f4123043a3768e0a08217b818501dc0a62a28ec201d83020198b2606240a704880a667481b2060412301d99d5029c0a604781aa0d3829e06c86ae029802606f81220c080662c6827106ac0a606fa78a29d81a90d3daba1289aa10c3de4226f9e450a3d8f268489c668641ab97081160a381a901dc30e8dda38282085ee01d430f000834d067cb1e019418b00082726c2805606780266f3414380e84ee0c385ee3b28ebe000814277a9fce014806614e81162c4818a6f3430f2c7a37605080650c0daba0f59ec90a6de4a2719e41028e03a02880020a69b09028e03a000842e1c7800e3b28ebe0f49b0a77a811e7f380a23508cea10c8566110844e0c3953e4889e5a865a51a0c086aa7e285760ed444f26c814203da07d10cc11e0009b0a03784da303847d10be03a0009b0a0008ece0a6c1b67eb423308c8a4660d4233419906e60e403700d810e08c41bf06f82990afc2be0ab82ca04580b203780e10f5c9c67b0417705d83d50a6dec606d9ab906fc1be06c9af90a3c28e0208292162405b289805a019423308c829907ac1ea142442b2718065109e41e29442ab88e82aa8d0440b2658065090c20a2fc824200e440756c80650fce23a8d090f60aae3ee043850e09e401f00782a9049c01e04943db00784650f5c01e13343c7007842d031c01e03143c300783c10c9c01e0c943b300786990eac01e18e43a7007a2f9036c01e036433b00783390e7c01e4c1439b00793110e5c01e204439300790090e1c01e31a437b0078779037c01e037437700794b10dcc01e619436b00798610d7c01e61c434b00798110ccc01e52d4323007986d0c7c01e61f42ff00798150b8c01e61d42d300798790b1c01e60742c3007975d0aec01e60342b300798190a8c01e22e427b00788b108dc01e5bb422700794c1086c01e52f420f00794b907fc01e51441f300794c507ac01e22f41e30079889075c01e62041af0079885044c01e608404f2a380f61cc80e201381122a182921238edd03dc732013800e30c8c3e03d404f1cc804e2a381ae03881160e641af0138c3a30b800e03dc4c2006404f0078a8e29f8a86021903a06b8ba22d08b36075868219f811640a80de013a35203da43d075cb36075926906bca8e29fa3768318c4e007873265a800e0028c7a06381ae1fb897264984be64341af0009a35050c0024fe40ab05e9ac101ac0fe019c06680e8069019c2e6007a03a01a81ae00780663239849019c01e80e806a05081e202a985661481f207a840a89a806507cc01e88e880680e806a3148f4e2f7a42a317980a480888e47d97722ff97dd078c01e078a35a61041e387ea342295833e1748149050c01e80e806a05081af0b794ad050c01e074828688e82ae01fa3420d1808a5b3413301ba34101ac01e61381ae007984e04c989e01a9826323a23a8fb8626626a61a819979607998a2059a71a49d8c12427820d04cc01e01a982661381d262882da04c94ca078971a07c97ee3d7a342089a28a07e807e01b8492152814256582b20b441f3007984e01a98260b6888e53241e3007984e01a98260b6827a532406b007984e01a98a21df8362052971a32c944e149417f5138cb101ac01e61381ae007902e05f989e1dfa34288ea3ee07e807e01b82a601a417f007984e05f81af0b694c905fc01e6138c8e626a61a0e481c105bc13a0924143050a03a625414300782e6611413f13d80e1030c6b60a840b71b49a91022c08a0dda1660dda0a60038056030808a0dd80b6002a0a600087ee1fa85d6007813d030c01e0dd800a82980021fb87ea02280b603082fe04fe28a55840c3003837602d80c204f8d228298002002994264f9be219d865e72d9cb23f08fc63ee8efe834920e8308bc63b88a8a38b83de40589a2294413f0dd800e02940c382984f2002814204f80c1050c00a097800212c849e050869204f9ca9050c25e00084b20c8813f63f916502dc37600380b6369813e1a940b70dd800e02d813f04280a702980e102dc00e0dd84f204f8651022c08a02d8eae00381f102dc0b6022cdca0038ed6022a2e258381423728e2e3cc81fd058ce2e06b408b0038dca3b5813e))))) (q (q (q (ReplayFast.packedGroup 6 0x810603e80f601581fa082819e0028fe28f18cba058800e0df80b60934163087866600c868e018405f000810603e80f6015805d041c1060548d2e99f41530218151041c0860518105011c0460fb415f051a171015c092015415b80e80026bb4157189807d03bc46e01f40c708a822205b407f01fa03a03b407f0b9807e02482b901fc2e60b08c7e0318c8e0bf8c522f3a34288e80022bfa4da47f8da28fb807e07981fa99e8b5601b82a60b18f0e1f4966609e41530518309052c20a2fc82423bba44e0de8c4a09a40ef04280ed019c0fe102806503bc2b205582aa0d1983660e8f4e03b956a0ac8746000801a05294a232381c28fb81460549831055c2da52840ef05294a25d981561dd81ee04480ed055cc8e60c983a0ac800260d8f4e1cf80928fb815360a81e68e5414b0b682b104fcfee140401f3cf801d04ec00218640ef1dd80ed008c83200841372f58165028c086028412b00685b9048c01a0bb411b0068211045c01a161411300680b1042c01a052410726c8979019ca1e01940ff2c4806503ec9fa01940f727f806503cca0201940eb2788065037cdce01940db3718065032cdaa01940c325b806502fc9f601940ab2fa8065029c01a17a40970008239009c0260ff4093006814501ec07a020c02e538407b006a78a13984da01e814a539407b3e2821a0008f4e01e94a204ba60e17792a6502824247d94fe537407b0a4a20265e85e9017c41e03283ca054405b2b9a6d5015c0920faa07d014c07a006910603c805207e8249014c07a44180f20bd404f1a3800900dc17a006c01a00d902240a8ffa3ff85e204f403780ea3a60068002015401b006811600d804e2a28389013c01a00d800e03d812a0e8403700681160e2801a045805e459401b80e80de0148036020801a105841201680668e9804e1cc80a60104083000808217e8002014803603782526f682fa104819a025408301480360208251014ceca01440a32a1a171014c05201de03a000405340a800e014404f79c9ff612b9fa100dc03601380660378ada39180f60038a9204a8076006403701380662be8b0280e83da00382da00d94d101dc416104804201d828202889be12b9e6d013c0be2b680de016801a01380aa03080ea2878b9203640eb02f8ada016801a037804e02a8bae036c00e13040c337380dd02acb8e2e88311013c04e02f405b1cc80a900dc28631e82ae01f832e073810600d8ff23ff805902fc0de1e980de322811a03f848201040ab03784121058a25027c472048409b569a38e56e403300c81b20699a45018c06206c819a6e6406369581a66b1404706c819a6e7402f0118f3e3ce8f3200281d20228062026858202780aa0658ee63b58342051a5d240884d29b88b2a30e802d02ac09e0268062011808a3cc8f3a051a5d21ae84d21068d52112856a0d08b29027c6be026804601884da0278f3a1ae84224088c3a3cc84d204e856616082be26a9051027c0628db409b01880460228002014c5e206e8051018ce2e05e80028e9825e0e080dd011c00240a817a8e986a60978da60378eb288483f605640030188026000817a40a8f3a3cc84d24088f6a0118c0a3194063009800a074808a000858205e902a9748f3a3cc84d29e781469b8902230e8da600b89a235980bd011c026000817a40a8f3a3cc84d23da902230e858202a8b9e2ef8aea41482ad00bcf6a04e80b2300835687c809e0ee81da09183ae09e83960a5400300b80269e7901e408800201185120ea4047000802e40780264088e2e10e8f320f78e123c38f2e06480620118369018c00200b90224078f2e009819201882de8a2822e0dd406338b843a3cc83de3848f0e011ca6e0198456058400300b9022384901e3c38f2e00280021fa80269e7819202281d20ac82fe08d81120ae8c522bf8a6e01986d60d28a3a46a861500bc0023ff80260228046312800a1fa81920ab807e0318462006822d009c02697498fe34880fa16e90760188e2e34882923ffa28a16d802e294810a03087de2eb80de3ac866a8924063009a5d263f8d2203e85ba0a48ffe41d8c723138a4a017c2168a24027000805e0db806232c8e2e3fc901e34887ae8d6805e05f83620d482f2042800a064a31608d811a0eca7261ad85c203a80266e540630178002018836e0e7406301780021f98231017c192057817a40a80aa0ab90223fd8136052817a40a8f420c980aa0ab81e63c3902205180da31680622f58b56473909e2cb8d3232ea1be01f80b20e78fe607d81fa0b2815606b8f4e060821a0e1827e4118c2639483223b58ed201789a615982a22b5839a153a0f6026418388e833e19088060c8a8720ce41570b281fa01f90620f183c211783f201b866603488fa09686e1018c14a05e902a05180da3c380aa07881d60ab81e60608f420c9862e01891ce46d83f20cfa536055835d060c17a40a90220518ff69858f45057c17a40a90220518ff63fe8366345979e1ef415728e86160ce41438998379049cc06) (ReplayFast.packedGroup 5 0xb78092001a03a01d837607f800e3158afe47e91fe48091b636891f6042802e07c822601687aa3d38bde0cc80720048f0e2648fa21c78d7a00e820e925820a2fc80ba014826d00ec0763ed8b4e01940070068005003c0920dd8afe01da4da985820d001c0920b78006925820e01d83762bfa4da47e909e003801e089920247d8bce00d810a07c8fee3d39036002a6aa6518f1e89486761d08fa23d2811d007e03a00b400f0b78006925800e03b8036022804e00e400702483762bf8c5601d80a200183323948e9228e890692e81f240d90423f98fee201801d028ce96001409f0c68316002873e7ab4067252812601940030008219010c7ee010400302480020da80ae075408f2c08aed021c77e0fc407f07a807d01cd8fe01f405f04a807d015c2b601f404f029807d011c12201f403f223807d00ec11a01f4033045807d007c07201f40133ff807d001c00e001801200d8ed9004c03a0e3800600c80560278012000808600f814692ca1720c280f203a8046013828a017801e07283cd007cb360e3830631998de0de86d20078f09017c4023c08ef60de8101013c0020158261011c0860018032051830a032403f051808600180320c280d9004c0068a3a376004800600c80ca0218309004c03a0e3800600c801203c8c9900ec00600c803a02c803e021815202a845e05c81dd00ec03a00fc00600c8086057403b001803200e8146054a4b202a8eda135a56e077403b00e803e80e817500fc00600c805610f8152037403b021800600c814685c820a0018032051a17205480aa00f835a00e403f0018032051a17200f861e05d403f88e80b2164808611740333498d1a3b640070418186017800600c8c8e05d4033001810603d80be00c80c68494033082a5e61dd8149001c03e001805e04180f601580fe028818e34b804e0118031013c046013829d011c56605d403f015810602f80f60288d2e03080b2330a23a0008f220ef800a6a486ce8024007041800603e80f600f800e1358ed500fc002157858e011400701581620038006000810603d8045001c05604180be03d80e287880fa001803e164843e077805e05c817500fc10e00085a2033820200f9ee27149fe27f980b67514007001805602381630038eae038408f0238806000800e015810603e80e216a85a202ca1e203382027889cae7a39c0a7a080b71a2a431023c8061e1a1a201f40638a2807d017c10602f80f601780c6099404f0138061017c05e023838e)) (q (ReplayFast.packedGroup 4 0x8181fa0a984920038c8e80e80760068016008833662f97325ff804a04298cd008c0928d0820607e82a6124800a079814e80e80763c780265fd97223d48bfe008a74a49d8156304909e3ca98b9009cf1e2f5a03a01da3963568b7e3d491ce43197f9006c0921c7a34208181fa0a9800a079800e88e8806323a03a01d837a05093b200f87e204b891662e98ce45c8c5a2f5a2f5004c1fa04c400f80e81d6004801a0499d56233806a0e9800d006c092323a03a0b8836a8d0a3ee079820607ea38e12486b20c840131c7a3ee003c092323a03a0b88bd60da8c5a8d0814e01d81e608181fa00284923c7a3960c88b562df8f19000c00200240070248391000c0020b980020018f0e99f82da80e94de3c78081001c092000a03a007800e0b6862a04280260048006024a03a01e8045004c09280e810a00982da5389456173812e01f400f00082da80e800e04294e5003c092000a03a538873e534807640b8f4e006800e1f8803201c93b65159602535805600a813a7bd81e6018400f024a03a01d801a5388f4e40b80021cf94d2001803201c93b651585ce5808916535917601591f600a813604e4007024800280e94e253480d69858095000e03a001802e0004007) (ReplayFast.packedGroup 3 0x2c0020028086017400b000a3ee8d081fa01b9d5604482ca034a23a00d86e24084007004800e000a03a01d8c8e002810a001831e2bf802e8fb845a07840130b9800f024800280ea342323801e0038012049a3ee079820607e825a095801a00284920a9873e010815a039801615995ba56995ae1ac8099005c09205680e680e82ce1998016111843606c81b60274017024a03a0b393b20239ead004c002007a3ee0068012005401b024a34208181fa0a9849288e880680e807662d98c25cd801a600a26600f813e635401b024a03a62d8076012810a63540170249d561c7a342))) (q (ReplayFast.packedGroup 1 0x498b0231791fa427800688e8806004a60a3f9816a2e3801e31e80720cf8425004c09200380023238076002812600780120b483720f8a2a1) (ReplayFast.packedGroup 0 0x9200082860038c8e0fe80760028bca))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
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
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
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
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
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
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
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
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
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
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h8 h16 h70 h72 h76 h78 h81 h90 h94 h120 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33537 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk109.2.2.2.2.2.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),bk1.1.1.1.1.2.1⟩,⟨Z1023,(zp true [14,19,31] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [26,47,59] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨(R Z190 u72 72),(zb 22 4 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1153,(zp true [19,21,59] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u16 Z1641 16),(zp false [3,53] [40] 1 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zb 47 2 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u120 Z1242 120),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1877,(zp false [27,30] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z898,(zp true [21,26] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1404,(zp true [22,31,38] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u8 Z2067 8),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨bk113.2.2.2.2.1.2,(zp false [24,27,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zl 62 0 [63,58,54,46,30] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1039,(zp true [14,21,62] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1587,(zp true [31,35,37] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z292 70),(zb 26 4 (by decide)),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1169,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1169,Z1169⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,23] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 53 2 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨bk109.1.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2772 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z957,(zp true [22,47] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1428,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 Z2989 126),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1089 u81 81),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1608,(zp true [31,47,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u16 Z2455 16),(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z347 u72 72),(zb 33 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1187,(zp true [19,31,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1781,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1781,Z1781⟩,⟨Z2642,(zp false [18,20,30] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(m.conC 8 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1322,(zp true [21,37,47] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u70 Z1979 70),(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2818 120),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z985 u81 81),(zp true [28,35] [32] 0 1 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1467,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1122,(zp true [14,31,59] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1624,(zp true [38,47,59] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zb 38 3 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u8 Z1204 8),(zp true [19,47,62] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1851,(zp false [20,54] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨(R u120 Z2667 120),(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z767,(zp true [14,22] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1382,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1382,Z1382⟩,⟨Z2041,(zp false [3,23,51] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 Z2878 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z1003,(zp true [37,38] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1507,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1507,Z1507⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3093,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.1.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1027,(zp true [14,19,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1575,(zp true [28,31,38] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.1.1.1,(zp false [9,23,27] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 23 2 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1157,(zp true [19,22,28] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u16 Z1645 16),(zp false [6,20] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u78 Z503 78),(zb 48 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1255,(zp true [21,26,35] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1881,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨Z2734,(zp false [20,23,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z907,(zp true [21,38] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1410,(zp true [22,35,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨(R u120 Z2081 120),(zp false [3,30,51] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2949,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z35,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),Z35,Z35⟩,⟨Z1044,(zp true [14,22,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1591,(zp true [31,35,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R u8 Z307 8),(zb 28 0 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1175,(zp true [19,26,31] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1754,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1754,Z1754⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u76 Z605 76),(zb 54 1 (by decide)),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1310,(zp true [21,31,37] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z1939,(zp false [3,6,39] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2787,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z962,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z962,Z962⟩,⟨Z1444,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1444,Z1444⟩,⟨Z2177,(zp false [6,17,30] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 3 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1094 u81 81),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1612,(zp true [35,37,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R Z351 u72 72),(zb 33 5 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1191,(zp true [19,35,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1807,(zp false [20,23] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨(R Z2650 u56 56),(zp false [18,23,27] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(m.conC 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1326,(zp true [21,38,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z1990 u110 110),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u120 Z2822 120),(zp false [23,24,27] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z990,(zp true [28,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1475,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1475,Z1475⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3063,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1128,(zp true [14,37,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R u16 Z1628 16),(zp true [41,59,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 41 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1212,(zp true [21,22,28] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1859,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨Z2674,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z775 u80 80),(zp true [14,35] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1388,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1388,Z1388⟩,⟨Z2047,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2047,Z2047⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z1007,(zp true [38,47] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨(R Z1514 u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3100 u128 128),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) 126) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(zp true [14,21,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1579,(zp true [28,31,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1161,(zp true [19,22,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [6,30] [46] 0 1 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(zb 51 0 (by decide)),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1276,(zp true [21,26,47] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z1885,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1885,Z1885⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z925,(zp true [21,47] [32] 0 1 (by decide)),Z925,Z925⟩,⟨Z1414,(zp true [22,37,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u120 Z2089 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2966,(zp false [24,30,39] [] 0 0 (by decide)),Z2966,Z2966⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zu 63 0 [62,59,47] (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1065,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1065,Z1065⟩,⟨Z1600,(zp true [31,37,47] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z320,(zb 29 2 (by decide)),Z320,Z320⟩,⟨Z1179,(zp true [19,28,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1769,(zp false [17,51] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(m.conC 9 (by decide)),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1314,(zp true [21,31,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z1964,(zp false [3,17,18] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2808 u56 56),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z970,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z970,Z970⟩,⟨Z1448,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1448,Z1448⟩,⟨(R Z2202 u110 110),(zp false [6,18,24] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1099,(zp true [14,28,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1616,(zp true [35,47,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z360 8),(zb 35 2 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1196,(zp true [19,37,38] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2654 u56 56),(zp false [18,23,54] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 62 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1360,(zp true [21,41,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2017,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2832,(zp false [23,24,57] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z994,(zp true [31,41] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1488,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,24,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3073,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z141,(zb 20 0 (by decide)),Z141,Z141⟩,⟨(R u70 Z1137 70),(zp true [14,47,59] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1632,(zp false [3,18] [46] 0 1 (by decide)),Z1632,Z1632⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [17,24,33] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z455,(zb 42 1 (by decide)),Z455,Z455⟩,⟨(R Z1223 u56 56),(zp true [21,22,59] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1866,(zp false [23,39] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z787 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1392,(zp true [22,26,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2051,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [23,30,63] [] 0 0 (by decide)) u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z1015,(zp true [47,59] [32] 0 1 (by decide)),Z1015,Z1015⟩,⟨Z1520,(zp true [26,31,47] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3104 u128 128),(R (zp false [30,51,63] [] 0 0 (by decide)) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 62 0 [63,54,30] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1035,(zp true [14,21,38] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1583,(zp true [28,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 26 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1165,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp false [17,18] [46] 0 1 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 51 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1293,(zp true [21,28,35] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1889,(R (R (zp false [29,63] [46] 0 0 (by decide)) u94 94) u128 128),Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp true [22,31] [32] 0 1 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1420,(zp true [22,41,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u126 Z2973 126),(zp false [24,39,51] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1072,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1072,Z1072⟩,⟨Z1604,(zp true [31,38,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z343,(zb 31 1 (by decide)),Z343,Z343⟩,⟨Z1183,(zp true [19,28,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1775,(zp false [18,20] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(m.conC 2 (by decide)),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1318,(zp true [21,35,41] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z1970,(zp false [3,17,30] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R Z2812 u56 56),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z981,(zp true [26,38] [32] 0 1 (by decide)),Z981,Z981⟩,⟨(R u76 Z1458 76),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨bk43.2.1.1.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 17 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1106,(zp true [14,31,37] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1620,(zp true [37,41,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 37 3 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1200,(zp true [19,38,59] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1837,(zp false [20,39] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2662,(zp false [18,24,30] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z724,(zb 62 5 (by decide)),Z724,Z724⟩,⟨Z1371,(zp true [21,59,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2022,(zp false [3,20,51] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2870 120),(zp false [23,27,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z999,(zp true [35,37] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1503,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3077,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(zb 20 5 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1149,(zp true [19,21,28] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u16 Z1637 16),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z484 u14 14),(zb 44 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u120 Z1234 120),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1873,(R (zp false [23,63] [46] 0 1 (by decide)) u128 128),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [19,31] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1397,(zp true [22,28,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u8 Z2058 8),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2916,(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z1019,(zp true [14,19,22] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1540 u14 14),(zp true [26,35,59] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 (R u76 Z2272 76) 107),(zp false [9,17,30] [] 0 0 (by decide)),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk109.2.2.2.2.2.1,bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1024,(zp true [14,19,38] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1572,(zp true [26,47,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨Z194,(zb 22 5 (by decide)),Z194,Z194⟩,⟨Z1154,(zp true [19,21,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u16 Z1642 16),(R (zp false [3,63] [46] 0 1 (by decide)) u128 128),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(zb 47 3 (by decide)),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u120 Z1245 120),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1878,(zp false [27,30] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z904,(zp true [21,31] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1407,(zp true [22,31,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2076,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1040,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1040,Z1040⟩,⟨Z1588,(zp true [31,35,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 26 5 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1172,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1172,Z1172⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,27] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u76 Z593 76),(zb 53 4 (by decide)),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1306 u81 81),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z958,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z958,Z958⟩,⟨Z1431,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1431,Z1431⟩,⟨Z2155,(zp false [6,17,23] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2996 u90 90),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R Z1090 u81 81),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1609,(zp true [31,47,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2456,(zp false [17,20,23] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨(R Z348 u72 72),(zb 33 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1188,(zp true [19,31,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1782,(zp false [18,51] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨Z2643,(zp false [18,20,39] [] 0 0 (by decide)),Z2643,Z2643⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 59 3 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1323,(zp true [21,37,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u70 Z1982 70),(zp false [3,18,23] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2819 120),(zp false [20,53,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z986 u81 81),(zp true [28,38] [32] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1468,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1468,Z1468⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,20,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3047,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u70 Z1124 70),(zp true [14,31,62] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1625,(zp true [38,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z406,(zb 38 4 (by decide)),Z406,Z406⟩,⟨Z1206,(zp true [19,59,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1853,(zp false [20,57] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2671 120),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1383,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨Z2043,(zp false [3,23,57] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z1004,(zp true [37,41] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1509,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3094,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u126 (zu 61 1 [60,57,53] (by decide)) 126),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1028,(zp true [14,21,22] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1576,(zp true [28,31,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 23 5 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1158,(zp true [19,22,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1647,(zp false [6,20] [46] 0 1 (by decide)),Z1647,Z1647⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 48 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1261,(zp true [21,26,37] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z1882,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1882,Z1882⟩,⟨(R (R Z2755 u56 56) u62 62),(zp false [20,23,51] [] 0 0 (by decide)),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z908,(zp true [21,41] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1411,(zp true [22,35,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u120 Z2083 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2956,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1056,(zp true [14,22,47] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1592,(zp true [31,35,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.2.1.1.1,(zp false [9,33,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 28 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1176,(zp true [19,26,47] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1755,(zp false [17,30] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u76 Z606 76),(zb 54 2 (by decide)),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1311,(zp true [21,31,38] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z1943,(zp false [3,6,57] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2801,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z967,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z967,Z967⟩,⟨(R u76 Z1445 76),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2178,(zp false [6,17,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z88,(zb 3 5 (by decide)),Z88,Z88⟩,⟨Z1095,(zp true [14,26,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1613,(zp true [35,38,47] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(zp false [17,20,30] [] 0 0 (by decide)),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z352,(zb 34 1 (by decide)),Z352,Z352⟩,⟨Z1192,(zp true [19,35,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2651 u56 56),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(m.conC 7 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1327,(zp true [21,38,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z1996,(zp false [3,18,51] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2823 120),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z991,(zp true [31,35] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1477,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3065,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 18 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u70 Z1131 70),(zp true [14,38,47] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1629,(zp true [47,59,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.2.1.1.1,(zp false [17,24,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 41 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u8 Z1213 8),(zp true [21,22,31] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1862,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1862,Z1862⟩,⟨Z2678,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨Z776,(zp true [14,37] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1389,(zp true [22,26,28] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2048,(zp false [3,24,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z1008,(zp true [38,59] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨(R Z1515 u94 94),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3101 u128 128),(zp false [30,39,51] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110) 126),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1032,(zp true [14,21,31] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1580,(zp true [28,35,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u45 Z2312 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1162,(zp true [19,22,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(zp false [6,53] [46] 0 1 (by decide)),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zb 51 1 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1278,(zp true [21,26,59] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1886,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R Z2759 u62 62),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp true [21,59] [32] 0 1 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1415,(zp true [22,38,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u120 Z2092 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2968 u62 62),(zp false [24,30,53] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zu 63 0 [62,59,31] (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1067,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1067,Z1067⟩,⟨Z1601,(zp true [31,37,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z340,(zb 30 1 (by decide)),Z340,Z340⟩,⟨Z1180,(zp true [19,28,38] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1771,(zp false [17,53] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(zb 56 1 (by decide)),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1315,(zp true [21,31,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R Z1965 u6 6),(zp false [3,17,20] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2809 u56 56),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z971,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z971,Z971⟩,⟨(R u76 Z1449 76),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2203 u110 110),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 14 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1100,(zp true [14,28,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1617,(zp true [37,38,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 35 3 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1197,(zp true [19,37,47] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2659 120),(zp false [18,23,57] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 62 2 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1361,(zp true [21,41,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2018,(zp false [3,20,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2839,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨Z995,(zp true [31,47] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1489,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3074,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 20 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u70 Z1140 70),(zp true [14,47,62] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1633 16),(zp false [3,20] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2522,(zp false [17,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z459,(zb 42 2 (by decide)),Z459,Z459⟩,⟨Z1229,(zp true [21,22,62] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1867,(zp false [23,51] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [14,59] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1393,(zp true [22,26,59] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u8 Z2053 8),(zp false [3,27,39] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [23,33,39] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z1016,(zp true [47,62] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1521,(zp true [26,31,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3105,(R (zp false [30,54,63] [] 0 0 (by decide)) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zl 62 0 [63,60,58,54,46] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1036,(zp true [14,21,41] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1584,(zp true [28,47,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R u70 Z283 70),(zb 26 1 (by decide)),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1166,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨Z1678,(zp false [17,20] [40] 1 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 51 5 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [21,28,37] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1890,(R (R (zp false [29,63] [46] 0 1 (by decide)) u94 94) u128 128),Z1890,Z1890⟩,⟨(R u120 Z2764 120),(zp false [20,27,30] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp true [22,38] [32] 0 1 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1422,(zp true [22,47,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,51,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 Z2978 126),(R (zp false [24,57,63] [] 0 0 (by decide)) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1076,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1076,Z1076⟩,⟨Z1605,(zp true [31,41,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z344,(zb 31 2 (by decide)),Z344,Z344⟩,⟨Z1184,(zp true [19,31,35] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1778,(zp false [18,23] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨Z2626,(zp false [18,20,23] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(zb 59 0 (by decide)),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1319,(zp true [21,35,47] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R u70 Z1973 70),(zp false [3,17,39] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2815 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z982,(zp true [26,47] [32] 0 1 (by decide)),Z982,Z982⟩,⟨(R u76 Z1459 76),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 17 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1108,(zp true [14,31,38] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1621,(zp true [37,47,59] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u49 Z2505 49),(zp false [17,23,27] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 38 0 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1201,(zp true [19,38,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1840,(zp false [20,51] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2664,(zp false [18,24,39] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z732 16),(zp true [47] [16,32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1374,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1374,Z1374⟩,⟨Z2032,(zp false [3,20,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2872 120),(zp false [23,27,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z1000,(zp true [35,38] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1504,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1504,Z1504⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3078,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z177,(zb 22 0 (by decide)),Z177,Z177⟩,⟨Z1150,(zp true [19,21,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1638,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1638,Z1638⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(m.conC 4 (by decide)),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u120 Z1236 120),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1874,(zp false [24,27] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.1.1,(zp false [18,30,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1398,(zp true [22,28,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2060,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z1020,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1020,Z1020⟩,⟨(R Z1541 u62 62),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [39,51,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk109.2.2.2.2.1,bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1025,(zp true [14,19,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1573,(zp true [28,31,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 23 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1155,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1155,Z1155⟩,⟨Z1643,(zp false [6,17] [40] 1 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(zb 47 4 (by decide)),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R Z1248 u72 72),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1879,(zp false [27,51] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z905,(zp true [21,35] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1408,(zp true [22,31,59] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2077,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2077,Z2077⟩,⟨Z2942,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 62 1 [58,54,30] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1041,(zp true [14,22,26] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1589,(zp true [31,35,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zb 27 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1173,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1173,Z1173⟩,⟨Z1731,(zp false [17,27] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,33,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R u76 Z594 76),(zb 53 5 (by decide)),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1308,(zp true [21,28,62] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z959,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z959,Z959⟩,⟨(R Z1434 u12 12),(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2175,(zp false [6,17,24] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2999,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 10 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1091 u81 81),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1610,(zp true [31,59,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R Z349 u72 72),(zb 33 2 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1189,(zp true [19,31,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1784,(R (zp false [18,63] [46] 0 1 (by decide)) u128 128),Z1784,Z1784⟩,⟨Z2648,(zp false [18,20,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 59 4 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1324,(zp true [21,37,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u70 Z1985 70),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2820 120),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z988 u81 81),(zp true [28,47] [32] 0 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1469,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1469,Z1469⟩,⟨(R u43 Z2225 43),(zp false [6,20,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1125,(zp true [14,35,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1626,(zp true [41,47,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 38 5 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u8 Z1207 8),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1856,(R (zp false [20,63] [40] 1 0 (by decide)) u128 128),Z1856,Z1856⟩,⟨(R u120 Z2672 120),(zp false [18,27,51] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,28] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1385,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1385,Z1385⟩,⟨Z2044,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),Z2044,Z2044⟩,⟨(R u120 Z2882 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z1005,(zp true [37,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1510,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1510,Z1510⟩,⟨Z2242,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨Z3098,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) 126) u128 128),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1029,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1029,Z1029⟩,⟨Z1577,(zp true [28,31,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 24 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1159,(zp true [19,22,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1656,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 48 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1267,(zp true [21,26,38] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z1883,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1883,Z1883⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z921,(zp true [21,47] [16] 0 0 (by decide)),Z921,Z921⟩,⟨Z1412,(zp true [22,35,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2086,(zp false [3,33,51] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2960,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2960,Z2960⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1063,(zp true [14,22,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1593,(zp true [31,37,38] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 29 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1177,(zp true [19,26,59] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1756,(zp false [17,39] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u76 Z607 76),(m.conC 3 (by decide)),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1312,(zp true [21,31,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z1944,(R (zp false [3,6,63] [] 0 0 (by decide)) u128 128),Z1944,Z1944⟩,⟨Z2804,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z968,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z968,Z968⟩,⟨Z1446,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z1446,Z1446⟩,⟨Z2179,(zp false [6,18,20] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk43.2.2.1.2.2.2,(zp false [27,30,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 7 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1096,(zp true [14,28,31] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1614,(zp true [35,41,47] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [17,20,39] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 35 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1193,(zp true [19,35,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,27] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2652,(zp false [18,23,39] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 62 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1329,(zp true [21,38,62] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2006,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2006,Z2006⟩,⟨Z2828,(zp false [23,24,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z992,(zp true [31,37] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1478,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1478,Z1478⟩,⟨bk107.2.1.1.1.1,(zp false [6,23,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3067,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u70 Z1133 70),(zp true [14,38,62] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1630,(zp false [3,17] [40] 1 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 41 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u8 Z1215 8),(zp true [21,22,38] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1863,(zp false [23,30] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2681,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1390,(zp true [22,26,31] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2049,(zp false [3,24,57] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2889 120),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z1009,(zp true [38,62] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨(R Z1516 u94 94),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3102,(zp false [30,39,54] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) 126) u128 128),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1033,(zp true [14,21,35] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1581,(zp true [28,37,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.2.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 25 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1163,(zp true [19,22,59] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp false [6,54] [46] 0 1 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zb 51 2 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1279,(zp true [21,26,62] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z1887,(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),Z1887,Z1887⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [20,24,30] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(zp true [21,62] [32] 0 1 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1417,(zp true [22,38,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨(R Z2097 u72 72),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2971 u62 62),(zp false [24,30,57] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 63 0 [62,47,31] (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1068,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1068,Z1068⟩,⟨Z1602,(zp true [31,37,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z341,(m.conC 5 (by decide)),Z341,Z341⟩,⟨Z1181,(zp true [19,28,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1772,(zp false [17,53] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(zb 57 1 (by decide)),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1316,(zp true [21,35,37] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R Z1967 u6 6),(zp false [3,17,23] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2810 u56 56),(zp false [20,33,39] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z979,(zp true [26,28] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R u76 Z1456 76),(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2204 u110 110),(zp false [6,18,30] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 14 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1102,(zp true [14,28,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1618,(zp true [37,41,47] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 37 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1198,(zp true [19,37,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.1.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 Z2660 120),(R (zp false [18,23,63] [] 0 0 (by decide)) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zb 62 3 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1362,(zp true [21,47,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2020,(zp false [3,20,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2867 120),(zp false [23,27,30] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z996,(zp true [31,59] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1490,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk107.1.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3075,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zb 20 2 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u94 94),(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1634,(zp false [3,23] [46] 0 1 (by decide)),Z1634,Z1634⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z479,(zb 42 4 (by decide)),Z479,Z479⟩,⟨(R u120 Z1231 120),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1869,(zp false [23,53] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1394,(zp true [22,26,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2054,(zp false [3,27,57] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2893,(zp false [23,51,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z1017,(zp true [59,62] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨Z1524,(zp true [26,31,62] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zl 62 0 [63,60,58,46,30] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1037,(zp true [14,21,47] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1585,(zp true [28,47,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 26 2 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1167,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2575,(zp false [17,30,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 53 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [21,28,38] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨bk45.1.1.2.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u126 Z2769 126),(zp false [20,27,53] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z936,(zp true [22,47] [16] 0 0 (by decide)),Z936,Z936⟩,⟨Z1424,(zp true [22,47,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u126 Z2983 126),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1077,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1077,Z1077⟩,⟨Z1606,(zp true [31,41,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,18,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z345,(zb 31 5 (by decide)),Z345,Z345⟩,⟨Z1185,(zp true [19,31,37] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1779,(zp false [18,23] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2628,(zp false [18,20,27] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z618,(zb 59 1 (by decide)),Z618,Z618⟩,⟨Z1320,(zp true [21,35,59] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z1975,(zp false [3,17,51] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z983 u81 81),(zp true [26,62] [32] 0 1 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1461 u90 90),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1110,(zp true [14,31,41] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1622,(zp true [37,47,62] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z372 8),(zb 38 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1202,(zp true [19,41,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1849,(zp false [20,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2665 120),(zp false [18,24,51] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z750,(zp true [14,19] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1377,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1377,Z1377⟩,⟨Z2035,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨(R u120 Z2873 120),(R (zp false [23,27,63] [] 0 0 (by decide)) u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z1001,(zp true [35,47] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1505,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1505,Z1505⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3082,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(zb 22 2 (by decide)),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1151,(zp true [19,21,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u16 Z1639 16),(zp false [3,39] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(zb 47 0 (by decide)),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1238,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1238,Z1238⟩,⟨Z1875,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z883,(zp true [19,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1400,(zp true [22,28,59] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u8 Z2062 8),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,27,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z1021,(zp true [14,19,26] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [26,38,47] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [39,51,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,bk109.2.2.1.2.2.1,bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1026,(zp true [14,19,59] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1574,(zp true [28,31,37] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.1.2.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 23 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1156,(zp true [19,22,26] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u16 Z1644 16),(zp false [6,17] [46] 0 1 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,27,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u76 Z500 76),(m.conC 10 (by decide)),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1254,(zp true [21,26,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1880,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1880,Z1880⟩,⟨Z2731,(zp false [20,23,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z906,(zp true [21,37] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1409,(zp true [22,31,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨(R u120 Z2078 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2946,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1042,(zp true [14,22,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1590,(zp true [31,35,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z300,(zb 27 3 (by decide)),Z300,Z300⟩,⟨Z1174,(zp true [19,26,28] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1742,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨bk49.2.1.1.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u76 Z599 76),(zb 54 0 (by decide)),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1309,(zp true [21,31,35] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk109.1.2.1.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u126 Z2778 126),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z960,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z960,Z960⟩,⟨(R Z1439 u12 12),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2176,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 3 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1093 u81 81),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1611,(zp true [35,37,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z350 u72 72),(zb 33 4 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1190,(zp true [19,35,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2649 u56 56),(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(m.conC 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1325,(zp true [21,38,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u70 Z1988 70),(zp false [3,18,30] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2821 120),(R (zp false [20,54,63] [] 0 0 (by decide)) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z989,(zp true [28,59] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1471,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3057,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u70 Z1127 70),(zp true [14,37,41] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1627,(zp true [41,47,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 41 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u8 Z1209 8),(zp true [21,22,26] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1858,(zp false [23,27] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2673 120),(zp false [18,27,53] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [14,31] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1387,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨Z2046,(zp false [3,24,27] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2885 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z1006,(zp true [38,41] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨(R Z1513 u94 94),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3099 u128 128),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) 126) u128 128),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1030,(zp true [14,21,26] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1578,(zp true [28,31,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 24 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1160,(zp true [19,22,37] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 48 5 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1275,(zp true [21,26,41] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z1884,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1884,Z1884⟩,⟨(R Z2757 u56 56),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z922,(zp true [21,47] [32] 0 0 (by decide)),Z922,Z922⟩,⟨Z1413,(zp true [22,37,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u120 Z2087 120),(zp false [3,33,53] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2962,(zp false [24,30,33] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1064,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1064,Z1064⟩,⟨Z1599,(zp true [31,37,41] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u8 Z310 8),(zb 29 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1178,(zp true [19,26,62] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1768,(zp false [17,39] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u76 Z611 76),(zb 54 5 (by decide)),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1313,(zp true [21,31,47] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z1955,(zp false [3,9,39] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2807,(zp false [20,30,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z969,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z969,Z969⟩,⟨(R u76 Z1447 76),(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2201,(zp false [6,18,23] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.2.1,(zp false [27,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 9 3 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1097,(zp true [14,28,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1615,(zp true [35,47,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z359 8),(zb 35 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1194,(zp true [19,35,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2653 u56 56),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(m.conC 6 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1330,(zp true [21,41,47] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2008,(zp false [3,20,23] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z2831,(zp false [23,24,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z993,(zp true [31,38] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1487,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z1487,Z1487⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3070,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z139,(zb 19 3 (by decide)),Z139,Z139⟩,⟨Z1134,(zp true [14,41,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨(R u16 Z1631 16),(zp false [3,17] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 42 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u8 Z1218 8),(zp true [21,22,47] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1864,(zp false [23,30] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1391,(zp true [22,26,38] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2050,(R (zp false [3,24,63] [] 0 0 (by decide)) u128 128),Z2050,Z2050⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [23,30,53] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z1014,(zp true [41,47] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨(R Z1517 u94 94),(zp true [26,31,35] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3103 u128 128),(zp false [30,39,57] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.sepC 62 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1034,(zp true [14,21,37] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1582,(zp true [28,38,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 25 4 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1164,(zp true [19,22,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z1676 u80 80) u128 128),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(zb 51 3 (by decide)),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1292,(zp true [21,28,31] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z1888,(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [20,24,53] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z932 u81 81),(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1418,(zp true [22,38,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2972 u62 62),(zp false [24,33,51] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zu 63 0 [59,47,31] (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1070,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1070,Z1070⟩,⟨Z1603,(zp true [31,38,47] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,18,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z342,(zb 31 0 (by decide)),Z342,Z342⟩,⟨Z1182,(zp true [19,28,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1773,(R (zp false [17,63] [46] 0 1 (by decide)) u128 128),Z1773,Z1773⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u76 Z615 76),(zb 57 3 (by decide)),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1317,(zp true [21,35,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R Z1969 u6 6),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2811 u56 56),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z980,(zp true [26,31] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1457,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1457,Z1457⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,18,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [27,57,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 17 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1104,(zp true [14,31,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1619,(zp true [37,41,59] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zb 37 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1199,(zp true [19,38,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1833,(zp false [20,33] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2661 120),(zp false [18,24,27] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(zb 62 4 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1365,(zp true [21,47,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2021,(zp false [3,20,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2869 120),(zp false [23,27,39] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z998,(zp true [31,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1492,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1492,Z1492⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,27,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3076,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(zb 20 3 (by decide)),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1148,(zp true [19,21,26] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1636,(zp false [3,27] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.1.1,(zp false [17,24,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(zb 44 0 (by decide)),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1232,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1232,Z1232⟩,⟨Z1870,(zp false [23,53] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,30,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,21] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1395,(zp true [22,28,31] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u8 Z2056 8),(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk49.2.2.2.1.1,(zp false [23,53,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z1018,(zp true [14,19,21] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1530,(zp true [26,35,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [33,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zl 62 0 [63,60,54,46,30] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1038,(zp true [14,21,59] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1586,(zp true [28,59,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 26 3 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1168,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1168,Z1168⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 53 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [21,28,41] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨bk45.1.1.2.2.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z941,(zp true [22,47] [32] 0 0 (by decide)),Z941,Z941⟩,⟨Z1426,(zp true [22,59,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 Z2984 126),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 0 4 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1083,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1083,Z1083⟩,⟨Z1607,(zp true [31,41,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2435,(zp false [17,18,54] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z346,(m.conC 11 (by decide)),Z346,Z346⟩,⟨Z1186,(zp true [19,31,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1780,(zp false [18,27] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨Z2637,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2637,Z2637⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 59 2 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1321,(zp true [21,35,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u70 Z1976 70),(zp false [3,17,53] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2817 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z984 u81 81),(zp true [28,31] [32] 0 1 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1466,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1113,(zp true [14,31,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1623,(zp true [38,41,47] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 38 2 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1203,(zp true [19,47,59] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1850,(zp false [20,54] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2666 120),(zp false [18,24,57] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z764,(zp true [14,21] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1381,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1381,Z1381⟩,⟨Z2038,(zp false [3,23,39] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2876 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z1002,(zp true [35,59] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1506,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3087,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(zb 22 3 (by decide)),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1152,(zp true [19,21,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1640,(zp false [3,39] [46] 0 1 (by decide)),Z1640,Z1640⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u76 Z489 76),(zb 47 1 (by decide)),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u120 Z1240 120),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1876,(R (zp false [24,63] [46] 0 1 (by decide)) u128 128),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z894,(zp true [19,59] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1403,(zp true [22,28,62] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u8 Z2064 8),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,27,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z1022,(zp true [14,19,28] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R (R Z1544 u14 14) u62 62),(zp true [26,41,47] [] 0 0 (by decide)),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
