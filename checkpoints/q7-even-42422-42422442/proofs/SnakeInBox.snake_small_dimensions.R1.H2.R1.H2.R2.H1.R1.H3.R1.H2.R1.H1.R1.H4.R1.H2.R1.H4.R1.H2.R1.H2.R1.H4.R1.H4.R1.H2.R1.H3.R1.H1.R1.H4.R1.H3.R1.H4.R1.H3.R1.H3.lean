import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s36379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1153025970157371442) (lf 57349)) (node (lf 8707709976289488486540) (lf 1008919572671741976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117540287063797563540) (lf 87970057805832) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1153029266142167052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9195012228) (lf 112163272884248) (lf 9195012228) (lf 9195012228)) (node (lf 8254906429) (lf 9298113863140357341214) (lf 8254906429) (lf 8254906429)) (node (lf 8389402717) (lf 116012436733990) (lf 8389402717) (lf 8389402717)) (node (lf 17249001717) (lf 1153051256911921172) (lf 17249001717) (lf 17249001717))) (node (node (lf 1243006692703223812) (lf 109964249595958) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 6912811079) (lf 109962706092096) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 140753327775852) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 1071984265401319528) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282391) (lf 1144046257687216240) (lf 105014166282391) (lf 105014166282391)) (node (lf 130305886871693) (lf 1080973869248479296) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1153018270757289992) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 1153025969352065062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3342701) (lf 1098992670905106492) (lf 1335435)) (node (lf 12819193999) (lf 918821190502776862) (lf 12819193999) (lf 12819193999)) (node (lf 1777815) (lf 116012436520972) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 1044923084010487822) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13624270987) (lf 89620801388574) (lf 13624270987) (lf 13624270987)) (node (lf 16980091053) (lf 4295409704) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 140751649718314) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 1044926383753330726) (lf 8523849851) (lf 8523849851))) (node (node (lf 3691241495) (lf 116559171977280) (lf 3691241495) (lf 3691241495)) (node (lf 12101532535098123517960) (lf 954875282731991116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1892455) (lf 8559928836122088685576) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8560054952304818077732) (lf 3227907) (lf 3227907))) (node (node (lf 1400995) (lf 11543052312) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898083468) (lf 1135023662652096576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 936856483759947784) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359035) (lf 1153019372550635562) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 140751448555582) (lf 9463472261)) (node (lf 7583703081) (lf 1144008873956327454) (lf 7583703081) (lf 7583703081)) (node (lf 5973286937) (lf 116009483894820) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 8707709957593427836942) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080497675) (lf 1135014319085289502) (lf 2080497675) (lf 2080497675)) (node (lf 1441187619047702576) (lf 139646432968744) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345375905) (lf 1044951124644003900) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675216444) (lf 1044931881311469616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 1080973869248479267) (lf 1302683) (lf 1302683)) (node (lf 128107668906121) (lf 1144052855360962684) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 140748226887688) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 936853187104063524) (lf 3408145) (lf 3408145))) (node (node (lf 126455045701766) (lf 116559775957016) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092566125265038) (lf 9298113886230101524552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1152999579327774732) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342661) (lf 1153052357899960362) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 140753327751276) (lf 9597689991)) (node (lf 2007229) (lf 7527172388865490616350) (lf 2007229) (lf 2007229)) (node (lf 1810643) (lf 1004393987374891044) (lf 1810643) (lf 1810643)) (node (lf 2072821) (lf 6936714443421567451156) (lf 2072821) (lf 2072821))) (node (node (lf 3288440841) (lf 13087637558) (lf 3288440841) (lf 3288440841)) (node (lf 97926681115941660810297348) (lf 1135023662652096552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 116012436979780) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 1098981673909780540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832279693) (lf 1135020366734786638) (lf 14832279693) (lf 14832279693)) (node (lf 13893197963) (lf 1135019264605519926) (lf 13893197963) (lf 13893197963)) (node (lf 16175145161) (lf 936839991085285384) (lf 16175145161) (lf 16175145161)) (node (lf 3359007) (lf 6936768496512700645414) (lf 3359007) (lf 3359007))) (node (node (lf 97318390292645) (lf 116553870213144) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898653896) (lf 9372081008709192351820) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773452495) (lf 936839991353720844) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391829) (lf 1153025970023153712) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3260771) (lf 936853188714676284) (lf 548875)) (node (lf 12819243179) (lf 1135023662652096536) (lf 12819243179) (lf 12819243179)) (node (lf 974937) (lf 950352988990685192) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 140751448145932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13422895238) (lf 123158389325848) (lf 13422895238) (lf 13422895238)) (node (lf 4093992987) (lf 9372026940224896368670) (lf 4093992987) (lf 4093992987)) (node (lf 15101305045) (lf 140751649685542) (lf 15101305045) (lf 15101305045)) (node (lf 2105591) (lf 792723705108496420) (lf 2105591) (lf 2105591))) (node (node (lf 1220755) (lf 123158389325878) (lf 1220755) (lf 1220755)) (node (lf 15503794375) (lf 123156845822016) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7010393326728413020168) (lf 6778560549) (lf 6778560549)) (node (lf 17249067261) (lf 140753461575790) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140627843104918) (lf 86864103194648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306960662733) (lf 954875276826345536) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 1153019370268934152) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309867) (lf 1071971071664439334) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9003056046445689634876) (lf 7158066364012550996100)) (node (lf 16040583335) (lf 1080950779504033822) (lf 16040583335) (lf 16040583335)) (node (lf 1827015) (lf 950362884998135822) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 936839991487938574) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5167489035) (lf 900806791725080606) (lf 5167489035) (lf 5167489035)) (node (lf 8523358271) (lf 116553870131240) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 114361021128752) (lf 2089183) (lf 2089183)) (node (lf 1007731) (lf 846770199171924010) (lf 1007731) (lf 1007731))) (node (node (lf 13745439023113) (lf 131952334995520) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035271) (lf 1080977171810222158) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 738678308946083848) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069458231330) (lf 112155286634520) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12322920488879339945998) (lf 1144037459110920256) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057627309) (lf 1071971069651173384) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375425) (lf 8707709972986590625834) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 8781713133058793504830) (lf 10000375941)) (node (lf 16107577516) (lf 927828389891850270) (lf 16107577516) (lf 16107577516)) (node (lf 15101272265) (lf 122607358967856) (lf 15101272265) (lf 15101272265)) (node (lf 1675407238955417700) (lf 936856484162600974) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9961593097067773902854) (lf 10939187240) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 175926223011888) (lf 1008916274136809512) (lf 175926223011888) (lf 175926223011888)) (node (lf 9445746397716005126304) (lf 140750105501756) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224768237) (lf 140749300826160) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671579275) (lf 1135017070347386952) (lf 10671579275) (lf 10671579275)) (node (lf 8560262138234951729288) (lf 116553870213174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 6567779555349635563528) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 1153029267752779812) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663433) (lf 139649520484376) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595533) (lf 9372026963314640552008) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143666995278) (lf 765699906978791436) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3457353) (lf 1153019372953288752) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 107212987154456) (lf 1153055660595642472) (lf 10134610055)) (node (lf 16443220133) (lf 8855337962174994251806) (lf 16443220133) (lf 16443220133)) (node (lf 2056415) (lf 950362886474530852) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 6936768486617095995412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 149536802717704) (lf 123156846370912) (lf 149536802717704) (lf 149536802717704)) (node (lf 112713432342661) (lf 1135039055815114792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 129756331606099) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 1062953976402378814) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282853200020) (lf 1080980471888609364) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 42336231399437) (lf 1080980466318344246) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1153012773199069192) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 1153018272770555942) (lf 3490079) (lf 3490079))) (node (node (lf 130303739125925) (lf 139646432968728) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 7010555458514021908492) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3424599) (lf 1062963873080770608) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 936856487249608764) (lf 1204357)) (node (lf 11879637135) (lf 1144037459110920216) (lf 11879637135) (lf 11879637135)) (node (lf 778263) (lf 116012436488200) (lf 778263) (lf 778263)) (node (lf 132507191877809) (lf 738678309348737038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885787659) (lf 138551552344088) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751533025017882) (lf 109962706092072) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 14832804045) (lf 1004406082405629994) (lf 14832804045) (lf 14832804045)) (node (lf 2007273) (lf 1062939682751217700) (lf 2007273) (lf 2007273))) (node (node (lf 1745045) (lf 138551552344118) (lf 1745045) (lf 1745045)) (node (lf 15503777927) (lf 918844286689706056) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 720654014831771656) (lf 15638241445) (lf 15638241445)) (node (lf 17249067233) (lf 6936723459416915230756) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100813471) (lf 900806791724777496) (lf 15100813471) (lf 15100813471)) (node (lf 121509793800333) (lf 1144026463994478656) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429645) (lf 8560136001704948105224) (lf 68726792429645) (lf 68726792429645)) (node (lf 3326257) (lf 1153051258119880742) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 1153051259596275772) (lf 2483101701)) (node (lf 1071961176731369638) (lf 94568603713566) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023575) (lf 950350790772703252) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 7010555459613533536270) (lf 1990771) (lf 1990771))) (node (node (lf 13758472331) (lf 927831144039825438) (lf 13758472331) (lf 13758472331)) (node (lf 4228309023) (lf 139646432886824) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 1044957720908464176) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 1062942981286101034) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573011789929414664) (lf 139648916504640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128107132035269) (lf 1080980470345105492) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 801728703729385480) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1153018272636338212) (lf 3293449) (lf 3293449))) (node (node (lf 15369347237) (lf 131948911853592) (lf 15369347237) (lf 15369347237)) (node (lf 114912858300559) (lf 7822338331533634011208) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 1153049057083326472) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506497) (lf 1153025969620500522) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1062963874422947908) (lf 13221666949)) (node (lf 1548467) (lf 900806791725056030) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 122608164274236) (lf 1007709) (lf 1007709)) (node (lf 16980549875) (lf 1071971070053826574) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 112161125400616) (lf 10671480967) (lf 10671480967)) (node (lf 1614019) (lf 1008918473160097832) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 114361960652862) (lf 876647) (lf 876647)) (node (lf 141304224653501) (lf 1044932980823097394) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403094669) (lf 1008918479804039244) (lf 10403094669) (lf 10403094669)) (node (lf 5302231115) (lf 139646432968758) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 8560027915313891016712) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277077) (lf 140751448342564) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128485) (lf 113254932594712) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085556937) (lf 8265096220299510841420) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 855771899526365196) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 8707709976285125509168) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 13087637528) (lf 13356032135) (lf 13356032135)) (node (lf 34638307581975) (lf 7822338308443889827870) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728667) (lf 1044957720103157796) (lf 1728667) (lf 1728667)) (node (lf 8523800691) (lf 936852086518677524) (lf 8523800691) (lf 8523800691))) (node (node (lf 10134659219) (lf 131952938975299) (lf 10134659219) (lf 10134659219)) (node (lf 125908377247941) (lf 109962706092086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 17181573215) (lf 1597603) (lf 1597603)) (node (lf 141304358953199) (lf 1062957274937262148) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 12249124504285601153092) (lf 1144037459110920246) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 8560054936911655288840) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 936852087726637094) (lf 3227941) (lf 3227941))) (node (node (lf 103915728511141) (lf 1135017065582231576) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 1153019370537369612) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490139) (lf 1153049059767681072) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1153029269363392572) (lf 1204359)) (node (lf 16040468623) (lf 94568603516958) (lf 16040468623) (lf 16040468623)) (node (lf 103367511432038938879508502) (lf 140746615840776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 801728704132038670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403029131) (lf 94568940027934) (lf 10403029131) (lf 10403029131)) (node (lf 173731159212093) (lf 123156845821992) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810637) (lf 1044951123436044330) (lf 1810637) (lf 1810637)) (node (lf 2105561) (lf 801732003874881574) (lf 2105561) (lf 2105561))) (node (node (lf 2080579607) (lf 112161125400640) (lf 2080579607) (lf 2080579607)) (node (lf 12101532535098123534404) (lf 1080973873275338824) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443547845) (lf 6936615357632695353352) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686305) (lf 8781397866791225835556) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 352291) (lf 1008893184392282136) (lf 352291) (lf 352291)) (node (lf 8117504253868195217548) (lf 1135020364117164096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 7231979435594699227144) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 1153018273038991402) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 1153029269497610302) (lf 4630618117)) (node (lf 1071961176328683662) (lf 954857689606422558) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973385289) (lf 116012436586516) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 1153019370671587342) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835717) (lf 1008913529518686238) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325151) (lf 116553870213160) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474257) (lf 1098994319501459506) (lf 141302345474257) (lf 141302345474257)) (node (lf 2072701) (lf 846773497706807344) (lf 2072701) (lf 2072701))) (node (node (lf 2080595979) (lf 954873077803057187) (lf 2080595979) (lf 2080595979)) (node (lf 128106595131529) (lf 1135030262943416416) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 114359947821064) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 936852087592419364) (lf 3326221) (lf 3326221))) (node (node (lf 10847144912192706764834) (lf 11543248920) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 131405532717199) (lf 8265069196502723313736) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 720654015100207116) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195205) (lf 1062963872678117418) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1062977069367787624) (lf 1006706695)) (node (lf 12013838485) (lf 1008893184392560670) (lf 12013838485) (lf 12013838485)) (node (lf 614427) (lf 14966980768) (lf 614427) (lf 614427)) (node (lf 16980549875) (lf 792721505279934484) (lf 16980549875) (lf 16980549875))) (node (node (lf 927828394254614662) (lf 131952334995496) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 46734412161093) (lf 1135020364117164072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1071972722542493758) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 114361827065916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832378005) (lf 1144026468625399884) (lf 14832378005) (lf 14832378005)) (node (lf 13893214411) (lf 1144024264971190326) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 6494001586253917896712) (lf 15638257865) (lf 15638257865)) (node (lf 3408153) (lf 1153052357497307172) (lf 3408153) (lf 3408153))) (node (node (lf 1342130965958639626) (lf 139646432886808) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1008921229322191048) (lf 9298167931624653324364) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114734831) (lf 140748226920460) (lf 17114734831) (lf 17114734831)) (node (lf 3359055) (lf 936853187909369904) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899151881) (lf 13086752792) (lf 4899151881) (lf 4899151881)) (node (lf 11437512784544503480342) (lf 9371864810638310735902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956932425629850) (lf 1004399485067329574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089207) (lf 936853186030321684) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 10939269174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670170696942895236) (lf 123156845822006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1099005866588143720) (lf 7852597349) (lf 7852597349)) (node (lf 140204578889919) (lf 130855843659886) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12249124504285601103884) (lf 918844280247222336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846282987) (lf 6936768480020026228744) (lf 16846282987) (lf 16846282987)) (node (lf 3162407) (lf 9002857875967457067046) (lf 3162407) (lf 3162407))) (node (node (lf 130303739076749) (lf 1008918473160097816) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 9372081028500401651824) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171696) (lf 1153024868095590412) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3408225) (lf 8707709977384637136946) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 1153029268692303922) (lf 90117)) (node (lf 8707709974640019669132) (lf 1135020364117164056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 950349690455752712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 1044949472155336716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 109960357789828) (lf 113260637044760) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094058539) (lf 9371900839435329765406) (lf 4094058539) (lf 4094058539)) (node (lf 6241820749) (lf 1044957720237375526) (lf 6241820749) (lf 6241820749)) (node (lf 16577896681) (lf 1153052356423565332) (lf 16577896681) (lf 16577896681))) (node (node (lf 10182981044251920580612) (lf 113262784528438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6912860231) (lf 112161729380416) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 5239505895649074839560) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099197104318) (lf 140753058922600) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014166282383) (lf 1144046259834699888) (lf 105014166282383) (lf 105014166282383)) (node (lf 121510062301381) (lf 1135017065582231616) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 936846588155150344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 1153029267886997542) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3162479) (lf 140751448539196) (lf 1597579)) (node (lf 16040583339) (lf 927828389891735582) (lf 16040583339) (lf 16040583339)) (node (lf 1728711) (lf 140751649472524) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 140748226936846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624500363) (lf 107212987432990) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 109955995058216) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 950362887279837232) (lf 778271) (lf 778271)) (node (lf 8389615731) (lf 140748629737510) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671546515) (lf 116561319460928) (lf 10671546515) (lf 10671546515)) (node (lf 114912455614661) (lf 1080976072298594380) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1152999579059339272) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 1153014974101405732) (lf 3252619) (lf 3252619))) (node (node (lf 1466531) (lf 3624206360) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1144030862041055296) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1153029265873731592) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391803) (lf 7231970447087142141994) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8707908142365311565886) (lf 10000343173)) (node (lf 7583834161) (lf 86865714003998) (lf 7583834161) (lf 7583834161)) (node (lf 15101272277) (lf 116009618112550) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 1153024868229808142) (lf 2007157) (lf 2007157))) (node (node (lf 2080497671) (lf 1144021518340046878) (lf 2080497671) (lf 2080497671)) (node (lf 175926223028284) (lf 918844280247222312) (lf 175926223028284) (lf 175926223028284)) (node (lf 9445746397716005191888) (lf 1062965523153518652) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050138345532) (lf 1062946279820984368) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 1080973869248479299) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 109955995140150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440913) (lf 8560145024297365651492) (lf 3440913) (lf 3440913))) (node (node (lf 26940786663461) (lf 123156845821976) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092016033906830) (lf 9298167929425630068808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1153002877862707212) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375433) (lf 7010564485504485965872) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134560903) (lf 86863767650328) (lf 140753461969006) (lf 10134560903)) (node (lf 1351829) (lf 7600959365160463040542) (lf 1351829) (lf 1351829)) (node (lf 1810635) (lf 950352990869733412) (lf 1810635) (lf 1810635)) (node (lf 16443547861) (lf 936838892378947604) (lf 16443547861) (lf 16443547861))) (node (node (lf 149534520999944) (lf 109962706837576) (lf 149534520999944) (lf 149534520999944)) (node (lf 97926681115943859833552900) (lf 1080987063388209192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 140750106132540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832607373) (lf 1135020368882270286) (lf 14832607373) (lf 14832607373)) (node (lf 8634004080183119200394) (lf 1144026463994478646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 8560036922513145774088) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 7010555472807673069606) (lf 3408159) (lf 3408159))) (node (node (lf 97318390292621) (lf 123151745286168) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 9298113889528636407886) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1153012773467504652) (lf 17114718439) (lf 17114718439)) (node (lf 3473749) (lf 936856486444302384) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 8560145037491505184828) (lf 77978150488493595035746308)) (node (lf 11879669903) (lf 1144030862041055256) (lf 11879669903) (lf 11879669903)) (node (lf 729111) (lf 950356287525617672) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 1153049057351761932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13422895236) (lf 131952334995480) (lf 13422895236) (lf 13422895236)) (node (lf 8254890027) (lf 9372080983420424912926) (lf 8254890027) (lf 8254890027)) (node (lf 15101305037) (lf 950356289807319082) (lf 15101305037) (lf 15101305037)) (node (lf 2023657) (lf 846766900637040676) (lf 2023657) (lf 2023657))) (node (node (lf 14295408787) (lf 131952334995510) (lf 14295408787) (lf 14295408787)) (node (lf 13490512007) (lf 131952938975296) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 936825697433911304) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002353) (lf 6272640672762163413028) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8191210140627843104910) (lf 94568603435032) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121510062301325) (lf 1008918473160097856) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930661) (lf 7010609499510527197192) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326251) (lf 140751448358950) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1153049060572987452) (lf 1089541)) (node (lf 16040386703) (lf 1134993975837786142) (lf 16040386703) (lf 16040386703)) (node (lf 1826967) (lf 950367283044712462) (lf 1826967) (lf 1826967)) (node (lf 9445818464107209818288) (lf 936842190511226894) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5167489029) (lf 900827138461597726) (lf 5167489029) (lf 5167489029)) (node (lf 35738356211743) (lf 123151745204264) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 116012436815920) (lf 1826975) (lf 1826975)) (node (lf 1007723) (lf 855777398426681386) (lf 1007723) (lf 1007723))) (node (node (lf 1261021641035644936) (lf 131954482479168) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 114912455614601) (lf 1135020367338766414) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 747685508200841224) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 936845490522554404) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 113254932480024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339913230) (lf 1135039055815114816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 1098992667415445512) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408193) (lf 1153024870108856362) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 1153051259730493502) (lf 11074117765)) (node (lf 1466419) (lf 1080950779504148510) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 116010423418930) (lf 1843417) (lf 1843417)) (node (lf 1675403390463279188) (lf 1153029266276384782) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671480971) (lf 10939269160) (lf 10671480971) (lf 10671480971)) (node (lf 565315) (lf 1080973869248479272) (lf 565315) (lf 565315)) (node (lf 9445746397715736690848) (lf 140751649865788) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 139105067245805) (lf 846774597218435122) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805797013) (lf 1144024267454660680) (lf 10805797013) (lf 10805797013)) (node (lf 8560262142083443769480) (lf 123151745286198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040680) (lf 6936714436824497684488) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178773) (lf 1044949473765949476) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128487) (lf 4295409688) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 9372081006510169096264) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573198) (lf 792721504743063564) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539273) (lf 7231970450385677025328) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208351879) (lf 10939072536) (lf 1153052362329145452) (lf 11208351879)) (node (lf 16443023509) (lf 9298059819944828796958) (lf 16443023509) (lf 16443023509)) (node (lf 1826971) (lf 114360215822372) (lf 1826971) (lf 1826971)) (node (lf 16980549861) (lf 936845489448812564) (lf 16980549861) (lf 16980549861))) (node (node (lf 149536802701320) (lf 123158389948512) (lf 149536802701320) (lf 149536802701320)) (node (lf 125908377215173) (lf 1144046255204073512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 129756533751916) (lf 1925283) (lf 1925283)) (node (lf 141304358985975) (lf 1071961175657136190) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 990895282853200012) (lf 1135023665269669972) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 59929625468997) (lf 1135023662652096566) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 6494019600652427411464) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 8560090982201348735014) (lf 3522847) (lf 3522847))) (node (node (lf 103915460059277) (lf 927851479636181016) (lf 103915460059277) (lf 103915460059277)) (node (lf 1990867) (lf 9371954912317672259668) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 936845488911941644) (lf 1974385) (lf 1974385)) (node (lf 3490135) (lf 1071971072335527984) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 8560172059089269456956) (lf 1335429)) (node (lf 16040468647) (lf 1135039055815114776) (lf 16040468647) (lf 16040468647)) (node (lf 974919) (lf 122609506254856) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 747685508603494414) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2885804043) (lf 139648916504600) (lf 2885804043) (lf 2885804043)) (node (lf 11585104751533024952346) (lf 112161729380392) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 16980353237) (lf 950363986388828202) (lf 16980353237) (lf 16980353237)) (node (lf 2007257) (lf 140748495519780) (lf 2007257) (lf 2007257))) (node (node (lf 14295408773) (lf 139651063988278) (lf 14295408773) (lf 14295408773)) (node (lf 8486430125394151096454) (lf 927851485944463432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 6051171642093026263048) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 7010510435711887654948) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15033704606) (lf 918821190502694936) (lf 15033704606) (lf 15033704606)) (node (lf 130305886822541) (lf 954876376337989696) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314408036) (lf 8707709954294892953608) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195187) (lf 7010555475006696325162) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 1153052359107919932) (lf 4630585349)) (node (lf 1071953479747289230) (lf 900814494077878302) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076798002143725928598) (lf 950352989795991572) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 936845489046159374) (lf 7852679219) (lf 7852679219))) (node (node (lf 112711552835723) (lf 927848736225869854) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341879) (lf 109955995140136) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 1062965522348212272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816755) (lf 1071950180540858410) (lf 17114816755) (lf 17114816755))) (node (node (lf 1261056275853262856) (lf 139651063988288) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 114912455598217) (lf 1135023665873649748) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 846764700003172360) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 8560090981101837107236) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284114751620) (lf 138546786926616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131405666967751) (lf 8855355999663247949896) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167084) (lf 1153051256106614792) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 936856486041649194) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 140751448604740) (lf 13221798021)) (node (lf 1466533) (lf 918821190502973470) (lf 1466533) (lf 1466533)) (node (lf 761883) (lf 122608298491966) (lf 761883) (lf 761883)) (node (lf 16443662549) (lf 140751448162318) (lf 16443662549) (lf 16443662549))) (node (node (lf 113810124955783) (lf 112163272884264) (lf 113810124955783) (lf 113810124955783)) (node (lf 1630403) (lf 1135019264605519912) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 116012436930622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 140749435043890) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684845197) (lf 1080976073842098252) (lf 12684845197) (lf 12684845197)) (node (lf 7181279307) (lf 927851479636181046) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960214593576) (lf 8781388844198808289288) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293461) (lf 8781695104366632828964) (lf 3293461) (lf 3293461))) (node (node (lf 57727112224777) (lf 123151745204248) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178579145) (lf 8855392030659290234956) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 114359947853836) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440973) (lf 8781496952580097933360) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7305658333200028598407) (lf 10939187224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437260579116744491030) (lf 8265060166213724373022) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056395) (lf 140751649669156) (lf 2056395) (lf 2056395)) (node (lf 8523800679) (lf 8560136008302017871892) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 131954482970736) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172896167502018) (lf 112161729380406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 17181696208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358953151) (lf 140750643003460) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10551960965571011592206) (lf 1080987068958376032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12249052438445024641036) (lf 1135039055815114806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 8560136018197622521894) (lf 3260709) (lf 3260709))) (node (node (lf 97318390243469) (lf 1144024264971190296) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 9298240000213807661152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 936852085981806604) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539291) (lf 1153051258790969392) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1044949475376562236) (lf 1335431)) (node (lf 12819194023) (lf 86865042800670) (lf 12819194023) (lf 12819194023)) (node (lf 1777875) (lf 140751649439752) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 846764700405825550) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11476770955) (lf 107213927727134) (lf 11476770955) (lf 11476770955)) (node (lf 1548461) (lf 131952938975272) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 1062965521945559082) (lf 2072797) (lf 2072797)) (node (lf 1908953) (lf 846768000148668454) (lf 1908953) (lf 1908953))) (node (node (lf 1677910023) (lf 112163272884288) (lf 1677910023) (lf 1677910023)) (node (lf 12101460469257547055112) (lf 1135017068803883080) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547813) (lf 7010402333927667777544) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 1153012775078117412) (lf 17248952545) (lf 17248952545))) (node (node (lf 417827) (lf 1080950779503951896) (lf 417827) (lf 417827)) (node (lf 8707800064226900869260) (lf 1144027563506122816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 936853185225015304) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424567) (lf 936846590436851754) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 1044949475510779966) (lf 2483200005)) (node (lf 1450033) (lf 1008900885134966814) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 1044951121959649300) (lf 5973385241) (lf 5973385241)) (node (lf 16846348531) (lf 7231970431693979353102) (lf 16846348531) (lf 16846348531))) (node (node (lf 13758734477) (lf 1080953531370700830) (lf 13758734477) (lf 13758734477)) (node (lf 17047216286) (lf 123151745286184) (lf 17047216286) (lf 17047216286)) (node (lf 141302345441489) (lf 950367286131720252) (lf 141302345441489) (lf 141302345441489)) (node (lf 68727329366077) (lf 855780696961564720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 253979) (lf 954873077803057219) (lf 253979) (lf 253979)) (node (lf 128107668971721) (lf 1144037462198173792) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1044923083607834632) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 8560136017098110894116) (lf 3162383) (lf 3162383))) (node (node (lf 10847144904496058220550) (lf 109962706092056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125297862) (lf 9298086864632337252424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 6936615359831718608908) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227973) (lf 1071971071932874794) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 1071984268622545000) (lf 2617319431)) (node (lf 16443138213) (lf 1080950779504230430) (lf 16443138213) (lf 16443138213)) (node (lf 1007643) (lf 127557510103144) (lf 1007643) (lf 1007643)) (node (lf 16443662549) (lf 846764700808478740) (lf 16443662549) (lf 16443662549))) (node (node (lf 1006739465) (lf 138549404860456) (lf 1006739465) (lf 1006739465)) (node (lf 55531042086981) (lf 1144027563506122792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 140750239719486) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 1044938478381236284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894349) (lf 954876383787122766) (lf 12684894349) (lf 12684894349)) (node (lf 15772262603) (lf 927853678659469366) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 6567788562548890320904) (lf 16175145189) (lf 16175145189)) (node (lf 3424537) (lf 6936741474914936373286) (lf 3424537) (lf 3424537))) (node (node (lf 11611234443) (lf 109955995140120) (lf 11611234443) (lf 11611234443)) (node (lf 1080978823360118984) (lf 9371954907919625748556) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194319) (lf 936838891842076684) (lf 16175194319) (lf 16175194319)) (node (lf 3440975) (lf 8560145030894435418160) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4899282953) (lf 109962102112280) (lf 4899282953) (lf 4899282953)) (node (lf 4228358195) (lf 9298086841542593069086) (lf 4228358195) (lf 4228358195)) (node (lf 1810525) (lf 950362886608748582) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 936856484565254164) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 4496818230) (lf 1220629) (lf 1220629)) (node (lf 8412670172895966150788) (lf 131952938975286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 140753059340392) (lf 7047258181) (lf 7047258181)) (node (lf 140204578824383) (lf 134154378543220) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572064459407374) (lf 1135039055815114787) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 130306155323595) (lf 927851479636181056) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 7010555456314998652936) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 1153024869840420902) (lf 3211559) (lf 3211559))) (node (node (lf 6936768500368374268044) (lf 1080976068271767576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 14161674335) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138928) (lf 936853185493450764) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3440993) (lf 1153024870645727282) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 140751448457266) (lf 90119)) (node (lf 8707709976289488437388) (lf 1144027563506122776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1004392885984198664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 1062963870664851468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 109960357789828) (lf 113262784528408) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094058523) (lf 9298167906335885885470) (lf 4094058523) (lf 4094058523)) (node (lf 8389369941) (lf 1062965521677123622) (lf 8389369941) (lf 8389369941)) (node (lf 2023669) (lf 747687708834709540) (lf 2023669) (lf 2023669))) (node (node (lf 1243039678052057092) (lf 116561319460918) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5302181895) (lf 113261241024576) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 720652915320127496) (lf 7852564549) (lf 7852564549)) (node (lf 9445881518900173848766) (lf 1071986464424575084) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 105014031999119) (lf 1144052854756982908) (lf 105014031999119) (lf 105014031999119)) (node (lf 130306155323589) (lf 1144024264971190336) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8560090965708674318344) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 1044949473900167206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3211631) (lf 8707908141265799938108) (lf 1335443)) (node (lf 16040419471) (lf 954849988058611742) (lf 16040419471) (lf 16040419471)) (node (lf 2023635) (lf 950340894765252622) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 936838891976294414) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7453250302387237781643) (lf 900806791724818462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592311) (lf 112155286749224) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 1004406082808283184) (lf 1843423) (lf 1843423)) (node (lf 1024123) (lf 792727003643379754) (lf 1024123) (lf 1024123))) (node (node (lf 10671546503) (lf 123156241842240) (lf 10671546503) (lf 10671546503)) (node (lf 128106595147973) (lf 1135019267827138636) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 936830095480487944) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 6936768495413189017636) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 4295295000) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339946054) (lf 1080987063388209216) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091597) (lf 1044949471886901256) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244349) (lf 936852087995072554) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8781695118660283990078) (lf 11074084997)) (node (lf 1369155863667154984) (lf 900806791724974110) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14564368585) (lf 116009886548010) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 936853185627668494) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301723143) (lf 11544059944) (lf 5301723143) (lf 5301723143)) (node (lf 1441187619047702576) (lf 927851479636181032) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8302034753247350751392) (lf 1062972120223285308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088509751603462204) (lf 1071953479075741744) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 112155286831158) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227529) (lf 6272631650169745866760) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457297) (lf 1153025969217847332) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 131952938975256) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 9371954905720602493000) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291535) (lf 738678309214519308) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408201) (lf 936846590839504944) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208302727) (lf 89620801110040) (lf 1153051262549065832) (lf 11208302727)) (node (lf 2007205) (lf 7822320294045380313118) (lf 2007205) (lf 2007205)) (node (lf 2056413) (lf 950356289404665892) (lf 2056413) (lf 2056413)) (node (lf 2007269) (lf 6936723450620822208532) (lf 2007269) (lf 2007269))) (node (node (lf 1225005487863463944) (lf 109964250415176) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 117111747322053) (lf 1135030259721961512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 140751649931332) (lf 1892515) (lf 1892515)) (node (lf 14093884496544365527102) (lf 114361961283646) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 846764701211852940) (lf 1144027568137027662) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1679437) (lf 1135020364117164086) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 8707610875103090622472) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 936845490656772134) (lf 3440927) (lf 3440927))) (node (node (lf 130304007577771) (lf 131948912050200) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 9372081009808703979598) (lf 696403) (lf 696403)) (node (lf 16040911055) (lf 936842190377009164) (lf 16040911055) (lf 16040911055)) (node (lf 3490133) (lf 1153029268558086192) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8707718990081450033212) (lf 1106053)) (node (lf 16040468651) (lf 1080987063388209176) (lf 16040468651) (lf 16040468651)) (node (lf 680007) (lf 1004399483054063624) (lf 680007) (lf 680007)) (node (lf 141303419363537) (lf 1153051256375050252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1138699) (lf 131954482479128) (lf 1138699) (lf 1138699)) (node (lf 4228276267) (lf 11543167016) (lf 4228276267) (lf 4228276267)) (node (lf 16980386013) (lf 950357389318963242) (lf 16980386013) (lf 16980386013)) (node (lf 17248985321) (lf 114360216453156) (lf 17248985321) (lf 17248985321))) (node (node (lf 1220741) (lf 131954482479158) (lf 1220741) (lf 1220741)) (node (lf 15503843527) (lf 138550008840256) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 8781280757807751200776) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002337) (lf 6494001601647080685604) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140627843072142) (lf 86865042718744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130306155323533) (lf 1080976068271767616) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722662989) (lf 7231970428395444469768) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178801) (lf 8781695105466144456742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8781713131959281877052) (lf 872488965)) (node (lf 16040583311) (lf 1144001175226744862) (lf 16040583311) (lf 16040583311)) (node (lf 2023623) (lf 116012436537358) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 1153014972625010702) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1207006482449645572) (lf 918823944785068062) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 69823350956087) (lf 131948911968296) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 122609506582576) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 114360619106346) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330573011789929414664) (lf 138549404860480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128106595147913) (lf 1144027566593523790) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 765699906710355976) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069256880132) (lf 116553870016536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644899552838074382) (lf 1144046255204073536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 140751448113160) (lf 130307497500845) (lf 130307497500845)) (node (lf 3440961) (lf 936853187506716714) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1153052359242137662) (lf 13221601413)) (node (lf 11289920813158002606098) (lf 1134993975837900830) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777865) (lf 122607493185586) (lf 1777865) (lf 1777865)) (node (lf 13724936101522781798484) (lf 1044949472289554446) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 113810124955787) (lf 13086752808) (lf 113810124955787) (lf 113810124955787)) (node (lf 581699) (lf 1135017065582231592) (lf 581699) (lf 581699)) (node (lf 843877) (lf 140750105600060) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 855781796473192498) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805797005) (lf 1144024269602144328) (lf 10805797005) (lf 10805797005)) (node (lf 8560262142083443753096) (lf 131948912050230) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 7010501413119470108680) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195157) (lf 1062963872275464228) (lf 3195157) (lf 3195157))) (node (node (lf 57727112241161) (lf 109955995058200) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 7822347340931912024140) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541540430) (lf 801728703997820940) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3293515) (lf 936852088397725744) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 13086556184) (lf 1153055660864077932) (lf 13355835527)) (node (lf 1098981675118133396) (lf 9371846796239801221150) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728715) (lf 116012436717604) (lf 1728715) (lf 1728715)) (node (lf 16980549845) (lf 1153018271562596372) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 131952938975267) (lf 1204243) (lf 1204243)) (node (lf 117111478853765) (lf 1144052852273938472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 17181573203) (lf 1990851) (lf 1990851)) (node (lf 141304358985967) (lf 140750240350270) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 990895282450497676) (lf 1135023667417153620) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 51132458639373) (lf 1080987063388209206) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 6936741458422261956616) (lf 7449960491) (lf 7449960491)) (node (lf 3178789) (lf 1153019372282200102) (lf 3178789) (lf 3178789))) (node (node (lf 130304812884139) (lf 954873077803057176) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728659) (lf 9298239993616737894484) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 1153018271025725452) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359067) (lf 1098992670099800112) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 8707746011679214305340) (lf 1597573)) (node (lf 12819243151) (lf 1144046255204073496) (lf 12819243151) (lf 12819243151)) (node (lf 581655) (lf 1044951121154342920) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 765699907113009166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885902347) (lf 139651063988248) (lf 2885902347) (lf 2885902347)) (node (lf 1548349) (lf 113261241024552) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 950367284923760682) (lf 1810645) (lf 1810645)) (node (lf 17248887001) (lf 765703206855852070) (lf 17248887001) (lf 17248887001))) (node (node (lf 1237015) (lf 109962102112320) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 954873083708735560) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 6272532570977943535624) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 936839992964333604) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 927828389891653656) (lf 303139) (lf 303139)) (node (lf 130306960629901) (lf 1008919572671742016) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429734148749317144652) (lf 8781496930589865377800) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227955) (lf 936845490925207594) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1153055657642852412) (lf 1409392645)) (node (lf 1071961176731369614) (lf 918828892587393054) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777753) (lf 950356288330924052) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 1153018271159943182) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 954852741804097566) (lf 11610988677) (lf 11610988677)) (node (lf 8523341855) (lf 112155286831144) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 140751649767472) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114816747) (lf 140748898172970) (lf 17114816747) (lf 17114816747))) (node (node (lf 1261056275853246472) (lf 918844288233209928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 128107668906181) (lf 1144030865128407124) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 855771899257929736) (lf 16577847527) (lf 16577847527)) (node (lf 3244301) (lf 1153019372147982372) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 139646432772120) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 9371864833728054919240) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 1153052355618258952) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 1153029268155433002) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 1153051260133146692) (lf 7231862348606289805445)) (node (lf 1466517) (lf 927828389891932190) (lf 1466517) (lf 1466517)) (node (lf 679963) (lf 116011631378500) (lf 679963) (lf 679963)) (node (lf 2007283) (lf 1153049057485979662) (lf 2007283) (lf 2007283))) (node (node (lf 13892706439) (lf 123156241842216) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 1144026463994478632) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1044951124778221630) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 855787294031331388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805747853) (lf 1135019267223158860) (lf 10805747853) (lf 10805747853)) (node (lf 5167996939) (lf 1008916274136809526) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 1153011673687425032) (lf 16175145191) (lf 16175145191)) (node (lf 3326229) (lf 1153049058962374692) (lf 3326229) (lf 3326229))) (node (node (lf 57727649128457) (lf 131948911968280) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353741) (lf 9298113888429124780108) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1071944681640542220) (lf 16175194343) (lf 16175194343)) (node (lf 3457357) (lf 9002857881465015205936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 13086670872) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 8855355976573503766558) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1663131) (lf 140752454975524) (lf 1663131) (lf 1663131)) (node (lf 8523800631) (lf 8707709960891962720276) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 139651064365182) (lf 12013723795) (lf 12013723795)) (node (lf 7822338331541218279556) (lf 113261241024566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1062977069569114216) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 127557308776552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551960982613777399830) (lf 1135030262339436640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12249124496039062568972) (lf 1144046255204073526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726091) (lf 1153014972222357512) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 8707709970787567370278) (lf 3309861) (lf 3309861))) (node (node (lf 130304007577765) (lf 927853678659469336) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762089264516544363790356) (lf 9372026976508780085344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 8560136003903971360780) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3318163) (lf 1153052358302613552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1062963873886076988) (lf 1597575)) (node (lf 11476983951) (lf 86865713889310) (lf 11476983951) (lf 11476983951)) (node (lf 1777863) (lf 140746615939080) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 855771899660582926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624254603) (lf 89620801306654) (lf 13624254603) (lf 13624254603)) (node (lf 16980091053) (lf 138550008840232) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1071972721200316458) (lf 794719) (lf 794719)) (node (lf 1153056760913527000) (lf 855775199403425830) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3691192343) (lf 113260637044800) (lf 3691192343) (lf 3691192343)) (node (lf 12101532526851584983048) (lf 1144024268058640456) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845)) (node (lf 1157564759124345056) (lf 6494019616045590200356) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1351843) (lf 1134993975837704216) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132620) (lf 1008922871206674496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 8560145008904202862600) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506487) (lf 8560090984400371990570) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 1062963874020294718) (lf 4630683653)) (node (lf 4362477609) (lf 1080958479173025822) (lf 4362477609) (lf 4362477609)) (node (lf 6510288969) (lf 1062965520469164052) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 936852086116024334) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 1080971123556745246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35738356260913) (lf 131948912050216) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622460577) (lf 116012436914236) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347548) (lf 882802294725836848) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 221203) (lf 954873085252239432) (lf 221203) (lf 221203)) (node (lf 119311039013001) (lf 1135039059036438640) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 1062937482117349384) (lf 15503777959) (lf 15503777959)) (node (lf 3293455) (lf 8707709969688055742500) (lf 3293455) (lf 3293455))) (node (node (lf 10847144912192639614982) (lf 112161729380376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191291231262545068174) (lf 9371873840927309676616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 7010402336126691033100) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 140751448391722) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 140753059315816) (lf 2617368583)) (node (lf 1548453) (lf 1134993975837982750) (lf 1548453) (lf 1548453)) (node (lf 104576584825608356753915930) (lf 129756533358700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549861) (lf 114359947919380) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288457229) (lf 138551552344104) (lf 3288457229) (lf 3288457229)) (node (lf 46734412128261) (lf 1008922871206674472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 140750239817790) (lf 1876131) (lf 1876131)) (node (lf 9445872510601273245884) (lf 1062952876890751036) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832377997) (lf 1008919579315667022) (lf 14832377997) (lf 14832377997)) (node (lf 13758980235) (lf 954875276826345526) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 6936723444023752441864) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473689) (lf 8560054953404329705510) (lf 3473689) (lf 3473689))) (node (node (lf 15772000427) (lf 112155286831128) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069898670284) (lf 9298239989218691383372) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773485263) (lf 1153011673955860492) (lf 140203773485263) (lf 140203773485263)) (node (lf 3457359) (lf 8707718983484380266544) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926082057) (lf 109964249595928) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228358187) (lf 9371873817837565493278) (lf 4228358187) (lf 4228358187)) (node (lf 6510321749) (lf 950363986120392742) (lf 6510321749) (lf 6510321749)) (node (lf 17114783987) (lf 140751448211476) (lf 17114783987) (lf 17114783987))) (node (node (lf 46730922074131) (lf 13086752822) (lf 46730922074131) (lf 46730922074131)) (node (lf 1630279) (lf 138550008840246) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1099008065611399276) (lf 7047258149) (lf 7047258149)) (node (lf 140204310388927) (lf 17181573280) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521357615255) (lf 1135039055815114819) (lf 88521357615255) (lf 88521357615255)) (node (lf 114912724082829) (lf 954873077803057216) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 936845488643506184) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 936853187238281254) (lf 3227943) (lf 3227943))) (node (node (lf 8707709976289488486564) (lf 1135019264605519896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704470204565) (lf 950340894362599432) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792527921200) (lf 1153025967607234572) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3473761) (lf 936853188043587634) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 1153052358436831282) (lf 155659)) (node (lf 11879669927) (lf 1080980466318344216) (lf 11879669927) (lf 11879669927)) (node (lf 729159) (lf 1004393985495842824) (lf 729159) (lf 729159)) (node (lf 141303419363561) (lf 1071971069919608844) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 109960357789828) (lf 116561319460888) (lf 109960357789828) (lf 109960357789828)) (node (lf 8254890035) (lf 9298239963929923944478) (lf 8254890035) (lf 8254890035)) (node (lf 8389369933) (lf 1098994318696153126) (lf 8389369933) (lf 8389369933)) (node (lf 17249001705) (lf 765702107344224292) (lf 17249001705) (lf 17249001705))) (node (node (lf 1243039678253408260) (lf 123156241842230) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 13893181639) (lf 116559775957056) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 6936606350433440595976) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 140753327358060) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191075032088930599054) (lf 1144052856904466556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912724033677) (lf 927853678659469376) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 8707664918298619166728) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244331) (lf 1062963872409681958) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3244399) (lf 8781695117560772362300) (lf 1597587)) (node (lf 12819161231) (lf 1008893184392364062) (lf 12819161231) (lf 12819161231)) (node (lf 1728663) (lf 950352989393338382) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 1153011674090078222) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 4362592287) (lf 113254932594728) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 950367285326413872) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 801734202898137130) (lf 1040507) (lf 1040507))) (node (node (lf 86871553228934) (lf 123158389325888) (lf 86871553228934) (lf 86871553228934)) (node (lf 110514274869385) (lf 1144026467081896012) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1153002877594271752) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 7010555471708161441828) (lf 3293443) (lf 3293443))) (node (node (lf 1315073083908046852) (lf 109955994943512) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12322848423038629232654) (lf 1135030259721961536) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091565) (lf 1062963870396416008) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 8560136020396645777450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 1153049060707205182) (lf 13221568645)) (node (lf 16174686381) (lf 918821190502891550) (lf 16174686381) (lf 16174686381)) (node (lf 1777877) (lf 116010289201200) (lf 1777877) (lf 1777877)) (node (lf 68727329300565) (lf 1153025967741452302) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5301854223) (lf 13087637544) (lf 5301854223) (lf 5301854223)) (node (lf 175926223028272) (lf 954873077803057192) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191840) (lf 1098994320172548156) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224768245) (lf 1098975076840013872) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10671579283) (lf 1135017068199903304) (lf 10671579283) (lf 10671579283)) (node (lf 8560226109437932765320) (lf 113254932676662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 6493992579054663139336) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490065) (lf 936856485638996004) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 138550008840216) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573325) (lf 9298239987019668127816) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573222) (lf 747685508469276684) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3424585) (lf 8560090987698906873904) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 86865915133976) (lf 1153052362060709992) (lf 13355786375)) (node (lf 2007189) (lf 8265042151815214858270) (lf 2007189) (lf 2007189)) (node (lf 1810587) (lf 1004399484933111844) (lf 1810587) (lf 1810587)) (node (lf 2007253) (lf 936842190913880084) (lf 2007253) (lf 2007253))) (node (node (lf 149536802717708) (lf 113262785298510) (lf 149536802717708) (lf 149536802717708)) (node (lf 125907840344261) (lf 1144037459110920232) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 127557510496360) (lf 1990891) (lf 1990891)) (node (lf 14093884494345342271550) (lf 1044939577892864062) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 990879889287708812) (lf 1008922877850550356) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 59928551710789) (lf 1144027563506122806) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 8781397851398063046664) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 8560081975002093977638) (lf 3473695) (lf 3473695))) (node (node (lf 95119232770189) (lf 138546787123224) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 8855446078252865290324) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 6936768482219049484300) (lf 17114718415) (lf 17114718415)) (node (lf 3359063) (lf 1044949474571255856) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1153025970828460092) (lf 1138821)) (node (lf 12819243175) (lf 1135030259721961496) (lf 12819243175) (lf 12819243175)) (node (lf 679959) (lf 950367282642059272) (lf 679959) (lf 679959)) (node (lf 141303419363505) (lf 1153055654421626892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1006739467) (lf 138549404860440) (lf 1006739467) (lf 1006739467)) (node (lf 4228210715) (lf 11543248936) (lf 4228210715) (lf 4228210715)) (node (lf 1843421) (lf 950362886877184042) (lf 1843421) (lf 1843421)) (node (lf 2105589) (lf 1044925284241702948) (lf 2105589) (lf 2105589))) (node (node (lf 14295408773) (lf 138549404860470) (lf 14295408773) (lf 14295408773)) (node (lf 13893165191) (lf 139649520484416) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1152998479547695112) (lf 15638241477) (lf 15638241477)) (node (lf 17249067249) (lf 6567788577942053109796) (lf 17249067249) (lf 17249067249))) (node (node (lf 8191210140077751713934) (lf 86865713807384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306960629957) (lf 1135019264605519936) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 936852085713371144) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211569) (lf 1153049059096592422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 9003074060844199149628) (lf 1409359877)) (node (lf 855780697633505422) (lf 94568603631646) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1630359) (lf 140751649488910) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 6936768483318561112078) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11610988683) (lf 918841536971112478) (lf 11610988683) (lf 11610988683)) (node (lf 69823350956063) (lf 138546787041320) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1044951123838697520) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 1044928582776586282) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261056275853262868) (lf 138551552344128) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 119311039013061) (lf 1008922876307046484) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 792721504474628104) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 11611185285) (lf 123151745089560) (lf 11611185285) (lf 11611185285)) (node (lf 131405666967755) (lf 1144052852273938496) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127393965) (lf 8781695088973470040072) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473729) (lf 8707718980185845383210) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 1153055657777070142) (lf 11074183301)) (node (lf 133052920774802) (lf 1144001175226859550) (lf 133052920774802) (lf 133052920774802)) (node (lf 761931) (lf 116011094507580) (lf 761931) (lf 761931)) (node (lf 1675407238955302996) (lf 1062963870799069198) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 13892706443) (lf 109964249595944) (lf 13892706443) (lf 13892706443)) (node (lf 614467) (lf 927853678659469352) (lf 614467) (lf 614467)) (node (lf 876645) (lf 140752455172156) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 114361155977266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684894363) (lf 927853686511222860) (lf 12684894363) (lf 12684894363)) (node (lf 1663051) (lf 138546787123254) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 936838891573641224) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227925) (lf 1071971071530221604) (lf 3227925) (lf 3227925))) (node (node (lf 26940786647049) (lf 112155286749208) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353743) (lf 9371873843126332932172) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 846764700271607820) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375437) (lf 8560136023695180660784) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 11544059928) (lf 1153055660998295662) (lf 11208417415)) (node (lf 34638307680295) (lf 7600977379558972555294) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 1044951123033391140) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 7231970434992514236436) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 131952939393136) (lf 3422724115) (lf 3422724115)) (node (lf 125907571875973) (lf 11543248950) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 17181597904) (lf 1990819) (lf 1990819)) (node (lf 141304358985919) (lf 114362363936836) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 990895282853150860) (lf 1144030864524427348) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 59928551661581) (lf 1135030259721961526) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 936842190108573704) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 7231970444888118886438) (lf 3195173) (lf 3195173))) (node (node (lf 130303739125901) (lf 1008916274136809496) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 936846588423585804) (lf 62129856946225) (lf 62129856946225)) (node (lf 3391835) (lf 140751448440880) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 8781532987974186729532) (lf 1138823)) (node (lf 16040583345) (lf 1144052852273938456) (lf 16040583345) (lf 16040583345)) (node (lf 974871) (lf 1044957718224109576) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 792721504877281294) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722763) (lf 107212987236382) (lf 9597722763) (lf 9597722763)) (node (lf 8389140541) (lf 116559775957032) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 116012436766762) (lf 16980353229) (lf 16980353229)) (node (lf 2105577) (lf 792724804620124198) (lf 2105577) (lf 2105577))) (node (node (lf 1677910035) (lf 109964249595968) (lf 1677910035) (lf 1677910035)) (node (lf 57729259970569) (lf 1008916279237279816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 6493893499862860808200) (lf 15906676901) (lf 15906676901)) (node (lf 17249050849) (lf 8560036937906308562980) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 954849988058529816) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 1080977167783411776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590604) (lf 1153024867827154952) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277107) (lf 8560081977201117233194) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 936856487383826494) (lf 2483134469)) (node (lf 1071961176731336846) (lf 927836091842150430) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510288981) (lf 950362885400789012) (lf 6510288981) (lf 6510288981)) (node (lf 16846332147) (lf 936846588557803534) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472325) (lf 954870333990141982) (lf 13758472325) (lf 13758472325)) (node (lf 69823216672799) (lf 113254932676648) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818520) (lf 140752455073840) (lf 193520556818520) (lf 193520556818520)) (node (lf 1144052860663513322) (lf 801737501433020464) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 1080987067414872160) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 882793497022201864) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 7231970443788607258660) (lf 3293453) (lf 3293453))) (node (node (lf 10846928731713944436742) (lf 11543167000) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 131405666967695) (lf 7822347338732888768584) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368015970476) (lf 1153055654153191432) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178821) (lf 1044949474168602666) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1153052359644790852) (lf 1105927)) (node (lf 2007219) (lf 954849988058808350) (lf 2007219) (lf 2007219)) (node (lf 1007691) (lf 14161674400) (lf 1007691) (lf 1007691)) (node (lf 139104664576213) (lf 1153051256509267982) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892837519) (lf 123158389325864) (lf 13892837519) (lf 13892837519)) (node (lf 1613893) (lf 954876376337989672) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1062965523287736382) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 882808891795603516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684894357) (lf 1135019269370642508) (lf 12684894357) (lf 12684894357)) (node (lf 99740291179273090748661770) (lf 1135017065582231606) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 6272640657369000624136) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375385) (lf 1153051257985663012) (lf 3375385) (lf 3375385))) (node (node (lf 1400875) (lf 138546787041304) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 9371900864724097204300) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 1098966279404814348) (lf 140203907735759) (lf 140203907735759)) (node (lf 3490125) (lf 1153024870511509552) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2751668233) (lf 10939269144) (lf 2751668233) (lf 2751668233)) (node (lf 11437512784544503578646) (lf 9298077834343338311710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 950352991003951142) (lf 2056347) (lf 2056347)) (node (lf 2023667) (lf 1153024868632461332) (lf 2023667) (lf 2023667))) (node (node (lf 12013756563) (lf 4295409699) (lf 12013756563) (lf 12013756563)) (node (lf 8412634141899923931268) (lf 116559775957046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1062977070374420584) (lf 7315726437) (lf 7315726437)) (node (lf 140204578889967) (lf 129756332032108) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10551960982613777399822) (lf 1135030264486920288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12249124504285601153036) (lf 1144052852273938486) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 6567833598545164107784) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 8781496947082539794470) (lf 3326245) (lf 3326245))) (node (node (lf 130304007577741) (lf 954875276826345496) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 9372081019704308629600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 8707709956493916209164) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375457) (lf 1153055656837546032) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1071971073140834364) (lf 1204363)) (node (lf 16040419495) (lf 900806791724859422) (lf 16040419495) (lf 16040419495)) (node (lf 2023641) (lf 950352989259120652) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 114359947870222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476787339) (lf 107212987351070) (lf 11476787339) (lf 11476787339)) (node (lf 2072765) (lf 139649520484392) (lf 2072765) (lf 2072765)) (node (lf 778319) (lf 1098994318964588586) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 114360350670886) (lf 2056315) (lf 2056315))) (node (node (lf 2080563219) (lf 113262784528448) (lf 2080563219) (lf 2080563219)) (node (lf 12101532535098123534344) (lf 927853684967718988) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9003074085041038983332) (lf 936826796945555464) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 936842191987621924) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1144001175226662936) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 1080980466318344256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1153025967338799112) (lf 130307900154029) (lf 130307900154029)) (node (lf 3522871) (lf 8707664936990316838954) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 1071971073275052094) (lf 4630814725)) (node (lf 62126769446953) (lf 1135001674701570078) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288921) (lf 140751649538068) (lf 6510288921) (lf 6510288921)) (node (lf 16846315699) (lf 8560136005003482988558) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702576) (lf 138546787123240) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345441441) (lf 122609506680892) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675347516) (lf 114361021759536) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 221195) (lf 1008916280780783688) (lf 221195) (lf 221195)) (node (lf 128107132035209) (lf 1144046258291196016) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1098966279136378888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 1153024869706203172) (lf 3375377) (lf 3375377))) (node (node (lf 15503515783) (lf 113261241024536) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092566125297806) (lf 8265096218100487585864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 936826797213990924) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293509) (lf 1153049059365027882) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 1071986467645800556) (lf 4765048839)) (node (lf 1548437) (lf 1144001175226941470) (lf 1548437) (lf 1548437)) (node (lf 1827037) (lf 17181179987) (lf 1827037) (lf 1827037)) (node (lf 16980549845) (lf 6493992585651732906004) (lf 16980549845) (lf 16980549845))) (node (node (lf 3288457225) (lf 11544059958) (lf 3288457225) (lf 3288457225)) (node (lf 97926681079912863791333380) (lf 1080980466318344232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 140752455188542) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 1071960076145508412) (lf 2089087) (lf 2089087))) (node (node (lf 12684796045) (lf 1080977173353726030) (lf 12684796045) (lf 12684796045)) (node (lf 15772278987) (lf 1008918473160097846) (lf 15772278987) (lf 15772278987)) (node (lf 15638241481) (lf 7010510420318724866056) (lf 15638241481) (lf 15638241481)) (node (lf 3522841) (lf 1153014974235623462) (lf 3522841) (lf 3522841))) (node (node (lf 1053936882281627786) (lf 113254932676632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069898670280) (lf 9372026965513663807564) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718443) (lf 6936723446222775697420) (lf 17114718443) (lf 17114718443)) (node (lf 3539279) (lf 8781505959779352690736) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605869319544422404) (lf 112161125400600) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228358171) (lf 8855392005370522796062) (lf 4228358171) (lf 4228358171)) (node (lf 6510321741) (lf 950367284655325222) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 1153049057888632852) (lf 17114783975) (lf 17114783975))) (node (node (lf 46730922074117) (lf 109962102112310) (lf 46730922074117) (lf 46730922074117)) (node (lf 5302198343) (lf 139649520484406) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 140753326932051) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106334) (lf 1062977066146562152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357582479) (lf 1135039060579942512) (lf 88521357582479) (lf 88521357582479)) (node (lf 130305886871749) (lf 1008916274136809536) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8560081958509419560968) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 8560145025396877279270) (lf 3309863) (lf 3309863))) (node (node (lf 8707655931444491223180) (lf 1144026463994478616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 87970057707528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 936856484028383244) (lf 132507192107241) (lf 132507192107241)) (node (lf 3490145) (lf 8707718984583891894322) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c01d81ad0eda21143bc80710f06438c293820d1b51438e1d08d4f032a082c87a47839a161e0c3bc8d8f0742353c0ca8d6f01220764268827d217e438c6cd50fb8aca0e846a78507015a02446b78577221543a60f181de907717b488a41ed80e2095469282511b1e095c0f68daa8c630c2c01441ed8c62139c26c83a11a9e0654283803b035a1dcc414883b0ee2210439a86490c961ae435d83f11b5a369c6d0861b0b6216cc1b2839303ca342c8698d6e80e3068c1d08d4f1822304c6be81ed038607446b08da50a66070400c807100de093c31e869b0865430616583f105c141e600c824e83db07b40d18c11182643a487f801900e201bc035824f1a3e094431e8d8f086641e43b688450f0643046b7869b21f543a66be81ed0742353c0ca85390a6636a46d290fb04a217c427e8d6f0352363c874876d1b36211411387831a3e430604990c0a1ff07b40d181c0a1f736946be81ed043e086c6d48d9b0be209446c790e9a0f20af43b790ff048943061d08d4f032a07642b6827d21d236a20f6c1ed108a1db483cc3a11a9e1e3c12b8daa92f7144c1d08d4f005600fc01d80371b42349468582d107fa25ea3c7c1950a0e06a20f6cd6103461de412a825104ae34946c78dab03da35bc13e8d9b1b5a1e3c3d2cda90a4e15b4886478f845a1a5c68f8da50a4a42fa0f6c3a11a9e06546c7803b034e1dc4420881d0a0e07b42be857721f641e20f6c3a11a9e06546be8d8f0076069c3b888410f4a1cd43b788470f1e445c68580dd1a3e027c0ef90c1040a08946cd8da9057a149c12281bb0be200146d2850b03d9445e1d08d4f032a35f401d81a70ee221043d2881d0a0e026c0ef81ef1b4e1aec83c82231b360af414c50799b4e36a483c91158ace164a860d0c11af907b61d08d4f007608840ef81ef1b3607b46858d8f057a0a6405682450d720d94889c5eb0b61444685785628bff17fc2b1510f832a13f40d650ab80e2070241fc05121551cb6396883e90272104409510d83321de43c181bb000a0762885cda70d76165a884c7870e4642fa882c56d1b5143ee35d8da68e3f1c7c00550e790821e9286bc197037206ec137805d1b36088468f41638a4617c42a541538136058c0a990c703be15fc23c50d187de0fc46d0897d85a225ee1c982fa907b0b2c28283f105c51d7e1c7837f08f10e861d0825d1b1e012c1298d83050643ec6b7472f82661ca6397875e874336b48738dab074218cc39443a187421ca61298d82874325ec1d090e71b5609746c78da70d7613fc8688d7d03360a0c13d8d6f1b361ca4288851d1b4a36842f982cb2212088c6d4472984ba363c1318d2501de0a0c6b790e71b5625ec6d386bb09fe06740d981e71a1600d432683ef07e2368416882fb092e1b6c239839c8c9b19340828729107925ee12e8d8f033a145c0d981e904a6435c6b747958f2a21043c343a184ba363c8738dab21a235f46d384ff0d760e8434b8da50be625f44bd82531b0618cc8848da905064412884c5670a46164c2698819108a20121d0c3a10d2e36921d0c25d1b1e43442a0862904a6360c1d0910784f6366a1d0c25d1b1e088c1d0510584f635bc1118d9a8dab1b5423286dca20701b4219510185a20bea3dec7bd21fb20a441d50e98452366a392c7bd0e4a20ec32550e7a1ce43a487e81e71a1643446be825b1b0609ec6cd90c18442430287fc8470f1d43f6874851b033a06cc12d804b1b0643ee8688d7d04f6366c11090c2a1d309a48748d8e90431cb441050f9908a1de287bc8190b2943d60dd805d1a3d43ce1b280ac8efb18046d647238e461df2406c4d30e5a2032878c5b121df15cc2ba8478a1db09143bc88450f1943ae3bd88470f091e5e3928796a1d335bc12d90d6a1cf09a46c74733a1be1cca872c2d100a6147417b50e3842a347a870c2d100a6147417c4753832e06e2394c7290ea5437e422878287430a0c6b7439b8742118c1cd50dda14e05b239bc7f50e6d436e22290d9892a100a86bc2831b05435639a87bb90821eea869c09101594346129825d1b06363c141827b1ade08246cd50cf833a014c28e81b2a19b2074865c8410ee14326281803b0359431e2c080a303bd4316291854aa187342c860c0dd1a3d16ee2448443098916de2db84d70b7542fe0cc805d037542f616c8da0a1771cfc836c8570ec141a68369068a0df016c29281baa0db41b42f6906ea173068c853802901e6059a85bc4a5097e12f437f847307751f2641987c8a16b12941f38443086535460e581c31aa142ce252844b0e36131a858c141030d42be19a8325086542b62bc85e8869b42240c78149829200a21a3c34d083a0d1a855c2d107fa146417d45798af615e423c50a986be11e42bc83c2a14f050c0a28028a14b1fe42a9c84d0fc115462a984cd0aa1428e0a480a4a14321343fc509f86a20dca84ec3610785426e25484330dd611e237cc4a908661be423c4411882e10443715099894a0f4424584c2a12f0d641cb50958266424e3b088570ead4246371908f8ed2200442f508d8ad6164a845c5230ada1722844c123028e063a843c59d0b5613ca842c2ab20f9420e24e843708fa12ca840c141031141fe23f84b4a0fb04840ba507b88fe0dca83ccda91b4e17bc6be5077893a10fc25b507588fe41ce24e84af887e12ba04cc099013a11e2838c1950355) (ReplayFast.packedGroup 6 0x1c2454e870f1536090c3888a99093a120425a87ff10021ec414b82c881172a5c50c867901162a4625482b90bb21c12045c679152e286454a84a90b7209247648cb515221a748a38433228a022a8a3c1811fc20a94546514586523fba548c44d0117268454880791b020226044800d0115450e25482b90e01450624686d6952b12a454a82b90e092a5e4d08119152e1ab454e8297054e360e87a911b0ec1156e2ad8d82952f268408c8a970e222a64890d0770fee435e42b876121e92a5e4d08a97153a046433c84a90e021bfc1518a951c7743d43b0885710971ea44254a978232128c33c84a90b721c2438086ff054643d43b088570f521fdc54a8a970dae0a5415f45ff8a5a142c2ff4a9788f612342578a98952b090c2ec8a9a918f16f42fd48c5881612ca425c297058916e62dc89a08ee3177c2f184f28b7344843308a9d0ee22a7c4258a990e22112c5478a970cf212a413088c5118e0fbc86b848f0322195433284c3143244dc6c183d507ae0f3c38286ff15262a441798a950d6a0b6406385b9052e189c10a8e3aa26701e418d50d78cc22a743b88a9f10962a643888a8f04c22a6c1248243052e3f5a425c84b08fa1204899484b887e127425987f9109a212c86b8a8f0c8644ea89fc6550cca13ca89ec5d90dfd44e638786790952194432e86ad22712a5e3b88a9f09522a5c54c844b0e22441254bca8f0c8619843338a9d152e120484187f9109a212c89dc6a5052e1b0289cc6ff226f173c2e984f28ee31dc486b50b7894242da89ac8570fed428625090a08ee3190c3338a970ee22a3a85bc4b30fee215c850c76110aa42823b8c48509420aa414b8785216e212c20b8409109a1d8c3fc8771096643d454c819114311dc62428785109621343fc877121062a6288bc4a1222d44ce54b865f15391e7e3da879ea263420c897c2c3225b1ffc895c8010f6144a63fb912790ae2152892c4a10cea0ab43715123894219d415b86e2a243199c54b511f8dc6447642a911b90ae1ea4161511984863aea88bc4810f0a42dc4258409109a1fe4259510d8cea0ab485b4771a21a1294247844b098a131c6088711153a2a7c3b89115855a2a323b8c711153e1e1442888010fca212c426885909420f9485b877108122a541f983cb078e2a4416c8a92a21b121423e8a9d1532442e2528c10a20f1294882c48f098d43fe183834aa1f7213442550f589460a9c09d81748fc31f84874c84d0f89435e3308a9ca18f0f9421b83f72187429484150b789421a843c286e31096213442c50ab8fc221343ac50a182ea105c3714c11889630426d5c52d0dfd36a6850884a9b0719e4254855509e61ad42e786fe9ac31a943604d4f818e03a2692c6510cba13ca609c8010ed130462468717098d25ee03a80e88f4b1d843c9c8570f511e1635086c08b7712942dd41ab807e06aa3bcc445092a10023b8c71b0e2e1c4454d8a9d153e170435086e48a7b14f429d84328373067c29e90aa835b0774279415f82be054e6cd80711b060a346b781b9043a06b40a990c31af907ae28585b482a7057c6cd80711b060a346b781a104f6363c0f58c111826054a0dcc15f1b3601c46c1828d1ade06b46be83a11a9e06546b0826f03861dc468f82251b52149c3bc81b88ee306b46be83a11a9e35840e180711b06057c6cd826f032a01743bc81b6835b057c6cd80711b060e846a78195035a36ac319828d04f635bc6c7820b040e083468f8d611b5201741378527037a1dec4238793049a03bc12f8d24835b09846c780711b06441c0afc1ad02be35ba0d6c7850742353c104821b1afa070c6b0415f8f0a0e846a7819502be21043c390b71afa070c6b08229044e25ea0afc7a50ee201c46c183a11a9e06540d6803b006e3494685828302be363a3d2c0711b060e846a785071b560a0c1308d8e8f0b0e846a781950f4a358410d8229044e35bc6d48d1f10761e1c42087710f091e968638d6f0742353c3c284cf0eda347c422822d0f49431e0388d83044636a429390d70ef3431c3bc50e7809200a2871c577013607bc0ef50b7842e44141d08d4f032a085485b50d1a1ce1dc283cc1a30c7a41e40e050c7908a1db43c250b78b2e347a4bdcda91a3e20ee2b685968f0b0e846a781951075133e02e8195099e06ec26684d103520e542cb44cf832a1de43bd8845108e1db43c281a9099e165a41dc1a90f1e069c2818dab12f6369a3dfc06908651e0e20e841f216d165e04981d8872b437c3b643918fea1efa1c0d0f90ed90bee0ca81ac83db0e041ca847881ef14942a7407184ae36ac12a8d2504a2363c03881a303da1e0c12783a11a9e0654283803b035a1dcc4148751034603b407b8105004e004400f8c1118260fbc1f88da105f6165c6b742fb83c643a486384d70afe0bec1c884788b2f0fc46d083a11a9e0654283803b035a1dc4420881d0b2e143c28a8da51b4e1aec41d827d1b52085c6cd459787e236841f7802700220e846a7850705f643441b28da70d7615ac2cb478383da0e846a7819504ae36ac28382551a4a00ec0d6877310521d443b888410e6a20741288d8f034630446098d0b21c635843c181c71b4a093c008802701da03d408283ef07e2368487a850f05f242bc29784f2a1eb135c87d836505f5438e038820f040e366c13e8d6e8f07095469282510742353c0ca82571b56)) (q (ReplayFast.packedGroup 6 0x1bfa381c4a90e05093e0d1824e831b12ac0c64aef895642020c3c4ab030d06262558188831712ac0c5470189521c02382c4a90e0928c622491cc93731ab48c348558cfa456a3ecc1a121c51d862249098896712ac84441358966123c25289b90116112c09a871b214242cc8b884c3160606445808089079e28c403b8441183a2c1408c82ff06a2031c1d387d910ae1d5c09941359616112c24784a51372022c124807704821d842638135098636040c883cb14622c140638e3500c2020400780d88ec3022c5858241137201dc12486970ec22c0404491a28ec3022c58589b900ee1c445878717161a1a84250844b13722bbc08e867516122c1c21d81330eae215c42a87610dc228c40c891ca831f12ac0c74b09888e100e24a83e70222100a3b0c675056e1d82259cb0923ae12cc4dc475b8b1e4182259c49d087e2c3424084b315de04743fd88430eb604cc8f3c077011547960b98459074d100e3338402a3c704748eec43f095f12740998a8d095d476621f91dd2105475e8ec91d6a3c30d641ce51d9888e2c1c4dc808b23b22c0403e843f15de420c8efc11d23bb1cbc40151db8ac21a728ecc44d23af26e4045843f22fe2bbc583811d21061fec421875b22bd1b7638a849b0cc20a7c8c486d70dba46f28eac041010136ae33f8daa8b331b742cc86d8a2ff12541f3811122fd16662cc91508dbb168433586dca3a7129c1838432a3a31e8c3b151cf865a10ca8e6c4a509160f4426251cb894a16f42e08b05060e0f2c1dd84630989132e252844d0e360f5c26547d790a220043eb47b58f6a2142850c4a5214143a617f909f063643a43e851c98a22158a8e3c49d09654716251811902e9470e50c8132a3831e4c16351bf8f520b128dec6b10d5e13ca8ddc467237311dc36d47c790861f1a8dbca8d025546d63ad88430f5a0b0a38cc48d0e3146ce38586ad227946c642b84a110aa1b8a89ec4a9227946be42b8855153946b638a86ad095219e489e4a9d8d4e2a7285bd0b72357102c2049090a34f12ac8d351a9814e0dda8d3c2b9031146968ca87c287eb0f941fa43ff87fe455417585b4a347151c6bf51a180f636028bdc4a322f5467e2368432a33b0bfc18f48c5888e2312393c00b0fea1c9a8b0c4a322c1466e28584f2a3330464097515f80ee04ca83ec4a3056e41f23f2c30722bd1f2618f875d8f921d723dac8010fc91d263da8748826b022c04481351b01465e50c87429acf36bc6a981c71acd465642b87d8a327198436b51918a5a17a209ac07700f626ea095c135081604aa38cc71922e1463e097918d94321eb2462c3e7118945561f39154a317200c3d982c8906320cc41851898cf6155434e518789521c2433c8700918b197c46251858f520b1a6c1c2a70232360a8c1d0fb0f55447e15a909189424242549c4a1223d044e0898a92a30302dc0b65167893a120435091668ec31d8442a817508b61b8a848d09102e945fe3368402a2fb0a5c161517b82ea1e963d282c6a2f31e4c16250db87ce436a3d1c84d0f451e6642b8798a2ef177c8a847e790ae1f9c20c51518cfa19fc279511b8556446c8a85175a25a0b1a86cc3e721b145ce22d9122a2e312941eb84490985446e3b0829722351ece3da87b2a2df126c14f8168a2db21743eec8330fb945ae03c8132a2d319b424986d68ed3128c15b8768a2cf1b8c89484b2a2cb01e40af515380f234e288ac3f1025944163509122a143122c1ea84c2982310540964a9f80f204b254ec4a10cea0acc37147698d421da483e44b1887a12c2462c49308051ffe3d487b110ae20043b087ff118a05d23b5c7b50ed52a6e23b86d6953309dc3cdc8430f352a3e0978a8d8ff62866421875a8b7319ec33b84f281172a3c2dc8a1901162a324d0c48f22ad022e0458a9f0d4e45443b4d08f224516e63b48a8f03222a644d085b915192a4e08580288b73022c54f82ad222a0b0c163829504862a6c5498a9d0e2a16e2549c08b153e1a8424091252252454a2dcc08b153e16e424d86dd0dae169434f8a93224a44a483a4769951e022c54f910514320abc8b2876915321294608871b153a2a6c3508243058e1ea442b813b21411da64d087691519458e3d487b110ae20043b087ff02ea114c259476981162a7c15784a122ce448c8b1885f026e20043b4907ca2cf022c54f84a108b6114483e913522a54596547808b153e441450c82af22330aec7765105951e022c54f9165220a459c54c871b153645a454682ad049244628b4c08b153e12ac6088a9d0d421c6c54d82a304860b1c3d4885710aa44945465165828212ac0458a9f0842112c84089a122ca2a6288ec2ad223a44923c9c79310a9459e547808b153e05044d08a8d055a1a9c8b1511581162a7c3d487b110ae200442a87ff224a11448a95105895644548828a98a22b0504547808b153e268488a916585461a9c5469163887e022c54f811d224a215442b87a90eae1fdc161812f22a60a5407d847b02d1445688a8eec8117022c5475161823205d489a84aea2bf175c1dd5135a26a1d828aec6b50d6613ca8adc3eb0d661902895c76922560b128acc3e70922100a8abc3e70805455617283fea2a71274259843f1341454609090f4a29f12048a6c49d0fee12d28a5c3e707fd452624d9147853e1b5a8a2c8010ffd2a5e849812e952b046487a408b8116) (q (ReplayFast.packedGroup 6 0x432c39a52c38b4e0812960c0f1024d4afe2d381fca57b046454b91c4a5770144880521f80f2487a95cc33b065210ca95bc5310a5e10ca116c22d07794ad621b843b087227ba116c22d07754a562869294a5670f141cc52b1833206aa868c1a90533434414c52af8cea4a8695091c6951f2a3c83a52ad823a04ba955c2d907e913261e784c8a55311242634a998cea2a6442d52a780f20b646cc4d119b7234440708e16a54b19ac36a52a39042165284bd0df03b116962d29096a54346c43fb529f892e16941cb529da3f228d2849d09324614a6e87d8762a533003c041400b8f82002a94bc09f00514a5628586d4a52716f41ac929181ae0f0a947c58f06ed4a363f887b6a51748241d55289a2e61fda943c06523a94a160239100a5070b5423c52818bb21c1293fd145210549f603d80e8a4f7200c3a480e8a4f3175c1dd5277a26a420a93ac52d22b949ce218818ea0fb457437f479d8f3a1e6c609885b20f949c623e90b782760ad435390b6a1c7048484187f720da04ec871526f801e126405890dca4db031c0b9526b80ee4762934c07723c5499e17d92658f821dda2f0cfe507e239b22eec5e10bba13ca931c51505ed42a609090a8a3db031c8f647e387e61f8c1bc5261801a036292fc6a50fd1497633a841910b548ce9198172a4b714641795259a28a471a92bd22302d94956216834aa4a70c1c1dd5251a28a12d2927c3510fd1316e02682f49887031c0bb4c419882310c0e38c5aa49b0be428a839ca497063c924c0cb01a200a28dcd16f053e46e2414c2ff1051491e90986daa12f0f2484b50f78fe243da922d135238d490e38486ad248319e437f523f8cea458a463c0bf01be231c1e1523d8bce0f0a91dc359078548e628e9100a46f3bd474f81c71d1948d63ee87fca46710541d35231856204ec586522f87560ea420a845902e548b618383dca457178c2ef8d24a45315c42da5227885a0f0a912c7dd10ba1b9a911c04d05ed1ed61f987b50d7948861d2916d0dc1487e08c80c7025a47f650c91fc81a7034c581521d891e05aa90dc48f2165486683c83f698230c8418f83f11821485e1bb84570d79485620a8132a42711cc1cf5211808e020a8a1c6ad228542a609d90a8a41f01840414829818e20a2906c85b023a1062905c7010dfe0a8c2de8179075248263ee8766a40f11641b9520588ae1b82901c75722e741b4893907da2e641f28ebc48d23ad4806221917e9067110c41951ff8086020a3f0c3210fc20fca8f7c0b123dd47f63b287db1051162e2c586bca3d30adc8f49122a3f741b48fcc2b523ef04ec8e251f5808202f400b8082877315e41dc8362a3e711148bf51f1853e1b6a8c4d189237a1b5a8f7c35d073147b617f83a6a3d7011c17a51e990be304c0bc51e588961c6c26151d788961c5c26150a5a14a0fca8e6c7f720da05ca8e5d129238d1f8e3ea87e2a3470fd42a987f9238d461e0918028a2c71a84371515b8b1e17e28aac2b91371447e2108b02a1c70ac40ba50c98a320bda863c359077542c6225848f098942a635382b1212142761a883a6a13311641d3508989fa41c2842c12301f1420614387e88fdf1c9c3f7507f8a1e0bda83cd0ab025941be2c785f48e971c7c3a54dab826628643fd84b69aa341b43fb84b6983b0d441d24857814e0dca426c37b08f1211e2e083a4908b0c1c1a148438086011c200484180ce10ca419c489098520ae1b883a5232a1f3a414c49f23c90ffe1f383fe9047127483f481b893a458a3ffc49d0ffd0d36255834c8ab71c3c2ad481788fa431a405c4a721511f961e687e4835714240d54597832e165a404c1c91aa1201e0e6906e900306548644177894605da0dbc197036d12de24e84b6849b066c12641bb832e06ea0dec197037907660cc81d885bf0b2c16f42e185960b82171c2cb05c506a60ca81a8874f127c1d343f787ca0fda1f9c3e507e512d624e84b48dc71284371417b894605ea0b9c4a302e505e625181788dcb128437246e189421b82374c4a10dd10eb624f83ac8757127c1d543a5893e0e921d4c49f0751069e0ca81a68fd720043f5472b90021caa3a3c8010e8d1c8642087208e9f21043a747ed908e1fb23dcc8470f711d36423874c8edf211c3b74805908e206a3eac8330fa91d1641987448833210c20c47cd909a1f323e8c84d0fa11fa642b87e88f43215c3d047a78f4e20aa3fac7a7102d1f063d387c086af1fd41ab473d8fea1cf2398c7f50e611d4641487508fe321143f8471f908a1c7a3f9c84510451cee422873a89a7202426947f1900a134a3f7c80b09a51fb640384d288bb1fcc22e47eb8fe211723f4c7ed08b91f363f7845c88331fa420c472b8fd610621abc7cd06ad002e395800a8e431c840054b0f8d4e04ec88f44b1893a12c2586c12102eb128c0ba4491888a12448aa46e789421b9a585c4a321092c1e2548daa8ef30f9c3bc4b058a7641e241ec03d107920ee0cc883a960712ac8584b01894e4272179c2d105e50be616882f88c830fac32040f987da03e20d9c19d036507060cf81c08993129426444c7894a131a262c4a50989130e25284c2880b0f9c202440187ce10021b1c2d506c50bd616882f485ef0b4417b43bd894e0ef2189c2d30625077e0d081de877f129c1df43bb894e0eea1e0c4a707810f0e25383c28e0f12a438346ff8952) (ReplayFast.packedGroup 6 0x3f329ecd03109824072200c48f088610029ebc36f1fc54f5605a829b1fff04340b24faf828a02bc0b54f9f9f3e3ebc7ff828320193e7e9ea8fa904f63e7a9eac28d04fa3fe2964c2d307d210ca00fc01f07da4b229e9c213041e1c1a9e8cc6703813f560a28361014939a67e58fd507e239a29d1c2a727454f3e2879100a79b01840208084a00b3ef4802828320454f2e1f284830f991e5e3cb84d2a79304ec92f53c7819e2c0244fc89d113e00a28b7c8bf118200a2873c29f22de0424873816aa78b04440b453c388920f2c26253c1891e110c0889156a557120c95553bf824a03c401453a3854a0aa452752e583a24b92965c487259547a609091e8a64315dc9d14c67833e319a1abc4fd26410b3e167835687fb14641fe53bd8d424492989c48b26254eee03192c0819b0d8406651ef893247ba3f2c4a90fc906ae0ca81aaa34710dc23e91a28d8b110c36252f98b824be437253b9a25605da979c3c1077e0c3c979513789621ff4381c8310bf919fe33f867d22ba44dc38143b988f202841dc482b86a220aa9dbc2d1276b1254200c11108014ece33c8432874b1a9c1d253b1852e4b2a9d7c6610da94eb621f843b12cd46e624d816a9f1b029c0b24f53888e4bfa78cc49901760e7a6b3c4430912452a6a1cd431ace07340e98f189e2f1adc23c4daf8936044433691b89aff41647f385ef20b5358e36b847702d1350e6d78f8d038a3d4a404cd431afe202478b81cf1ac54eae15a86e32753105c0ba53a780ee477294fc4772291310e15a8c429ecf0f2416882d5253d3cb635684a905aa0fa424d814108f11f563ea87fc9aff350c6bf8f2d038a3d9a9d2c447092a100293bd27702e94e8e0f285b4a743246c16c8922a73f25644a682d912e14e763879240a7374ccc2d885730dfd21161e688448d8b122420043fd87fa0be235fc6bf08a21b12894d12915394dde6a88178a63b114422d916099071a9c3714c718ed62184372497d809a14544be45d18baa17442794c61894e129498e4c178c360922603c58309e5201e0cb8806980b301c6308c71039a3012603cc83180e071c60b4c83838a074c6414c0da6ee30329ccd2e30a954e5e23f90b6a637012c98d53958a224e4e02581b2a69709749a5472d8e5a1dda9c8c511271f01140d9538d82d6097c0b3538b8c4609229b8c1dd03b6319c9b881c0a6ef4ddc60b81cf18e14dde0e893768a7308bc29c85e8a71314e40e0538786a21a841d25385867e02129b9c339011132c66588b7705622a2a658c2b505662932629d34726e612a425582bb18a5319e27181bf005130366338c0d03a632c29c1c06501014dfe032806104654dce25484ab26e64dfc15993818562297a9bfd373095212ac52182b516a10e5641d839505f51e563ca824ca6fb14cc9bdc06503814de62b581d8a6ef075460250978ada425a63cd37718f230340e28c66a6ef4ddc0e181c918094dde60381cf18c14dd62b38594a15319d4854508187024d72142c28521014dce15484a909560a941538a4ea6e30074279536f943a0ad4560536d854e0aa4516536b80b64d629b4c09303b14d9e1c692d0a6cb0aec11b53638ada0762972c4fd0be2148c97281a8a6c317c49afc5230a994d7602e9358a6b701740dd53598a4e06ea9abc5eb26654d562cf84f2a6a7025c06c5351862a0f629a7c05d0a4a06ea9a6c4ab09520aea9a5c26302d94d263fb9082a48b47e423f9244a68f12942558192a68b06ec2a693438fea1e029a0c037034d09d61ca81d884e709d420b8272810f1134043533f806241c299ec503267243342ca533b8a4613f49729339806e41c299bc33321c9133626684d10b294cd604881d8a66715c42d8533180c647fa997c4470926197c8a540cd819a428a996c3390a1e011c17c47e388721f8a995c50b0a261a72994c43d096d4c9e24c80bb02d90e962e093250dc2102420991c7246a0e92992c85d10be1f748a283a5080e471a912c5c1108e19d49124f05808e143c19c82f69e033c1476285f31e014c8e41887fc9e1b124c24b91009ab3145428c86d49a8735640e881cb03aa350a6accf0d03a6071c6ac4f0d9e1a351a7b5cd3b1d4207147474d5b9ed6074c0e38d5a9ed73dac0e28d84a643071c0d4531f838e072c792531d871a0f7298dc51703654c6686582faa62f0a0c7d853158e92200a989c3c709854c460ce81a11e453c360e68f0ca61f122422184c6a61b0ea422791c6a6171c0c382867f22b94c2623f91c6a60f037c711530587b24c0e31783b70c4d4c06027805308014bfe24a914aa5134a248e352fda2a213cc2f186fea5f712048e352f988ae0e9297bd0870db14bd606f8e42a5e70d8401452f187820efc2178475031d4bbe2ba8362a5db11141a552eb81f200a2974c049009a10020a4d2d5031a062c092814882df4544382416582ca119c0b751778e0245dc38152e79fde038470452e58a9a4b8e3fa8776a5c31a9c9504ea59d6e3ae41418ea4a5bf10842178348a5bb49dc58652db89fa41c496cc381037547468e88290a5af499416f5085828e421296ac12315dd4b4e0a08168a5a30edc1ee52cf86a20ea2966c4730e05461e0929186908f0d4417f8846a597163c35286c2a593050c1b18478a5174a2c0bd47e389060b643f147eb8fd6214254bc121152e2c3290fc2ff243d4b1e35a8706a58b)))) (q (q (ReplayFast.packedGroup 6 0x54e62a38db0aa6f2a34096553585aa0b441cf55338d421b0aa98cdbf01c238ca97cc6e708264be2a97d14525f554ae3ab8a1920da1feca95552d86b25052609d145182654ae839845323894a2621f8119056e19d4944931d08a64242a94c6752121549e2239158a7eb10fc9fa5525a4a2217a84cd19520da031c0bc8177082a4262a91c11902f1548621f92faa7f34fe483a551ba25a12da2aec55d2a35547e025940aaa3b036c6cf551b8aae13caa8cc5af04054a0e1f49282aa2f12043615515873e0e6c1ac83dea89f1864a27551386b20efa1f9c47d07e554461f683eb049d52761ac949d0785543e1218afa9b5701e46d5540f819e503aa86c49908ea05341cf550b885a01caa84c0fb2345541e063922eaa0b126405d85ad040a14741cf54eb88e60e741e9847708e653ac0b655038dfe1c042de82a3261a05dc2298459238e48d41d4550188a6471a919c0c724654c363b3906d0fba1fdc986527986b20f2493c5463a8c60e62a7fc29f0cda04448b486d508ee495a6d2cda51e9607147c241b5836a16f411954fd85063abaa7dc5410be953e61588b48a9ef145488054f5856a0ac45a854f39d26070c75154f1806253be2819070a9db140c0d454eb873e0ff602883fca9d31ec48a29328a9cf1ffc16254e5a57a466422993f2a9c71e9c3c054e185fe4ca43fb91951839537e92c87b0a9bb350474981c51d45536e3b79070a9b34c8c2fd54d78cda2682a6ac1c926d5534e08990daa9a33bf437a8ee4a99f356488054cd85423ebaa65c1110cda0a7ca228daea9930bfc18d54c780d607028a5c5150a26452a3aec1310eba46720b9c7df0ed605caa62c5150b65530e35087e8a9830ac48b054bf88ea05aaa5ec119212a05ca3dfc06d0f7d45862409160a7eb12049fa54bb80c200a2a5cc1190242275a926d24d073152de1c38c5aa96b0aac090917a90731fc441c54b380825062a58c2a702762c2c8fb89d6a95f42ec07447838f0605daa56c29b138952ae2c78b3ea95342a45ae54a78f660b12a52c2430589310e09d8c42a947142417d54a181320d8aa4fc243058d44ae8958174899313242eb83cf08c611941dd842d0dfd0b2611e82c8a93b108c23c513b890a44ea360c2970d4a4fa436053b98486031c9dc549ba25a4beaa4cc3c70989525e24c80bb02d552562d480bb0739524e3d3877687670ecc2195491823205ca22bc4870d86115c1b8548f8bb6189aa46c23d058d522e090948985fe4f822ccc6ad0b31521e6f68d8101b638d29f0c0c706a24f82a42c23d15c5502e0f3941882f741b4090813b05624f240bd834f2815520e28a82f2a903121c89d547f86a250c2a3ec12127bd51ee22483cb098546a60fe81fb0b0a46a29f0d3e102f14fae12193eaa30744ec8c182c28b0316041b1471f81861c7a207c0c706a2121c251813b054e1a940bb840d0ec6103c3e6547985ae1002a3bc0fb02d925ee05f897aa3db0d448f649a188862682a3ac449060e0f2c1a2463185a618c290bc7d121f6485aa39c73f01d1432622192e9219151768de945ca8e314542858342a8df090c5e3546d84862ba2a35c7ad058d1e0e85d80e689931c4c2eb83cf09921e0c261440d89460d4406393e302e61034a34c7cd0ec5519e3899170a8cb0d449e54599853e126c2cc545988ca51628d9c0c702e64824967470b8d5a166638585992365518e23a816ca8c31c9c3bf545f87220b82a2ec6d90dae195c843545b828a11e2a2cc47702d9515e23683c2a8ab14f40e0543389aa50ca78bc4ed09d20b5478b5453878618341de545183ca16da4d6c07b135948e60299238a89f180c37f544d80f6368aa25c0791a8151266ac82f2a32f465c074544789ae136435b5257892a101486d941d24ad511624a840521b60594a0e9222a193110c4d090c90d89510e199884305ed51060a88478a87f15dc0ef4379833a06840fd437586ea113c1bc47038e06213aa1ec0a106c541fe198907ea87703740b954398a2a15d42d85437807e142417083910eea41c2a1ac5770b6150ce26f85b0a60f35049838ec8958f01e403b8ac6a863031c1d3542f80c20202a16ca0b05b227caa15c1f90b6d4e4e28d81f3272550a60fa85b6a84f078ca0c54258a32508e0269100a843046493653fd892a09949fe541f83ee16daa0ec5130a2a1012a0dc4d909ce16c29e4c4a327912a5e15b8a96a833026c05e54178c0208c29fed0db27f9505618783c2a827125423c54118bb60f02a07c0d500514a0631385db07b119fe33f9280a81b166c2794a8f823a2a3a9dfc14115de062c04b93bea45b0d249168346a81702fc1e15409853604d2a03c515257550160328084a14b0b6485291c6a8070efc1e1830707c1500628992c7a6664b1c2d853ff85ae1012565c07915954ff6872840487ff11141ff53fba63a1b8a9fcc7f727ef41b48fb53f5a3324fce5469072a7e320c43d753ef82322c3a7ffcc5b1ffe0bd29f6c2971b054fae243829727624fa68c182c4a7cf11241e590fea7cb3b5426090088f4b1e940bc4825847a022a3f6c7ed10494f8e1a880c702e64f8690483a6a5fb4f747f95123a3060b2232cc29b091e1c3435686d9229216742d5865925f92a5e08e812f152e1d5c22d912722453b1e7fb8ec709823fb29efc13b054e45ea9eecec309823fa29ecd3d91db94f6e75c8fd70982) (ReplayFast.packedGroup 6 0x2dcc330946b03222754525546b8592442c5b949d585922dcc14f923316ea2d34154920116d2275457d8aaca54b044486c490d8a2616c22bdc57b06c5242e50c946a85932d3414b890b121a0a9c525819113aa2db4240843f238e200c3d982c9155924364858b4d052e24340c88b6d13aa120421f912f238d24364868a4a95f70464952490d93aa4fb45a6490b969a58045b6848f2ab62dd4154829712160aecb048ed4921758045b6848f121624340a08afb27aa0a6c0b48faf0212461c9248b02ac032c245b48485169a0a5c35c890b121a12b421b91c70fee200c83687b313aa2a54525960d0546493c96a9601249158365a682c52a1e0a6c7718ed52c170ae438e560985362beab03c7470f61581609d9160ac07143c34e5601a7aa2beaaffc44d23a5491e24b85af248d57f624c94bf073d45b624d916caabf13ecaaf503f8a4e15b481f55fba1f2437c85f84d10b2d57e6214841d085e108c95b832d0ac53696afc8f15039a3692afcc1a503a63692afbc1bb2686152aafac2af02324f826dacdb520ce0c5c82b4d6f9f660c5c6b755f38a1616c2a4ec4a709325272af8c2b901ae1c1c2398477078610bc0c754eb817653aaaf7d24904424b528dbd1b7238d55fe153957e9dd73ba42f68eeaabdb14942b59108abd74b1405655e9806e579e2b58091015a579639981d8abc708541e1431986e217b418c55e180ca47faaefc241171957766e580db1a5d3f7e25486ed0132575423c4fdd9fb63f7c2f68fdca1ab435405655dba94211e2aecc2751001575e0cf81a1046557562bc83af06c514be29792b7215e574e22382f8aba3407c80d85ed203904c603b8130a54b01dc21d909523ed499e01f926705bd1f8616c87e08b43168495255cf8e124902ae6c6092b6d572e021942eab931704350915b105a571e8ca9127183a104c37055c58b1e2cc2a97c43f22cd52662459498a9bf54bc42853bf821a4efa14ec5a70e2a0a7292cd4df058920e620492588c9720e432551398d5a490424691d7227219e4225922b0bbe48cc36982a1265616d2ae1c3cf23c9570622587172b7556fe353911cab7b112caddc48f0322131a8a1c679228544e63568679289e44e436955b9823255faadbc55b0d664e72adac481087e537c8be514fa46241b48a755b3887a56c62fe88352b5f451425b55ad8f262a728d5d1ab27561fdaad5c5af053949ce93987068e4f1c9c3c455a988961b729f4d3e92761569e05980b90051569698484150fed44268848596a83b19e43824c07a83a10148ab8393088a488a563c3e907d611b42378c068f7b14143de49ad958e26b44f653698ad64da2ad1c33105e5517e281803b28be20023dec3f121821ef4327472587e21c94860464d8c6603bc32655a188425662acfd59d1daa09ec1468ea8a847143ca11559d84f60a0c755559b8a6656660dc81c100de10caa2fc77507e2517a840d08120e1565e01d8f36ab2b0f0c1ed5299802e4a62ac9c1c31b8d56467648e2301ba3762ac7c017001e020279bc50305f61db486f856b0b2d39be2f793749cc3398401d803f1cdd3986730803d1e6d563631a863d04d90936319824cab17141c01d9070ab131e043c5903f837600140ec4eeba07e3bac260904ca5e30ae42f380d725e105e60908178ab0f11242615585888245aa0a3c147030d560e0a0818e9fff0d941f782d91ffe34daac0c10d016a05b2abfc13b225555f60e281cf1ed155eeabb922d07c155e66cb8317203155de226844b07c155d63b781aaaae70d7c1e155718be217cc835556f945628a42c78a20aadb208c98ad31501cd55ae7f785f120b9525624c8359079252529dfc155277d1ee627d880705be1ee43bd556998ae316423c5283895605049415567882e46c2847c2af0d421b9484791c4aacb175c356939caa03112c24784c2a85b074499c524f8282062a919c6ad091a1c3436b42798cea09e2902c2470ba2189a3a5c74b020545b6a2c86d8853b0a749d746e9a32a41b49194415893e11fc92743ada85a27fa1d4c3ab0752104c902417782f205dc20a841708b2116c1d6916d0dd14c3684c930d0fee5402ab1c19115dd558601684f706de557e18b82deaabb0ab48bc93bca2fb0a948be555b88961c4426355598486462c25a555782760a9c0bb5543855e550aaaac6ad0e12179c920555381aa54b2aa8c4990b5e0a8436d554f8abe15648ae51ab82761a9c8d584b6aa87449c8369542aa9b0ad41538b9aaa0305e40bb840b2a01541e8ca906d2a0d4c363b3930d0fba101c1d55439890212d2917c0c720da465484c82a3245e1c12227d0990fee113a6a8cd5123ed0fce21b83f286ff0dfca1c52ab88724aaa9b8c19f26e130462208c108fc310e43f05219887648629d8c48727615316a628398a44f489c382554b8112057aaa4c5590d39551e31683850c4d551620986e8aa8351648a444918cbe124238fc0c10e3d4eae09d912720da1a9c9d55529a07e40f42f6903aa8630484a945349a1324d22227c0c72a8212dc229844f080e05dc904943082e7031c0b983a8aa072c245f6522f8b7a48ba945c7010546031ca81840b080e482c22c928aa94f529c401514da2e64532aa1c17702f2116c2085541896a42643fb553f887a10dc5db553d8bca0f0a8d8d1b10f514ea683691270dca1b9c22d93a8a26f151c89b553b80f6)) (q (ReplayFast.packedGroup 6 0x1fec40182950f3228643d989c7255a0b1c07d932712ae0d44142827303922372481c44b0e2256ea479c91f2b7a23cc4818f2d12d9247e47987090e2225b4481c9672b6a2412479c447276d2216442896511e6239e38884a5089619e4add96469167190c89d4885910a22cc8548902910b23cc44295c112c5221648f88852cc22122442c91f052e25744ad84852a6623cc225888505a2005400e848f11ce257c38d9171214224dc041894f2cc701e48b0c2d91b45239e479848f0b0a163c473894f017654d24aec2d1080223ce442891f12ba10fc8b0896511e6258c97d87f72cc3449c9de890291e725748b0896511e6256c84187f7224e2a74481516192ba221448f916112c656d44815161a2c23cb44595161910a247c09d82a722c2292c4b1563d85562cca964c4a508964b22866c6cd0b61173623784690865172e2b385030b26433499f44d18b9613442e655a98916130aa06c5a3281951f63d3878aa66b13e418b90c0a623112c388869ca4ff07849c751a58ad64cd28c4c49902d5424e06e8e42a0f310e483c92aa9e6b03746824c5b84ca1a7258ccd2d1a620a0c699416798b658f40b343a785fe0b641a894c9234a0e9a477c8ef11e70b4499748ef888e4622472c19d03463cd40ce8f3f05064c42471c5c12b8d238693f885e91bf0474b2e43d587aa570457e43d5ac9a0f5457e47198cbe1b5a1eac13528fa237c155812111c2271438c89bb07aa26f48eb83cf291226fa470c71711c22c6447188f311de44e48548b3e91c7112c38c88e511c61b7258cc76116320f561ea91d691c30484849958491bf238446f95a9059151f6a3e8134acbf0484b2bc24327bd51f6121947d136e475c08c8a4b15fe595c5958af507965974578518da31a5612b2ec0790882242e4858132ac9b2bf4517964d026a262c03c811d088204cc50c87ad2cba28f412182c705460ab44dc8a40acbb262c03c8441023a04cc3ab91271136226454e8599148159365178afd2c9a28cc38b91d70ec20f2c51b87171136226409a9185227229028c2c243055a4be48c2521b823245cc90d565785560abc57f4b3989823f6257ec9c715f92cce09d92dc947f2864ac249c7938e28fc59c8b091666420c3fd8a192c72022ab29c0752459132638984c8ac870ab4a46521b8eae56123cec1210f3a09e2899c2d9226528fe51f81350322590a8dfc2ad22e646125a0d3ab237d2cf6b29936a947f04d451f921b167928fe121848f2cae556c51f8b412cb70aa49d59184acaf123c8598b3d2ab62d0415482430322123caad8b41230a449cb2b52f9a24e46542e092f8a20f112c8835659888e4362b2bca9d15f92cae15781769637163c35095330b82571c42447eb8fd64b2a0bbc5c10752031c0bb4b138dce2c4c90d8b1896271b9c5958b110916556c09a86e704862cac588848b163a112c88584c516360f1c58996518b821a8414b82a922f12cae373910b1636163c2f583650b6e04d4592c24316491b9eb28910b0dcd2c7e10c8217249d1b9e2f58a310b6e123c9e192a9026a090c58f96592cae04d45958afd0486123c16387a9224e556c5a085c10cea1b9ab2cc48f255204d4b2c965b0e222d02b2dc2ad15f95966518848f25524f0c58f8135048617ac2db96578b1e2c9612492fc963f2c7c3888b25026a090c59386a10b820a5c8bc82ad15e545e68bc86e4acab0e04403565387024cfab28c4cb059204d4247910b2ab62cf459f86a12c9f0a5c88e4a9f88822a7aafac2ff2be947f606382ff023247f4ac2564d947a1c6451955d78036008406c95d6ac971464942507f906626846b3850f00a241fc19883d50ac5592619f83e08b4b125c2d24f8d81f63e32aafc0332abd591e00e8027024e4b22b0bd6172b0949d633c941d24ea1c02b22ca95246226dab21c08b138e28fc1538afb16122cca874c2d921d1590607d92189d433a140e88ea0ac7f073c742563d80a20bd2b1dc11d2b0958e621f9637823a457a8c4d32f0cbe124c6ac9188ac6b26dc090898a8fc3120c3f05507818e541ca3954bd827652f28cbc079232e5612546ca8d255958ce2b886050b6958c61c3907eac5f11e435690acac5b143c91153438a4a4d0ab0dc5230a9a586c407562b8a4a07349a1c54d268642fab14c7f30b91589e020942ea18300f4860562580c602029a2c1c70a4a01749a256238666020ab10c50f21b7013417b90db220107ae30b81eaabef1494afb561f808e498ab0ec42d0d39586e87c8806ac330c5404140998b6e16d424d86b1013119361f8803d0c994f969f2900eac2f463415f53a9855e4ea21d4c76b10c21d9c3ee80c70b820ea2b0ac8590ec61a9c20890f4ac2749940d55611855e4ea48c2560f881204cab06c445011158268ff80830082059ab00d1870865212e15793ab109553fe35386e4a9d319e438795b70d39526ea7482c6a2d30a5ca4d82c4880b126c3368111080a0a7c8b494ff0daa0e4ca2c52cda31a04aa913d2cd244d549e3339526a8d7122c1e38398a45708f40744b758226455a5b9c49308f12db618a82d91ba6316c7774b69a62a12d25a6d22b24852ab615486e293ab01e407542c996122da44ea88030f660b22525c6610d5a1c248a449d593aa420c5b642c985922dcc5a68aad0e12292a556c2c916e619845a691490d5a292e5ba82a9058e08f455649d58592) (q (ReplayFast.packedGroup 6 0xcc3dc4dab888236aa939c03f24e523be38a88ee8c9b1414326521f8882487a9c3c47f24d14c36063930c961711fc585526f804649ba171c50905c523ce23f88f2a62319e498850c18a0a4302992c1f327294c6e0fc931a8147028c2c04f679ece09ca3aec4410eb9439e24d90e6951f10fc54752ed887e539278bc3e91e2d49be010926ea5af10fc8cc50c989124322957c11127f90b8e01f82e2a51704ec240829729cd494612194b5058e114c92887b0a4ef126424a9100a4e7142496b81aaa4db01344be839325da498a2f0c5e11fed3c5678a926d1e56072c7a5526d838e070c7f34f159f0a3d940e88f148e4b14143924f01884e061a77fc42708f13b0e7808ec30bde17c477f4ec39d8617b4760525d80764202915c5e72be11bae15c85e701ae489caf886eb24e5478e82e90610bda418a8d5c47f06a24c94ae386e10fee10248e3519d90061d24071516b889a0d228a1c47f270d44c62a3919ca14b0fc473a50a180ee48aa78cc3e5086e5692769c0791a6d3b3613f87e8966721a44488f2d11292a462e091788633420c3fd87c70ff21f4423e843d05fe0d4416c831929c11fae352849f06a21faa4adc0bf160521b6442886c91fb01ec0af48cfac0e0b1a13cc13b02324f8a139c273152209e4497848110f2233403b91e311f9221603c8077119d09e613c8273124e256c1398885248616f438486ad0cf24a2c8a188a292b73b345488273126613a4276891b166624bc35b8481216e256c4514b33952209cc49982d1265e248c84187f7224e2cca766ca9108fe09cc43c90730fee449c4998b33953a23f2585c43721492ab6448807912912a461398279124d271e76a959d1d992596584896692bb04eca1048f3890e120c479495b89324a0a489c2831da5227ea928a9c8583085c380427984e609e416088a284f309cc4428279113e21e4168932f1246120c08c8351027610340b9869f0d4e16f4ae78932913f24bc09d88790d4a121c206c119081909e609d817104e6221400a8023003a244c06380d912361e7c43c892b125e0464352926d04f224cc38887610106227a489c17104e62214011801d01b2246c38b8015003a1d840418879018e1c5c44fc91700f2348a13cc76b10c21d9c3ee85c1056a55141d5427384e621d413c8913113e09cc22584a52c8e19e48548894929f1ccc9bc427984f209cc4444937847a0afa489c27904e62224160c44b09560fa424781412b7657043888f16847f08fc160489f84e621a23ccc2a912bd1ca615391aa84f309e4139886902761ca424084b50fee41b458588748e5309cc13c886902760a9c1688891265e221c93b812110e909e613982790e524554448472989020a5c35286791612221c84187f921f61b0c2c287290f322232394c2d105aa4ec44388f19110109e613984e909da1ca435c86a509021adc44a82a925061254443843704f11ca6139889104e60b449978895110e11ee35382a9086e11f413cd2af10e909ce139827908f61ca414b86a5223a227a488c0771b2d23d65848968913f00540138023003a24dc44f88d78cde4fba3cfc44b0e364282394d3ed118511ee276827309d209e435c86b72506123c23d89792b6a244a23dc27309da13a413c86b90d6e4a0c24782970d4a11ec88e890888f70aa427684e90d721adc9418495091e4eb414b912f25f509e613984e909da253c47a86a7055209e446086b7250611ec2478495275a25dc957891084f323d44a7888505a200540138023003a4cbc13c88b70e5222e484187f7224e2a7444f4729802a009c011801d113e461445e829d2c9909e6168932f11ea57049d6827910c2200c54e84b7121109e639482d1265e23d413c879f11ae24f484187f7224e2a7448048d785521a9c168932f2b824eb425b87f7224e10448b5479f91ea09e4168932f110a57049d6849f11e624fc1f282ff1212047492e8a9c84f31e7c39487b305a24cbcae093ad0552256c484811d058e04cc13c81c911ad256e15486a7110a256c4ae8963ab5e217a4aeca9d12be0b224adc44d05a20b4c2b084b706921fdc03a9127082204ca47ac94f04e60b4416988c3130e256c21d95c112f2420c3fd880314321ecc4ae89830e2a23d42b0844d069201d4489811d026523d624d82d509560fa40a08479129a126c00a801d00f2020c47a8dad0542169c1ec94eb0da92576139949f054a244a4a7c88504e60a9c54a906d0ed61fdc4308b09129e25744af8979210625c24afc6a70b821b924aeca9520da1fdc584894f275a12dc4bb8973053a23aa4a7c2a702e222141398023003a253c4c3871701b2031c15d8e46929f112c2528a950ed621840b886a72152253cb23495b85a225c4997898691e70b44479494f8cde2ab448948f392ee4cbc4b342738cf209cc4798937802a009c011801d024e4b249f6889f2b6a22e2479c2730cf212a4013801d024e591c964844711e60a9452588c112ee2ccc4b648f394962442139c27311e63cb448848f384e6240c484829711e61214139891f850a247a1cbc2d105aa12641cb491faab20b22142c6790f3109ce479890304e656d40a08297087645f43d587ad21f6286489d92ad07e203ec14288ea8f331c3c548428585a20a6c993901912a21c3c965897284e70a9408e8903110a23cc21d83e5093e3cb40a0897723b211f484191310fee) (ReplayFast.packedGroup 6 0x2f4471d8bd7176229c424082852ab22f4a590cbb114e238ec5eb82b903222d741528ed505362c8271dc6a7223a2d725d8d4a917ae2ec45ae4bcd8232090c71d4bb193ee0aacb2f8bd317622f4488b95b517a92ec638789f709922f348fe8bb1261b0f5ca805117a48655942de930d1799192e3508481087e445c97d91670fee1fe43388673224e43ec372953309fe159c32551c1a38244928e1c4092385584e8a29520a1ef43dca99495f856a257a898c44100fa44c2171d61305c5591e6cb8f3f03a640aa8dbc43f236d587620e841f0a7d573e07a8126a98f14cca6355af85a60b541dd8272ab471074b0e546589261abc32b86d68ba3176c13985d0893f127ca324b7387ce2dcaa79d4f31d91474692481488e5b0b641ba464f8e5a193a692c6a702760ad48e891f88aab155469252e7a5ce36b2acfc23b01be54c2a92cd29038e34aaa8ac079143d49ee93d9076a62b4c5483b4ea7905a17e267ecad515d6163c57649c7938e567c67e827d1d4d2b2e33c870093632b2c4d854c58c324332a60c4730df60f0aa41c5af092e545290ac44b098943de27f90f6a39b1ab438486d8a33b46748415075a0ea04648e643b98772063a3ffc13b054e1ffc16151db889a19e438791da81a705048c380d321cd0c6e22087c71432485418d53758bda4dd2a15c50100720b7a9a7cebf1a7203846e952d989fa074c838519b8122071487550af892e0e72765c50f215e574c2194da9888e10ca0b7c6b30d6a1dc40b74cfdab3e3b2a64fd00f193e3fea67cc19f034208c264fc28d1f5532366468d5c9937452c2d84c998276530264acda90d7932366468f72992708ac7bd4c8fa98a16da646c1d31e211c0e2c78703276120e635382a905862a4c41c87b0991754946754c778a1e568a637c33323d530f661e8cfd07e2338a631c5011865077e2bb81e90a2e06cc00781de986717bc2b3836f0b29307e19f8088982b06841f583e9183d300e60181d1039e3052601cc0303aa31ba613c6bb19f1307e2bb919a982f072c9a74c0987ce108c20d94f72906011c1a54b158c064cca283c50705f51936293875284bb15b49b185f10a461e2c3d385c683ff011404041f183e207fc12e8c62899b0e4440f8815099a15320f8cc7703e10d5e2f5942a83e30d5c0ff8c6303e2323c98d8c9b0d76099464f4357986619340ff8c6304a632342378265193e118436d8afd03e207fc1ab8c628c9b30cc0f881ff18c60f9c4be8c9504a60994646864d193d0d5e1f3864d192a02ec91c4269a85e4e0c11941f183fe318c1348045183e07c4645942f01ba309a134d5cf03e307fc631826903e2323c0f98c1f182e30241ab8259191a09ecad78c9286af07fc631835704d307fc631847108c22c541358269272605b258acc9f162a31de0ff826318c52c560ff8c6308e2118458a8c99272a09740b64b15986607fc63190cf192a0fc460b8c0907ce108c20d8541062e0d2458a4c1783fe318c1328c9f04c630cc60b938f219e145c12e8253192a326c6478c8d0d76193260bc1ff18c6098c1abc47108c207cc0f8816c83ff07fcb238c99182e30cc02195cb2706309c63b81c70a4a017496c8356a96f18642d84ca1838e149402e92d9034d305e60b9664992f011ca7b4c178076591c64c84fd05f61db487c8c17192a325c63b9647193214940e38ca126b6309a650c1ff193b011ca174c9783fe011c9c14c4589fa071c292854c982f00ecb238c9909fa0bec3ba839103fe4304310c3150111097e10b83c283ff591c0ff8c8b182e30240188c9909fa074c0d387770fea311418a8621192e307c06d8ca1184e326c64e854b0a4a097a64ec5eb0bda0f7c1db8c9c988b3264604803103a6069c3bb87f509fa311464e854f8a46153a622c1ff1916305c2388427296e31140c98217031d52de0ff8c8b1932302401881d3034e1db487c94b684bf084463b41ff992e302411d825f03fe59a212fcc0904be59a2b35c60925a159a6b238c9884bf073c01881a701be309c3bb87f50eda43e427e9361193a08ac4038c7683ff097c0d28621194207fab26c50b0c2a158a650c3e7062a0c5c64a83852905305e6508c17192d52de10c8211193a4dac63b4c178982311212fd64d04be0922368c77b0ede422212fc25f0e363282310c3e7296d097e045966919425994321964d08de1184310825f182e1b6a310cca12c9a1884124425facd232843688c9b2cca11b41f384611932071c0e98c771812097c61993830082011c60f8c95073e0fc41b78b20acd3325c650964d0c4a328434b8c990e3a022cb26846f084a071c9e98c76accf071484047b9862e1ee2b2ad65521115996650868f193d5986238846102d9593664596471932074404556478d2e3282b03c04100ca4e12b01c625077552de18a8317192a52dc64b55f1899a152aae7cc8b183e0384604524d88da0f9c230924cab5f036c0708c27042a322a926d24d05e952ee02083e907da025ca5d55a589320e72ad0c52726ba5676a7185c8aa8b18941f0552586de3382a75c1b10405504e1f39412a9cf550c3fb46fd885a1bf41dd54e5a0a641841b78e08a9c313041f050eb8ada4dac87581d8a96b1c7434686daa553123c954525b85e6496cb01542180f2368a9fec3171b4d4f8e05f958285330a6417d53b78c224b423dec03d0f794eb621895a08f73))))) (q (q (q (ReplayFast.packedGroup 6 0x49045e68a6aa2571eac87d93b0a12b42541528a46a12b403c1218fd7115a264c45796b717ae40c45238217023a5974819924114c22f362f6954f205529be5378bcd1b06284a5e6d11b059129be5378bcd054e04ec12194b922552f361538853a7625a2c4294a6f94de360c4fd4a6f854e29bc4fe82432b7129be09d8bcd04861fae8da89ce82e75adc2478cc9199a05cc52d945114a629744c79031090e1a949659023109229bc09b814d0fd61fa46fc8a5506d20f2c80c8a510a2a0bdc03c80471b2d29be52d94512062332c66790ef21e257cc289931082e75adc537817313ca2eac08c813b0d4a121ca80840d172e0f2c5c0844100f242548fb91b38546179ca0e417382e60a8c90589e7283a046409d85bd0bce46cc5cc520b8546163c818844b0cf24cac9634173891e05cc9058b8313ce01e40448d9697af19e42258bd6a4174b2c424906d23ee48c44e54173a01e51ec13993f7125a279c5cc8679023204ec1a880c7241605cc721954f042a40ac2f88fd6a7ef3324243813b25961fac42493f713bd29be53782b1168929be4ee81192d6e123c80791f70eca2864537958516f129bea3d8b87018e390c10a954d1fad0a3eb5b8ee3051e3f5cb5e96c104860a3c7eb8a6f20625af4b6095d51bf250ec1208a1ca8775afcb2886a5090e1b0c424906d056a27a409d8119287554ce2439532abbf03846cb554dabbe2ad2537c28f1fae5af4b608a6f04865146529858f14b929beb5f858f056a0a9c5d7428f94de0aec14796c1201d0a3e81894511f5608ec2478cc90576403c14780891b2e4f269e4954d055228b403b969caa9b5ab44c753c9854e5ab415a89e8851f51ec9e496bb2a9a5b0c24382a914fa0a3c3f556c3855229e2aa6ca5314be572452a53c9ad7e55341a882a72ca2121c35286c327922122537ca6f2d7a5b06b6082b5054e2eb2b28c2b5175d29be53782bb201e02246cb96512d86163c535807913395b0e530807913255946b5f858f16125942b5fc2b5054e2e42537c48f28f629bcb5e96c12a9a5afc15a8bad081e2fe2b60ca5b05522a22b5fc2b517bd29be247947b161229bc15d900f2ca25aee52e82a91515594615a8baf142e2fc479a8cfc94df08ec2c789f72d7629bc529965114f15aeeb5d82b52d7b0aec80756bb972227fc79a8ad4ab8b571416c8b12abab16dc6658ccf015e05740a690f1288e142c23c902b0be240ccaea9022ad7304eca3456b783263b8ab5ac221201d1cce3999362ad6717ccb58c4f72bed15fe2bf86b692bf1a9c24f885912bd5abe0e48f1aa8630adca1852cf8b824b3ab56c07900ee2aca1dcc4ab077138be6bc80db1c5d5aae2b6805b2d53149c0dd94e30b8d5a9e9318204ad4b142483856a38a265a5ab50c4c102bd58c603c807b13694a2e153928a9637121c58d479d856e1e72b0dc5270b911c9601e8724abab11b4aea52f3ab5e4bcaac0c29b2b014dd627b9374a75b109c9d6529185a64a4296cc03125b150ae1b7942aa85b13f4a16526f802e49ba2e9c04d2c61173e2e985cf0bae09cc2794099815e02625b6c3ef16d914be26a852ea2731c3489c4fff862a3ffab0ac1cd2c35575623195d4a68b13f49a24da580ea3692af7c2b52c2957760d095ee9e6b0a9c57d4d119a22577406f8f348c6318c41a5569f818e1e0ab4ec2a7133d5a6e06e8d22ad3301dc0af467d8cfa44f2b4bc2b902dd5a566d2815ead273f8406e8e46876b0ed4219529189b613b49485177903e16525a0c24316812d7616982d516b905be0b79176ad230c9c042525185564942b47c1b910115a3615d93a3201d5716ae28afca3830ab48e0568b8f665292915c67924552a461218a9096eb111c3338b74a90b090ca42568990aa1dc2b43d12f104548d691a92cead0b090c75f5225855a48928c7ca930586105c204918ead070f9c8a590f0a46b48d425a5681877a09cab3fc19f034208ba8c9c2a523250e9e21c83a696830abc5a0567d8cf619dca0652918ba20b549488272acf711c40c7472785961c9a422c561089a211229bc537215959e6a4689889d4f170497c8ea681730f1c86340b3816602e48c3924aacef082c7d5547380ea51cab3ac2a517a108fe152823ea25344a484156738a1e158a84ec2ff232a4272b38c54706414d562d69354a3c30f1c8f0566f8a2a0d1a8e8c2b91dc24b5413991d09dc30ae491580d70862063272dce5b1dae0fc4770566d857208dab34c2b9046959961be838b08f152a69cc81a88ee3179c1398770a94f4574920549f854a29328dac2ab024244aa369c48d24861c243568661262217fc3695193a36a4ab2898c2ad11bd39b631484c10c4d1f2e72c8e6d098239aa397d13100fa1cbc3e55135a46244d4411512d9e0e07dc6ec5117a28a208a76ad1ed2412310a71dc67917af4cac9cd4bd5a8060f725e9ca192c6d2c3e23184730dad102e9d587f7096e102c2048b0e8c970aa414b864a97a32f4c25a497188ca11cc1cc496f92e225bc0144b898d4e1a945f84b5d878609ca590c6790e0d29c61c3820493ef29c45e88b2117ae1a9c5c489f716ba258e21f896322492ec625b912d293d2c865c48b21052a0a5c5ea86ad0e12126c8c94a71971229c45ea8297164106260c48187048608547644a71ab8229c45d88b8897a7090ca534b219c762f5c5d88a71164245545ea4b219642) (ReplayFast.packedGroup 6 0x3eaca1b908310061d240d5876d21be08ec9908f7b04224da47215321abf6039a619c5eb0c4618448159033062e4d7a180c30118664064a158df91b2e53d461990192642014c9f8851503ea06ca990cdf91b2e4fc4a7a8f3f1bf24c846cb53f19866406418093f128570ccc81153f1a06237e46cb94f5186640646fc830127e214740299277247206746cb82d1062a05cc2569023066240ac27b942b1c864edc81985ed2c2a3dec035811121b950ae06d8df8a7e3365ca7a8f3f1b2e0c540b984ad20460cc4815964701b6390c9db90330bda4cea619c30118660c549f8942d1bf23f5c9a2903120460cfc81584fb02e612b4a158fab0122037472195a1206617c429193630f0e204c2a4542b8a2e01140f4c1e903654d1618a943b0a0250ac1c890d501ba207c81180911c864d147d5542da7e230cca169031271f145c0fa938ea85b30cc18083151bf250ec811833f205650ac1c8881f0a0205cc25690d526ea023c81993b71c854a6e819929b1f554fc66198df906020c540b984ad1e7e1424a58903127e23f5c811833f205650b40e887770fea0374adbd3611c8640ccad0c60325a14fc66fc8301186652c481894811e7e05cc25690230c3a0cac19f83dd205650fc7d5956120665684adb81c727e156de2b6827584ea06aaad0d0330a1237e401c8395872a390aab0d3b70426390c7bd81c72a9b57ec3b681aaa87f079410693c7287d435601c90d4a96300e418a943b28560e443e0881f0e7202b4048808f1f56390c8119345867e08948159375206530ce6fc8c332bbe3f5a619cc33268a07d428b90230c3a50a42da849b0ae6099436b53459b2e37e401c8301062a40c41b7942b0f821ce406d80ad1c860244b3b4c339b2e37e418083151e7e30cc8189321a04652040b984ad264240ac96c876d21be036c72193b7041640cc9b18faaa64318740b984ad0a164c847d580db07ba390c1db934498673cfc6cb836f24e607147bd881581b6084472143019bf220547eb94b10602406402390c4860352c440a8fd71bf230cc18050c581ba23069078e42860323042f583011bf220547eb8f3f0a124c0c3bb87f520461854301902b2066074486253039e7e142401c82fa860337e4a58881506023f5c619d093162301149074301918237e440a94b100ea05cc102903106de3f5c588843d0bd6408c28084ad07b2037499483a31c861fec1db93030f8e40cc2a0856718660c7c40c83012c51545629691c8a9eb03847eb54b1902a3f5caef8df8a953087472150d5a1aa0b7a40ac0891029522e10c8e42902b37e446088152062187481148158bd605cc25690230c461844819881507460f6240ac5672056148c6cb88152032439479f964729e258a43b648158a4613dc18b9561072220542a454818122023ca4048c182e612b446052238a2a488aa42c5b12be659baa40d6771c8550ee1b7902327ef0ccc80c53f184223dea9a2c2112066466c7bd52cb8d16566294dc2251c85324e6499032a4870f3c06c520b9b2e02f406f80971c85474e8198f7b0ace568289cc8070ef61dbc96c4381870253c284ac4fd295129d6295805f03751e4e020816c8d7f52145d28241157505ce0b9879323a61afc84a8a751fae08f457395bf155542565d48b4b13c62a7442d8a191612425253ac24714ea0854807918d026929d61238e43026a4634807820f1ef6482c53a80891b2e01dc89c520b8bd60c542b0902b268a3cfc867826504c6094c80c90351cee3fec3198724a3a705cc14286be94eb02244d78a751b2d175e2eb94c10dfd460eabc902a8d7f05cc35f879383223b8a35fc6bf02e648ac3c98bf50d4e2e9488e82c88f27408c9158ccb07c2035c8c195771dc64634807818123a619bc90586a70f261b8a905d00f17b6090ca528fd70f561a1410b90fb28064b2c239914917ed463615482a516e1460e5c58b4b13c62ea454e885910b643ec50c92cb174e101484acb9d087658dc55d46bf87ba408a0b9c6bf02e539b64ed807b13492f5e5eb899100f626225ebc0772a291afe35f968d212a2f5a35fd6b7091e45c477185eb0dbe13242ec82732066112ca0e92430546460c8c6920b2bae56dca748e6d0c86161416187a90f5641b487d86bf296146368c185d9283a0a8c264929b13b627744e5948b13bd460e2ec941d0546112c26493f104e617648c1943b27ee291c530811d231a0b0aa1dc89d114e575c11d88dea7ef490ca74864305861eac3d690fb14325204535963b1499460e921899310ca267424394e90c86460a9f8c98f25370224b568d96a4170a8c11d82150412083c1628e431f563dec3d4805d0ada149c83685c7104e1c8c91881bca27301e45644a7580f627ba0b9c1732d6e29d4525968c94eb29d45259095857653d48074a75a12a5a3484a848d1372490c8e685bd14ea22ec45e913894eb0a8c53a509597ae228445191388f271e4ca524bd794be0aec52182b3201d2f3608c82432afd29d6a5293f10b0a090c2fc4a6f8ee2085c1bc491184263dea460c3e12045214e4c9899705b22642147d3b125362a520b9c28f1dc65adc0b98a6f10a62a1c53a899b2a020b248be811d0f561eb487d8a19290256143218a6926220cfc4888a2890a75adc84a8853293e163c5eb903090a74254b5b8853133a090c7eb88bf1182403c5eb9031149a085c08e965d2066)) (q (ReplayFast.packedGroup 6 0x403a0b9c1731b2e3f5c811800b071a07fa0b9cd971fae07fc811903102e6365c7eb800b06ca0e1c80c8501071640ac2f981d52af21334aaf438b9fae40c42b79033033a1444304852d06fa0e1c1c58ccb199e037c7718e43076e09cca86847922ba42b22b7c387203214041b28e6f1032207487c90df0f765354aaf8f7b20564e540f38fab26d2531c7214301871a408a0b9cd971fae05cc0ffc0e11bf105ce05e8f3f1fae365c0e7808a817b02ec00540998d7247240d990cf062a19840279019206a1ef473b408d8c125452019c21f0c4d002e0b98301001600cc98d8f3e8067408c04681f70066010405e80971c860274a138fab095a332c667861d020607fc04c941f07ba40ac6ac94032032084c01f8f7b0a4a1b4485f408da6360232268c3a326a10236019808d204510d60e881eb89fa1494622880f102243e43b781bb000241c2046cf3f1fae01042c280a7095a021481581d109a2506405e8fab011a07ac819860324520f842db8d59062a10d2268c4ad010a40ac0e88585014e07bc7d581eb2066180c96883e11c860c541998093086b4064958943724e61db423e908321be1fe40ec87d10ade0dda0f5c085205613f40e881eb062a0ccc9b0901910221dbc95841eb810a40ac2f881d107b2587c1d190192116524c95840858c2a5922019cccb199e00cc042804b0a2e408c04cc1f70c3a026405e4085a046365c79f803303ee08ec2c284ad0c3a4d7c1f083dd283e0c54183943f09363eac0f5902b09fa02142de93b72c66390c6ac9019069210d41098f7b2c561ee42fc81f9a6464c22042cd97283e126c0f5902b03ee02142898d59206a1b5c80c84732806025c05e80491cee562c9329334810b507c24d81f71996333c04285b483d707dc6658ccf03d60216877814d1dc500ce019804b03f2482c7eb4033a046365c7eb8f3f039e00c42568033205613f4042831520e213f40e787770fea037cadb40859e7e13f46cb8fd7039e0f84301903324464064abc93612aea2042019cf3f1fae174c80c8509095a18541f08315039e1614053933f286e49cc3b6847d210643e486f87f901be1f4472183772b420d54819936329aa13447d5400b860205cc0058041006602140f9958f0179021679f8085095a3cfc81181ff820640ac0e392871ef5021681884ad20460104a138fab0a0615ac081902b010a0c5419990192ac206ac81987770fea4c82042c10320560104a138fab07c218448198523279a0214721806522123dea081c6232c9100ce180800b206205cc2568fd70066040c81180411996333ca058fab03fe40ac0e58f7b00ca1546b128085067a51520ffc56b067e01fc1f083d9279a01942f586090746390c7bd903326d251f4b0d4103895a408c7eb804120624cdc80c850128163eac0818315067e1cc48158e430be64d0c7bd810580ca07fa081d03107c20f641d18b111c86523c2f5807f0c1201948e940339fae002c79f803303a2070c815937d1ef501fe0209384806740c47eb8f3f00160c040b9803320460c54199833f203240ac0d585f30eee1fd42a84033a04640c479f8041095a0f841ec83a3291e17ac7828609203240cc0d585670eda1fccb0d94051ef5002e1808d97020601fc0f99325205604140e69393219e3dec81a9019040e094c13182cb006608447d58ffb1cee390c0cc809301de4cd402c800a820b07cc045407f8602040c6cb81731fae01fc0ea902b0a22098c12982651cee3fec81a90db005e03bc80c83f1020a01ec3aa87c1218101fe256807f20463f5c6cb85cb062a4bd4398d031205613dc7eb85f30096025c05e81e71f5615ac2a68f7b045640cc31393610a460f7440783a32c511536292854d0fea56222e5cfd71b2e4bd498283e080ff40c48118fd71b2e4bd42568d970b960c542e9901900661404165804b012e59ac05e903303ce3eac61981990ace17bc02d94d50a4e5aac3bd877f0f0243e440688050e621e34338859300fe0914154952e8b974bd41f083d92cd617ac1d190330ace172c619d4c71ef5172ea6a94e32c35040e6cb9031060205cc79f850318663f5c0e794f10eee1fd4081831501be390c2e5902b0be64d846228c928b97408c0e794f1062a037c721876d21be12b46648ccd0ba64064939943708fe0d9c84187f72cd640cc2f785cb25023eac9b1809524bd4a060e794f101be390c3b690f929aa134610e8f7a8207365c0b98301186612b4811810325020f82081c17306023cfc7eb81cf206253c4811876d0fe6437c87c84ad19923334b169019020649cca1b847f06ce420c3fb83e107b217ac30483a3206653542e58f7b27e23eac9b1809529861342081c3012c5a40640b98f3f00623f5c0e7903129e2408c3bb88210ee61d443b690df0a0612b4a158fab03fa15ac9b48e43012e02f41f080490bd6182473b859520660b649b1800700f2040aa15cfd7039e53c43b690f902e612b41f08609206653547bd93f181be52a2619d0311e7e140c6cb84ad20464d7ca788c330eda1ddc2e9804d0fe61fd481594271f564fc418a932120664edc72195fb12214fc681184ad07c20f642f586110746422c819535f9e7e365c6658ccf2c8e07143118f7b07ba0f84299869b275a0c1c3458432986730cc05a808aa64317b49af4c33a032408c2568d970a0606ac3bb87f518660f8418a80a7284e) (q (ReplayFast.packedGroup 6 0x64a2a8ccc719760fc461b451ba1be40fa266d0ed29a90e5606f8d32860314cc34d92ca85ef0194020855085bf0b7c6a581d51e750b7e0e881cf1b2109c61d181e9862a0f6a0cbc5230a4e3dca0b9c31505ed02b697193608133037c71e402d8a4e56749b5400b82ba053423c4005805a002c266800b06ca0014056802d02e607d49c78d970c0a145c2b885b3013240ac10981e91ef50266296809882e702b4002802d0c0a002c1b28ccb199e3cfc0b981971b2e084c7bd81c72056142cafc85ff062a0d0419c868b203210cc1ca803f0a120b7c7d587c10e7207fc0d98df883ff0104b1241979e7e071448841739e7e00b4056800b06ca05cc6cb83951f560c046fc803703661cd48659071035613f480c902b067217fa0b9d0231e7e00b40058365070a0e3480c8df90a120e547d581b3258a4cfa016d023015a00140cb8d97001640c4016902b02e637e41b28219041a390c7d5808f26f21e2439b90d300724fdc0444197805a40ac0058005015a40c40b98df9032e036c7214197800a0864056417389ee0d941068fab033215ac0b98f3f03e64e4c867903520320b2c1098f7b0a4a065a0f4c7b9203105ce1098f7b038e084c7bd8525041a3eac2b59109291500b681880ad000a002c305852d02e63dec0f48df90a3647240ff8005015a08347d5809100160d9401682708a37002c00280ad02e63dec0f48df920620d9479f83952bd23eaa1cac005041a02b20ffcd97011a0ce41cd41e98a5a182c81893251e7e08347d5856b03fe07146cb82191c86165c3c381e9063f00fc1ca41ffa64a3cfc1068fab0a5a182c10c8e432bf61db4a7881ab1b2e07a680c83392ce505ce0568213000902b6002800b06ca05cc056938f1b2e07a481581ff1ef61ee428d41ff800a05cc056938f1b2e4c6c40a8df883d302b40b9800503ea07fa056cf3f02e6002c1b2831f205613f40568fab03d23dec0e383011bf214a60d992c5267107a60b985291b2e40cc2b6800500160d9494381e88a53002c1b292d90eea1cdc1c881b32abe40641c98df8863f3cfc18f8173000a185c12441e99bf252040f440ad800a05cc79f800b06ca1f646fc9481006e02b439a83950a374064266c38520450e5686594a2863f05cc819800500160d940fb81e51bf23eaca40856d03d357940d9419784c6094c1ca8e7682e740cc818800500160d940cb902b26ea206440e90df0f7605cc0f48d97008a0c7c7d5883b285e390a18fd27f0a36147481a9019107a098c73b41e982e640cc005836526ea207c39b881d0f76206487c955f203207a44038f7a83d300140058365040e433c7d581f31bf2024401680ac82e740cc005836526ea206486f90f9000a3cfc0b98fab1076390c1088f7b038e40fa0d9c03721a505ce005836526ea20748658f3f25b2365c409881921f217b40b98f7b038e31149ae81ab062a390c80c80612421065e8189033000a002c1b281e9264a14446fc81971b2e49fc7d5809126c61e2439b80ad00724dcc80c4197800a4c946fc903300160d94016831f0a22159c10381e11ef606cc86781970a4e013c80c8e77059614041328253206a0e567fd883d0c664a3218fd5e71f5509c64a780ac83d340c40f48d97183e408a0ffd38b204507a679f8503206600140ff8fab03d200c42818211072907fe281817303d33dec0e28b3c82e7081c00240bd800206ea002d023017a00140b9804500160e346fc8385203200e47eb836503d240cc046902b09f607fc7d58091015a435439a83150e460e2c7bd8c17118107fe0f49033017a002c1c68df90a523f5a0f4c0bd000a145c0b9804500160e346fc8385203200e41b281ff03d23eaa0ffc0910e6602b2002c0bd00160e346fc83852032001439a90cb260500160029033017a002c1c68df9070a406401c8fd706ca03740568e43012207fa002c0bd00160e3479f8df9070a406401c8fd706ca4c0c3b6877521f21cdc06e80ad1c8600140488fab043a3dec0e19358817b02f481141ff844a3eaa05ed031017a40ac27b8fd70be607fc0b9800b06ca09c46fc831f099a40cc1c58f7b039614941718fab0a53089484944cda062002c0b981ff017a09c46fc831f1fae40ac2f983650ace148c9ba8819104243e486f87f30f220e2c7bd81cb182e40fc32685c7048a390c7d582ad2d690e2e0229404863f05cc7eb934527ed09c6818902b06ca09c427b8fd70be60d9418f8f7b039614941718fab03ce022a18fc065271109c6818902b1fae40cc0828f7b0396148c27b85f304e24dd205ec1ff02e6002c05e831f011a0e6c99682632a4d0c7e05e81ff02e61444022800b1996333c18f862b07364cb419c85630a5e4cc4a93431f9fae02f46fc817303fe011419f90c4817b05cc0ff80bd2721023619f808c85c715ac951958884e32074409854a83ff408c8188fd71e7e002c1b281ff1bf209c47bd82e3205617cc0e8933d0ace15ac819821f1f5509c601b8fd70a06002c1b281c329de1db43bb90df1042469413842e3a6fa05ca138c0dd1cde4a6a0ffd0311fae3cfc281817300160d941c39019007e07fc81585f303a253bc3bb88210fea57c20ffcf3f007e40c47eb85030a82581c7bd81c329de49cc171876d0eee10e487c88211cde40cc0ff81fd011507fe03a8cc9199a0894721805d26b629d40db8529063e1f0c3f382710446) (ReplayFast.packedGroup 6 0x56ec4ee90e913f523c60a7930d0536056c225814f052a56ec1d6c135075a2c8a476c44b02b6053c14a8b8f17c2123cadd917114ee2d045ee47dd85fe47b49f087dd082e21748b14189888244ca0add40902b606240a79501078e090c14a845702760a9c8da93b913a1115e0a7844b2b76115a373d5bb0322050421091a688af0a6c4c5418982b61e7ca56415ba81206240ad845704860a5479f82950536090c3738a2e8c670984988445782b6062412182951e7e0a6c0a78761146506260ad814f2b7610840a081910311056e0a7876102b6115c3cf88ed1702296c31991fd172d18ce0a7863291db1e7c0ad82950536360c51e47a381ba394a22bc14f2a020f1c3cf815b06ca0a5414d8b09026a115c1ea4249a74628da0adc19102b6053c14d82491a811b9e08e82a52c2d18ce2f386328b6f01e46d643ab975e2e3c5d58ba11732257c52e424d890a39920a7c14f2811059e4ae90bb1a9d056e2478191146241e20a7c711052a059c126871b053e0a6c717814f0756123c90a8b0902b61e8c1e383cb0b6e47ac47694ab1de20b6458e43ab891e1b9c83c414f9c5e1c6c584824d052a06440a7848502b72fbc5058bcd1505053e0a7819102b61304717871b053e0a6c126848f052a1e8c1d588ed148252ac35286c3109241b454a89c891db27fc1d68bde8f470a54520813b054e2cb49dc8b3e849b0a7c126479783b63f5229cc53904690936126871b21da0a5414d898b16822712126c6df0e362c2414d8e2f089643b4247816700ea0a54154824d0f2e131451e88ed294a0f1c8814797852a059c03a871b1c5e0a6c584824d21da123c260815b029e43da126c2a90d42447408c813b27de34949d595ef1682423c20486710ce6066c3ab88490f4623c4598812d22760a4c0778647049a15b43cb50f785521b7c87b83ab147a5294881d12b075943de4768a3ca1db059c247819120f20c5414d8b12a18b018c03390b4a0f3050483c801d2c1141e60a096092532003400d80610e65257e09d895e9ef727a44f38f7b131d40d609d840c9ef74eac4ee884921893bae54e89ca9da7086c10e924e991f3bac7734b2980fa41e2592c0e11bf52c6e6978ec103a63a22548cebb1ba2038469a4a3788324e045a8495b975e0ad452e4419856a10620b3c16728111e6615a898e8f0b0ea48fc44198566290a124c0791625059e14d848f1c5e1ae438d82950e22059c3c282490982056c0c8814f146e0eae252835923c2323c2b88f7b21dd0926225829b29322a441248b09053627242508b13138226fc21c82ff07ca17043cc885b10ba26dc3ee86750756256c20c4a9185360a5451bca371392090c15486a110962a4251bc29b052a090c4768f3f148123b612186a10552212c8bc85c1146d1e163888e2f0e360a6c14a86a50592447459f4457967e23c44768a3d16622ca49f7813b211e4eac24285c30b8a19c4424878482cf1c4414d8e2f0e360a5476981670322115c12189c91096262a22bc6b90b6e0eb42c78b24875b090c1d68f3f14f10eb61d694a50f5241b494e43ad855e5b0a0b3c29b1612123c14a9035075a1ae42db89bd0b1e34f435c85b7137a050424782431626163c18a81671de20c5c38143ada1d2090c1d693c308ae214e502840f133d115e83e8b1a875b43a42c783ad08ae1eac9d182c4875b0eb483e8852a1d327fc83e8992a06b0a6c124cb13048601e41248d2e9da71c4414d8e2f0e360a54769819120693b4e14d89c505362c2487481410dce1ae414d85b7091e059c76950e9852a40d6b6090e905853b4e5918b13206a1ae4ae28ed2a1d31ea459f93ab1479115e3e890fb08ad434eb4e93e8a19f163c81a50c58b1e54ca85fc4df09c21ada58dc9951636264a548ca91132941f6121884a92b704544ad503580f234f27bdc423218d3de614d8afc9e7f0464abf4e77890643a2737c4a10cea48349de4785a1ee1e12732c48713ed38be14d83d49bb7123c0c89563084213126ddc48f0322447c2624da99c4a036c6ed4d199ca2036c7034ccf9bca036c7154ccd815e429c0aa92ea99970e341f0478d8bce09cc0d0878c83df07bca594cc9a036363c18b9010992746f43209086991b02248ea844d00ce0d0a0a3c49928c5048e0918146988b050415d4c3385a60b54b4043b18762028a59ec339008e158c92693310a5d2c4624d8a7594ea059237ec3bb0dfa0c3483e4605a2a2181253ac16d129f05040c942df85be3c946bc81d31f9d205604c8fcc87170cfc1c54755902a34ca2dac5b50ea924462b396a8918310c4a85484180f234ca1cac3951d7120f618a83e0903f57ec3b694f0902b373c06d8e1a901b018c420469b8d161a6cb1291cf01111bde37b86d8858319e416092408def119490945798af214d437b85e8900b084c107941c8fcf2b0c03c89a88a97149427e854b25c64ce23e0cc8d0f82071c0e68d4a8f8713f40e9939925b11f0679d8d91038a3dca3dcc3e71b511e36111816e8f0305342bc86d08eab38bc6f346178a3a185a39cc4ab2c011cce8c38b028e63461c0c746d182ba528400540998132363a1cac3951c35193631f824e8c6702e420e93128b2f03642cb91028c57109423786fe8c2f014c58482f88c174abc91c46058a7e41f22e5cf791ede0fc473245b58b66341c06e8d188b67037c0708dba8b2f01a406c456f8306)))) (q (q (ReplayFast.packedGroup 6 0x1b9e37389c905860f5414b93ed0dce0b0c247814f14822bdc589831500f241e469946e785861c4437348e984862cba373c2c30dce270c51782c311d204d458489c108760f548be87ad143258dc04549c391d204d4475c2c327da0f52474c2c3026a240c4c583d5223626da459c1912ab51eae11f81648a572f7477842c3858604d41528af8858704d44748b3511d614ac2cc8afd052e270c57c811d05861eac3d690fb1432561458b8b0923b622cc4e0452b966e2be409a82430a560b143d68a191386022cb1b843b027114ae09a8b35052e14aa59acb3b15f22a744308a978f6604d4154948d011514ae5258afc82732c244e0405f8d4210ec1f2879d1cde2a5c3b491e900be14ac07e80ff027251849ad4b2f852e3cfa3ffc481052e1ffa0add2f11dc213040ad429580f20a549944af78322290251cca9f27561d5a4e0c135166a2cbc1ea814f091e270414b914f147206440a08b1302d2110407d919315ed453e59a8b2f07aa4fb44e04b35826a2cd41528af6966b270421f951b229e28e4161829715fa46d48aa8b34a36b2704353896315ed453e8a7840b1669453e57b8a4b229e2bf21cec23b073a35fa8d3c327066e10ca8d2c0bb2a3146866d881c51f1d467e2f6905ca0bf55ac8314b819fce2e047f4439d8be2417a1adc35b0739462e23194bea2f3238c2e0882d0be944ee8cf83c2a2570ea48fb4a9b8daa2a6c0fb91b8a23f124ca2e510397ae349a87bd1bd25ed43b698092e9040911462289430a1d352bca914f8d80ee552a3cbc0af0f2d134626885c89467121c519472d8e5a3e3495550d3818e4b3a85dc43b17a542ae21d8fd4826304740984dc1a90e29de53b80df01c2370264ac58f192a4c2284ec4a32d7247da580c0f108650d36580842f061e0d32580cb01078611d4398508fa1562a7a81acfc905063e62800c47f08fa27da7f5c59d210e16e4aa44fd5a40658da7bdc11102c93c3e1588afa9ccb4c5c8004bd3953a2f4c42d4b1b9636399469481d51d1d3bc67878ef12afa5aba7bcc309061a0f6a799cfe11b3e03846fe4f0f9de235540e18d689de33604abe8f3094e30e145384e7780ee038a54cd3f325ad0ade09082b715324412732cb1b03a2073c69d4e2f9a6634fc35d8d3c895f10fc08c84ae9b0710fc08c953720e535862b885e8835b081410081b10359356ea6c91c69a93090493e4d258b9a1c1a16ec2dd07e9162e323858a982301ecb384bdfa08209f47de4bdd8d2e20225e6c6890d2e10cc0dc8d5b1e663c3c0e68d48970317b47f54b7980ee090493d4b6d80ea49ea5a0d0e52d4d2a6e2338a9a967f03ec9ff454b838e152a266c1c9099907ae0e381ea9663011cb114a3ba88631ba51ac14f27b1207e0e2881e946313dc99048f1847e53aa42ac42b2759168611f85a0904b08fcac6426d847e09b23d0c39324451e5627892908e5f053c91946c388821cba319c36516d9156e0a793e488af11fc91a429f829e4f6a14dc0d704e6492211fc29f047d0a5618d87fa8527472c54e423f9ef20a4c11f814f08ae18ca149c6a108ae053c14a94090536156a148c2a702761a94240843721064b741d687f70ff2191483687a121f643d4aab829305221b0c08f879526d1115e14d8135047e115c09a8481052a20e2319c29b1675156e88e8af888af2bfcada89c8847f3de422b9409047e053c14d89c30536053c2ad423f850a08fa2add3ed147508fe22b814f047e0a6c4e1423f8536115c0a78b3728122c2422b829b029e0a5457c8b2f011623c411f445785362bf4a04855b053618cc14a8457131518ce240843f238e1fdc8368a952b6a28ba2adc28505362bf4a048b090536156c16495b51389156e14a82430ab62bdc14a918b2105156e240967488af12043ff43ad89020eb203ec07d0a8e30421d6d4df1ac109861f284850f99056e15c85e701ae489a0a7c15b029e123c1d6955b075a0a6c09a83d5032218cc2a0826104861c0a130ca3d27da2712128cded14623fca0a7c48f075a556c1d684c904e6053c0c886332a02115c128415b875a056c247955a84a3156c130825110a9056e0ad8a35052a0a6c09a89bd104a3cfa51ac15b03220a6c51a4a338d4a40d2429d09d0f9d1f5e2c787e286ef1f5c1bb43ad853e0eb221cc4391ced1e666728d0106de308a22bc6230c12575a1d6ca33075a115c0a7844b2b760a544298799142e285412190d28f33115c42987991c5d214e0a7844b2b76056c14a8f7b13c91e660a7844b2b760a543cc829b20fa27123ccc99b048655744c64457829e54041e7844b2b76115c4f48853142d115e0a79501079e123c8b8844b2b762cc422b89db131e277c3cc87dc88af053ca8083cf091e45c422b82af053626ec3ee89be966326744f389f114060abc17f94b927c12cb611e91a0964704ec3c14a3394660eb253bd69b1a1d28de6d18d0f06de36ca519c14f089656eca808295053628cc51b8135167e2f345204a37826a0f3c57e8b2d081e2902519ca33026a0a541ea86a1223a28bca878f3e946704d414a83cf15fa1a8488e8a2f081e2bd2518c36f1fc923c63d6843b17a523b60e38d68875b0a7c476844b02b6053c14a8e2f11e20a6cadd83ad146123c6225815b029e0a5414d95012b760f3c4de8b2711e2294c5c391fd16f123c6350911d15e523b6225815b029e23b498688f11463) (q (ReplayFast.packedGroup 6 0x4cbc4438015003a020c43e82d91b4601ec4364023804e0074150848f10a20a842478273094e008c0a095c11e2d008e18d82d104e60a84427947509d2136c011891700f2057c1e3891b07d216c4497858f1a7a13046d943e991460b441399475122e24cc99793a1056a0aec6cc402386360a84427802284bf1a84638402384e6123c22584a705aa13a427683e90046475c26288990d6e002a011c24305a209cca3a84e909b60f1c2718717098216c401188851a7a097c15789590b1e261a12fc27305aa0b4c69790e91a6a02fc12f4023802a009c011801d115622bc867916e89c7138c26d87a5115601e42b19539112d1e961218119117a2d7405f9197129a0abc3d248bd848616f445e9611129922f608c95850eae41b454a431b85a209cc150884f28ea053c4a2807902be0f1c4a988e7130623d416c8fff063606443b291f91179214633c955b25920644093484f802a007404042a1854223d41508973125611f484187f720da213c4bf8a95117a3cb4164889f1305213e1508973125656d416442a18116241421d884f096e1ff441888cd0b0a214415085f912d216f45ae80bf110a49ea466c08b12460a84428c24304822332150c84f120a10ec25b88030e9211f41688015003a234c2de8d5b0a820a8407480bf18660204abd42a1909e241421d847d11a616f46ad854110a212dc401874912ce022c168807500f248b4abd89351866163c05f894901ce126c15080a706de542453a48d390a2213c482843b096e200c3a4808b16ba02fc5bc80e7014e234c2c7836f11ba468c15080fb162121464278905087612dc3fe883105a217f42fc85410b7a56bc5ae957b017e2db2427c08b05a2249c12189651212248c49e8851109e1d1c41885fd0bf215042de95af16ba25ecabd4909924e090c0458909023a13a426d93df054a22e446f82c7127e1ea44b491270b622a747968978927b249c045892312a224f49d88976927b249c121893d0115259649382430116161449189510b1e25dc49ec49b054247344bc86a723822422491c0bb136d24164b2808b120a25a45848923048624f2482c43f096e1fdc482896d161227da482d12720da0b4400a802700460074997849b12462a5445b92831e5a241434f912512dd25b64e08b0912d9270621f84b70ffa20c4401874912ce0b442c78b091246090c2fe85f90a8216f45ae80bf01d2594c49e496984e60b4416a849901764aca4b3c44d088e022c4b389271246245c23e80791382113448b8015003a020c22382d12aee4e846d04967802a00742268083088e0b444b38969128a01e44e19577217a254a4e1c44d12ce2514223896912e611f403c808b1383126405d823f14ea03ec8db4967889a111c045827305a6090c4e08193127a259c49f90830ffa20c44e180bb136e161494985f89387005401384f12aee0a6c6194967889a27040c98015003a020c210808b00f2259cabb86991b59259e27882d1002a009c24c80bb29064a0c14d827305aa13a427682d30786560c37d86b6927b09cc16a82d3127a259c03c907724f6200c3fe80bf0e9220c41e18c3313aa16f41f080a70bf216144db49c18d26090c00a801d089a020c045823f0d323b24a258ee315360a5c4a449bfa6824b140d949bd8d4247024ddc6c9001526de24c9534931708fc10048eb829e487244dc2a101152266437814f04e613a426d8c332b5e475c2ed8225043216c4100c201011521be13982d105aa51aa40dc2bb0e3a092477647d58176022a38cd0010969119e15d82491d75080e13983c90bb656ba0b5c38d2b5104e623a846707a20e6209ac203011708fc0458139139205ac04581350faa090c14289c482d705ac58489c1086e022c38c8afd026a26dc14b816b0e322bf42408135054a496238cc81b0faa1c6424d808b239a21bc79686cd2d45206e38c86ad09361c2436b47d5811605ac09a8b091382420c3fb906d2c8a262a385c4950e151c66045813913911c2e35687090e31022e09a88eb054a022c47587d5026a05ac21f881b1132226cada8afd09361c2c5d88a3c903704740b5843f2a56206c09982c701be4dda3eac08b026a23ac0b591550fa923ae045813502d610fc4758afd09024bec14b87f720da2a54517891f02d523ae525808a892301248e8408b82722bfc09c816b09222c9c9c3808a892304d40b584910fab56d457e4491827205ac08e8dab163a12444e091e723b11cae3ea907a879f125411f93c482730f3c09c46e7847e3dea1eac23f23710f3e0b5843708fa471c54b8802858710dc23e8c9482d704d439582c30dce05ac1ea82c30dce05ac1e7824313891cae475816a87ab212c1ea43cf891e1c6c859879f23ca0f3c8b882af02e21cacb1a89bd137e52244dd472b8e562bcc57a95f515e11cae08c83d50d421284247814f224a0adca1891730cea47048f4885f033604dc22a8757047602fc4e18a4102da43244e0843b02661cac03b82cd00bd29060aa8dc09387123c0a7807523ea51dc095416b85861b9c0b5819107aa1a8414b89c282d70b0c1ea829705860f5437386a1091e053c0b581690282270a0b5c2c307aa1b9c350816b138744745174871a5aa0a6c927416b8586053c247814102d60124084844b216613140a7848f028205ac589831520f22104438886f24922c0c3998395085e02c404e8b1f2b29) (ReplayFast.packedGroup 6 0x5600a808a91332264045493f94e2022a49ecb410115225e44b808a912b2254045493594de022a443c88701152216442808a816702cc0454933ab56022a497d12d011524aeac0808a924f525c04548f191e2022a43cc8790115248e8d4808a9237491c045484f909e022a482d55101152406a82808a915f4f5404546598cb2022a455d37101151e76993808a8cbf4b0c04544ed89da022a2cfc59f011516762ce808a83eb07d404541af835e022a0f3c1e7011507ce0f9808a83ef07dc04540b5816a022a0f0c1e1011507960f2808a83c7078c04541dd83ba022a0edc1db011502be057808a8b37166c0454247848e022a2d4c5a901150816102808a8b5b16b404545ab8b56022a2d1c5a3011506c60d8808a83f707ec04545af8b5e022a1ffc6af0d962402181c8330912110c0a788c50cbe4cbca32830308f61b5402886b1070a498c45583fe860b22bc0454303829e35643348d6685bb1a9c84e413d86a210ec1f28487052e1a8425093bd221a39bc42c86470c8a0c0c182855321f64f2ca99813d027e16243f780ff05b9017e08c86a1087645cc3ce91c100be1d5c48241ad835a022a484ca1300f22f1a47ac8f517ea292c484491782264362484ca0d17e62b8c5d282c922fa1eb450c963708762c245f34905839204ca480c5ab115523d65d282c90d4e1afc8e048f3aa22093c273863f0da1239e08488dd85361cca469d1a50115233611f81688e27126ca66467f8e2619fa461c273049122f624d86da8a3743e428d48b987e240ba45bc1612881005600a911e915f005487b48ab802a3faa0d6c0150359228e00a940e869b00541a64899802a569a44bc0151999225600a8c928c0b005430246fd802a1bf2448c01526151ce600a87388e6700543994731802a1cc2446c015294d222600a9696910f0054b3e4885802a4d52059c0150165220600a8b748aab00542aa40d3802a034a2dcc0150b7121f600a924a8cff005433f416f802a05ba43cc015281921d600a927490df00548c3486d802a5772434c01529a5217e00a94e890a30054ae6484f802a48122aec0150ab9211600a954e8b3300542cc4841802a4efa3f2c01521cd196600a8658829300540a447a5802a2d322eec0150bb91e5600a91bc8dbb005436e477d802a44fa089c01502251cb600a91508b4f00548ae45a5802a42e2279c01521b913c600a90a689db005484344e9802a13ca014c0150051138e3e885530e59136e6069598896f2d3c2c78b44816f0c542b140b1816202dc248c015230e2bba23dc14f22810fa611f8fa68793169c045439785460ad44dc893086f34afc045431b8c3a04d20abc15702aa0b4a16ac4eb09ba1314263838d296d0b4e1bc808a83fb07f404542d19f5e022a150c19100461244139c48f029e06449694203802a068494b41f9847e40c20bdc1f922b502ee0a083d4804705040c888ea803b1234a3d40158046080c05d817b04e6249c01183e9127e005400e808309da13c426d895105a20a844bc870f0b9e2d74a0e856f052e08fc42042d1804605ec139829d12ed0a8613988f3017605ec01183e9127e005400e8083072e249c03c815f0d420b4430c87951172064c1578d3717fe34f41b3909c84e7008c013827282f7008c3ca802307d205ec48b80bb00f20a8424084ad002a0074041827305a2064c4518d371a72360c1e480fb274a4e820bdc31b095a005400e802307d2020c05d817b05a61e540c9944b11550b4e05d843f05420c6c97d817b10061d2401183e90f2a09cc16a82d328a602fc2568015003a020c1688193115601e4101916501c634dc457861906de34f218dc2a10636120401183e90176253403c8795095e230a1cbc4b728950c6e1508481095a005400e802307d2020c05d84ed09e2136c38785cf16ba507405f82a30ade41cc3fb906d2a460c6ca2595b512010a8615084ad00460e5c00a801d07d2020c05d827305a211ec99795650e2a4e7ca10894c88f7005400e802307d2020c05d84ed09e2136c4c389490e1e173ca258b5d0ade50721cbc27305a20b4c2d29279130d0a8600a801d00460fa4041827305a20a842d283c9155a56bc3be839685432c2401182a1053a255a150c2a1004611ec3ca88b688f702ec2568015003a008c1f4808305a211ec03c82d91a6e12de3ca819288f7008c1f48949053b0a7404543e984e60b44422431b8f2a228a150c0bb087e008c0bd892f1ece491448d417b887e0abc609931d10be1b942de8b5d017e539c25b40bb804609cc1688027111202ec434817b11224cbcab28f67200242dc44a417b817621a443c82730046009c444817b112a022ca4a888110461fdcaa185db017e2d720bdc2730046009c4448481017621a40c982d509da13c416984db0e1e1f942e78c5f10fa4ca443a817b0fed02ee3ca8022804f123cae1402385a2008c43c802702e202ec35c932f2b822ccc443847b111102ee013802304e6224405d82a124562252150c879111250e43fb9127277a21d205dc4e909da123c0c892832ab61ada013c02310f22234121808b09d2136c4348027112202ec44085b10b1e0a8414b8a3485432244446887904860a8443440bb817621bc150d28b1111009e011808b004e22042d78922804f008c168932f110e126c434827309060a8438b947b004d0a8644490b714962252013c02305a2))) (q (ReplayFast.packedGroup 6 0x1f540114a3f847e04443ce4709847e1c224e2c471101a13c244dc57d0c4d20661f6800a8aab226c2aa47b784161c523c5cc8b18411b6e0f9847108c24d2a2c1c4710abb11849c64505847e14122abc4f70a4a0b8a282c50507ce48e423889c48a0b098c13285570a0a29042c1823f04a607c466382831971155e0f98a408a0b290418a8505194e30d411f8ca3263632cc35d87bc8a0b29042c181f1009608fc0ce846f0846118420d850519764c6c0d886db19c613fc35d855d211a206486f9369185652ec2ab83448abb090c1208abe8aaf0fb4211841b297615341a48c0f18fe155c51f4505948208fc18a8505186e154486087b721be08fc65e858303e208fc0ce83e70846106c98d81b1198629249b48557185252ec1a445058a0a29042c181f1009608fc0ce846f08c24c6c0d8855d0db630f41f886bb0ad62a34a5d8c2526d21e2c41085930be630e419f8c3a951b0fb4211841b06920d145fe855701be30942a68c31147f0724a368abe8b0728fca8f455d9482012c11f8315033a0f9c1f6931b03ce06c454694bb1492157419f858300ca270e05780288b0707c421184250b0614fc56345838bd6183468089c3185d1576237846d07d6108c20d83430aba160c3038cee951b0f9c211841b06920d142ab8a49949208f41208b9e94932ae41218ade948308fcb3040a5814a00a22abc6090aae2b1a4e1c56b08e211849b4878b1042164c52089c303964d0a51fc47113eb08fc4e2c2630f3926366398c7508f1234e24d8d62914b203404047ed809e012c0b24715884e108c1f68a9a8db32104139431b863607ea311c6230c2a0812358c43f151a548232ec2af22e61ea4a46455589361c541e486d50db2197432886b10aaa213a3c9c0a325de07f22e4c0610f2516462c785670b221fb42e4470989361ab438487a50dad225e3889240912b4b341634853858e1ea489387ad1432214c20b8c8290a701d409984091905116e08c82af058e45ec3d487ad08b6449c50c960f0dc51f760e596b28f2f0a9ca4f4397854e0e5a2c5c4850b151e0644d88d28dfb180c9b345a1807e528a2a6c19f1389033e067879688ab068c31c84e8887305743c04405839615321d3c0b5112d0b362d58894856f1bf4448419b85b20e9c07080df10a6427a02fc43b08aa0adc166819b00bd0e9e1d380dd087104f6202813d0b4226cc435898c8b43101438d848f22e2022409e87dd0b4227c23eec4050e36123c8b887dd00f621ec4c647dd847a1c6c24791710112091c6c045a1848e2cb2202c71b091e45c4044813d15e21e7c3ee8bd7114a28ac5108a1f0b42101417991611449229638d848f22e20224452498d88961b723eec2af004e1f74063952320da1ea4a4680270fba04f438d848f22e247f414e8acc8fbb091c38d848f22e202245788af314462a9c90d8ac4827b1c6c2479171029e04f43ee8079011222a614b8d968fbb1c6c2479171027a22a44c682af0fba091c0138089165a26aa4c6caf113ea2634156923f10c21eccb3c49f58e36123c8b8813d004e2bc44fa8a49055a48fc08e8a3f10b527d638d8af1091e45c409e844100f2091c17f808915e630647378a1a88ab1da422a8e6e9153123c38d9171027a009c350879f029e2bdc45489f5017e47a44e74af7891e1c6c8b88af10f3e091c4c9808915e628824fac8a913ea2bd606382971c8522a690d91fd16b522961238af2835b21e412381ac8c37186c0fd413d95e21e7c0a7871b004e2bd45308a63132222944548b0914ca04f45224af5855e1b7c15d8297201d2bce11e80771b0121b6436873295e3123c0c890b295c705040c883ce956709f41418fc2955b071c6af461b8c3604d254dc07300512a5e3ea85a9073529d65668297156529c65598a1d243e2ada537d6ad1cd929066428c870d7631ea4e1c46f08da270c6138cc0947b365c6db86bb1b65122624491e4840701841014a2f9d7e387c06f8d38942b25cc1d04a1392e6057a506d26521811e4e8ff87930105281e0868109005127ee084810d040527966958d2f038634a24e4c5af0735271604b806b0051270e67b8cf508f115ee1d7857a9383143c59e48299a9e1cfc8369195105126de7dc8de506de3eca2a5c54b1fb5266e31f86b68a9737a4793854b1ec521362d387068767129c1d94389871221324c3c53f1109260e2968533046125fe75f8dd301ba387a4bdc6a7238125e621f8d5092ef00c40d34973ab3e54c406d8dea92db21bc0c3439d97020e742f98d7e92cb088c39849538a7e13a24a8c26304a64212459c1db01490fce86183f28cef19dc50a8953133625940a089e51166123c24c896c916722cc4a888f49167254c4cd8677116628524a8c951059125be11f816c92a327944a88a1312ca0a94897943892db0b2415c86eb07ba0a944b4c23f2011259e11f8cbc81630504058918892cb25944a88a1292cb0a5c4f24959847e3b724abc23f1dc5254e4f282c912a2446c50949518cee292c50a46778cee266c445d0a9059119de33b89fb111611fc44f82c8911723d413980230092064444580af11cd249e084829a8cef050433b88f5029e064449346778cee10dc23e8293059125360a08949847e249a33bcb09140d0ffe33b867b0f2a13b436d4005847e0012181c7170605022e1ff808a8e271c4c04547978f2e022a4a2d0ed0115) (q (ReplayFast.packedGroup 6 0x150439782b9161209dc44685110a1e0814053815506260afc0ad81290cee1b0c121812129721c0c4e74129811204640949102857f02245378a3d14ba279c5d08afb157d056e254931108de0c040a7871101660ae413c872f004a172c15f808902b6037c121823d147a2ba20adc08902b62f5c6c0415b8112056c59785628b97022433b96570d8509de0a78711004a020c98882790166119423784732ab6112c261824b09521bec29892b7022a09dc10281fd0ba60554110826d06260f0c07a88f284ef1c440a7844b01064c44059846f08ca009413c84730986092c37d82b909522c2418082a301121cbc30b826328b2029c0f38233017e09dc15f86770d86090c59142bf8e2209e404480b30e5e00940a782bf135a158c14b8e690b96072412189b08ac7242403c82430eb90afe51e80e30e7e1d0c8368a1921ea56145354277811229bc51e8b8314ba279c22094bc8497507443a85e712020f6a059c27926221cbc01287110cf2112c0a782bf09aa4cac287907f04960b04232847308ee130c0448a6f016628f452e8abf13ce2e841898afb23660f6a125c2790e22112c33c82bf26564c4428780250582119423984770166130c044851104761504397814f04960c4c33b83db0d86179c09d8705041204d4053815b04ee0a5c38187ea84ef19fc4f8415b947a03aca5c90d70e7d02ce388844b0986020c01282b902b650741ed8219073e12cc059424b8e22112c0129311058211942618279011211cc15f850f0a2219e4995823b0e5e053c18983db0bce1c141048135014e092c0948277152a1d943b38a190e8a03acac2875c84ef053c388872f089619e415f932b262209e401282c108ca0224261850f08e60c4c1ed824b0252179c382821507860bf42a0827714d6561422080790f9109de3888679089609e415f932b0112053c5eb8a3c8253047408c8129147a2932125c711004a4c4416084652ab6053c2258679057e4cac28884c304f2143c239831307b6179c3828209026a0554044824b0232440a125c711004a4c4416084652ab6053c2258679057e4cac28884c304f2143c239831307b6179c3828209026a020c10a83c3085e0c3c1d3824b02aa0a8c044823b0e5e440c597813b152a4af43b2840908821e6c13b8b5686271f541cf42bfa62208ec13c85410e5e020c01287110cf2112c0a788750ac60a8c10a8b070a620ae423284770b9a5304261811501120f6c584879d01f60c4c36987270fae56143ab8a1920da1eb487a82bf052e29ea3ebcac514c63cd45db47278e4e22543aecbd700ee2cbc566472780f21d72369d3df0d872f5c454899c8cff01ec4d9431394de0c4c361867f14e11b0e4ed898f1052277a33fc12b0eae41b48fb8a510d862952189ca5b0cee2af457d8b9e84f34c440418711108a0b0401293110abe1564041871110ea2234111844b0e5e1d8471d814f03fa094cb44425d85063f12041c0250e22112c0a781a3033a0684041876104ba38ec09a8279255205541364279920606840a7819d0896009438880830ec2097471d81fd0476123ca3d8279114221dc48e88cb051b01dc0b34279829e112c388802504ba020c3b081a1033a38ec09a86910cce509400d81fd002602048b582fd1206123ca3d8643047606840d1828d117e2554447827912c10a3612682971f563fec14686c084bb198439740838342067401287110896053c369808305a607f40b58e3a8107240c11d86d3034206740d180250e2219e4225814f091e2c24aad8083262638ec09a80a702aa09b432185e70e0a0a8c12e892d12d622fc4478f3511b50976126825d0cfe0c4c36088768cff22d445687d711750c4e18989210c232bec46543138232597212ec7271229020e38880130036020c0a786d30042036412e83130cfe1844393c8a7165e21ea33fc8b1165e220a308c61115ea2192308c07911510c4e4b088bf111e47f44a3425d923a228443b91fd1229009638886790896053c264848f2b765404a33825d0036139401283130e4e184433f939c8e4f06840ce8025003619e40fe944f0cff049c2e6425d891e519c388844b2a0256ec2648679029e12a4428913d262211bc35a82670efa5164290825d0cfe091c04485eb015e165c3938d171a42074484a47278f86395233fc25d08961c44add8679227a053ca8088512622099ca2c826508de132425480af0b2e389a12ec7112a02214422595bb0cf244f435993110cca173c33f814f04ce516456f80a70d6a1df4132864308ee123ca33879f1612496c26486df017e1f9c57b85850c3a24ac057823318ce03b412e8727159e28843f18a24959f2b5c3f180c7159d2b5e0638ad68e4f287c0638ac484bb02247aa87271a8a351c6a9809304b91c9e02c81d51e5e3c7472f8f290332024c41d802f0e4d2bde388950110a219e489e86b32622199442747e78e225404428844b0cf244f435993110cca173c33f814f04ce516456f86b50efa148412b82650c86123ca3380890f3e2c2492d8a4b15ee213c0538521011217ac2c2861d0fce2bf43e181d11aee0a0c6b54afd95fa073c7e382831f2d1f9e0448a75212a2bf44d687e30fcd2bf66c28af9850635c257bc5eb1cc2213c30e82df034e1ddc3fa8af71b1a35e46c88d950a12058a57bc7c301be3f3a56fc2090fb2189a563c6d900452a6e14b8956951b) (ReplayFast.packedGroup 6 0x8847d48959030601fc7ba81bd04865aac36f82ba80ff08fc01a8d9300023f4406f8e4112b206a40708df70096153451a8951032500d611f81f91eea06d403080011fa200d47d4856d040206a402285bd241e01fc18a8333204a209480a84fb080907e608281a8836b08fc00080351f5206a40228fd1037a390404981b51eea50141c583150666409480a84fb26c2425c4074035847e00047e881a903ce37dc13b80dd1c8100060d481e1047e3ea411f856d035207cc6fb809103b21e1c3c487230e6e09bc6c9800121e608fc4ac81f904de364c2b681a903e637dc04881d90f0e204c26081bd266e55140819015062a409427d854e800308fc0de8001006a00e49ac8e75202a3dd419995e084df08fc0d481f31bee09bc7ba821101b63902137c23f037a06a40f990eb012237da0dec23f203a08fc1378527037a39040d481e11f5220ec3c387bb03e637dc0448c1f062a0ccc8129015007213ec4a382e08a4f08fc0d4826f037a39040f98d9301b637da137c23f037a39047e889ad035209bc02585bd03ce09a2137c23f037a39047e880dd1bed06f611f81a90b92364c4aa81bd1fa2242410041bd847e06a42e48d9312aa08fc0d48d9304223dd402d85271bee082c10a8fa9201a15b404881d90f0e1c8c0de826f12a5255611f895503e63f424aac23f03aa072481294c71ee917260d48277808a50ba0d4c23f1e7a25544b081a90b92364c030896504ee08124b2c23f1986331403f9025038e26c22e4c23f039e071453841a9847e25544b081a9040a25644b28d9300c23f4479e814d02ba2cc480a850903561ddc3fa85c9062a0cfc9b0902492cb08fc53789651ee929be11f8955035208740fe4965847e06a41028fd112c23cf44b294d48a4f08fc2938a6e835308fc79e81a91b2625844aa821104163dd409a936b12cb25943bd41a9847e255403089610352409403f8276835308fc79e84fd12aa06a43b6823f0422082c7ba851b1f5129c67e88a6f84223dd2512c0310a361db40d349ad81be364a4b2c76f1359255611f8e4112ca25546c9823f01be3f424d6c23f25b206ac81285d32029255611f901d047e25947e88e411e7a25547ba805d03864d643bd876f03564054199808892ab08fc4aa804112ca3f4479e9607280a409418a833309fa07449b09015102200fca6d4965847e25547208f3d198633144b28d9303c63ea441d87870e4640744d689b185ee3dd24d6c23f26ba071c60f902492cb01d411f8e4112aa3cf46c9901d03c63ea441d878721964b6481285d30b4240524aac23f1c8237dc4b0895501b6364a4aacc1f047e04d41028f3d204a25940e3895492cb08fc09a8205040e08fc79e902509fa37dc01b896492d70c541fe4965a1023dd24b0c23f203925561038f7492a7094c7fc450d8a1a11524a3c23f04ca098c852902e921308fc0e4821d1ee9172611f85c88fd710943f54903847e3b6a45ec23f117924065ce8b491742278464c8a5691e708fc93748bf862e3efa0c6c2250446063245ac8b520ce41942f78ff0917712ac0a088ba86fb0df42bd48bb9dfe063a45ad5711fe617b42f98ff491633a0474185ed1cfd22b626e84eb0b621c0a454c90b2ace0b1a44dcf651ed2130474b441f883e49522c0c09b029a002cb328580912f226c100416985a2044c0b448839b3640dc18b903a90a3279c52e8b4f174e4a245d74669934a28745608abb25122a8232bc6570cd213a2422c0970b2d20a680d85f31f9920967e890250be240b23ebc6532cb115267ee85490be617bc82245498fae410a1dac4a707690c4e7b58d430bda0c4c74844f989f2148c2a448058ad610123f5c42307d6254a3f3c82313f91f8e7028e030bda381a3ebc5f12091114e7a685ed1e9d11468a6845308a11f2611289648f4b143c888479b8e5a1c1a3c6c23f1bf11d761068b208e4f1a842c791788daf0f7477e408b8daa022c36b47118ae61ada382ccd519b217b466b4703833a06840fe451184da2094127416b8a2205aa087c495001a043c0b446d389324602361c8a3282a00a20b4c16502d24ba4278467f8326350230bc8a325e507b60ae90ef03da1b422ffc6c70d6d178e018966682db31140b645cb839a3c2a2bec72d0dfd158e2b18f5d038a35c22b1c1d3038e355a288c5111efe07146ce451183a62ab2189c1d3038e359215fc2670d3905ae0b58f4284f307347424277841604d20b5cf13039a35320adc0eb0e8a1ff4411414f811229bc0af40b39eaa3c6c0e68d548107083409a40258e2254040ad80b30106009433c814f02d61df434882670582516440285e30faa09da0b5c6b50581056e24780b30106056c32a86650ee1056e0b5814f02b607f410287110896130c0598083004a19e438288970d6a086c3ea86910efa09de7bc853e8253053c094416b8166020c0128711089609e40b5827684f3053c0ad81fb0e22112c33c932b0166053c3c6889704ce516213bc7a51c75092e018908082b709940594129891a4732090c57d0ae207f2059c0b304f24c4409080250e22053c56588970bfe545411181fc82431c4422584650986556c23b847308de02cc13c93110e5e020c012814f0952092c0908e3b2c9a05ac95b81810f3a4b04034871104f202240598dc08243053c388802501064c4413c80b308ca11ccaad844b0986092c37d82a30112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4222464c1830461225e7c783171f05221e0ed81fa907305043984555843e07f2065c0af0196076c85144db910e225c2dc428f87d6138426d8808803b0a3c55788c90aaa2a8400e8aab10722ac415482c90816286c4d190770fee449ca7f85bd25f22a9c0a088c9019e2a8c3ce8aa5aaa6281a551c01d155620e455882c90816286c55082a916122aa423e89a320ee1fdc97c8aa7019e23240a0828f155e126c495886f01ae449ca7f85bd0ff61f1c21f92e1082619bc5529403226611b4aff8aa290730a3c5258aae803b0a3c557801d2b82286a00ec839154a268c1478aaf154223240128717156204f4164830316562aa4553801d15460224609966290730a3c5578aa10f3e0b2441c8a1b004a475c55883c716562a9a41cc28f2b822aba147c83915560a3c6488a8d143532464d18aa1192223a4164428f90722aac4d18aa119220b2412180251562232455295c9154e324c1478a1a9927033c0c8802301ae02d43994c9190722aac550813d004a2ac241ccaa11072286c15396051345247e3ea90da90732a8414b8481123e20e4558491f95420a5c240891e99170a5c5e84c87855256b4a4641d5833a06843c041cd839a07240ea8f84839b3f9c0e68f64990b11d44b74c838f2a451a63fc46508ee4e3258bc0a7040908be117823101aa17a22a7c0010a9e17b458b45358a6a17a263dce0d1cae036c6d9423f847e33220a3c23f028d1bde11f86f6905308fc414431b847e0c6a44bc23f112d22b611f88ac82d308fc0b4410f847e043a0b6c23f02d91b4e11f86d291a708fc4694c75847e4eba381c23f0e051f0611f87c098e308fca67408b847e022a090c23f0241188e11f8622947b08fc51e4793847e1e4a40ac23f10291fb611f87ec835b08fc0d6461b847e186a3cec23f0f3931a611f91828cbf08fc32f4935847e24d21ffc23f07fd02c611f80b085a308fc168491b847e246a1bcc23f06f1138e11f84e298bf08fc752470b847e1c2a169c23f05a5314611f918a928b08fc4a24015847e0052182c23f060924fe11f893e989f08fc717493d847e24f2587c23f161d0b7e11f82de8b6b08fc2da4c3d847e55021cac23f07291d5611f8754987708fc73445b3847e16ca0cbc23f032d026611f8098987308fc72d4551847e154261bc23f237530d611f8c9e986708fca5a48e5847e2392477c23f11dd271e11f89c6963308fc58c4c31847e4622491c23f124530ae11f95fc985308fcae84c27847e3ffa612c23f22d9081611f8204983308fca2c4c13847e5122607c23f24ad2ffe11f944497fb08fc8024bf5847e4a520fdc23f03f513ce11f84f297e708fc6ef4be7847e3c425eec23f18f52f5e11f8df4976308fc7b94ba5847e3cea5c0c23f20412dd611f900a96db08fc80c4b5d847e36325adc23f1f452d3611f8fca968308fc76b4b3d847e404a59dc23f1edd2cde11f9010966b08fc65d46d5847e1b52599c23f1c792cc611f9016965b08fc80f4b27847e3f4a591c23f1b292c7611f9026962f08fc8194b13847e3b7a588c23f1eed2c1e11f8c68826b08fc09a4aff847e3a2a57ec23f1a9507f611f81fc95ef08fc6484af5847e328a56fc23f19492b5e11f8cbe959f08fc7384acd847e313a565c23f18a12b1611f8d8a955b08fc80d4a71847e3642537c23f1f9d28d611f9028936308fc7b049ad847e3c924bbc23f1f99259611f8f7092c308fc6f94959847e341a4aac23f1b9d254e11f8f3892a308fc6c74947847e39ca484c23f1d3522e611f8d5c904b08fc75c47bb847e34ca3bfc23f1bcd1d3611f8d788e7b08fc71f4723847e3e92363c23f1d511ace11f8f5a8d3708fc6b6467d847e386a2e4c23f2045153e11f902a8a4f08fc6cb43e1847e390a1c5c23f1fad0c4611f900e84ef28ac03b899c84df08fc7eb90931bf108061ae945a83f34db49b741bd847e3b620dac23f03f60e340fe4149a5aa067c2a681488353068c1364165862210cc037853e820b048c10a92d481ef13f40e380f6817b08fc0b2950d0f39025699695271e09023629290cb0e4602f4844408395e2490a03fc6b30cf9001e11f931f1f9e070c79d4001847e001c7e8807f1c8203746fb87d5047e01fc72080071fa203746fb808303ce3ea4049896101be364c000902d011a409476e8a35206218341ee83a3020a3dd402e8c170efe1cf406481710325020e11f8001205a001c7e8807f1c8203746fb896103fa026c1be8f3d1dba037c6c98a35206218346618cc501060f8418a833f066605340ae81550016409480a8fdf1cea074438e94370d8e22e2041c23f000e3f4403f8e4101ba1f546fb407f847e00048168225047e00048168a3512c240c430692d1000e1f541004007847e001c000902d00fe078410b823f04a63e7a03fc23f0002020c816402f8ef61dbc4bb4007847e00bc6c98001205a08347d480071eea07cc79e81c50432133c7204035839a5952017c23f000e3dd411f81f31e7a0104000902d041a3ea46618cc50432390426781c70d364092003c23f0002084c8164001847e407411f80351b2600047e880e11bee06a42de807f000e079c1184007847e00d46c980011fa203846fb80df1c8201fc7ba94d50ef61d344ac81bd030608847d481b5143a055473a802f21d61f540038095156a28d40809075157506d611f80351b2600047e880df1c82) (ReplayFast.packedGroup 6 0xb7e98d869705bd251e4a38b3d07e228d2536c9dd0b1e279a535c9190b1e24b2003c00715422ec2534c4c9114d299657f81d11205132655384c894c700944f44a618bde17b45374a4596462cc418b8b1c943f22e459d8317176108fe1a3823f025d286e70e80db1ba127ce0fe87930d9211e24f8c317025d034e24d814112560b4406949ef83e2334c13e896693db1f542d7820493d70814a1a81fa93b74f9c09749cd81f625ba4d3c1f507351a8e02087aa85871a8c32282c291cf123c0c8802304e6012447349918e3a0012473c2d111cd252e183812e8cdb19b46d786e71ea60e4ca654943abfe04ba4a0c449025d24eeac3812e9273089410c81fa8e63067c006801700d61cc2499c44906852456282878a91ff196c27448e988aa03e213ccf6b03a609e2470c70307260b4a467c44d2ba514161f3850521c105a624a8168914f0d1c097472f81ea03c450d470d8e5e04a4386851302dd1c262608db08dbb2ce475d4599a4a604ba293c52702bd13266348619047d113e2a28528881f262c0fd82918a2e16c2097c12f081e0a142078291025e229c227859914d5113e1488991081e04bc3848a63099227bcada8a44881f1c24097802513de113c16486772b6a292c5e34291889e1c2414882a70dba2f1c20789ef10f7581433b46dd949604ba148c12f235a0a44207870913de16cc4f842918e120a9c20789ef052e5814584829113d9103e012812f825e21ec2278bc9119e27bc3cf8bb512961c2422580270dba27ac2078bca90f7233c4f7812f089e21ec5e448cf8e1204bc4f988cf179656d45ac48cf825e113c14e8bc890f72bc45364491892202d43d546eb92de029c05780b5262a1b6605f8838889f1b6422788ce88fb20443c9444f889e1b648aa887b0e121bac15285eb28de11f48ba84b488fb21ec23e88e090f71c2437582a511d1113e38486eb054a113c36c887b13de292c53588e98902322a375c8e9089e29140a086d90bd61bac4e683df1f1a0072474c44f148a23fc15086d8889f1b6422788cf804a27ba227c709119e090c227870921c64a2c470cb091781113e38488cf0556113c4f595550db1233e4e6870910f616cc4f7487b804a1b66384812f0db2597c5ac46d9825e1c2443d89ef129629b40118191014e1b6405780b505461ccc12180bf119e039a43dc12f13e604bc384824316b2192e83b88030f660a9416345b3823244822c8d06d2aad10462c2813487b708641128f9504fa25da097c3db082204bc88589ee825f2c2409785912106102c5324591825e1fdc89393ab153a2912097c3db0e12238483b841105521a9c24d8141119a03ec21f812e87b7192c2088933091e4854384893910f616cc48a83db074623a44a0894314d22ecc9d5829704be4fbc42486730ce21644a9948e98b66245438488e914c20aa49f548e991d21c2248ac709122a41f44c845b38896123c25284110e1252644f58a630b662cac48a45b38e12298c15786a10822046416889490faa04dc23887ab238a424407d87650cde102450c8597025a0a5c2d98b2e90f724e4499887b0e1209cc07d86a105520a5c8c7487b9266008c3258411091e485443d87d5155124e63258b570d4e1c24a3791c0926727bc4998b09178211f421b893a92671c2414b864b0dbe1c7420889568c971c2409e89ef12662c243258709027a27bc23e92b5127224ee1498b5692731c2409e89ef05524ad48b4464b8c961c22499c709027a2c244f789330c9724ec49c8bc10c9627b2499c709027a27bc20889a7126649c44a68a1e934f08f438449338e1204f44f78a7515860aa4b4344118e12104409e89ef13b608f414e893322520072499c709082204f458489ef134e24ec49c864b1781104638489db08222aac0c882a9134e1b7c5848ab128de1c5c33089330576304c09d93ef2072413c20486710e4a4af2558c9a727da1c22208c70913de269c4ed90770fee449c54e8243059104be3fb87fb224e2864208812e955f03844b049a78e12276c11e89a69557276c384813d0322090c534445b80ee116a4edc9db032227bc55588e1939a2c2454e88e113d92aae38482a913b606444f78a51a2ea41da4edc9db0d4e1c248e08a4493b7596c3844915827a19da384c70916122df2384c9db13de1c245c2843708fa0a4c5a147098e12050437589db122a0f7c0a74915850a1c2652889db13de1c242058b848e13276c4f7870917062944a1c87f720da48c45a14709922a1c224edc025170a276c33a8b4293b72aac52889db004a4fbc5c2425fa3f20ad412f4aab83222534578819121622454554cc9307b5299e2d790ae93df2d544f7811d16fe299c5e1917d0f5a28645848bbf256a457c5644a6794ce292c5e24a6796aa2dfc35391c1223a090c14b88f5053a2f0a4e1c0b51385298e52289eb14c6299c240899124d2287a531c02514da461409e8a6893d727ac5dc8b7b004a2ef409e8aa914c6008c0c890b10faa0f6a4f5cb5313d62c245db847d2a7e0a4c5258bbc93d72eec5bd89eb2b6a2d4a554c9eb15522ee40128bbd21522d4a554cb7b152a41b43fb908316122eda293c4c10a4d022e246844b23ae198414e808b07b52a9e30986150b912a8e020804504092a8600389b103a22f9a50dc68f04d9268e31f863704d920460578886800713f40b1880f1022437c3b793630006)) (q (ReplayFast.packedGroup 6 0x58e2da85eb0e9a29c459184f70a4a159c264805302c624f418a93610442203c3fa8ac521f21fcc3c887530b8e0ab412241638ace13dc2f5836502c61652264cb2309ee1d342648163903a204c0b144c98e9a2d744ac8c631645101645c89b101c22fca07cc4f70809001e123823f102a0b7c0268097000e4c6c0ce851d0c5213248729239088a0d2c318842f0616050c08580f910d218e42e844c985be4c6c00085eb06ca079c4b28aad0aae1c8a224c8b914e2155c34d4007848e205416f80070c52107e11281fc85bf25445578976845735ec6f480db1c61080e102851313d502662ee83c280c71eac13181fb0456010c084820305a6107c00b873300ca015c133806301321124044897f06660cfc26480dd05bd13267088e13006e0214710444983f6372c6e28db900ca03ec22484351b8e25546eb82bd0f1e37443b6822321f24d746ea444980ca564a21aca1d134a2aec9fa8abe883f1eac13181fb05a60ece0ed8a0685bf385c75e8dcb1d2e3a24760805d00720212115c22b05bd0e360848307821a0a6a16fcd110f560b7c13181ee85bf344463f87ab04c607ec1128a9105be19e412442df8e0e0922138c6190e3908ae3d5810d02123444169829a83df08840fd413996421c72031c0990f560f5423b814303de1fb41358905117a0f2409c87ab03de1fb41ea847704d622f42ce83c9120a0b4c278809918a2018a0f7c09907aa050c0a282d318a21eac10281fb0cbe27b42bb88af140e04e4031c06100c616ac23882d3011225fc5ea83dd067a16e41d9413985a6344445183dd269d026688588eb00da081404c848f05a61eac02184f100c207bc09c822b00ca07ec2bb9433004a09c41e585e9188a08da138c089013104e61c28139011108ae265808883df09c4262409991d6051416987ab140e01b40fd82050046344410e8221152202642858809004a07e204cc8eb00da11c423b8023028a07ec2528d1104422a4406a8225043a08142bb82d30b72165c383844903f24f244f2406d91d611c425282d30fda13c40d8822b013234440368069089610cc16981ee845708ac138c449011108ae24784c511d611c425282d30fda13c440684c70362022426583cb03de4dfc4c585710de214d20f7c1dd0b7102664c587ed11d606c416984f108e21294688806d00d201ac883844b086616e423884330ae208c43798c44810b14940e392da800f08ac0a6815502ba001c3098099010a07bc28586130faa1c5c87841ef8c2607dc1f38af512fa107c52440858456001c30980990a1605740aa814d03ee4c6c0f7838d1996174c04283150ef20b7c1388a49016a02bc183841f8d1a1542183c61319960e3428590f10d8e1b3495c81a910de064a138caf5135a2d3487894370d9a30ea0f7c1f712ee08ac00386130132142c0ae8155029a1f544b38acf21e21b3460390db170229241f88b368133318456b4007800e02643ec8af68133001c115815d02aa02641838271083e1f540f78722883f0e34665833d03de07c44864271800e08ac13884c90fb21c8a183c099045605740aa814d03ee09cc25f84c1060e09c440a841f27ce10d44224307a3aa02241858435126651c41c988e8813302643008619045607dc1388a69102a0e4c9368c09083a10bc183830b0fb24d4c40388c8813308ac04c8088886b108c1f3897d0685026604c861902aa47541858063068651c41c98c09234e1a0486d40998c3258344be8c8c800f0264003844d0111001e04c8089013201d40fb931b0f42001c115815d02aa029c21a861909820ccc6308779121a2bd45ee8b35160e1afc524954d23392436020931b114a1b1e36386790e391b1e36681a90b560ffa21ac22b02ba05540a686c715ae10d4183947106860e4c60488e9a1b61b3487844358faa07dc98d86c715ae0c5404c81d7045605740a6843523aa563c185893328e230244f990f0886b07dc98d87a115ae075c115815d029a02bc4bb8967155a254c4b281ed13e610d438e85f10dda2cb2363c601013201040fb81d704d102663d081d7045605740a681f7263609c448688e90d8e026411f834b21fe025c1c98c090a2a10a4185935313e643bc0c194170b611b1e30c8c610d8d23a6474822a921b08ac13881f726361e840eb8adf15ea29bc4d689b1089a05740a690ef04e20c543638815047e43fc04b839313e652142f581ea8d8f05740aa814d071a1864260922d0d8e25f23d0c22b02ba05540a681f70f422b7c57a90ef250e09c44748807085e4b7c1a5839312fa145430c90cd181d23a62268270900f08ac138815d029a43bc0cf945506160d2421985150b711e86943822b04e205740aa814d0992067c04c823f15ae259c04b806b016a1f54936897d0a2a43bc014842f061223a460744c982ba05540a6838d0c323184264897d065e1b1eb4186cd181d13261c68619098255ea138c12f0f42132411f838d29c108ae0fb931b104a2bfc486839505be1eec0de8031071a18643ec86c70d2e240c27e90890eda1ddc87c87f30fea201c484822b162617c49b08271211524364868c1f037924360448a7516824c6c57f890309fa07dc4128a65062a1f54057943703561ddc3fa9361162615c43008aa118721b344864aa18c022b2c566815102c206f41be8fdf116e1b24a19871d278642b253ac7a1066606f251ac4212b35) (q (ReplayFast.packedGroup 6 0xb76226812e856b0ad416e449f893e017c47a449f94b6022454382c92b6a19da1fed521087e477a02fc0250cba2bac24f869f07fa19dc164865d00be28a234fc65d01122ba232ec49f047a19dc03b83fd0876022432e8a8715121a84b6088a88cbb127c33b8f3507f9127e1fe867714b62af45d6843b1faa0b2223dc76922e604dc22c87cf10ae25ba1fec3fd1612222c5f743fd961229fa044ca4b0d6619dc08c865d011224a424d86bf0fee1ab423d869f08ee5b0409d91f70ec61c5c1818b9f07fa2e3424f8b9728f6561409743fd89361f542d786f70ec21e741fe86d488f7022435986770d7e1fdc35687170cc211ea35fcbad23f619da356d07711e9197650c87fb0eae022416486ad004a1972356c0890d6645cc5d6465d8e1623d48418b9e81170c34a9e408981121c5c35986770b6623d2044c6b30cc21b542d7849b228e1ab433b86bf11ea5b0404582bb28f604bc04480791b3d022e04582c91302197446c46bf8cc2126c8a386ad0cee5b0435984ad0326234c07d92ec8d67292c33b8b0914fe10ec54482c917a628a218fc31f0f0d16d62da8dac816702cc8d081d311d91a6e21194568a4f149c3aa42cf859e45da1ebc3d7025d1a562c28b1687a30f44097467fac7a540a335cdfd2a3a391a32fce451bf6036c6cd422b8456197c06f80e11b79197e68480dd1a3518c63ca84ed23e117be41480008bbb11ac4b745d78112126c19b8c530bae011c8f9910118e219ac8f8846f0d122292229c453038e3e1c2f68f888baf325c8f9961e869308746e04347868e04bc1a48d7c8ba7286c69a45c7870a53da2dad05d062e414a1c3c387220116568328db3062e41522bac4272cf515ce2b986971ea115ce0e286971f1515ae6ff8d0b1c06155e1a389f08aa345cc5a443cb879604ba29ac6dd1fc114960ee812087eb110484783f489ef348c2608d1e89cf0a5c50744df9d1234a406f8e10856f36247e480e11be101fe0b7807f0bb213a4396830d227a175c2398227056e185430240bd8faa02f226bc8cb052e236a1f4c0a70f55053e0d885a303f9000e75f8ef91dea3ab40018e8c824307ec090814f26fe47520a7c1fb09d6137c27381fd110a21e42ce84d7029e05440b083e909ee0fb42ab84ab21e113de27b81fb029e05540b084eb09be139c0fe888502a202d440888790ae615d409086c307ba55a227bc3e903fa15d42b981fb029e13ac0aa80b51022048425288b707da237429243e989ce053c0fd815509d6137c0fe8885016a204443c8575024208d439982bb004a0fa20a7c1fb09d6137c27381fd110a21e42ba812109ee123c0ae814f07d32f54517414f89ee053c26f84eb09ce07f443c848f03f6057405a88850b3a035c8e883dd0e3a3bf20a7c1fb09ee057424784df09d6139c0fe88790b3a15cc090881b029e089c590414f83f613dc0fe815d091e137c27584e710f202d426b9277110a04840a783e90d2e55ea1f4c67f1de23a4c75a8f09144a3a8a0a7cefd0d321a5c295922d07d25a140a744f783f602d40fe85730aea048427b8551094a09cc00583ed0a4a14d22a8c4f703f613ac26f84e703fa221443c859d0ae615d4090855117aa064c255966900161c74677455183fa15d42b981fb09ee02d440884eb0aa1155e00c83ed26a6129c8784551829a15bc0c984ab10de206443e44f783f602d440884eb09be139c0fe888510f216742ba8121119a11c4235814302821b0c2a884f707ba1c740af8679145e3afc77c8ead1d1a165c0e780030d2a3bd22a8c1fb016a04842a885258a9a14941184551824214d611a8525804a0aea27bc0b50d861b5a268c9a5156e28748958ac089973bc49ae8f6889933bdc77c85ef1d7d0636437818c892f4ff482844499106229a223d16b025d0ac615282b11439101614b8a2a87d323d433b8a290b662af2004c00900010f666918e4b062e39521e9c8971ad10df650384f286933f8c18b8fe685c7111c3df8112848b077c1cd41eb94561ac44c4409d813a0df20ebc951032f2ccc06d896082c70d2409740f98f2a125c8f8408d87a604ba02dd47b025d00b6376871c8013298459385f31639001e0b18009005a05540a6879d000e18943068619001200b426080010bd6016c45c8a7115fa2c8c2928567011a07ac41384d080b7000402d8a6f17622c745d2838129a9016e02d8b1117ce065c3e1405b89960002016caff12121eec89c89028013001c004879f09820f5c09790e500b500260b18007001200b41c383d3025e016e3dd8903062e2d02016c0070c4a00240b18619000218342f5951f005a0c541ec89090996240a004c00702c600241c383d3025e016c07c81e70d3503e60f383e9062e2d6a02dc163000e0e1c1e9812f143e1834522819706ca186400085eb03ae0b8c22484cb0a022cf2004c163000e1864000860d0c4a17aca8f802d062a0f6402d89b116222ec43598567032e28c427b8199101e1fd486f87f30f224de42e3824500121a9c15487f10ce22a4a02dc05b14de2c9c27b961480b7037c07c856b00b503e626583e880b7016c07c8b1d0e7a244426682a90ade2dd21ecc74d117229c434d84f7100900b609790e507b2287c52283a30ace065c016869b2c361e9cac44163800e1864000860d0c4a17ac4c58205080a058c2648a6f099713dc02d95f68993016c07096b117ad) (ReplayFast.packedGroup 6 0x9d414b87d907920724569825504ae18cc5ff8ae0815b073c056818d01c609d60fe8087037a3a3477b82bd052e140c77294ed0eee20842c9856704463be2071c08703a22aec0e780630faa2ad441188030e92063402f80ad03fa1c0c05a80af014e09d470f80e3044a3be410e84cd1d3d09d605f8733143a031c3c88ab6831b073c05681fd010e018c05a80af048613241128223031a387c7728a1d018e07e42f38ab6815b021c03187d5039e074405385850fb202b402f824315762ad4411847f1d1a3ab43fc87d112460dd41a9835504e902b60438063039e02b417bcb0912f902b67468efd1dde184c30081ab0a123bd40568ef884672694310915283a3123c4a084c4839f094c0de806303ce072675682831d9d021e26f808703920744043830105ee3a54484825305063a62043c39d039e1884043833f1d7d073e11981ce873b08cc02f82411a5d08ce17b81d1046634b41ce87bb04a60a0c698423385ee074404385dd0c26181c4c59627046517760e894f305ee255c75a82531225137e04386971d910e764f28301860207140e48e8886030744b1f8e9685ef0bdc0e894f30d2e021a113c80d2c310746043937d0386074410e8253044d07460438a2f03a2073c30f93068387070c0e8cc4718920c0404341c3810e070c0e8937d145d0746a6380868387021c0e181fd0c2a073e120805e8387018c043821d0a66086c92781c303a2087c0e0801904ae19343ec88bd09be08f458281cf0e0e34d4627895a83a3070c10d821d09be0e540e7839d1a69070e9be8087810e074458d81c31d42177494382048bbb021c0e881c31d422c6c2ee81cba50e07ea0e1c1cb03863a3a2eec7d900c50e7613d85dc83a30e74129806303ce07421cec08704a60e742f881cb1d320a0c17b8e948be33b4403181e729f90e7648481cb1205021e76080871d2e071c7448253010e3b0474b81c71d120bdc62f4087810e094c1ce4087963601946238c4926f613841ce824f002203d4043853c873b3adc41281d104f6086c75d42f783ce018a114c39d0c51089e11389c683a3271c113886903a219f41418e1483a321a44e3934d18be074406f8b1883a34df40e894fd120507460e8937d045221ec2f88283159a0bdc0de45f19d0e07c4759931b05ee17c4314c62900bd21ee43d80dd1b9121ee14180dd12a921a64e38c5f044e38644348c4d1896037c69882f71d9d21a606e8dcc8bbb08742ee806523aa018a2eece191d6e037c698445f88be177242bc55f00bd1b5e2ac86d6908b10fc11e907714a21fec40182a314321d248af90a1022a4f8a414c621104e252c0218041148210ca413c621129650bc04083bd08da203240ec463190905e606390d3241205e236cc0a7016a02bc36c8b6890330d0c2eb812e8cdb064c3364815892a04444b7481387a224ea403c445254920164a083d109891fce1ac80888f6b0cac2194485890a1ed2384c07b0e12057a3f2c80d2d2210ca385c05f0abe1c2a3f0c49b0f93064c46647c383261eaa3d6c79d129e1eaa359c5410d651e9e2ed805e8f430c5c0b14791929650423bcc5a900bd1d868d6805e8ebb0b7433c88890cca113434e47538faa05ca3a6c24700bd1ab63d687af14321d1409586ad01d51cf645482c7081246c2385c3cd0def252c1a146eb8a821f842af445b847a116a36bc309068519de2a083428c97252c1e0449f80be0b26121864a830f050424d86ea80bf061c02f88f5093e19dc21f82c90dae0a9433f8aea8daf0b2433b805f11ea061c35389628d8f0f9c17146bf85ba252c09746b385ae229a33fc11d00ee08f4485449f830e19dc164811d00be23d4ada8a4b16122ba49358bec860f04bc9e7834480bf19dc02f81912216009413980fb060e0b240c3849f08764ab43ab8a19224e1eb454e917d17f1127e0c38bef1712593c5f6430795c6017a0c3c05f028224a424f842707da19fc0c88273060e061a33fc8f50cee19fc02f81410f3a03ec47a849f07ce2e7c84187fb143210dc95682c88d5b029c4e6449f80be24a4473849f11ea19dc33fc2c9171a4e1c55e449f8932017c0a0892b12921e7451f8191173e19dc47a90830fee1fec8938a19093e0d761ae80ca893f03ec4948a07059224a402f8a9d023a2eb454f867905ba0c2c39c408992960ef202fc0890cfe2eac02f88f5093e0b2464c86768cff017c47a8089093e1ab433f82c88d5b127c153805f11ea21ec24f469f890e485a2b9c5731b4914de104875c885310a429b41ed829a07b232ec46b138910162028a1c831b06840c644e789ce278a13cc07504f117fe0d087c88ac340d41c543df8e261f9207cc5af01f1080624c8200870f18dc2ff419b8906066a1a5c04d070d043e009810e860723bc18141a9833a06a218ac31507bd0bce18a82f285f30c5417c42f5862a0bd2097c34b025d0d0e1a1812e868b0d1409742ed85da04ba1e2c3c5025d0f361e6812e86630cc40974333866604ba172c2e5025d0ba6174812e866b0cd4097432b865604ba193c327025d0c96192812e86470c8c097455f8ac204ba175c2eb025d0b9e173812e85df0bbc09745598ab204ba196c32d025d0d061a0812e889b157c097433b867604ba194c329025d0ce619c812e867f0cfc097432f865e04ba19ec33d025d0cde19b812e888b1114097430b861604ba184c309025d)))) (q (q (ReplayFast.packedGroup 6 0x26c45b8029048e1f549dd806f046e1764a23811125760d8c9a8800286c710bc21083070c12058a0eac0cd03264eec1238d10832f010c32e418b824e033423a80a30f3e064c4a4412781e2033412385db046e01bc09340b181ae02c20b0c60f2c0503361c680cd034204941d940cd819a06440b08ac6819b065c06641578faa16c2066c10d0222055c058838d024a109c0a084ab019a21bc0d184dd033e067430d81350102035c915823903161c740ac81d50d9211e495d857b0be1055e058838d024a185442080cd140d02c60ab8247016109be30f8c34816302c4137802307ba055c065838d024a1bb43278699004605040bf821907aa31fc09c8efc84df032c0cbc155108205860d189c682af032c058838d084e0504255815702aa012442081610292067427584ef2bb608c40cb83790bb21ada0cbc4eb00420d8c272962f1159055e06580b1071a049401181fb009e055c1ee819702fe018a0cbc19703f5055e06581fb1316013c1c6812500c605fc12c81570c32065e0408a1482af187c13740cb871a04944fd81a1158e210405880a3071a04940788427028212ac0c5815908f219340658157048e0f747048e5301b61bb46d6415782ae09ba065c38d084e050405880a30956062c0ac847901e219340d08ac7024a032c12383dd0dda193c42081968ddb010c04040cb8342210456380b101460e34218842f084e1084065804303b61ce2065ca1307ba1864102804f01961ce2058c38d024a03c421384ab0162068c503864d0401055e0ab827b0dd902c6058838d024a18541ae8a068ddb5a4c6fe41579c723f2406e8df081630d740a080b103161bb40ab838d024a281a376c1410162062c0c88155071a04940788431085e109c210824706ba1e2408682470956020439c93d1033a06840ea8239026a1c7437683890be31a5c2f8478980a212ac39c93d1033a06840ea8239026a1c74376875e8e67054c34cc1d70cbe189e13e8cce81630e340bf80b10342271a1c6d5832b960e32300cfc504f63f621c6caef2b0604340848601071917c64538449047e09f413d8d6f1f390e36084810d0c4e2bbcac1838d0be2560c3c7846f2ac6560c25582110536068c24f86970d322f343e0827b02d5127e00e88d51196127c435438d821204343138aef02b20554ab195830e661e241c6819d034204d21c6c38d2b051e263c4878f833a0a6a3c4c20b01ae086414d813903aa0f740a084ab0f0216744f7943d08f11cce084810d15de17c4ac1467d8abe0f3435f464f87ba057a319c71d05ba426a2dac5b5114d187e30f8e648c4f0434313462f9f6a3c8c6ba8f5f038a49ca313d583124e18560d181a1186a185430fc27d04f63e8230ac1a30342399461a46079bfa3d14826933b208d0ade799827b056d180612385f182ae0a6a0cbc075032e197c13d85dd9c6e036c6f745d59282110c17c45b780a2135429f81650612044c17c45939ca239342f68e4e8adb18341db83148acf229c09792392d1d02e64a583cb0fe6086405c455783c607cc3c0451b86a20dc441587d105fa20bca7d812e815b1c6c05644fd9282252c1834027804e017a26fcb9b153a2d1a1bbc0432c31053e1bb86bc806700cc0a744cd898616dc4a044c99132221a1c9c3ed08da11c44598028871f16bc3308c3686ab118c23991f08603088c0fe42fba9f22c345a440ad848e112c1eb855f0c5e18b42b885d50efa1a74ad180ad0b710af6184812e846722d4313805e805f00bc9b541cf87ba000a0e4c421085e0d0a0dec2dd0685038e29680b6815b14541a140039dfa038c1198ead0006021c0de80ad0eda437c34b923704264a1c77c87ab1076572c70f40ad84663a3405685a11ddd06f60568697039d06363a380e68007038c75681bd04fa000c75f8ee5031a085c77c418d84663a340568eef01c606ac3b68ead0a36083c74f40038466038c0c68ead037a08ec0fe81fb03921f5485882bd0e3a09f4a6880030a4a57ca15ec2331d1a02b47778509007e06f435c829883930634121805e815b08cc07180ad039209d60fe839303f5072605687d503921e2439b80ad06ca08cc74680e31d5a06cc6e941c9815a038c75681bd03920e4c6e9809103b215b413e82751df1072615e8ef6815b072407182331d1a3c1469c8031015a07f477b850305f61db486f82bd81c63ab40de9379012609f470f82151dc902b60e48f051a72038c1198e8d1d5a02b40fb8dd301b6387c1088e9f2336086477c41c9815a08cc0718ead037a0d5409a8dd3039209f477286e7192e34e406d82151c3d07261aa823301c604d477a824700be0af462b8c590f020e3c17488051dfa1c7416e867907920c04377875f01c606f40e481a309e10c060718ead060206f21e4c30b101a04ba1aac24703ee3bdc02f8ef50bda3be40718ead037a085c180c27d1dc90af61198e8d09fa06f42a382bd009a07dc77b87d502e60bd428c83ef1df61aec327878e857b038c1198e8d1d5a04d46e9851526721dcc3a882bd06ca14a215ec2331d1a00dc0b982f300a2011c1f78e5d1a7201e4083409593820252119c0ad03e608ca13ac2171dc908ce07181bd0f5609640e441cf9dea34e42ab8eee831b091c05640e3815a079410682471dee3be402f8efd0bda1a5c77a40ad9d7e021c0568233037a021c031824300be1f5405681cf014e) (q (ReplayFast.packedGroup 6 0x141d785e70e3a158c2e5409d870a07f40fd86030dfa25f413c809d07ba00141ca83e7094e26ea1bcc2a300a60e1400a832f06f2176c29281fd03f6145430186fd12fa09e404e83dd2cfe124c04584a70f2a195c5b9815122ad176e1bc827d0546014c1c28033002a0cc419982470432084c1ee83af0bce158c2b2871d0b97126c0fc80cd0966560c45d8c19024a270a2b2cf231aea3efc7168f5f00620164042456389ba004c1fccb0922010de613e82a300a60e140198015065e0fe41bc84dd002644048bf84d686f3014c1c2824707ba017c1518015066205bc09a804d069a064c1bc454d856200721a6c24706920d321bcceaf1d6217b4759416f86f207dc28a824707ba0a8c01980150646014c60c816f0b62126c4b78141164207e20b7c515048e0a8c2ce957302720d240b781f887f3014c1c2801506620cbc29281fd03f608d41188cf9102214544be804d00d649dc0899157298a3e647918fc125ca3efa13cc5151629074e13e81c38ac635142e58f2082fb30644b7849b027100ce0be801506620ccc0298033032609e20bec01506620ccc029803304f2014c00a8331066600cc40480b30c4a0d2460281c306460cbc0e9820d042e15d4259838507ba48ac38e868f0d1206a4219817d024a270c24d896e8693082c06b838507b9074e00a83310666014c0198809016618946028323065e074c10482b903021c74344878108661a6c1ee41d3802a0cc41998053006620240598625064608e425981a103ca076c0e983dd05d200a4437807283a70f0c915871d0d1e0d52019c1c3002a0c8c0cf8033048e08441098207041e074c259856502820f7439883c31386118c4b7428f87860f720e9c033002a0c8c10382130422091c0e1856507ba0f0c23184750f9100ce00a83310666014c30e8053002a0ccc19881d3051e0c6c584834b12fa00ca18dc34906350a3e0298015065e0ccc191833103860a3a0e9c053002a0ccc19881c306460cbc02f82410c36074c1478f3083a7014c00a832f06460ccc198805f0482186c0e181d3051e36020e9c053002a0cbc19983230662070c02f82410c36074c7f8828f981a1a3c344826d08660a3c07a824e8387070c2ed83f9002a0c8c2a682110426081c1078565107e0f741e1847318a207dc45e813904aa09ba2b2c053070b1f541c281348a9b070c2ed83f900a20054198833300a624fc6068811107e15340cf8051002a0cbc9528109140e171c03785648a9b018c98381090a99070e2ed83f900a6091c0e1461d9806186e6578c6503a6302a2b2c6890ac9176e1fc80150662014c19982788acb014400a8323065e10cc2e6846108da11c48f882d112921c741ee92bb0bce137436143f980a20054198833300a605541fc88090326033410481351612171a1fcc1550296014402983f9040a20542e343f9841e150a13ccf6b04f254921c1c207026907ae0f58a26821f0f9c95d8a4080ff081428a861b118a0bca00ac10f0706159400a80530d6e0bcc2d18204802b159400a838326a2043c029807f07f2013405786ff09ba168c0fe85db10da0554b2c45db809a176c2cd83cf83260f3a2cdc47502861b0a1fcc565002a0e0c9a8810f00a6081428a861902e6011c0288dc10f56035c0c9407f892a159400a838326a2043c029851912d60fe437f817312de251451d862306360b4c0a0859b0c32370403f8221043a3ccc40481f88acb091c0874543819a064a1c1c10f00a6091c49f410f802a014c18a883d0faa0e141c1893f026a0684104820b041a54b491d842f2b06020c2788051085e560c3e1408383264e3200ac0530d2a14541c286ff05e605cc0098443021e1304247805112de11d404189390c064ccc0f4808b0029020e24786950a2a1bfc1c2817300a225bc23a82f30886043c26090d9008e004c007800d0046150c041869100be05cc1798443021e1bfc023802300a61a64179920102e6011c009861b04760854448875303f2367a2a1c4c10886370453b861d03ca017c0f4808b078602dc00a842d19364e6c2b2869903f219ac10787090a861d4c6ba8d23221235a23a9c0792c6226cc4c4884b13491c267058e5501b636c234cc5470e111a5602986950d3214644b582730dfe04d43d581a10982081c104820b041a1884448866b03f21a4405946ff809a1d4a34cc0250d311ade02687d505e91a6634a862100a61a643ea8023026a082410586b709821be612485d28d6f008c31082490cd51a6634a8621048e4f0402981e905ea31dc009804d115e324c09a84c1040e0824105866b016607e234ac053127e0814026817305ea14649e0464d86a2427c34a83708c3705cc02689ea8c1f17b45894609aa8e417c02f45f181be36c228ecab31f25029627880a48217006408584f28a0b05b4461822a831710cc23c86f9031510ae1e6805e80a7014c305432182de1bfc10a820f1181014e190848b0a3a014c2ea842b05f2204c1e8826318a614140ce86890d2e0f243ea84f28aff1564274444993660a5c4d244078a8e01ec6c28af914e10c861908193028227d2190c7d504c61eaa18ec31d080e0c82215c26504c645621d9c5370e390e36312805e86f30444a03436387ae017a12ec8a704ba08fc13e844884bb35bc7db41d59f2a09744bb418b8c7615fa093c18b024e03c42158427034203340ea81550092) (ReplayFast.packedGroup 6 0x19aa13cc007002a0f4428a83d7065e09e40ee917f0b6109e602980150666001c1e883d702420bb414d848f004614540fd9201102a16c413c8477028a13ac1be8321049207ec177820f042219aa177cc451bfa41346cf8f811e8a466c7d8429b89821b9a0a8c1e500c5048600a800707a2043c247851507960f5c252832f00a625f43ec81f7015e0bbc9878121053653140a890d8821f14541f3897d021d01be03795ce85ef436c4b742ef92fa05540a681ed21b21b2cb4142b187c2036c3c6429b87ce27ccb41428f9206183c00041bf849e09ba0b7c38313d505a6373894f1029049e7138d5501b6377204ec5712ae5020e4978d4101b6388a035c495010500ce0a0881480131ce40c94007802a0cc4191832f00a601ac0d0809d024e24fc00480070a2a1f64a03810f00c6117c0c980d702fe0f74219861909b5001e0938053002a0ccc198806b0012087449f83b10442089405f809d03b600cc19782050466029c026942502d222f409c83cd000e314c0b780d9080a006402b81bf116e14443df41bf8276109438381f90f06335463e87dd19ad05be11081a110e20a6c1f6858082d3014c0938205009a0054198806b00120894119822103b606840198323065e11bc0df846908de08cc00e82b10a92017c1e680d90d121efa089c2970f2d00260298127127e027403581db034200cc00a83330226171c880820500120f740518169043e088c30685d90e2a20e4638930703f2511c66f800a82d301ac0298127127e00241ee809d002a00cc08991010a32171c0ed81a106620c8c199832f046605bc0b4821b0e2a0aec0dfc6890e7105a60298015065e0ccc03581270066027449f81132202146400483dd02de076c0d0816882df068442f400980a6049c04e8015006601ac49f81130b8e081405391010a320cc419182d7079a017c0b783c3046600241a7847306aa04e438e82f705460ae414b8405157625e44d2416f802a02740298127127e00cc035811303b6068419982230bce05a641c81f90326037e75d8d3501be3872089c323066601341778051040a37040898c190c320f744f583c30d9e088c2f388bb03f208aa093c09d00d6005419182470416083409382ef05d2044c147412780d608341058209040e078c12381db034200541918333107205bc1ee812708ee13c446081930e0e0e3c40d4127832630c204ec06b03b607740d08033002a0c8c199832f00a60bac17682e5013a049c1ee816903c60824105834d02df0f0c0c98c5082d30054172812707ba014c1978333006601ac0ee81db05d60bb404e81a1092a166c0b4896f107e4a920b4c0150662014c1978333006601ac0ee81db05d60bb4172809d0fb208cc0d0812707ba166c24a83e706464a9441f88cd03261a0439c4127802a0b9417682eb00d600cc198832306660cbc0298247079a17ac0ee81db013a068424a8127040a042c30c8029063618146e080d1044207e43034127824e07740d0816909d205bc2dc853e82df12540ed81dd18ce314c00f41698cb64a92093c2470fb208cc0ee8169024e1bbc1c392a482d311a40ed81dd034208740b489a30c761b1a0b4c4e90cf614fa093c24703b607740d08839046e049c27481bf02d1049e23489a30d5e18ec09387b8813b06841068223044a15ec41c809d0c0618342ec85d1040a4c1c0fc814d02aa337c4d19412813b0f742f285e709d207e4115809d0c6e4a9204ec4a707ce22dc3eb406b9612014c1c2809d02de01ac00a833106660d241238213042e0f742f380cf0ac60de409a804d284a20e41ca871d186e064c3f08255138d0e567c085652096391c6cf881f1e890de6029838507ba0ebc1a4816f002a0ccc0fb8279280e30642e9849b1176064a1a4c1fd12fa07ea0b7d2d1276e180c0fe409d80d6014c1c2803305ae027411d824702de02fc1a48379072a145409a80a701ce1d043a287d10ffa1c645688a2715ba1e0c2419206872b0de4029809d048e05bc1a4838525760d2c3e1437980a60e1404e824707ba05bc06a8349002a017c019806b065e0de40b4c19302d10de646888cb06f223520b7c053070a027412383dd00be00cc035801506460cbc1e1816f09ba234446588d502260de68bf847f09ae2f420b7c0150646014c1c2809d048e0f741e1847508c61a6cab993c7065e05bc08982ed254a20fc466824b832607ae2dc873882df05bc11c80150646014c1c2809d048e0f741e18475069e118c34d84a700be00cc11d833106660cbc16b84f50a2a1464175813506aa029c17b824b0e3a0ae4379801d086604540c988cd01f610d40f582972afd092e2a790690d7628f47ab8e571f22092c83542f795ca2b4c395871882df00541918053070a027412383dd078611cc02f806b0662083c0b785150a320d5409c8235a08e41342f6904a82df00541918053070a027412383dd078611d4107811305da0d341e7411388ea118c95d834b12dd027602981fb05ee07f2035c053070a005419782a306f202740b7852503fa07ec11a823119f2204428a897d00d6044c86c94c5000905be019837900a60e1412383dd02de2644915854c82df091c019805302de0d242a6416f8546027424d8053070a091c1ee8015064608e41e1819f08e611d40b7813523e2013441f834d0f9102761bc82a300a60e14019801506660274123821907ba))) (q (ReplayFast.packedGroup 6 0x2b678691f080ff02b4003801500a6149407a88e100fe0f9c1f582f90afd01fe0298033000e005405680f502a608c4778868d18f2149447085b904ea076c03f82f92cb20b8c0a4407f800e005405680f511c2014c2928231006601fc0a98ef10d1a15642af82e501f21c740e581208463001c00a80ad01ea014c29288e10b72233c19c932d07ce089c34b8cf282a7014c13a8007043a05240329619067105263ea8a1281eb02b4003801500a61494880817307ce15642af80f5033e16e434b885519e61e9207acf050066014c29540ad8066001c0298047046a14aa03fc007002a014c29280f523ae05240268051040a01fc17480ad0b6101fe094807f09120bca094c44b02510526225800700a6149400a80f50b720094252814902e60be413a879f2b520f9c0ed80b70d1a14bc51a886f13424d943df92c08293001c8eb80530a4a005407a8559015a13a40a4910113d616ec329810a8293112c00381298d2e56a2085c155134103d60d083490d2e20ca035c5d713d500ce0298525000e0054094829b19f208c40ed806b04521f64085803301e9042e2dc87eb09520484590961d0b6e306207ac23703f2327415b815280d7014c2928007002a0a6c67c806b0faa508c37f80070ab2074c3eb84e881a349dc279406b806604a414d823103b608dc67c8007002a014c29280f501a20c940a4849505da042c01485b900d20f9c85a87bf08d601aa0a4c007064a0054029820502920144a0390c701b201a42dc8559182a314c7654149800e005407a845f148220741dd80d90b721efa068c053040a00cc094829b0462076c11b8007002a052417980d10b5214c405b42b7964a3f620a4c007002a04a414d82370462076c019840301eb107419a80d107f602c43d540d185e60be486392608163110c0c9403382520a6c11881db046e33e4003801500a6149425580b101a205043ce849102fe03d40a483350dfe00cc17941498f3a001c00a82290fb225bc24a82f305b903d63ce8007002a014c07a910105e60134023820512de290424d85b10bd60adc15e8121003a054c0a4800700a62c942a542b7800e0b7c0298205256e0c943098879086618f415b40f587ce125486c896f0fb2270c1d380f504510a6e0948b090397014c1a481db000e0054292829b039601343ea91008537014c1a481a1000e0054023932d24ee0be488082290fd60cdc3ea89ed0b520a6c25282b38b7220341be429b8452011c00a86090b721c7432e84a90dde1d7a13cc5b90cb9072e0038053040a07ec3ec8221142503d607a92b708a904a60038053046a04a413c80530436072a13cc053000e08d4094821b0692005413a8173088a07ec29281d321b609e4147c533057909e61f3819f09d218d49a69598846b013402381bf83f608745094129825206fc02981fb043a001c9c1865e837f001c0df81d382aa000a0dfc7d5000e005486d91010dfe11140cf80530a4a23fc2999383057904a62a682a3000e0054029852510220504066873102520704151853b0e0e00740a4c2a505662b02094c1410f3a12ac0cf846508de306417b804d0dfe509431b886f088a14f427441218e5a213200ac5150a1e08a2003c0150662001c1eb805f024206fc26081d31d86074c00381bf098212e40a482d1024200541eb805f07960cc402982350a9a04a211ac2730046041402888dd09ba2c241a5412984760a3c6478209026a029c11a8129057508d601282ee82ef017c67e956f02ee2adc4de8ad883a7001c0df84c10292048400a833100a6074c0b582350432083458f854d1d563ba47738e9d2bda387211ac053024205ac00381bf0982052400a83330e0607f456382250a9a037a0b5c21706010526090801506620ccc029814903a6202410b816a83a7084c2aa416b90121f040b5820d03a5052600a800707ae017c0df84c102420cc419980530626001c0df84c1024200541eb805f0662014c0a481fd04363b4c2a480250491052600381bf0982048400a83d700be0cc4107820702921c140f8827d1599052600381bf0982083c0298121040e04d40268149002a1294191832f138e01bc5828432837f048400a800707ae017c1988333065e014c0df823504f202cc10782070166153c30f8257160a1a7213cc235042602ca11ac05f116a07f410f8808837f09e40908015000e0f5c02f83cb07a21294198832f00a6123c26381bf0a4a081445a86d1009a05540a6829b004a42fc85641bf837e08d2177c405027607e4268969f052e2b6214dd4d718e108d60908015000e0f5c02f8331065e0094add81f9057608d20dfc217041a0054191832f000e129424784c707a20f2c13c8053024204d421c83d7029a00942bc85cd215a13840df80f504dd09e614d8015065e001c1f6842702420f5c02f833106460ccc02995bb04f2081438188b503fa270c112821f00e509e61f38425084e048400a800707ae017c198832306660cbc1778279009a02bc1a584dd0e2a085410c87051a4a07e2177c46f084a4f4c107821303f21c1214dc121002a001c1eb805f06620ccc02982410c360a6c107820704261c140f8827d0a9d0a6e00a805306660cc40594279824200541998053148204d402881a103b61eda090c007004a09e42e3800f000e048401180150796003406c83d1280e1eac2608333091e25bc0118249188a) (q (ReplayFast.packedGroup 6 0xc5c7f8415395760fcc55c4149943a2aecb0289a48243014c4d3410b88c211b41cc40d192820d12019c033073502e616e86d681432a5c2d4803380a60812017c4990faa167c1ad4021995630b406e8c20801f001c0298033048e003c0178215041602b425280a101a2250417380b91bb61f54a1781350b3e042c15e812f08460c2c06c802104020484442863f04923ff44b482831f59042e0508033005e082c0568247001e03442458697102503e65f18a09051a2a02068c05301a20be428a87d50269034602f8053094a02fc00382d707ce0bc422186ff026a167c07c862102be01e443585b90f7e044406840f99a921d0c03d85470f8e0c72050c0ad006600bc105800f000e014c050817305ea145428c85bb021604d2050c0ad094a00cc017820b042a003c123800700a6250407c848f1bb6130ca178153025e0c1c1f3814901b2025c050813482931a1c3df40a187ce0514050814882a7108c18580d9012e0514050813508f243bc3648c9b29ed052623c86c92d0503e6017800712960eec23a80ad1282118c26284c301aa003c040812f09fa205405681550d1a2682056c0f50d2e001c019802f0416085405680f5048e017c07c81f7032600d6066803481eb00cc017820b042a001c03f40ad800e000a04acf511f16071c82e402f800e0254108800f015a020402980070066003c0178095015a091c9b98017003620e410482b90292054c07a871d04633d447c58e53099e3ef20a9c05f000e014c8f181350e3a1f542eb4149815a00cc0298007048e017c0178095001e4dcc3108337002e006c41c82b9041212ac0a4823123c50526003851503ee03d493b816d0e3a03a612a8bfc815b0254017800f0066091c00380e90292054c11c82350572000c2558053026a001c0c080ad0a1e233c05787d50dfe055438a83252c421a0c21940ad8a1e068c2728bfd016e0b74343871d0d1a0c942e680ac846b001c108c1930005054e003814901d2143c04a800f0066091c0d081dd03b608240f1883924ee064c63f8efd0f3630ca0a4c02f006607940fb800700a6057c68c8ccf039615cc04940e9805e00cc003805301d207dc0f2815f2d2a346466781cb012743ac04980911b7d03a6019802f000e091c02f800f01d202540af859323c6036c3f1800303c61f540aa82392202052415c81928293231438e40e9829200cc0178053000e091c02f969501d2025427a82e70c9e164c06d87e303c6054c1088fbb1f12133c7a742118bda3d2c2f18f8482a7001c0298fb91f0e133c7a64149806600bc0298007048e017cb4a80950476057c2c9807901b61f8c0f1823905462694a4d89ae81d3003c00380e8812b003c003809501d30f041df864b2a261074187836105ea05cc26e8519122d02560038dbb094a00bc0078033048e017c003805301d208e40f281e30292054c04a815f039607146d441cb9c52036c6f0415388a61294b4a905b1e9641648cf8003097e08440404149805e03a411c803303c60794123805f000e05240a9952926e6197a0a9c2a50039052601780330476001c0298ab7143a269406381671c5238947288e4f07024daa074c02f006608ec0038053054608240748149156e28740a989a481d303a40a4c053000e00cc007802f094a091c02f844b0ae6057c0a481cb010208c61188211846a339c1084235838e3204108423198da0846344880c83970ce49968687218a58620a4c8331ea23e2c83195a9265a071c8cf8c9720b103a60198209054600bc11d800700a605240e589892132031c39f80e71c5238947288e2b233603a20e5c03304120a8c017824700be08ec003805302a6072c3d492f9004a28b20e5c2a3294a475c2024153a132031c39f80e71c5238947288e2b233643a20a4ca23004a475c56d884b15b103c60128a04805f00cc01781f7040e083c123805f000e03e428780f081f330a4a94827d1f723edc2f68fba81e300bc3ea800f07f101fe5ef8004805f00cc103820f0422003c00393830e65003e0198007009a011c0078211041e081c399402b82be189c0eb400f801e011c003805302be15cc34b8007008e057c0298f511f1600bc831400f80a2011c02680330476001c029807f103a003c17486d314ce05040af80f1001e01443698141009a1f0a007c013001e00340158495110103c60128752805701340198053000e091c03f8047001e003411d802b23ae008c012805f03f203c435f80d909a2075c14b840515da2b4c56c895f15c103c63a9815e80570144026803300a6001c1238c19008e03c417985150a32057c09a88bd076600aa078c04d00a200cc12387ab008e03c44a5864f0056064c01ac45f103a3064520814108f2126cb05817c805700ac0038053006903c6003804705ba04ba01acf511f1600d482e407f808e5a52019c00700a600cc03f80f1008e08d440440f198a6001c03f8229002a014c29280f101f2302447087ea81f3001c029852500fe08a40a480f501f200542dc868911c218b445640f981f2001c0a48015119e1f9207cd625029103c6003807f0452052407a8015119e014c292819f00ca054c27080f928aa03c40fd82750b6218b439789c281e3233c07c806528aa067c0784153a6f60526003807f045200cc0298809037e06e493640f18fb222ac07880d081f3014c1f683e711560d2207ac5af0bad) (ReplayFast.packedGroup 6 0x4a41c481570d2e001401787d50a1607ac0f280e9001e14b405280e312721fca074c7d5000a03a40a341eb8faa07ac9b9800525cd07ae3ea82d3000a00bc24c91ef0732051c0858c5103260dfc6e0862106820cb402181ea87131f54002805304c6051a0abc69702ae15c428587d507120b4c396852d0b4e1c0444286910c82088c12981fa8713142c10b838682af1de4285834d000a0e242758157001e25c492043898ef2142c24c834d000a0e2423986b502ae003c1cc43898a16167c2be43878d2e185443a43859fee0e2c35d8ff28707132401443818086006c040437f828225341ad879c86f700148b24379800a1e8a1b0c4a50952023a02fc74d000a1f5402f4245800a014c122435b830603321a6c5af000a0d342ab89c9024204d41aac20d001d0d362d780050faa00ca1a5c941068500163ea8004867302cc19ac1b902c50cbe943808118822032192c30b02c502862f58d6080bf028402f40e38bd6038a016c5eb005900d62f5803480d717ac03541778bd605da0b7c5eb02dd05f62f5817c82c3058402f41578bd6055a191c6eb00bd02de2f580b6864317ac41e41e98bd607a218ec67d00bd0c6e2f583dc839f17ac0e741398bd604e218bc5eb0c9d080e2f58202862b17ac4f543138bd6103a117c5eb045d0a462f58290860317ac45642f98bd62922178c84f00bd0bbe2f58428827b04f402f42ed95e2017a0d6c1ad00bd0ba62f5853885cf17ac1d542e58bd638ea171c5cf00bd0b7e2f59682857b174402f42b78bd65002158c5eb21e10a16142805e853b21e402f429b8bd657ca146c29d00bd09e62f5956e84eb17aca19426b8bd64b1a123c5eb06fd08ae2f5942883f317aca0d41b58bd6507a0d9d39d00bd06962f5939a833f479402f41978e1e017a0c5c71b00bd049e30c805e814b17ac2f440918b46017a047c5eb0e39023625493b280730a5c1c5401b803616e44064005800a0f4431080050f3e017c01183c707a202340528039011e024403c8989134a26ac5958025136902460118365004a355468789bf1aea088410581f91e65023e05f805f00f6151c1208d490e9220dc6c085fd0416104201cc005004a00e4052818b011a00143cf805f00460f1c1e8800706ca049c048819700f6343c6d184f7006e168404795ea832f29dc6e0836503f20bbc0a1866b137e08246ba40a5800a008c1e384a50932001c26084bb129230ac16884710b5a167c05280398316001403180071856079404683d106ca1d540a180391a5a34dc0d285a10eea1cdc3b690df0eaa0d9413e81b31076174c10b8d0c8073345468e8d130072340a0a1c07900f6112205ec249057608aa052c0d90b2e006c2dc40918562149a046c00704c602f40fa85ad000a2904479808d097a0f443cf84a5093202940488069804a06740d7837d00d21412052c00704c602f42cf85ad033a16e4002808d098212f462d4091a56e02da046c007185607d403140058f5a098c0a181970f5a00140528499031604d40cf8193268e052c06681810ade02341468126811b04d41bd808d000e0d94195833f008606d423786331e9237747918f55012213ec86a41b586f60e244c6842507d64e0c13886f5130d067e0a181350b3e16b43d68005014a25240cf833d008609e20cfc0a5011a065c0c58143036a31fc0cf81a59a52384406d8dc4833f24e410a81391d25050e00382470f5a02940468499000e064c9a3814b019a06042b782090572088c0a18205033e1c746e0833f0465067e135891a828716bc0a14197800e067c0c98c2b0b3e16b40cb419f834a1eb40528275033e04d213ac94d0f5a03342b78181028212ac0c580a5093209d40a1c37b03ca050c146c2b904e109d63d680cd034a0824102418b800e198448d41439b820cf419581430315091e0a88c2a847340e45b6827d1f69065e24c819305a225243d68005014a001c11c8ef30b720b740cb8a0706161a5c0b14239814a0d940e1419f834a1e041b284ab0282033415c819f03871424933419f84e2001c6728b6d1f6a0e2414187110c7e400a002c01b002602040ce81a1033e068c052808d000e0d9411c81c3000a18bc05988e5050649cc80141c398a606840ce819f03460b740b1842f0846127c3e081c305062f3211cc697014a06740d084ef033e13741e2808d000e0d9400286150c5e091c49a8238848f001427591910473067c0d188e505063db46c48df12336401a11bc1af00a908d622685b88287308c61780dd196902963108499000e08dc18a8359073e161411a80a50286020c6884143846e029424c823505a21eac18a83b70286185455240a5846a126463f8007046e0c541ac839f0b5e02942b681390287085403140a5846e1264003831506b20e7c2d78271046a31fc05285e70271029624c8007046e0c541ac839f046a34440f287550b5e09c44a4814305a216b402f86f52a5a48ec45780a50b4a0c3405b840709ad08d624c8007046e0c541ac839f0b5e064c0a0879d019a060c11a82710dde1bd4a4e4235832605043ce80cd030612640038237062a0d641cf85af0b0a017c1b2800514ee37040fa81e5024e08d42a095b30472343c6ba8da3007300e40d9850926321cd211cc07909cd08d61b28709046a15142a385291c020c5c6874237800e16a405e824704c6081211acfb5117e35d2100cfe51b02))))) (q (q (q (ReplayFast.packedGroup 6 0x67e00b8baf153a2d3a0cdc005002e00cc5c893871581062e00b828d01c200cc20b93a6826718840af410b800a009c314853f06120c349a84017851a005a01cc079114d005e5848005026600cc085843f2002471c3fd87c70fee449c01c801716d6062c0028b6116ee00cc013819319622934001934927f62d942098189085504ce0028033021610fc80091c70ff6286401c8017050a293408c915f0039042e01c8017004e2dba01cc017004e00e4099810b17ed04ce013874d050a064c0438ae4821700cc00b802700722fa421d82ad0cfe2b9201cc0050066005c08e8dab087e40048e387f70ff628648af813300722b848948aec807301d418e8679032e236c56c875d245e09da00bc017006656d401c8297032e009c4ab8285032500e600b8039004e0a5c352911d15cd00e6019811d004e01dc11e83fd137a00e45f5843b054a242a00bc01d002e00e63a681970071005e002824d002e00cc00e8077004e241c257810b1139005e019801d00ee009c00b819b03261d341ce419b847a00cc03b802702162dc40cd86a10e79042e4228032802f00740198027002e02044578193021621140cdc02705522dc2085c23d0066009c0cd4017804e003400b8061033e064c085419f847a00cc01388390546066e16388530f62584c5b8418b8066055e422801c828f05744954039847a00e2090c49b125503c62118c1b19ca1e8467d405f828212ac0aa8f01116d00ce0028147051a017c09080f110061ecc01989a92c86273a019c14702420a3407888030f66017c01989b32c86275a0a8c00505ae182c3264033828e017c090828d01e21fdc89393bd0e9a048423f801d10e608f40194147800a017c09089dd027b208c094c7f7224e3baa03fc00513ba0a5c4fe405f80fe017c14289e8824f065c33c869d057e19543328c1905c606ca02fc12700be0a3450b405f80be26d4093c28500fd017e002807f00be0a144ff405f824208f4240807f0e9a0a144498033852e048441188030f6601fc162838b12ee0a8c003812700be1b640198000824301fc0138121050a2842090c027135e009c1468a0f13c6274c9de88610f660ab4273893682171d3404340e1800a120423f8b8e80ff0014013807f01c2278c4c789e9272e2772070c0270326038408540a5814a00ba085c74d004e021c4d740f1800a50e43f340e1804e064c03f80e10e9a021c39489b481c3009c0c9874d010e2622052c0270f4e02b203fc761004e064c0cb807f09ce255a03fc00500fe263c4ee9135139501fe0cb874d0ec2009c0c9808712ae0a5c4d94027891e067c013807f027a029407880a500fe04f4176802701c2009453e40e1804a01fc09e80a506c6009c54a8765143258ec5b340a5814a0d8c176807f027a00944cf818b145a18843a68af2814b0d8c17f807f018e0294a3f87df0ed6555a052c00500fe04f41b1802523fa27fa03fc00506c60bb4013807f14a62e1c8fe89dc80ff0d8c24782ed004e01fc52a89df023200945cd8b091726120c16c83f501f60a345cc847b168d01fe002836300fe47b4176874d131e01e40c58b0914ae066c16c8d8118de3f9203fc7df0ed6029403f895d14c501fe3ed87c706c60bfc176807e814b1f6c3e3836305fe0bb476a807f931e110403c8189299251e452b4067800e100202fcb6d071a2d32026c005009a0bd40b98519134100ce1b7877e805f0b74385402b82922afa010c62101020c2c1a1401b83724dec0b140058faa0294002801b00a6048401083a1068e03842b540218c42006c3ea802b000a014c1cd85ad014a250403388a680370014015802f094a1f5400d81a100be042c00780471272083401985ad0baa16e432e879d00fe0c9c010838307262c02010c10b00fe00ac02f8047000a1f5400d800f041a00cc2d685d5034200bc2dc8939094a029401083c8821700ac3ea80050916017c0a3804300360e6c2d6810b03b6068401784a500fe2504159407f8c42017e00d805f0faa0294002807f001e0e6c45381e506f60d1c0df8f150486269203fc7d5000a24e41068a1280cf0014015802f094a1f5403f401b8faa04d42d68005005600bc25280670c42250400d807f82160e040a3401b805618844a08005005e12940ab8047010227bc00d40678faa07ec052800500ce229c0ab80e30e65019e002815f0faa00ac245806700be0dec03d8989134a0094b188b2b055e26ac094835902ae0e62015c0670faa0014015849903260544628839900a6055c49c9591041a01fa0abc00f00a61f5410b822303f500ae02f834d005603a40a8c00f00ce1f540028193093231441cc402b869a017c047867906c2019c3ea800502ae064c24c87ad18a22524ad2839908e2014c49c81bd0cbe054401541bd80a207aa0abc7d5000a003c4b8870680cf06f4007805300ce1f541a6894d0046055c074877902d506f603387d5069a00141cd8779151a023c15c80cd028d019e3ea8067048a0014029812106fe051c704825906f21582033c7d5129a0dfc011835d0282055c3d682d30086019c2ff821703f5019e0528005015a1884040806703790b4e3ea80a5000a370410b80ad0b6907ae31083371149055e3ea85430f5904a63ea80a5000a0d9481d8dfb1f5a113c7a040e98dea023a071c219001d029605280050faa0e2409a803306aa0e6a052c779000a) (ReplayFast.packedGroup 6 0x43a17bc00505ed05be00b800502dd05f60be801687e70014a1143e78a36005a1f2d28f002d02de05b801682e700140b94321800a0c8400b41e9802e00140f4431b802e001418d417982f2005a164c2c9002d073e00b8005039d0f86002856685e7001417941398272005a1eec00510310f5e2f78016860f00141834317802e001418b43d1800a29ac00b4203802e001410142c38586005a1e7c00508f90c5600b800506290f360028a6d002d0c4e0028313002d0f262a78016845f08bc00b4291802e001414843c7800a576a1e2c8b1002d0c0600b800506010be617c801687731c9c00b42ef85de005a1dbc0050f250ecead880168763005c00284b685d30ba400b417b82f6005a1d7c00520010eb62c580168757304400b43a996f2005a03ec07d002d0e9689b8016873f1e1400b439d91c6005a173c017000a0b9a126c00504990e6e0028c6e8733001421c4395800a514400b42e5800a0b9400b4103800a040a1c9c0052d7d0e3e00286d0871b00141dc4389a44a005a1c1cea7002d0b7e00b800505bd0e060028c9686ff41bc00b42b7802e001415b437ba286005a158c017000a0ac21bcd251002d0d968c2801686330c6400b4363800a501a1aed2f9002d0a6e002829b002d0d661d4801686af572400b40a3800a028a1a6d559002d09e600b800504f10d1eab5801686830014a7b4275802e001413a426b802e00141354337800a5092123c247002d08ae00b8005045507e600281f9002d0cb600b800506ad06d600281b5002d007e002801e864f0e9400b4323a2b6005a0d2c017000a069218ed3b1002d0c163ad801685ff3b0c00b42fb802e00149ab42f5908e005a178c8c7002d0bb62df80168483090400b42438486005a171c5c1002d0b4e0028b62859f163400b42bd8b0e005a159c5ed002d0abe2f98016855b163c00b429d800a444c00b4295800a29e2147c00517210a360028ab4850b00144fc427f800a2f3a130c00517b109160028bda847b001452341eb800a27da0edc00514a506fe0028a72837b001443f41b3800a273a0d6c0051689067e0028b5e833700145c54197800a24620c5c5f5002d061e2fb801682d317e400b41618a8e005a0a9c005171d05460028be0829f00145104149800a2b5209fc00513b9049e00289fe81ff00144fe40fd800a264a062c5fb002d023e0478016814b17f400b4091819a061a019c00516c100be002841b0842064c0a083b8804f2fd432885590609005e0a880050066029421f80910c86053c1d68017005e031452b8a531616009c0c98003085629541a892fb0ff2127435293cb04fe1d340438148818b0294019843f029e4bec3fb906d002e04ec4ae86a52922030417d80910c8602940a78481006610fc97d87f921f61af424e83f304c214042b48367059d00be017801d000a005c013802f0122190c55a88cb02a2054c55c82d905ba215c3328655018a2b0409381970cf20b8c05780b5111a18ac1848738818b00cc0528017087e0a340708292805f053c01980a5087e005c14680e1238e1fec50c80912c7200bc3338b48805f001401980a5087e005c14680e1238e1fe43fd8a192c722d14048864311ee23ec401874921f61fdc1f2881707e62c2c07e80ff05ae0b6c0178b47050a2d4435283ad0d7a1054ae3858906de04fc13f85c51cee4a8406286710fdd053e01980a5002e0a340708abf028f49a45a7410b800a592a052c0050216029404881510cca053c942802e8217009c00b8161029e051c2c280a5124a0244332865510ae1d3417882bd035a2a8c3409383021505860138017029e02940b0833f028e161449280910cca195434782f082c300140488151284a02d40a780a505ba215c01041518cce02420a3c147029f18840524147800a005c0138925171602443218147014e05a45ce8483029e05040a880fb12de126c5d38b4b05ba215c0938ba90d421af48d7884882a3001400b80271716120c01980a500ea02443219219023a2d2a0a7c005002e009c5c58483014a01d404886430066064c52c87ab023259020a3c005002e009c5c58b9506a20244321828d174e121c352814e814b02443338005002e009c5ce8b8b0122190c0198665157601dc1918161031611840a88147220202920a3c00501221994629810d115e051c0d782370166001c17986850d260a3cacc4161800a00cc00b8027157601dc1468ba7124a2e2c23a8141032629644578a3309e2021c6a08b95061e05820c5c005002e009c0488b9d0cca24ac88080a502a31a3c04840a5800a005c0138b8b0122190c0198abb00ee0c8c32a8665124a368c16c844706120a741784091814a005c013809103362ea2048c19702a218840028017004e02940c58b9d17160b640198abb00ee0a345d38a3d01220bcc6d1419b804e029400b8b4b157600cc0c590bb1739062e0889658814b0a3400b803301c2029403c818b092a46dc59f829483170a34052801701c200140198079002e477414a811d168a0b645a440a5814a054633c819705ba215c34e40a5800a1d34019843f002e0a3407091c70ff243ec3e887f7224e201c0cf819b16a22d1447b88fb16921a8485b8a4310ae029400e8b47031605448d58f190b8a170c8b3827f0546545c1d680cd09fe19144a387f1101e13e20cdc28d006610fc00b80e1238e1fdc8938a9d0335)) (q (ReplayFast.packedGroup 6 0x19a2020c041009b0c8400140418232129c24792150082013407d8a38809b1eac02686c521522d22020c03300f204641f7848305b2309c1fa839b01f6315477987ab0976010446b822680ff0f2c0e84065a21601fc0328033124a22841cb93f880cb198424d86df00fe01941ea8c370b560ffc2388713115e0df46288c532216000c18d8321061e0b7440687bf00c60f0c10b86f880cb19848858065186e07dc043866880cb442c3f0810907be000c003910b06420c6c330849b00ca035423986af011618c427681b1089a147a032c3df0cc2126c45e81f70fb2167462982bb0492271ca88824f078e138406a822f00ca037a03fc49b0282233407d910b00fe034c0e7407f8066249454788f8806703f4019807f02a65704019811681fb00cc09f81db01fa066c83b87f720da046a07ec033027e03f40f5843b03b6049c147828d1faa06b2093c033032e01fc32c815281fb00cc03f8153240200cc03f866d02a500ce019807f80fe03f40c8812681fb01fc0c682970d72064c07e81a502ae0a940cf4157862225a40ab808e834b063412182b9033e26f412240fd831a0a5c240834c80ff063407e807f01f61eac14b8243104a000c0f9800706422bfc0e18b4080ff063403f81a70d6206943ff823c834f01fc07e81a5037e4fb40c641a581fa063435c81a5011e2a6a0d2c00302af48ac18d40fda16203f4093c025031a055c14b82bb0ab503f60c6800701fa07ac03f8297049a008c13980cd014e090c15186c116822094162864703e61ebc57f874513aa499a07ec4430b76001c9da407f831a069407e807f050a00941bc8126834b01fc142848f05a206f40118273028202d4493896c80ff063403f87ff01f901fe256800306361ae416986b900fe255a0c6c1ad022e06940ed827301f6065c56382a3031a0a3c09f923f10b6286409580770519069609f818d051e47e40c6828f0ed6218488281ac831b009408b411ba46206b208bc19b161207ac84187fb143204fc0d69639051901f60bb8487055a2c240c6807d1dd621dc4d289e904820e943ae407d8d4a121c15695210ff21fec3fe90fb0f8e20c435e81a511ee23ec00e88f9169209049d3807d00ee0b0c1d68323014a056c08d81170eba148c05480ab0fde0bb45a841a5913e49a408e8ac1119636ac3ae418d961205dc156890121061fe40c984e305ba3c1c1728249223105de121829722460c72085c7d1055a1a7c392837481c3203411383770d4500864528021021e33aa06ec0510086229a06cd2ff1ace0c8422240b382960564158409f81c20f3454c839480371994333825704ca1a3c348868504ce314c349801b021602cc101833701ba03642479107029a0ac404f823281bb07f413780d9034a0a74622848f21dd02ce059820d042e09ba059c00f0b6a03640128273091e02cc0c6959901ba06d40f2816d04dd037600785b504760f1406e803b034e1db43bb90f90fea06ac1e5817720ca03dc7c84177803a05dc13c82ab26dd06ae1e985951b6a4dac1598db0831b09d41e4818d0a7e0c340f48308831b081c107861e816702cc1fc833482df0f2c2cc410b8036314c3428693101a095c132868f0d22099c0788c1904061eac04086210582004c08581e504de0aec5fe81810f69042e1018665026a05bc10681dd00d61df4195853e81e30104452401b8cca199c132868f0d22099c3498c7319f630fc01d80f10216339400d96a514821ddc94387f51912188407b401b99f631cc0e381611912006c943827502dd03c60788337148103767aa8f5905663d5a06cc09b0b69027e11285b501e208cc983814d02ba027c0b1829512960094177409f840216541ec82af0be1026e190829480b3144c14e40319e6207f40ee8e351fe6140c102838b1b0200c402c809b1ed23bc4838876d21f2132c0dd81b71fea14841118fe104f60a947e4850d070a434204dc1dd1fe6140c04d8703071614cc10d8fe104f63f2428683850daa0a6405a82a7054a20e452640979e620f2c4a08097013e56ec06c821d044a01847b48ff51b023bc49b5877b0ede4b647f8833103563f9204bc0bf03fa07ec2c280a7012e02940c68834812f25041e581fb01ba001c04b8cb5196e15040b1842d2b76165a06ec09700c256ec06c4037800e079406e83af006e087c7b44037806e32821d7c00701ba1f640f28dec81bb1f6412080dd1c0206ac3b690f9182e087c6f143798486212c019402786f2009c226855919050de61bc8162848f145412382fb0b310e4e12180770e790de633095a284ff25041e5827e85a748ac04742958636001c4a5844684ff252c1ee415192960c6a0a7c5bd02d1052615c80ff8282033436c896e806705440198149059203fa0a4c151006609fc5258149190e0de414a4149829e11440a4427fa2aa0b240938261913e06ce58483ae82a30544019824304c2292c4bd824482a300940d9827f02a2570414a427f8066090c4bd41b3804a00cc0d990a9024d06ce01280330556090c46f91bf058e05443d491d721320f2c13f4033806606ca0abc2a907260a52074c541076500ce019819f01d2055c11e40e98b66067a019c02500660b4cae0823d08b6007200bc0e9002d0d861b0801687f354ec00b40a18142005a016c02d002d00d601a801680d7478c00b4005802e00140354177800a05dc00b410f800a) (q (ReplayFast.packedGroup 6 0xeaa036c04100da022e5848ba280db00cc020806d1752023c5d790830fee1fec8938a1900f901b60198041175e1a9424389e916122e8c03695012b7a441c52f813b081a2e6c1e5807905b21884045406d806601045d782ad00da0104560824125f901b60208b09174627a424784a5126207e43888ac100ee01b414888110252050464981911256007c46e41298082049e52f824915f501b62b881dd0a4a0cb40d7806d098209a40af41178a82045c0524125806611fc36c41238a2e09aa08dc679137209aa08bd117106903f62a080fc821f00cc9eb8fe881fb125c45340e18df60e6206fc03310461fdc8ca8457183a02fc17e857508650366190815081a700cc1728304814344d4019407f86b2310a020c04100fe02840c8898f02761a9ca1889ca814300cc020813d13c501fe02080a113c201fc4f18129210501fe01980410142278488583cd00fe138c42c8eea8143044424a8041119a05044c7840b13c616ec00386c4812300cc23f8351064d01fe02089e700fe03f44ef40498642250c18d404180920104190806580f204ca020c033014211fc020889f003901060198049014210fc98487fd10621fdc8938041268e064c36f9387048201dc1d488f902b602fc16e80a70d4e0e7426f894b00ca0334048881d0762053c1e140658546060403240a180922aec0248b4b17a610ec5848b9c80e304bc003816280cb1b8c372866f0b7a44ea024c0710c42019402482750b0a112c0388041091e064425286df01a613041e583330142037c06c810f01c22952087c0330d42121c03880750082064417183572b8e415c12082f90eae212450e843b0d7a046488a40d980e201d403280410322297455f8b9904820b8ca8340d38092112c032848f0dbe130c06c869701a5036613a82470142003a069c0330896012406a80d30082064437b80d901c30e7c8548b4681ab108c087834281a701040c8806514ba112c03886df11ae045a024c44b00e2019402081910dbe0354260804901a60384675811a81c3034c0248065008201c406a86df03222974260844b094a038408dc689022f123c25288a51086011c37b82e681c32afc1208075084e109467388290566541c5cc40d38d2e0352024c0d50d2e00cc02080d509820ab467480e10092045c2de800f01a6414208bc25f01c10126070811900820354260844b00e201d44a586f705ae011c08b85bd023600cc3508487055a0dc402487d323861b8208bc03312960ab4674848707760d3c15a40e180820354260844b01c21bdc08b85bd001d045e01980710896010406a84c101c21bdc02382d712960ab46748001022e046e1a7942f0779045e01986a1090e0ab422584a106e201243e78ecd0dc9038601980410322036206ac03300ca01040c895010796035452e80d994aa0d5c1208a1c81ab54041e5806501aa00cc038950106660f2c1568cff20aa034e0198487073e4eac15a8369023501c602080d300f25a84019844b0082034c03c8065091e129426181e91836001c6d180d905b20ab46d980df1242033c03880e105620bec0a682370b35038628583f9157101c60198041094a123c032844b0986034c03c800701b20ab46d980df1b460b642208071023203ec09685510ead037e9d2814b05bd03660198c1b1b460b645d093a501b2198c0aa80b3146d034e01980df008213040708007055a0f2c4a0807100ca034c0858541156e090405293ab1059042e0b1801b2b45038606f83cb01c1037e03280df2d322afa070c06501aa01c206fc033091e13344a082ad01c2037c0af8077156d037e34b89da80e30194020819114ba0e54350844b00e2037c0708a5512960d141238a1d00ee369a070c033090e0b8c1f386b30771037e26083cb01a62952038c191072a29742208079006606445848a5705b21214321808b074201c46d38da106c609b2045c4c1000e368a032c03323ae001c9978717089601042478191094a1b7c3308c7508320aec8a4929f161e16ac090806514ae24845a482f915721e540bc8077172643a405f808a80cb019430888a080cb00cc237879507fe1a7445292a70ab10126019885910ba1f44418837103160b5c33b404181be0104032804900fe035c03c8b030842035c58181250862109c091807f0046123c25580e11386068c0d082d507a2361c00082831ae5012602080df04e6008c024848f00ca042416888dd125a03f448e40df8066037c3508487055a045c5a58a9d10b2216c58490fb14322e7435e843b09c6191455d813101f60fa408541178066121c0208141087e0dec1498b4711f2035c06788af12d9037e0198065174e10fc98487f7235e2d3a020c04101be03f452a8117014e4eac08dc033090e1f3c1f284590ed22d1a08bc7ab01f64fbc9d584090eae466207ec0330d42121c1a88357073a08ec3e783e5014e018a06fc06514ba03561cf8b9881a700cc3508487055a0b741a883b9073a15043e7884906e21af416b86432b46058a020c04100661b7c0328a5d0d42034c03f83951612295c27187c510b20624209841922c5034e0198a5d090e0e5452c843f26121fe487d86bd0066190c52c808f14ba121c00180071de63d4c52b83f101a601d48db404180ca1b7c08c804100fe000c00380d300ea214406a801b01b22aec5ce90ab16950356019848723b9034e0478d4100ee) (ReplayFast.packedGroup 6 0x38cc3b687730e3e43f408f90f50ec61f3414386a90d563f143f885210c923fb428984548033004412180011fc63cac01f81950596000c08782051fd21c0c05a81551cd620043b682a702763f643c1816b0e3e03b430b4001803200040f281f70052057c6678733042e083c3258d19039601ec049402980220004010821704260a9c2b8800302e239147a090371efa030c01f808520760a6c8eb81928043188432540018066008459b89531666000406082bd00de078c391831f03b10086008800300423d1c724905101820a9c81b803500660af40aa81e31cf657647d94021802200cc12182a702760084727836f0f05008600882a7004200ac01480a7006b082409a402980223d3401f8195059616843b6871f023e43d43b388310e8a437c1218e0501d6078c03a802901fa20ec0c3402b80220a9c0108209006600441b58367018204ec1538003094604d40aa802926f20a2c3c390cb0e9e16846358e6308ba427401e876b0202047c87a40298022000c09a8155016a0a9c01082cb1e3e399c0ca803f0b421db438f80ed01de3e6c0d1816b25e500860198e451e8240f406085a106de1db46fd90df03c64de47d64019802200cc10a80bf0486128c153813b2aae40dc66889690f061d8c1b6836906de1f3481e828b03ca3eb200ac01102ee00ca008c033008200540088a4b175227a4560847f24d22d42008c0330022005411d804100320ab4243802913d221dc4f189a5074a0b74010802b01a608440a082b9019a049460c817d0a6e0864399402b8066008400a802913c6006415680110476045c04d40218066005401489e3008227a4008823b00ea008406c831b2456064c0ad80a7009100860198015003200a415689e3002208ec24389a5074a0b74015804113d219e425480d3004202d402180470f56072437b819313be0ae401a85bd01bd00ae01989e3008227a41568011047615040819373014a034c41a868d228a3d4c84189e0805300cc00c8015008200ac18d802917522aec5ca8077026628cc52c82b9007211341c3403980660054014801900562e545198a5900822ea415c80cd0636004455d807702660b7418b867909520ab401080b5008e30640e482c102720864ac1402980660054015831b00321a9424382ad002208ec83b843f00521fe40bd83b321f616f42a086bd015a190c01c831724f6188405f82dd0392560c1a182b9011e568a01cc075007100ae0198019055a004400a823b005601d403b807915760b744a5843f01d201c2015c033094e00641568011002a01040158ba90cf248ac0c98003009a036416e804903ee02d469e8c5d114901262f3801118fe314416095e3027100ae0198019055a0054008823b20ee10fc93d815b0fee1fec0bd83b3017e029c8938a190b7a150434d802b011e01f2015c0150cf248ac0c980030f56026c9dd8048803300cc00a8ba713ce2afc23f8146802b0094020808b008200944f48ac1002a06440934015802201040128931091e0b4400a8a5f020a09cc08688dc802b00cc020802522162ebc156848f242a27a45608077089628cc5cd83cb0c4205846138d3d1a762e8c13a914b016d0046036802500222d2c5848b9d1576278c00a8f0f14b10056019806d004a004455d8a4b174e278c03b8241002a0ab4584922b05720c6c18b95831fd204cc1c081c90a16046a00ac06d004a2c240088b9d017e2aec4f18241087601dca5e8a5924560ae418d83171fb23fbcb1383db00690046019806d004a0044015922b062e0c6c05c8a4b00be0054226850f05b2050c59b401580be01b4012802b24560c6c15c8011003216f41a38035045200543ec825c803300cc02f866509b21354015806d05720334012801124560c5c18d81b104da093c00c84b3038202fc0e68457156d017e0368025002200ac915831706360ae4525811b00be16f404c854107ae050c036802b05720094915831b0022017c2de80990a822c2433c84a905ba04bc1f0842f01be2ada04cc0330172420c3fe883100da292c1bf80c504822afa02fc06d02360e1c114402b802201b45258301004a064c01480870006179c06c8321000e111c2ac844d0b4e223401582a3027100460368a4b060219e401284a90022011431082dd03622294040938308460fac23680610ee20264b3680298326073a008c621102214940368a4b0602009416e801108c2108c1f6846d08e224ac014806100be0a6c06a923d0635017e102846f08da01b4525801b2a2209b407d815500be027c62e401185ba01b42548679101a292c1808811140e006c13680f1062a13641278011010102e60198b0913c22ae49c38b4880df00cc4b0836f166d01b603680410cc201bc05a8121021a30f40a0871714be2d440508ba880df02e4036866118a601045608931025a16ac2ce85b909360424037931b03be094c0b68a4109e60b344c181650f7e1794174406f80da01045608109017219846298931025a16ac2ce85b9102209b4a8888a50a5606e4219873900dd04260208b0902522e8a05cc033025a2c241a08041174601b43308ac1126216ac2ce85b901f604244f4826304aa2d4440882cd023a281c6338b2906160b742ac80b90a7e0afc2f28717063504a622582dd02522ea2096c041158200cc036804118ea1c5c5d48b51270e27a2094c03321061fec3e3843705b2)))) (q (q (ReplayFast.packedGroup 6 0x1eac021867905ba229200cc0110012000412183cb014e008400c802f011e026c03a803501d61cfc836801105ba090c4a585e7054e04ec3c180bf02ea1a6c08a808c805f0044121802983263b22010c0330022005400083cb0012029c00c81f3016a090c2538193004200d40ad8a0f15ca0b7404d832f08b619e45fb402180020f2c004807501350066053800900020f2c04d8033002a004403a800104860f2c915815b141e2fdc8c68852801300a4017932500020f2c00c833b00120084198894b016a02bc06b801b0d1600c40aa81a904da544439c4031802a00cc0a08b0312da3bcc497811512ea223c46d836b274d00be00080190676002401083311296129c6ec8e01002a308c00d868b1c1e10cc3de8181019a370a014c0110042090c01486971bd900a6008830100120504000833b067e090c1e5894b01ae48ac0478cb5260e0574405829b0062012c05782350e7100860198029014e0004198833f129600640178e4b06de008463d402f81ae0022014c033014e0004198833f129602fc06d8019146e008604e829a8033002400083cb05a5002634b800107960cfc19880090032150401480631a82036c010402980020f2c0c940218066004400a824300420dbc052882d106a41b48a288232aae2a12010ce4b0416085411c401980020f2c0048697001b064c6ec4009802a00640f980af016a0034000833b067e15041e5894b094e0084542897515ca00a434d9573046a10cc0048a350d2e5372010c02f0066005400885410486029cab6894b02b611fc25a87fd10620bc41af846d0fee41b401085b3111d008600880010676252c2538020805f00440198015014e090c13b815a8033005405380010796006413b80348033150400c80298066004400a800104860f2c2de80c5105a20d49d491451046179c5fb401980660044180800d00020cec1e5894b094e1a6cab9801908fe12d43fb906d004308d4219811521e9006600a8301015e02d457282350012021a006c01100660054053800104860f2c05f80e72ada1cfc2c88a84800300040108001005e0064014821112960d2c0298247001e086420f4001802200cc00a8019000200bc0068029042207440aa8941014e252c121864b011216f41a7803913b60d2c03a82d701d61d043e8837309062a0400d90d8807300540088001003200bc00680a70486150406288350e8e09dc075402f8032475c1084021802200a400c82110486150400680a7017e039c3a48837018a16f44a59627001e034200cc0d7001a02d400880210052192c006824300323fbc7298e7d03e607dc0f18f5120c23ef401d8f3704263e2a00cc141005202242318021119a11cc236864b1b7600344a58019071a00bc58481ff060d00660a080290112118c01088cd08da192c6dd894b003100860e9800d8022003401082431fde00a401c864b0112207410b80cc8073035c0064021801a00a44a580390c961664010835b18a100e600680230052252c01c808908da207462880cd0033060400c80168073008c01080cd06b602ec00b40218046050452087ab12de05fc24d808f05ba0232006c0110052252c1218211091e016c006881d02de0224116821907b61b72006c029042225044a5803d001a00e400a8011001a0844247802900b625044a582430002129c030882700421bc434383dd133a2a2c6588852807b00a44a58003032600f4021805101a100f60148003032625044a5808100730444183403580220054019824302b62a12014c001005218840af88fd00f22622014c0d7245636ec310815f11fa01e4b18801d04c226ba00cc2dd12861a1c1ee40058bce023a000c0110486000c00080050032055402980290057043c6f54029806600440008005000600640aa8053122a07844db802b054e00a2015c155042a013c0ce84a7042e192c1e092f3083a10b407982270742075c14185dc8033004400280010032014c0f9881d054e00a410a8217077d00a60199037207a0dbc6fd4019802200cc121897719523fa47358053021e3f8c6f582cb06ce0dac01e81e71f2a00440cc84a302760a2c00c87cd018603043b1937921ea1e1c08f8720800b004401980010486128c0fa931b03be014c4bb8ca91fc637ac7ca82cb015202ac1b6836903320014735881d054e04ec14580190f9a427405f80c30ec6022487a82d9023e1d2a00cc011094604ecaab828b28d1001600280008027004412181d4800b00440fa824303be3e544bb828304b23f12000c001003200140888362800b000400c8515000a07dc40e8029077e02241de857105f605cc179841d061a004c32b90d8805300140718000803300440018019026a05540028001001e038c109816b054e3df481e8fad1c8a3d04acb8e78803300141aa8000800b00440008003048605c400282a71fb205ac00740058022090c28a80190fb200146be8973044a003a00cc0110a2a090c253834903f612540588155029a247c16f86cd1fdd000600880330006090c251800112ee3f8c79582cb0a12065401f801900523e540fd80a702aa39ac2d0876d0ee61dd486f875107220a9c09d828b0f06030438f81d9023e0d4c87a87630ece4f2c3a282e113aa041a014c011048600a41538fd880530044019801504861f646f5836906da15dc795803f032a14241658ca912ee128c09d81ef0b42) (q (ReplayFast.packedGroup 6 0x1494408800f00e20a6c10281fd016a002c0c8886c8017004c29280091282003c038829b03fa081405a8029000a0f3c40883010126129408a93dd0dba020415d82210446086c37787151136002c45b8e591d12021c762925d1c2d003e009800f061610bc01580050012129424785250602270c00f80b51022024ca23899b053a0e9c0fe886d08cd00ae0078423085a004c40880091282129400280230b2e02f2007c30b084600a40098005079e149418080090126123c25282a1022a1b7437a86ef001e11e400f84f1138601540a580628053004c0048941091e130c00384c701263f9479880971b8205543e5801700363b1a00bc03f141a141a009c0170026024c1c580091282123c00b84c300a6042c194868b04c656ec00984a5005229044b78433028a01a2014c009004a024c0f3825301f20aec28e40178026014c0ce80091282123c00280250d2e229c0388325002e130421180b5263613c417782fe8027014c00481f300261a5c00bc19d1282229c19284c111d61fb4278401383e600242478013004a098c0b6401383e608ac004802300a603f4010808b020d00360128009800a0c6c009800d00a6002434b88a6801300240068013011e1b6c33c82dd06c20114452400d8026023c33c82dd06c2001418d8009002e003402380ad00e6085c4f788a4801b005c009808f06c2001418d8009001a038c0568073042e00b42ef89ef071e1cca00bc0170026023c33c82dd06c2001418d80090d2e072445383430846084407881410572063c10c817c802f003400b82dd000a0c6c22688a706860c2c3764017829605640aa80170026001418d82dd0dae023c1b08009047600a40d081e50146169c0198478805305540ac814b026a0ac42c283e318da2fec6708c21005207c200bc013011e19e416e8361000a0c6c4b38697047e037445240138056005c00480050636004c017849505d601cc77e8135029a055400d82f6805f0c6c0178073026a0fcc109806a805f0c6c0178073841a02b2017c13507e601ac04a8219046100ae00b851505f603d200bc005063600240098f510b9233c4676823b20a6005c2c281f703ca38247de80298152026c04f801985160a243f485a1105a1db484b8168802f001418d800900263d44829803f0b9233c4676823b20c2037c05c80b10106078c7de85a10eda43e486f8bdf05160a243f4873f105a005c03a820f01ca3cdc7c54017847636b44538541041e03147c581c5207d004e0f9822b00a6037a004c009001b00140e7400980120014049831b195a3fbc655808f002e37ac0558019005207ec00980530a2e3f8c0598e6b04b60032014c57703be0a6c7958fe7221e1ddc10d87f501ee3d9200cc093000a0c6c7f7808f0cf209ac15b81230a2a3fb40fd8fe301a608440658e6a802f32ac4bb8cad0fb207b47ca86ef04fa3f62004c00501260c6c6568fef1956023c00480af002e0edc005802d0d2e08a200bc00902aa39ac6558977195a014c0f38fe31f2a09f47ec80e104521a34006c0d31fd9002610280530055001600083cb001a0014017922b04e1001600080070796003400c894b000a0024014810301ae033c104820f042e0f0cab9813511e2314440e819d035e0604503824b067a01ca004c0010796003400c894b011e005c33c82dd00120f0c34d8c5103020232004c1410002060c0c2855d0769001600680d70012252c0068141031e10842188019019a20741e184b300020f2c089824f0c72001434e41139296003400c80cd103a0f0c00083cb000a00a4106826e80230e4c00840f98226004200ac01501f1045600a87970021044633f8010821f2114008410d85920042084c45b0021041e00a827680671e2c01941038f3200ca080c895002103f651b803281df463400840ed80660e2400840e9a2620042073d1c10021037ea72803281b70d9400840d9863200ca06ac8df0021034e00a87bc81a3309c01940c9a91a0042061d3cb006503069ef8010817f0bd401940bb85b600ca05cc36f006502a60548032815702ac01940b785b200ca058c3670065027e1b48032813b0d44019409b86da00ca04cc015111d024e121801081170a9c0084089854a0042042c0150c91020e1b5803281030b3c019407d802a2b62037c01517c501b600a8b6a80c3005450b405f802a243a02ec01517c9016e00a8bf080b3005446d4057802a2bb2028c0151365013e00a8a08809b0054501404b802a2672024c015141d01061548010807b00544c2403b858e004201cc015145500de00a8a7a806b00545264031802a2a2a017c029001a035c4a581f903ca00bc1e1821704de12cc127402f801a00040a0801900120f2c231881d019a0a8c00880150066090c04d82c700ea1ec435691451046283a014c0110066003406b8001000e05c400c80090486252c1d18ded04a23fc471a80a901560274189805905223fdc7988507006e1db41e1873b103a0324066805d04363da2010c033209637f41b79038801b004400083cb0042023c121802900660054008800d0b0a00041e580190042023c00481f5032637643d58f031d2602ac0178d41010609dc10a82a71dd900be02180812706015c0428ea2801b00041e580190042023c00681931e0d0036019800d000e0dbc0c98ef28043006400083cb0326160c00080090796026c00c84a70326) (ReplayFast.packedGroup 5 0x24433886323460fdc05d84d321fa0212004c0052b820024005922b002621cc1308892802700140d984b510061ecc049849b01fe0a8c01d400b801248ac4e98a1101de2a7443087b3019226ba004c0050282126c18d800b12de03341518009012606cc25a88030f6600ea005c093001606cc25a88030f66004c044803a8027024c43989d1024a024415c89d880170c6c004ca01000a274c044809d0126455450880ed0d4e0b8c1ae867505ba488441682fd018a15041ee4003801605c40c980050012000c005831b2aaa102c05089d880130014005809314960024508400d94960012005c0250126001400585850e2e31d2005c00b0019003e1e58000801b001409d800d21524eac03f882d014a150413f89d0801b00144a0848d1126475c38b83cb000e2814013809d018e1ba4a39400b800a05c4045920123ae001c15d86210012282cb1880b71b31002604593ab0f5200ea002c00900160034025802500c201fc0268001000e0014200804e800b004c0068005001e01ec0284013801a0024005804b004a018403f804d0002001c00284c10026013c05b8621289a0142009c00d0012002c025802500c201fc0268067000100360028079001a001c099400d8026001403c8009002a18840af84c11b4602dc00640158026001403c80090886123c25286c502960b7c0aa80050c42057c26080fc8027001403c8009091e4854003800f08020032007c0050c420342006c09300120014012805b01d201b2005c0930012123c002819104e60334151921503d2324c04c80d500bd0026002832100ca01240d9800509621fec3e3843d064200040048b0900de02dc1d5807c801306cc00284b10fee465405f80d90642000c04981930132013c03084950291001600580090126123c002819104e6003c16880430602237443680f318bd00160048025001a00c40068005006e036c01a400d80460014006801300ba042401440138046002c03a809302cd002e005800f004600a400a8009012601dc00d815f000e130400980a701d61d0c50c812b1b46034c6db4013802a002403b815f0982001c00d80131282129407e8c1b1b4635546db80170672349c28580b2802b0024005800f0126123c00281d1000e008c014801f00ee4e343d58d050f7634dc600801b026e03ec04f8d67020204ac00a828101861d62014c009000a01f401c807f004a015a011c009000a012c026807f004a018200fc00b03ee029c00481d1000e004c04980771a7a34a469b80eb00361d0c69f8a1928be04aa007c009091e06441398023020a0b4406680b511ba0a8c15c803d00b2026435380108017004c00489410602))) (q (ReplayFast.packedGroup 3 0x1461286d503c6095c137400980021c5c00240038002024c29a40018002024c00181190181000e0008b090012000c02086a700220072004c001001a00245b88a4f021e0072004c001001a02240868beb15ce10ec088400381261a9c0734001800600240008013132a002c0074013800a000c004800d133e010400080930e2e0e0c2c28c74801700140018009001a267c020886500020c0c4cb91d7000e1c5c05b82bb20710006002800900062664006899f012226540008007265e265c84187f7224e10dc0d98865019e010497094ff0ce219cc2de82ed001603ec3f0859b016a1f0a005d0830ff2154c21b81b30006) (q (ReplayFast.packedGroup 2 0x1e000800b01260024006855b20823bb466d8cdd000e055481c80211bfa02e404d809f03ca07d40548fb100323d12006c0050002002430a870d0491002e00280010126002c14f80030082022c13d80091fde18547e480070e1a1b1454182570bc1002e00080050e2e002c00281e503ee09bc12b8c3c8017) (ReplayFast.packedGroup 1 0x400295c1000a000c52582ba80070004049800b000e0a7c001827b04aa3f2430084c11d6d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36379 : (runProg 6 (evenMask 217) (s36379,get4 s36379 0) p36379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h87 h90 h92 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u90 Z1443 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1452 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1454 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1455 90) 92) 124)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7711 u64 64),(R u1 Z3 1)⟩,⟨Z1145,(R Z5037 u76 76),Z1145,Z1145⟩,⟨Z2203,(R Z5967 u16 16),Z2203,Z2203⟩,⟨Z2868,(R Z7021 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4092 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1470 29),Z5301,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6378 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3079 124),(R Z7289 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4480 u91 91),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u43 Z1792 43),(R (R Z5464 u22 22) u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z6698 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3260,(R Z7389 u16 16),Z3260,Z3260⟩⟩,⟨⟨Z756,Z4718,Z756,Z756⟩,⟨Z1979,(R Z5757 u96 96),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R Z6828 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3506,(R Z7545 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7785 u40 40),(R u65 Z29 65)⟩,⟨(R u87 Z1188 87),(R Z5200 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2230 107),(R Z6078 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R Z7063 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z233 65),(R Z4214 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u78 Z1565 78),(R (R (R Z5353 u84 84) u91 91) u96 96),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7315 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4566 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1863 u40 40),(R Z5482 u22 22),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2575,Z6743,Z2575,Z2575⟩,⟨Z3321,Z7418,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4937 u22 22) u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1995,(R Z5777 u96 96),Z1995,Z1995⟩,⟨Z2771,(R Z6863 u40 40),Z2771,Z2771⟩,⟨Z3589,(R Z7587 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R (R Z7807 u40 40) u64 64),(R u65 Z62 65)⟩,⟨(R u8 Z1220 8),(R Z5221 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2251 43),(R Z6234 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,Z7141,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z302 8),Z4248,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5381 u84 84) u96 96),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2481,Z6582,Z2481,Z2481⟩,⟨(R Z3181 u64 64),(R Z7338 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4605,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1883,(R Z5508 u22 22),Z1883,Z1883⟩,⟨Z2628,(R (R Z6778 u16 16) u64 64),Z2628,Z2628⟩,⟨Z3393,(R Z7462 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z4960 u22 22) u76 76),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2047,Z5805,Z2047,Z2047⟩,⟨Z2795,(R Z6900 u64 64),Z2795,Z2795⟩,⟨Z3641,(R Z7631 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7839 u40 40) u64 64),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5277,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2314 109),Z6296,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z7193,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4324 u22 22) u91 91),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1755,(R Z5406 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6630 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R Z7368 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4666,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u109 Z1931 109),(R Z5685 u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2671 124),(R Z6800 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3460,Z7503,Z3460,Z3460⟩⟩,⟨⟨Z1122,(R (R Z5015 u76 76) u96 96),Z1122,Z1122⟩,⟨(R Z2101 u72 72),Z5837,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2830,(R Z6953 u40 40),Z2830,Z2830⟩,⟨Z3708,(R Z7666 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3771,(R Z7770 u40 40),(R u1 Z14 1)⟩,⟨(R u87 Z1176 87),(R Z5045 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2213 43),Z5978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R Z7026 u40 40) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4104 u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1474 29),Z5309,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6398 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7295 u16 16),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4496 u91 91),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u107 Z1818 107),(R (R Z5468 u22 22) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6723,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3291 124),(R (R Z7396 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z773,(R (R Z4921 u76 76) u84 84),Z773,Z773⟩,⟨Z1983,(R Z5762 u96 96),Z1983,Z1983⟩,⟨Z2742,(R Z6838 u64 64),Z2742,Z2742⟩,⟨Z3524,(R Z7554 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7789,(R u65 Z34 65)⟩,⟨(R u87 Z1192 87),(R Z5204 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2235 107),Z6134,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,(R Z7089 u40 40),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z251 8),Z4219,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1576 29),(R (R Z5357 u84 84) u91 91),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6469 u40 40),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7323 u16 16),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z567,(R Z4574 u96 96),Z567,Z567⟩,⟨Z1869,(R Z5490 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R Z6764 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3326,Z7427,Z3326,Z3326⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4944 u76 76) u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z2020 u40 40),(R Z5782 u96 96),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2776,(R Z6871 u40 40),Z2776,Z2776⟩,⟨Z3614,Z7601,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,Z7812,(R u65 Z66 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5251 u91 91),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u107 Z2273 107),(R Z6248 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7152 u40 40),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4266 u84 84) u91 91),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5385 u84 84),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2485,(R Z6597 u64 64),Z2485,Z2485⟩,⟨Z3186,(R (R Z7342 u16 16) u64 64),Z3186,Z3186⟩⟩,⟨⟨(R u109 Z659 109),Z4616,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1887,(R (R Z5666 u91 91) u96 96),Z1887,Z1887⟩,⟨(R Z2649 u60 60),Z6782,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3399,(R Z7473 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z995,(R (R Z4965 u22 22) u76 76),Z995,Z995⟩,⟨Z2078,Z5813,Z2078,Z2078⟩,⟨(R Z2810 u23 23),(R Z6919 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3656,(R Z7642 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u76 76),(R Z7848 u64 64),(R u65 Z125 65)⟩,⟨(R u90 Z1351 90),Z5281,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2320 109),Z6314,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,Z7229,Z2989,Z2989⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4350 u22 22),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1770,(R Z5413 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6657 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R Z7373 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z720 78),Z4680,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1950,(R Z5694 u91 91),Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R Z6805 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3465,(R Z7511 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z1128,(R (R Z5020 u76 76) u96 96),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5855,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,Z6974,Z2834,Z2834⟩,⟨Z3719,(R Z7674 u40 40),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7776 u40 40),(R u65 Z21 65)⟩,⟨(R u87 Z1180 87),(R Z5050 u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2221 43),(R Z6006 u40 40),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2876,(R Z7053 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z200 1),(R Z4116 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1489 29),(R (R Z5318 u22 22) u84 84),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2360 109),Z6416,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7303 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4508 u91 91),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u107 Z1830 107),(R Z5473 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z6732 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3296 124),Z7402,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4928 u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1987,(R Z5767 u96 96),Z1987,Z1987⟩,⟨Z2751,Z6851,Z2751,Z2751⟩,⟨Z3551,(R Z7563 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R Z7793 u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1196 87),(R (R Z5212 u22 22) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2240 107),Z6178,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,Z7110,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z282 78),Z4226,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1584 29),(R (R Z5362 u84 84) u91 91),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6476,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u109 Z3139 109),(R Z7328 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4586 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1875,(R Z5495 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z6768 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3357,(R Z7433 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4948 u76 76) u84 84),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2026,Z5790,Z2026,Z2026⟩,⟨Z2781,(R Z6877 u64 64),Z2781,Z2781⟩,⟨Z3618,(R Z7611 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7819 u40 40),(R u65 Z70 65)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5268 u96 96),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u45 Z2300 45),(R Z6260 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2973 124),(R Z7160 u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4282 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5392 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6605 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3199,(R Z7348 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z702 78),Z4632,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u45 Z1892 45),(R (R Z5671 u91 91) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2653 u60 60),Z6788,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3417,(R (R Z7478 u40 40) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1002,(R (R Z4995 u76 76) u91 91),Z1002,Z1002⟩,⟨Z2086,Z5823,Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R Z6924 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3672,Z7656,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4064 u22 22) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1377,Z5286,Z1377,Z1377⟩,⟨(R u109 Z2324 109),Z6332,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3011 43),(R Z7259 u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4355 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1774,(R (R Z5445 u22 22) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R (R Z6671 u40 40) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3242,(R Z7379 u16 16),Z3242,Z3242⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R Z1964 u40 40),(R Z5701 u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2708 113),Z6813,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3491,(R Z7533 u40 40),Z3491,Z3491⟩⟩,⟨⟨Z1132,(R Z5027 u76 76),Z1132,Z1132⟩,⟨Z2175,Z5862,Z2175,Z2175⟩,⟨Z2847,(R Z6991 u64 64),Z2847,Z2847⟩,⟨Z3739,(R Z7681 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R Z7781 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z1184 87),(R (R Z5193 u22 22) u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2225 43),(R Z6025 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,(R Z7057 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z225 65),(R Z4194 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5322 u22 22) u84 84),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6430,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7309 u16 16),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4558 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1858 u40 40),(R Z5477 u22 22),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2556 113),Z6739,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3304,Z7408,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1991,(R Z5772 u96 96),Z1991,Z1991⟩,⟨Z2762,Z6856,Z2762,Z2762⟩,⟨Z3572,(R Z7577 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R Z7802 u64 64),(R u1 Z42 1)⟩,⟨(R u87 Z1200 87),(R Z5216 u22 22),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2244 43),(R Z6210 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),(R Z7127 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z292,Z4236,Z292,Z292⟩,⟨(R u87 Z1618 87),(R (R Z5376 u84 84) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2475,Z6526,Z2475,Z2475⟩,⟨Z3158,(R Z7334 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z633 45),Z4597,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1879,(R Z5501 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3380,(R Z7455 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R Z958 u23 23),(R (R (R Z4956 u22 22) u76 76) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2038,Z5797,Z2038,Z2038⟩,⟨Z2785,(R Z6885 u16 16),Z2785,Z2785⟩,⟨Z3633,(R Z7619 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R Z7833 u40 40),(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),(R Z5272 u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2310 45),(R (R Z6272 u16 16) u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2979 90),(R Z7176 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4298 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1742,(R Z5401 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3208,(R (R Z7364 u16 16) u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z710 78),Z4648,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u109 Z1918 109),(R Z5679 u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2662 124),Z6794,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3433,(R Z7487 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5001 u76 76) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2097 u72 72),Z5830,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2822 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z3680,(R Z7661 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4084 u76 76) u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1385 u28 28),Z5291,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2328 109),Z6356,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7266 u40 40),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z455,(R (R Z4474 u91 91) u96 96),Z455,Z455⟩,⟨Z1781,(R (R Z5449 u22 22) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z6682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3250,(R (R Z7385 u16 16) u40 40),Z3250,Z3250⟩⟩,⟨⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1969 u40 40),(R Z5753 u96 96),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2718 113),Z6820,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3498,Z7537,Z3498,Z3498⟩⟩,⟨⟨Z1140,(R Z5031 u76 76),Z1140,Z1140⟩,⟨Z2195,Z5871,Z2195,Z2195⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7008 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3759,Z7701,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7717 u64 64),(R u1 Z4 1)⟩,⟨Z1146,(R Z5040 u76 76),Z1146,Z1146⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨Z2869,(R Z7022 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4094 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1471 29),Z5302,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z6384,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3080 124),(R Z7291 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4488 u91 91),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u43 Z1801 43),(R (R Z5465 u22 22) u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),Z6713,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3261,(R (R Z7391 u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z758,Z4720,Z758,Z758⟩,⟨Z1980,(R Z5759 u96 96),Z1980,Z1980⟩,⟨Z2731,(R Z6833 u40 40),Z2731,Z2731⟩,⟨Z3517,(R Z7551 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R (R Z7786 u40 40) u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z1189 87),(R Z5201 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2232 107),(R Z6098 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R (R Z7067 u16 16) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z239 65),(R Z4216 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1572,(R (R Z5354 u84 84) u91 91),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6458,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3111 45),(R (R Z7319 u16 16) u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4568 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1864,(R Z5484 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z6747 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3322,(R Z7422 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4940 u76 76) u84 84) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,(R Z5778 u96 96),Z1996,Z1996⟩,⟨Z2773,(R Z6868 u64 64),Z2773,Z2773⟩,⟨Z3591,Z7598,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7808,(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),(R (R Z5248 u91 91) u96 96),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2269 107),(R Z6238 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R Z7144 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z305 8),Z4252,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5382 u84 84),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2482,Z6586,Z2482,Z2482⟩,⟨(R Z3182 u64 64),(R Z7339 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4607,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1884,(R (R Z5663 u91 91) u96 96),Z1884,Z1884⟩,⟨Z2634,Z6779,Z2634,Z2634⟩,⟨Z3394,Z7463,Z3394,Z3394⟩⟩,⟨⟨Z990,(R (R Z4961 u22 22) u76 76),Z990,Z990⟩,⟨Z2048,Z5809,Z2048,Z2048⟩,⟨Z2801,(R Z6916 u64 64),Z2801,Z2801⟩,⟨Z3652,Z7635,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4053 u76 76),(R (R Z7841 u40 40) u64 64),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5278,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2315 109),Z6298,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2986 124),(R Z7196 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4334 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1756,(R Z5408 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),(R (R Z7369 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z717 78),Z4668,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1939,(R Z5686 u91 91),Z1939,Z1939⟩,⟨(R Z2677 u84 84),Z6801,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3462,Z7504,Z3462,Z3462⟩⟩,⟨⟨Z1124,(R (R Z5016 u76 76) u96 96),Z1124,Z1124⟩,⟨Z2102,Z5841,Z2102,Z2102⟩,⟨(R u87 Z2831 87),(R Z6958 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z3712,(R Z7667 u40 40),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z7771,(R u1 Z18 1)⟩,⟨(R u87 Z1177 87),(R Z5046 u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2214 43),Z5982,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R Z7030 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4106 u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1475 29),Z5312,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7298 u16 16),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4498 u91 91),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u107 Z1819 107),(R (R Z5469 u22 22) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6725 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3292,Z7398,Z3292,Z3292⟩⟩,⟨⟨Z774,(R (R Z4922 u22 22) u76 76),Z774,Z774⟩,⟨Z1984,(R Z5763 u96 96),Z1984,Z1984⟩,⟨Z2745,Z6848,Z2745,Z2745⟩,⟨Z3525,(R (R Z7556 u40 40) u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7790 u64 64),Z35⟩,⟨(R u87 Z1193 87),(R Z5206 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2237 107),Z6142,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2890,(R Z7101 u40 40),Z2890,Z2890⟩⟩,⟨⟨(R u8 Z260 8),Z4220,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1578,(R (R Z5358 u84 84) u91 91),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6470 u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7324 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4576 u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1870,(R Z5492 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2591 49),(R Z6765 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3327,(R Z7428 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4945 u76 76) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z2021 u40 40),(R Z5784 u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2778,(R Z6872 u40 40),Z2778,Z2778⟩,⟨Z3615,(R Z7604 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7814 u64 64),(R u65 Z67 65)⟩,⟨Z1254,(R Z5254 u91 91),Z1254,Z1254⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6250 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7157 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4274 u84 84) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5386 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2486,(R Z6598 u64 64),Z2486,Z2486⟩,⟨Z3189,(R Z7344 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u78 Z698 78),Z4618,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1888,(R (R Z5667 u91 91) u96 96),Z1888,Z1888⟩,⟨(R Z2650 u60 60),Z6784,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3412,(R Z7474 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z996,(R (R (R Z4992 u76 76) u91 91) u96 96),Z996,Z996⟩,⟨Z2080,Z5816,Z2080,Z2080⟩,⟨(R Z2811 u23 23),(R Z6920 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3660,Z7653,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4058 u76 76) u84 84),(R Z7850 u64 64),(R u65 Z126 65)⟩,⟨(R u90 Z1353 90),Z5283,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2321 109),(R Z6325 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2990 90),(R Z7232 u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4352 u22 22),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1771,(R Z5414 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6658 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3238,(R Z7374 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z721 78),Z4686,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1960,(R Z5696 u91 91),Z1960,Z1960⟩,⟨(R u49 Z2688 49),Z6806,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3467,Z7517,Z3467,Z3467⟩⟩,⟨⟨Z1129,(R Z5022 u76 76),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z6976 u40 40),Z2840,Z2840⟩,⟨Z3722,(R Z7675 u40 40),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,Z7777,(R u65 Z22 65)⟩,⟨(R u87 Z1181 87),(R Z5052 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2222 43),(R Z6008 u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,(R Z7054 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z206 1),(R Z4118 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1490 29),(R (R Z5319 u22 22) u84 84),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2361 109),Z6418,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z7306 u16 16) u64 64),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4512 u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1833,(R Z5474 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6733,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3298,Z7403,Z3298,Z3298⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),(R Z4929 u76 76),(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,⟨Z1988,(R Z5768 u96 96),Z1988,Z1988⟩,⟨(R Z2756 u22 22),Z6852,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3555,Z7570,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7795 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1197 87),(R Z5213 u22 22),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2241 107),Z6182,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),(R Z7112 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z283,Z4228,Z283,Z283⟩,⟨(R u29 Z1585 29),(R (R Z5373 u84 84) u96 96),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6478,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7329 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4588 u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1876,(R Z5497 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z6770 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3372,Z7439,Z3372,Z3372⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4950 u76 76) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2028,Z5792,Z2028,Z2028⟩,⟨Z2782,(R Z6880 u64 64),Z2782,Z2782⟩,⟨Z3619,(R Z7612 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R (R Z7822 u40 40) u64 64),(R u65 Z71 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5269 u96 96),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2301 45),(R Z6264 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2975 124),(R (R Z7162 u40 40) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z344,(R Z4284 u84 84),Z344,Z344⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5395 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6606 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3205,(R (R Z7352 u16 16) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z705 78),Z4636,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u45 Z1898 45),(R Z5673 u91 91),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2654 u60 60),Z6790,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3418,Z7480,Z3418,Z3418⟩⟩,⟨⟨Z1005,(R (R Z4997 u76 76) u91 91),Z1005,Z1005⟩,⟨Z2087,Z5824,Z2087,Z2087⟩,⟨Z2818,(R (R Z6926 u16 16) u40 40),Z2818,Z2818⟩,⟨Z3674,Z7657,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4074 u76 76) u91 91),Z139,Z139⟩,⟨(R Z1381 u28 28),Z5287,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6346 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3016 43),Z7260,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4356 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1778,(R (R Z5446 u22 22) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R Z6672 u40 40) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3244,(R (R Z7382 u16 16) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z746 u16 16),Z4696,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1965 u40 40),(R Z5703 u91 91),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2712 113),Z6814,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3493,Z7534,Z3493,Z3493⟩⟩,⟨⟨Z1133,(R Z5028 u76 76),Z1133,Z1133⟩,⟨Z2176,Z5864,Z2176,Z2176⟩,⟨Z2853,(R Z7003 u40 40),Z2853,Z2853⟩,⟨Z3741,(R Z7684 u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R Z7782 u40 40),(R u65 Z26 65)⟩,⟨(R u87 Z1185 87),(R (R Z5196 u84 84) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2226 107),(R Z6026 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,(R Z7059 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z226 65),(R Z4196 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5323 u22 22) u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6434,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7311 u16 16),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4560 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1859 u40 40),(R Z5479 u22 22),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2557 113),Z6740,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3307 124),(R Z7410 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1992,(R Z5773 u96 96),Z1992,Z1992⟩,⟨Z2764,(R Z6857 u40 40),Z2764,Z2764⟩,⟨Z3575,(R Z7582 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R Z7803 u40 40),(R u1 Z43 1)⟩,⟨Z1201,(R Z5217 u22 22),Z1201,Z1201⟩,⟨(R u43 Z2246 43),Z6214,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2930 113),Z7138,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4238,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R Z5377 u84 84) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,⟨Z2478,Z6574,Z2478,Z2478⟩,⟨Z3176,(R Z7335 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1880,(R Z5502 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R Z6774 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,Z7456,Z3382,Z3382⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4957 u22 22) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2043,Z5800,Z2043,Z2043⟩,⟨Z2786,Z6892,Z2786,Z2786⟩,⟨Z3635,(R Z7620 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R Z7834 u40 40),(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),(R Z5273 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2311 45),(R Z6274 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2982 90),(R Z7179 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4306 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1748,(R Z5402 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2509 113),(R Z6625 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,(R Z7365 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z711 78),Z4652,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u109 Z1924 109),(R Z5680 u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2665 124),Z6795,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3434,Z7492,Z3434,Z3434⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z5012 u76 76) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2098 u72 72),Z5831,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2823 87),(R Z6940 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3683,Z7662,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4086 u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1467 29),Z5296,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7272 u40 40),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z459,(R (R Z4475 u91 91) u96 96),Z459,Z459⟩,⟨Z1782,(R (R Z5450 u22 22) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6686 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3252,(R (R Z7386 u16 16) u40 40),Z3252,Z3252⟩⟩,⟨⟨Z750,Z4713,Z750,Z750⟩,⟨Z1972,(R Z5754 u96 96),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6821,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3500,(R Z7538 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1142,(R Z5032 u76 76),Z1142,Z1142⟩,⟨Z2196,(R Z5931 u40 40),Z2196,Z2196⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7010 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3760,(R Z7704 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R (R Z7722 u40 40) u64 64),(R u1 Z8 1)⟩,⟨Z1147,(R Z5041 u76 76),Z1147,Z1147⟩,⟨Z2206,Z5972,Z2206,Z2206⟩,⟨Z2870,(R Z7023 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4096 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1472 29),Z5305,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z6386,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7293 u16 16),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4492 u91 91),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u43 Z1802 43),(R (R Z5466 u22 22) u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R Z6715 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3262,(R Z7392 u16 16),Z3262,Z3262⟩⟩,⟨⟨Z767,Z4730,Z767,Z767⟩,⟨Z1981,(R Z5760 u96 96),Z1981,Z1981⟩,⟨Z2734,Z6834,Z2734,Z2734⟩,⟨Z3519,(R Z7552 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,Z7787,(R u65 Z31 65)⟩,⟨(R u87 Z1190 87),(R Z5202 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2233 107),Z6102,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,(R Z7076 u40 40),Z2886,Z2886⟩⟩,⟨⟨Z244,Z4217,Z244,Z244⟩,⟨(R u29 Z1573 29),(R (R Z5355 u84 84) u91 91),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6460,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7320 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4570 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1866,(R Z5486 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R Z6758 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,Z7425,Z3324,Z3324⟩⟩,⟨⟨Z883,(R (R (R Z4942 u76 76) u84 84) u96 96),Z883,Z883⟩,⟨(R Z2017 u40 40),(R Z5779 u96 96),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2774,(R Z6869 u40 40),Z2774,Z2774⟩,⟨Z3601,(R Z7599 u40 40),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7809,(R u65 Z64 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5249 u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2270 107),(R Z6242 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,(R Z7146 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4254 u22 22) u84 84),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5383 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2483,Z6588,Z2483,Z2483⟩,⟨(R Z3184 u64 64),(R Z7340 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4608,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1885,(R (R Z5664 u91 91) u96 96),Z1885,Z1885⟩,⟨Z2640,Z6780,Z2640,Z2640⟩,⟨Z3395,(R Z7467 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z992,(R (R Z4962 u22 22) u76 76),Z992,Z992⟩,⟨Z2076,Z5810,Z2076,Z2076⟩,⟨Z2804,(R Z6917 u16 16),Z2804,Z2804⟩,⟨Z3653,(R Z7637 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u76 76),(R Z7845 u64 64),(R u65 Z117 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5279,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2316 109),Z6302,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z7206,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4336 u22 22),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1768,(R Z5410 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z6650 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3235 u64 64),(R (R Z7371 u16 16) u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z718 78),Z4672,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1943,(R Z5691 u91 91),Z1943,Z1943⟩,⟨Z2681,Z6802,Z2681,Z2681⟩,⟨Z3463,(R Z7506 u40 40),Z3463,Z3463⟩⟩,⟨⟨Z1125,(R (R Z5017 u76 76) u96 96),Z1125,Z1125⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5852,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2832 87),(R Z6965 u40 40),(R u87 Z2832 87),(R u87 Z2832 87)⟩,⟨Z3713,(R Z7672 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7772,(R u65 Z19 65)⟩,⟨(R u87 Z1178 87),(R Z5047 u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2216 43),Z5984,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2874,(R Z7033 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z194,(R Z4108 u76 76),Z194,Z194⟩,⟨(R u29 Z1477 29),(R (R (R Z5315 u22 22) u84 84) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6406,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3089 124),(R (R Z7301 u16 16) u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4500 u91 91),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u107 Z1827 107),(R (R Z5471 u22 22) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6728,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3293,Z7399,Z3293,Z3293⟩⟩,⟨⟨Z775,(R (R Z4925 u76 76) u91 91),Z775,Z775⟩,⟨Z1985,(R Z5764 u96 96),Z1985,Z1985⟩,⟨Z2746,Z6849,Z2746,Z2746⟩,⟨Z3545,Z7558,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7791,(R u1 Z36 1)⟩,⟨(R u87 Z1194 87),(R Z5207 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2238 107),(R Z6146 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,(R Z7106 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4222,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1579,(R (R Z5359 u84 84) u91 91),Z1579,Z1579⟩,⟨Z2435,(R Z6472 u40 40),Z2435,Z2435⟩,⟨(R u109 Z3134 109),(R (R Z7326 u16 16) u40 40),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4582 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1873,(R Z5493 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6766 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,Z7429,Z3328,Z3328⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4946 u76 76) u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2022,(R Z5785 u96 96),Z2022,Z2022⟩,⟨Z2779,(R (R Z6873 u40 40) u64 64),Z2779,Z2779⟩,⟨Z3616,(R Z7606 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7816 u64 64),(R u65 Z68 65)⟩,⟨(R Z1278 u26 26),(R Z5256 u91 91),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6252 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z2971 u26 26),(R Z7158 u40 40),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z341,(R (R Z4276 u84 84) u96 96),Z341,Z341⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6599 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,(R Z7345 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u78 Z699 78),Z4620,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1889,(R (R Z5668 u91 91) u96 96),Z1889,Z1889⟩,⟨Z2651,Z6785,Z2651,Z2651⟩,⟨Z3413,(R Z7475 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z999,(R (R Z4993 u76 76) u91 91),Z999,Z999⟩,⟨Z2081,Z5817,Z2081,Z2081⟩,⟨(R Z2812 u23 23),(R Z6921 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z3668,(R Z7654 u40 40),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4060 u76 76) u84 84),(R Z7851 u64 64),(R u65 Z127 65)⟩,⟨(R u90 Z1358 90),Z5284,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2322 109),(R Z6326 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2991 90),(R Z7237 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z406,(R Z4353 u22 22),Z406,Z406⟩,⟨Z1772,(R Z5417 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z6669 u40 40) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3239,(R (R Z7376 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u78 Z722 78),Z4688,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1961,(R Z5698 u91 91),Z1961,Z1961⟩,⟨(R u49 Z2694 49),Z6809,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3488,(R Z7521 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1130,(R Z5023 u76 76),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z6981 u64 64),Z2841,Z2841⟩,⟨Z3733,(R Z7676 u40 40),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7778,(R u65 Z23 65)⟩,⟨(R u87 Z1182 87),(R Z5053 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2223 43),Z6010,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,(R Z7055 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z211 1),(R Z4120 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1519,(R (R Z5320 u22 22) u84 84),Z1519,Z1519⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6422,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3095 124),(R Z7307 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z512,(R Z4554 u96 96),Z512,Z512⟩,⟨Z1837,(R Z5475 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6735,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3301 124),(R Z7405 u40 40),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1989,(R Z5769 u96 96),Z1989,Z1989⟩,⟨(R Z2757 u22 22),Z6853,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3557,(R Z7572 u40 40),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7796 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1198 87),(R Z5214 u22 22),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2242,Z6186,Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z7117 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4230,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1588 29),(R (R Z5374 u84 84) u96 96),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6490 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7331 u16 16) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4592,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1877,(R Z5498 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R Z6771 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3375,(R Z7443 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z936,(R (R Z4951 u76 76) u84 84),Z936,Z936⟩,⟨Z2029,Z5795,Z2029,Z2029⟩,⟨Z2783,(R Z6882 u64 64),Z2783,Z2783⟩,⟨Z3620,(R Z7617 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z3880,(R Z7829 u64 64),Z87⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5270 u96 96),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2308 45),(R Z6266 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7166 u64 64),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4294 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5396 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6610,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3206,(R Z7362 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z708 78),Z4642,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u45 Z1899 45),(R Z5675 u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2659 124),(R Z6792 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3420,(R Z7482 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z1008,(R (R Z4998 u76 76) u91 91),Z1008,Z1008⟩,⟨Z2089,Z5826,Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R Z6929 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3675,Z7658,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4076 u76 76) u91 91),Z141,Z141⟩,⟨(R Z1382 u28 28),Z5288,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6348 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3018 43),Z7261,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4368 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1779,(R (R Z5447 u22 22) u91 91),Z1779,Z1779⟩,⟨Z2522,Z6674,Z2522,Z2522⟩,⟨Z3246,(R (R Z7383 u16 16) u40 40),Z3246,Z3246⟩⟩,⟨⟨(R Z747 u16 16),Z4702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1966 u40 40),(R Z5704 u91 91),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6817 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3495,Z7535,Z3495,Z3495⟩⟩,⟨⟨Z1134,(R Z5029 u76 76),Z1134,Z1134⟩,⟨Z2177,Z5865,Z2177,Z2177⟩,⟨(R (R Z2861 u40 40) u64 64),Z7004,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3756,(R Z7686 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7783 u40 40),(R u65 Z27 65)⟩,⟨(R u87 Z1186 87),(R (R Z5198 u84 84) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2228 107),(R Z6027 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,(R Z7060 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z227 65),(R Z4206 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1563 90),(R (R Z5325 u22 22) u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6438,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3099 124),(R Z7312 u16 16),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4562 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1860 u40 40),(R Z5480 u22 22),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u113 Z2558 113),Z6741,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3314 u96 96),Z7411,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4935 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1993,(R Z5774 u96 96),Z1993,Z1993⟩,⟨Z2769,Z6858,Z2769,Z2769⟩,⟨Z3578,Z7583,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R Z7804 u40 40),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),(R Z5218 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2247 43),Z6218,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),(R Z7139 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4240,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1627,(R (R Z5378 u84 84) u96 96),Z1627,Z1627⟩,⟨Z2479,(R Z6578 u40 40),Z2479,Z2479⟩,⟨(R Z3179 u64 64),(R Z7336 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4600,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1881,(R Z5504 u22 22),Z1881,Z1881⟩,⟨(R u113 Z2617 113),(R Z6775 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3388,Z7457,Z3388,Z3388⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4958 u22 22) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2044,Z5801,Z2044,Z2044⟩,⟨Z2787,Z6893,Z2787,Z2787⟩,⟨Z3637,(R (R Z7622 u40 40) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R (R Z7836 u40 40) u64 64),(R u1 Z100 1)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5275 u96 96),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u45 Z2312 45),(R Z6278 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2983 124),(R (R Z7182 u16 16) u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4308 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1749,(R Z5403 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R Z6627 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3210,(R Z7366 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z712 78),Z4656,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u109 Z1925 109),(R Z5681 u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,Z6797,Z2666,Z2666⟩,⟨Z3436,Z7496,Z3436,Z3436⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z5013 u76 76) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2099 u72 72),Z5833,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2827,(R Z6945 u64 64),Z2827,Z2827⟩,⟨Z3684,Z7663,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z161,(R Z4088 u76 76),Z161,Z161⟩,⟨(R u29 Z1468 29),Z5297,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6370,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3037 107),(R (R Z7282 u40 40) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z463,(R (R Z4476 u91 91) u96 96),Z463,Z463⟩,⟨Z1784,(R (R Z5452 u22 22) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3255,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3255,Z3255⟩⟩,⟨⟨Z751,Z4715,Z751,Z751⟩,⟨Z1973,(R Z5755 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R Z6823 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3501,(R Z7540 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z1143,(R Z5034 u76 76),Z1143,Z1143⟩,⟨Z2201,Z5962,Z2201,Z2201⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7015 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3761,(R Z7706 u40 40),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R Z7731 u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z1175 87),(R Z5043 u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2212 43),Z5976,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2871,(R Z7024 u40 40),Z2871,Z2871⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4100 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1473 29),Z5308,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3083 124),(R Z7294 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4494 u91 91),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z5467 u22 22) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6722,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3263,(R (R Z7394 u16 16) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z772,Z4732,Z772,Z772⟩,⟨Z1982,(R Z5761 u96 96),Z1982,Z1982⟩,⟨Z2737,Z6835,Z2737,Z2737⟩,⟨Z3521,(R Z7553 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7788,(R u65 Z32 65)⟩,⟨(R u87 Z1191 87),(R Z5203 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2234 107),Z6118,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,(R Z7081 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z247,Z4218,Z247,Z247⟩,⟨(R u29 Z1575 29),(R (R Z5356 u84 84) u91 91),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6466,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7321 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4572 u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1867,(R Z5487 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z6763 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,Z7426,Z3325,Z3325⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4943 u76 76) u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z2018 u40 40),(R Z5781 u96 96),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2775,(R Z6870 u40 40),Z2775,Z2775⟩,⟨Z3613,Z7600,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7811 u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z1231 87),(R Z5250 u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6246 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2963,(R Z7151 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4256 u22 22) u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5384 u84 84),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2484,Z6594,Z2484,Z2484⟩,⟨Z3185,(R Z7341 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R u109 Z657 109),Z4614,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1886,(R (R Z5665 u91 91) u96 96),Z1886,Z1886⟩,⟨Z2647,Z6781,Z2647,Z2647⟩,⟨Z3397,(R Z7468 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z993,(R (R Z4964 u22 22) u76 76),Z993,Z993⟩,⟨Z2077,Z5812,Z2077,Z2077⟩,⟨(R Z2809 u23 23),(R Z6918 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3654,Z7638,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u76 76),(R Z7847 u64 64),(R u65 Z118 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5280,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2317 109),Z6304,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7221 u40 40),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4344 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1769,(R Z5411 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6654 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3236 u64 64),(R Z7372 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z719 78),Z4676,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1949,(R Z5692 u91 91),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6803,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,Z7507,Z3464,Z3464⟩⟩,⟨⟨Z1127,(R (R Z5019 u76 76) u96 96),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5853,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),Z6973,(R u87 Z2833 87),(R u87 Z2833 87)⟩,⟨Z3716,(R Z7673 u40 40),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7775 u64 64),(R u65 Z20 65)⟩,⟨(R u87 Z1179 87),(R Z5049 u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2218 43),Z6002,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2875,(R Z7036 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z195 1),(R Z4114 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1480 29),(R (R (R Z5317 u22 22) u84 84) u96 96),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6414,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7302 u16 16),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4506 u91 91),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u107 Z1828 107),(R (R Z5472 u22 22) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6730 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3295 124),Z7400,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z776,(R (R Z4927 u76 76) u96 96),Z776,Z776⟩,⟨Z1986,(R Z5766 u96 96),Z1986,Z1986⟩,⟨Z2748,(R Z6850 u40 40),Z2748,Z2748⟩,⟨Z3546,(R Z7560 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7792,(R u1 Z37 1)⟩,⟨(R u87 Z1195 87),(R (R Z5210 u22 22) u91 91),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2239 107),(R Z6166 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,Z7109,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z281 78),Z4224,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1582,(R (R Z5361 u84 84) u91 91),Z1582,Z1582⟩,⟨(R (R Z2456 u40 40) u64 64),Z6474,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u109 Z3137 109),(R Z7327 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4584 u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1874,(R Z5494 u22 22),Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R Z6767 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,Z7431,Z3339,Z3339⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4947 u76 76) u84 84),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2025,(R Z5788 u96 96),Z2025,Z2025⟩,⟨Z2780,Z6875,Z2780,Z2780⟩,⟨Z3617,Z7608,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7817 u64 64),(R u65 Z69 65)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5257 u91 91),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2299 45),(R Z6258 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7159 u40 40),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4280 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5390 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6600 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3198,(R (R Z7347 u16 16) u40 40),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z700 78),Z4624,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1890,(R (R Z5670 u91 91) u96 96),Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z6787 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3415,(R Z7476 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z1001,(R (R Z4994 u76 76) u91 91),Z1001,Z1001⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨Z2815,(R Z6923 u16 16),Z2815,Z2815⟩,⟨Z3671,Z7655,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4062 u22 22) u76 76),(R Z7852 u64 64),(R u65 Z128 65)⟩,⟨Z1371,Z5285,Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z6330,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z7258,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R Z4354 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1773,(R (R (R Z5444 u22 22) u91 91) u96 96),Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3241,(R (R Z7377 u16 16) u40 40),Z3241,Z3241⟩⟩,⟨⟨(R u78 Z723 78),Z4690,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1962,(R Z5700 u91 91),Z1962,Z1962⟩,⟨(R u49 Z2700 49),(R Z6812 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3489,Z7532,Z3489,Z3489⟩⟩,⟨⟨Z1131,(R Z5024 u76 76),Z1131,Z1131⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨Z2844,(R Z6986 u40 40),Z2844,Z2844⟩,⟨Z3735,(R (R Z7677 u40 40) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7779,(R u65 Z24 65)⟩,⟨(R u87 Z1183 87),(R Z5056 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2224 43),Z6012,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R Z7056 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z221 65),(R Z4192 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1523 29),(R (R Z5321 u22 22) u84 84),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 Z2363 109),(R Z6426 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7308 u16 16),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4556 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1853,(R Z5476 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6736,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3302 124),Z7406,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4931 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1990,(R Z5770 u96 96),Z1990,Z1990⟩,⟨(R Z2759 u22 22),(R Z6855 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3559,Z7573,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R Z7797 u40 40),(R u1 Z41 1)⟩,⟨(R u87 Z1199 87),(R Z5215 u22 22),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2243 43),Z6198,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2924 113),(R Z7122 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4232,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1591,(R (R Z5375 u84 84) u96 96),Z1591,Z1591⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6492 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3153 u93 93),(R Z7332 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1878,(R Z5499 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R Z6772 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3378,Z7454,Z3378,Z3378⟩⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4954 u22 22) u76 76) u91 91),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨Z2784,(R Z6883 u64 64),Z2784,Z2784⟩,⟨Z3632,(R Z7618 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7831 u64 64),Z88⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5271 u96 96),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2309 45),(R (R Z6270 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2978,(R Z7169 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u87 Z346 87),(R Z4296 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1731,(R Z5397 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6614,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3207,(R Z7363 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z709 78),Z4644,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1913,(R Z5678 u91 91),Z1913,Z1913⟩,⟨Z2660,Z6793,Z2660,Z2660⟩,⟨Z3432,(R Z7485 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z1042,(R (R Z5000 u76 76) u91 91),Z1042,Z1042⟩,⟨Z2092,Z5827,Z2092,Z2092⟩,⟨Z2821,(R Z6930 u16 16),Z2821,Z2821⟩,⟨Z3677,(R Z7659 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4082 u76 76) u96 96),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1383 u28 28),Z5290,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),Z6350,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7264 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4473 u91 91) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1780,(R (R Z5448 u22 22) u91 91),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3248,(R (R Z7384 u16 16) u40 40),Z3248,Z3248⟩⟩,⟨⟨(R Z748 u16 16),Z4704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1967 u40 40),(R Z5707 u91 91),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2714 113),Z6818,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩,⟨⟨Z1137,(R Z5030 u76 76),Z1137,Z1137⟩,⟨Z2178,Z5868,Z2178,Z2178⟩,⟨(R Z2863 u40 40),Z7005,(R Z2863 u40 40),(R Z2863 u40 40)⟩,⟨Z3758,(R Z7687 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7784 u40 40),(R u65 Z28 65)⟩,⟨(R u87 Z1187 87),(R Z5199 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2229 107),Z6050,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R (R Z7062 u16 16) u40 40),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z232 65),(R Z4208 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5326 u22 22) u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6442,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R (R Z7314 u16 16) u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z525 43),(R Z4564 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1862 u40 40),(R Z5481 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2574,(R Z6742 u40 40),Z2574,Z2574⟩,⟨Z3317,(R Z7417 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1994,(R Z5775 u96 96),Z1994,Z1994⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩,⟨Z3579,Z7584,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R Z7805 u40 40),(R u1 Z45 1)⟩,⟨Z1219,(R Z5220 u22 22),Z1219,Z1219⟩,⟨(R u43 Z2249 43),(R Z6230 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2937 113),Z7140,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5380 u84 84) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2480,(R Z6580 u40 40),Z2480,Z2480⟩,⟨(R Z3180 u64 64),(R (R Z7337 u16 16) u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4604,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1882,(R Z5505 u22 22),Z1882,Z1882⟩,⟨Z2626,(R Z6777 u16 16),Z2626,Z2626⟩,⟨Z3392,(R Z7460 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4959 u22 22) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2046,Z5802,Z2046,Z2046⟩,⟨Z2789,(R Z6895 u40 40),Z2789,Z2789⟩,⟨Z3639,(R Z7626 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7837 u40 40),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z5276 u96 96),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2313 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2984 124),Z7190,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4322 u22 22) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1754,(R Z5404 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z6628 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R Z7367 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z714 78),Z4660,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u109 Z1930 109),(R Z5682 u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2668 124),Z6798,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3439,(R Z7500 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z5014 u76 76) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z2100 u72 72),Z5834,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2828 87),Z6950,(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z3688,Z7664,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z165,(R Z4090 u76 76),Z165,Z165⟩,⟨(R u29 Z1469 29),Z5299,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6374,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),(R Z7286 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z474,(R Z4478 u91 91),Z474,Z474⟩,⟨(R u43 Z1789 43),(R (R Z5453 u22 22) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6697 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3258,(R Z7388 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z755,Z4716,Z755,Z755⟩,⟨Z1975,(R Z5756 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6824,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3505,Z7541,Z3505,Z3505⟩⟩,⟨⟨Z1144,(R Z5035 u76 76),Z1144,Z1144⟩,⟨Z2202,(R Z5965 u16 16),Z2202,Z2202⟩,⟨Z2867,(R Z7016 u40 40),Z2867,Z2867⟩,⟨Z3762,Z7708,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36379 ok36379)
