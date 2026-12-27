import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16779149532) (lf 7600977402648716738632) (lf 57349)) (node (lf 10478164980977407000588) (lf 139648916504604) (lf 1062963872007028816) (lf 10478164980977407000588)) (node (lf 1144019871287656606) (lf 86871619387416) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827019) (lf 136350717116456) (lf 1827019) (lf 1827019))) (node (node (lf 40134926082057) (lf 3326245) (lf 122606552809508) (lf 40134926082057)) (node (lf 127005875314855) (lf 12886237248) (lf 127555295051826) (lf 127005875314855)) (node (lf 128107668906181) (lf 9150449835259330035736) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 9371765739143089799212) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3539285) (lf 720657313635139596) (lf 918828891648401540)) (node (lf 16174620817) (lf 1116998271643877440) (lf 16174620817) (lf 16174620817)) (node (lf 1712209) (lf 1080962874132037660) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 136352327729216) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980840614172431630340) (lf 107212047613968) (lf 765699907515662356) (lf 83418980840614172431630340)) (node (lf 1107989974220062870) (lf 9150359758868735950864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 972894631594852500) (lf 8264916051025648255006) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16175194349) (lf 1144014369366425654) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1335435) (lf 3195139) (lf 8855446074954330406990) (lf 1335435)) (node (lf 8191210140627843104910) (lf 954870333990141982) (lf 93469494558756) (lf 8191210140627843104910)) (node (lf 55531042086981) (lf 8264898033328603856920) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241755165) (lf 954855485616898088) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 3506487) (lf 1004417078864248894) (lf 110512261177481)) (node (lf 57727112224777) (lf 16644595832) (lf 127556100358206) (lf 57727112224777)) (node (lf 5302214667) (lf 864777994168942620) (lf 5302214667) (lf 5302214667)) (node (lf 15906676901) (lf 9371864818334892130348) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 3490145) (lf 6272631652368769122316) (lf 711647915559436422)) (node (lf 133602945179827) (lf 954876383787122766) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418129) (lf 123151745237020) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722466349) (lf 123159127523406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080579607) (lf 918841536031588368) (lf 9932570644) (lf 2080579607)) (node (lf 66524279119897) (lf 8264952072126085890064) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023641) (lf 6715425577628246376478) (lf 2023641) (lf 2023641)) (node (lf 13724918087123332661300) (lf 900825483422728250) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 87970326142988) (lf 13221568645)) (node (lf 1008911880453079184) (lf 1144021519011135528) (lf 93469628776486) (lf 1008911880453079184)) (node (lf 5302198343) (lf 116558433779736) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 8855337967672552390696) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3506497) (lf 7674485120582419595272) (lf 11476770955)) (node (lf 128654404575394) (lf 1116991674574110772) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344827939109294114947084) (lf 1080956277062172700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 109963242962996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956877) (lf 3285391) (lf 8560145011103226118156) (lf 9731956877)) (node (lf 7852204085) (lf 756683904920027152) (lf 7852204085) (lf 7852204085)) (node (lf 132505178579145) (lf 1144024264971190300) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 9150404814656219037748) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282159239) (lf 83567380480024) (lf 1071946882005975076) (lf 12282159239)) (node (lf 4362559541) (lf 7600923328666862616592) (lf 4362559541) (lf 4362559541)) (node (lf 6510288969) (lf 1080950779504181278) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 954876376337989690) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 1044957718626762766) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 927836086473162787) (lf 104465013653546) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 9150404799263056248856) (lf 57729259970569) (lf 57729259970569)) (node (lf 876579) (lf 139649520484396) (lf 876579) (lf 876579))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 93467615510536) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 131954482479162) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 475164) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789388489) (lf 139650191573046) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14027071633) (lf 3506553) (lf 7674584203072756809742) (lf 14027071633)) (node (lf 34638441930791) (lf 7526983229984559317008) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 756691602709479454) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 9371810779537410097204) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 720660063086346376) (lf 1335324) (lf 11946688562) (lf 720660063086346376)) (node (lf 35738356211743) (lf 756688302966538264) (lf 35738356211743) (lf 35738356211743)) (node (lf 761939) (lf 9371900839435329765406) (lf 761939) (lf 761939)) (node (lf 136905708339416) (lf 7822338327135587500096) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 286731) (lf 14093884496544902529118) (lf 8265069196502723313736) (lf 286731)) (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 1062977066146562152) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 7084261376612771282968) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056403) (lf 7379508369780556333096) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209030) (lf 3260711) (lf 14161313828) (lf 79791760605869320014209030)) (node (lf 1035920284480454790) (lf 13423370312) (lf 12751192120) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 8265060162915189489688) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 1008900880973905964) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3490135) (lf 7674512144379207122956) (lf 43432789811215)) (node (lf 131952939434128) (lf 1144021520621748288) (lf 131952939434128) (lf 131952939434128)) (node (lf 44535523155985) (lf 864791188308672540) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960235) (lf 116561655005256) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 878296495001272336) (lf 1044923084413141012) (lf 99516071190661)) (node (lf 66524279136309) (lf 9664151568) (lf 66524279136309) (lf 66524279136309)) (node (lf 974937) (lf 98966650126366) (lf 974937) (lf 974937)) (node (lf 16175177961) (lf 8265006136212335362102) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9150666041026793046100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 11274616867) (lf 97867541135396) (lf 106113677910169)) (node (lf 125907840344261) (lf 774702702684110872) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1144006672785031208) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454313395251101828) (lf 3277113) (lf 1071979320820219984) (lf 7379454313395251101828)) (node (lf 11342766217) (lf 819754099167117364) (lf 8781587035567761784900) (lf 11342766217)) (node (lf 13758980235) (lf 954849988058529820) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 8855392013067104190508) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764486) (lf 3195235) (lf 90169349013516) (lf 927828394321764486)) (node (lf 8929043885775664726162) (lf 1144030864524427348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 918839882200645660) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726093) (lf 123159530176596) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691175955) (lf 1144021517400522768) (lf 114359142055956) (lf 3691175955)) (node (lf 66524279021593) (lf 8264961079325340647440) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 8264952079822667284510) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 1008911876090232890) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 1004407179904008204) (lf 11074183301)) (node (lf 352291) (lf 878300894926897196) (lf 104464745218086) (lf 352291)) (node (lf 13893181639) (lf 139648178307096) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457315920) (lf 9371900844932887904296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476885643) (lf 3195205) (lf 765699906710355976) (lf 11476885643)) (node (lf 1417261) (lf 107214597996598) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 810742494416699420) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642281) (lf 131953475846196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715087) (lf 3482023) (lf 8560226075896518934540) (lf 10805715087)) (node (lf 3557072917) (lf 900799095143366672) (lf 3557072917) (lf 3557072917)) (node (lf 132505178579089) (lf 1117004865827602460) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574799) (lf 918833285130829876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 1044926383753330726) (lf 31337759285257)) (node (lf 3959857181) (lf 9371810759746200797200) (lf 3959857181) (lf 3959857181)) (node (lf 5973286937) (lf 7600923336363444011038) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 1117009263874179130) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 14161182740) (lf 13356032135)) (node (lf 99517413499013) (lf 1144008871808172067) (lf 8707800044979138199594) (lf 99517413499013)) (node (lf 99135754491495030974873608) (lf 918817891968040984) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925349) (lf 8264952087519248678956) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3391821) (lf 7231979435594699227144) (lf 95117487743115)) (node (lf 15906218149) (lf 900827140743299136) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 13825064988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 13825065018) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82814444134824463330082835) (lf 3244411) (lf 855761998687174670) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 92368640737296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 7822176178857304195102) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 8855392017465150701620) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134344) (lf 100066497314844) (lf 129753110380600) (lf 972865490711134344)) (node (lf 69823216705591) (lf 819738698689249304) (lf 69823216705591) (lf 69823216705591)) (node (lf 680011) (lf 94569274638376) (lf 680011) (lf 680011)) (node (lf 8523833459) (lf 9371864829330008408128) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 9371900862525073948744) (lf 1204357)) (node (lf 88521357615247) (lf 819744752982736926) (lf 15839002732) (lf 88521357615247)) (node (lf 614467) (lf 8855148807692109463576) (lf 614467) (lf 614467)) (node (lf 2056347) (lf 819747495050919976) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3244331) (lf 1062972119015325738) (lf 110511187370119)) (node (lf 31338833174565) (lf 14228676692) (lf 15570108472) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 9371900836136794882072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 7527172396562072010796) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 87970325921804) (lf 9961593089371192508422)) (node (lf 32439284441139) (lf 1008916280780783688) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192783) (lf 1008906378532012060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846282987) (lf 139651399532616) (lf 16846282987) (lf 16846282987))) (node (node (lf 810731505810817156) (lf 13087408144) (lf 738671706507608084) (lf 810731505810817156)) (node (lf 31339772715033) (lf 113259361976336) (lf 31339772715033) (lf 31339772715033)) (node (lf 778263) (lf 109961766567966) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 8855337975369133785142) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 1004379691844468744) (lf 4630585349)) (node (lf 123708011454623) (lf 810740302842593320) (lf 7674701308757696561188) (lf 123708011454623)) (node (lf 125908377247941) (lf 9371720692151699734552) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 7822284270745919422504) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3277117) (lf 15972810835) (lf 1138699)) (node (lf 15637749925) (lf 864790088998453300) (lf 127557308317776) (lf 15637749925)) (node (lf 1679437) (lf 1144001175226662940) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 9150593961442522431532) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3457383) (lf 7010528436916257636364) (lf 44531361898509)) (node (lf 3825639475) (lf 1144046259834699888) (lf 3825639475) (lf 3825639475)) (node (lf 114912858316945) (lf 1080969471201902620) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177933) (lf 131956428636256) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893331) (lf 878294296514854936) (lf 747687708834709540) (lf 10268893331)) (node (lf 4228341811) (lf 918813493921529872) (lf 4228341811) (lf 4228341811)) (node (lf 1630359) (lf 7084369466302363254814) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 954873077803057210) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1105927) (lf 3391763) (lf 14966423564) (lf 1105927)) (node (lf 1400995) (lf 94561892663331) (lf 129753513033766) (lf 1400995)) (node (lf 13893165191) (lf 7527082313574408159256) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 105564659515436) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 15944059559947) (lf 3342661) (lf 1044923083607834632) (lf 15944059559947)) (node (lf 7315234859) (lf 954870335600754742) (lf 7315234859) (lf 7315234859)) (node (lf 130306960629901) (lf 918828887084204060) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751456828358694338600) (lf 105565330604086) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940489) (lf 3277173) (lf 129751768203276) (lf 9731940489)) (node (lf 99517816152213) (lf 1080943082922541072) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 1117005965339246620) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 1116991671687921716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84628054252196339615170568) (lf 1008913529116033048) (lf 936842191719497770) (lf 84628054252196339615170568)) (node (lf 4362444829) (lf 8265042144118633463824) (lf 4362444829) (lf 4362444829)) (node (lf 16711885013) (lf 8855337962174994251806) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 1144037459110920250) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 40133315338247) (lf 3473695) (lf 104464342736958) (lf 40133315338247)) (node (lf 8412490009117514285188) (lf 13087703092) (lf 130853293113386) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 1080947480969297944) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 819749694074175532) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3440975) (lf 107761266884616) (lf 112709673787525)) (node (lf 12953428137) (lf 927847081589628992) (lf 12953428137) (lf 12953428137)) (node (lf 100949364644899552838074382) (lf 16643981340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 16643981370) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 104463134605326) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7822176171160722800656) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 94568603549726) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 9150666023434607001652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378259) (lf 109964249595932) (lf 1062953976402378814) (lf 1946378259)) (node (lf 106115691372703) (lf 918817891967795224) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 11274764328) (lf 614427) (lf 614427)) (node (lf 13946306040905086091322) (lf 9371873836529263165504) (lf 13946306040905086091322) (lf 13946306040905086091322))))) (node (node (node (node (lf 1204359) (lf 1148555359906676926) (lf 8855365009061525962828) (lf 1204359)) (node (lf 105014166282383) (lf 878307491057238046) (lf 91270471270436) (lf 105014166282383)) (node (lf 1613893) (lf 6715371531134182948888) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 9150404808059149271080) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001325701) (lf 3277107) (lf 127550328823864) (lf 92919001325701)) (node (lf 57728185999399) (lf 15033983072) (lf 8560172060188781084734) (lf 57728185999399)) (node (lf 5302231115) (lf 10603446300) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 9371846803936382615596) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431687) (lf 3375457) (lf 1044923083876270092) (lf 113809185431687)) (node (lf 92487031319406406334308386) (lf 954875282128011340) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418185) (lf 105557411708956) (lf 62127843418185) (lf 62127843418185)) (node (lf 15772246187) (lf 131955086458956) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 107212047859728) (lf 801722101290909716) (lf 954862087049461892)) (node (lf 35737953542169) (lf 136349106503696) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 123155906297886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 9150539923744552026166) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 122604673761288) (lf 4630814725)) (node (lf 123708011454609) (lf 107213658472488) (lf 114360215797796) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 105563317338136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827023) (lf 9371810772940340330536) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3375425) (lf 7010393326728413020168) (lf 2885804043)) (node (lf 1400875) (lf 1008905283517022260) (lf 13959594064) (lf 1400875)) (node (lf 59928551661581) (lf 864783491727163420) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 9372062976718496792620) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851336) (lf 3178861) (lf 97865930522636) (lf 1225023080250851336)) (node (lf 7852171315) (lf 684626312090026000) (lf 7852171315) (lf 7852171315)) (node (lf 132506252353743) (lf 927851479636181020) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676909) (lf 139654083887216) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 819738699561877528) (lf 855774099891798052) (lf 10671546515)) (node (lf 3959840795) (lf 1116971880478621712) (lf 3959840795) (lf 3959840795)) (node (lf 6510288981) (lf 900806791725006878) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 1008918473160097850) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 122605076414478) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 900827139401121836) (lf 1062942977796014122) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 819738698957897752) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 116559775957036) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3424585) (lf 90169080578056) (lf 42333143965709)) (node (lf 59926403915789) (lf 116559171977274) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1116987273641295900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 116560447045686) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940557) (lf 3408249) (lf 87970460139534) (lf 14026940557)) (node (lf 12148048020) (lf 6346391609265000529936) (lf 12148048020) (lf 12148048020)) (node (lf 8855446076609906966672) (lf 1144046255204073500) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773485263) (lf 7600923348458071916596) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 89620801110044) (lf 93469226729514) (lf 84122774184073)) (node (lf 1564735) (lf 8855355968876922372112) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 9150503881753393463326) (lf 15101272217) (lf 15101272217)) (node (lf 13872496542763149099064) (lf 7822320312737077985344) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 40134925950981) (lf 3195173) (lf 1310803) (lf 40134925950981)) (node (lf 10846928731713944436742) (lf 1335354) (lf 11945836594) (lf 10846928731713944436742)) (node (lf 128106595147913) (lf 7600923333064909127704) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 7822239236948668891180) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3375445) (lf 129751499767816) (lf 918813498284261508)) (node (lf 16174817453) (lf 1080969471201902627) (lf 16174817453) (lf 16174817453)) (node (lf 8191291231262545068174) (lf 864790088797028380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 113262583201856) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46731190542357) (lf 3506559) (lf 8707908115977032499214) (lf 46731190542357)) (node (lf 855784546461073558) (lf 774698304637599760) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 7379472335485979164702) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662138960) (lf 918834384642457654) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671579283) (lf 123156241842204) (lf 1044942876427747396) (lf 10671579283)) (node (lf 105565935550622) (lf 1080947480969052184) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810643) (lf 113260972589096) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 8855446067257749012544) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 286725) (lf 16779149532) (lf 8265060189303468556360) (lf 286725)) (node (lf 1302559) (lf 139651063988252) (lf 1071971071261786192) (lf 1302559)) (node (lf 139650796011678) (lf 6641539518842936737816) (lf 139650796011678) (lf 139650796011678)) (node (lf 2056415) (lf 139649252048936) (lf 2056415) (lf 2056415))) (node (node (lf 79790579942186610048679940) (lf 3162407) (lf 1044957720103157796) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 12885450816) (lf 11946328114) (lf 127005875298439)) (node (lf 128106595131529) (lf 9371810764144247308312) (lf 128106595131529) (lf 128106595131529)) (node (lf 1597603) (lf 900814488306401324) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3359063) (lf 6051198665889813790732) (lf 1171471)) (node (lf 16174817425) (lf 1144019866924613667) (lf 16174817425) (lf 16174817425)) (node (lf 44535523156041) (lf 1116991671687872540) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255299691) (lf 139650862661696) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516071190675) (lf 878288798419763216) (lf 801728704534691860) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 9371720687753653223440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 8855211861385427648542) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175194345) (lf 7527136373262611120182) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1597579) (lf 3227907) (lf 8855446078252865290324) (lf 1597579)) (node (lf 8191210140627843072142) (lf 1008913529518686238) (lf 801730897383931940) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 9150341748868272947224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1008898681950650408) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261243017) (lf 3522871) (lf 1071979319612260414) (lf 110512261243017)) (node (lf 57728185999369) (lf 17046683683) (lf 129755123646526) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 900806791724777500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 9150512896649229615148) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 6567779557548658819084) (lf 7600770206283894702214)) (node (lf 133602945163411) (lf 1008919579315667022) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 131948912001052) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429734148749317144620) (lf 131955220676686) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677910023) (lf 954870333050617872) (lf 104463537258516) (lf 1677910023)) (node (lf 35737953443865) (lf 9371756716550672252944) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 810734798238023710) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 918839882200645690) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 122606285062156) (lf 10000375941)) (node (lf 1008911880453030032) (lf 11544059948) (lf 801731996895559718) (lf 1008911880453030032)) (node (lf 6912811079) (lf 123155503644696) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 9371846801737359360040) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3522881) (lf 78074452492296) (lf 13624254603)) (node (lf 1053936882281627786) (lf 1116999922052169780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 1116985074618007580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 112162266251316) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3375473) (lf 104463000387596) (lf 114908697059469)) (node (lf 31339638464533) (lf 9663905808) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 927853678659469340) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856929871) (lf 9371765743541136310324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6715326495144419672198) (lf 107212584730648) (lf 90170691846180) (lf 6715326495144419672198)) (node (lf 4362559533) (lf 8265006115321614434320) (lf 4362559533) (lf 4362559533)) (node (lf 8120967257) (lf 1116979577060016158) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 1080977167783411770) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 1071972719321268238) (lf 13355786375)) (node (lf 99517413531813) (lf 1008900885470511148) (lf 7674728333653995716650) (lf 99517413531813)) (node (lf 57729796874249) (lf 9371765728147973521432) (lf 57729796874249) (lf 57729796874249)) (node (lf 942115) (lf 6715425585324827770924) (lf 942115) (lf 942115))) (node (node (lf 81000833945388945089052676) (lf 3293515) (lf 882780298319167496) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 136352529055802) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 12885426204) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 12885426234) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 90169483231246) (lf 7674566190327676371080)) (node (lf 31339772698647) (lf 8855148803294062952464) (lf 31339772698647) (lf 31339772698647)) (node (lf 679955) (lf 7084306415907579953182) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 8855337974269622157364) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7969714099905612644488) (lf 548892) (lf 104464342564920) (lf 7969714099905612644488)) (node (lf 69823350956087) (lf 774702701744455704) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 9150666011339979096094) (lf 761931) (lf 761931)) (node (lf 136905708339416) (lf 8265060184905422045248) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 8855365006862502707272) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 774706001822973982) (lf 1071984265401319528) (lf 10551960982613777367054)) (node (lf 12953575585) (lf 7379409281792660979736) (lf 12953575585) (lf 12953575585)) (node (lf 1728667) (lf 8855247895680004816936) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605869320014209028) (lf 3326247) (lf 14966620196) (lf 79791760605869320014209028)) (node (lf 8486322021408760414342) (lf 13691805772) (lf 1044949469739221048) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 8265096191712208519192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 1080958476085575724) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3539287) (lf 738678309214519308) (lf 43432789794827)) (node (lf 131954281644176) (lf 918844288233209928) (lf 131954281644176) (lf 131954281644176)) (node (lf 53331750412361) (lf 918834384642424860) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846266603) (lf 123158724870216) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235077) (lf 9663963152) (lf 87970863284244) (lf 117108257235077)) (node (lf 35737953558569) (lf 105562780467216) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 100066161770526) (lf 729111) (lf 729111)) (node (lf 16175177937) (lf 8855301946572114755638) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1089541) (lf 3293443) (lf 9372026969911710318676) (lf 1089541)) (node (lf 123705863954585) (lf 11275624488) (lf 936838887815708708) (lf 123705863954585)) (node (lf 112713432342661) (lf 7822194189957278826520) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810645) (lf 7379562412976084877352) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 13959323728) (lf 7379454317793297612932)) (node (lf 15637749927) (lf 98966985719860) (lf 114362363281476) (lf 15637749927)) (node (lf 15772278987) (lf 1008893184392282140) (lf 15772278987) (lf 15772278987)) (node (lf 6912794663) (lf 9150539918246993887276) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394254614662) (lf 3228003) (lf 7010510422517748121612) (lf 927828394254614662)) (node (lf 1089970077883973778) (lf 1144030866671910996) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858317001) (lf 927847081589604380) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906726061) (lf 131955623329876) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080563207) (lf 89620398440472) (lf 127553281785876) (lf 2080563207)) (node (lf 94298575369917379513745432) (lf 9150404794865009737744) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023647) (lf 9150395795362336374814) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 1080969471201902650) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 1044957718492545036) (lf 13221666949)) (node (lf 417827) (lf 819749693805658147) (lf 8560226090190170095654) (lf 417827)) (node (lf 15503794375) (lf 6715425574329711493144) (lf 15503794375) (lf 15503794375)) (node (lf 123709890896033) (lf 98967589650476) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624500363) (lf 3227973) (lf 87970057486344) (lf 13624500363)) (node (lf 3020251173) (lf 878307492667850806) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 819749693805658140) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 136351522422836) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114909770817679) (lf 3506545) (lf 8707800028486463782924) (lf 114909770817679)) (node (lf 7852171301) (lf 918813493921284112) (lf 7852171301) (lf 7852171301)) (node (lf 132506252353737) (lf 1144026463994478620) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 954862082686664756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10330428896601853558792) (lf 918841536568459288) (lf 11141382182) (lf 10330428896601853558792)) (node (lf 3959791645) (lf 7527172381168909221904) (lf 3959791645) (lf 3959791645)) (node (lf 8120901657) (lf 7822284265248361283614) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 1144030862041055290) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7305658333200028598407) (lf 3359007) (lf 14966489108) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 1144008874291871788) (lf 114360618450986) (lf 125906229502117)) (node (lf 99135754527523827993837576) (lf 927825091356999704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990885) (lf 8855247897879028072492) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3457357) (lf 7674701293364533772296) (lf 112709673787531)) (node (lf 15906218125) (lf 918841539252813888) (lf 15906218125) (lf 15906218125)) (node (lf 100948774286038799349235726) (lf 14227767324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 14227767354) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10134659219) (lf 3277179) (lf 936826793187803150) (lf 10134659219)) (node (lf 105015642841255) (lf 756683906128085008) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 8855193846986918133790) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 9371900851529957670964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711117960) (lf 107214597963804) (lf 10738368568) (lf 972865490711117960)) (node (lf 69823216705567) (lf 83566776254488) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007699) (lf 9150359772062875484200) (lf 1007699) (lf 1007699)) (node (lf 8523833451) (lf 7822347334334842257472) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 8855446071655795523656) (lf 1335429)) (node (lf 105014166282395) (lf 878301993499017246) (lf 15973220462) (lf 105014166282395)) (node (lf 1614019) (lf 9150296712871999160344) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 7084369471799921393704) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111943) (lf 3309867) (lf 1071979318270083114) (lf 110512261111943)) (node (lf 22542605918217) (lf 15033172003) (lf 15838576696) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 9150593950447406153752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 8265042159511796252716) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3490139) (lf 855771899526365196) (lf 87420906365067)) (node (lf 32439284424723) (lf 1080973874818842696) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412305) (lf 1080963973643681820) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 113263388508236) (lf 16040943819) (lf 16040943819))) (node (node (lf 954846693886673028) (lf 878300893047848976) (lf 738671710534139924) (lf 954846693886673028)) (node (lf 66524279136297) (lf 116557896908816) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 112160789856286) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 9371846809433940754486) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1004380791356112904) (lf 2483134469)) (node (lf 106113677861009) (lf 878300894658461736) (lf 7674728330355460833316) (lf 106113677861009)) (node (lf 117111747289221) (lf 98966247473176) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 8265006128515753967656) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3326269) (lf 15973736558) (lf 1006739467)) (node (lf 128104447385737) (lf 878307492533633076) (lf 8781713142954398154832) (lf 128104447385737)) (node (lf 42336231399437) (lf 11274616860) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 9371954890327439704108) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3211625) (lf 7674611223571009454092) (lf 44531361882121)) (node (lf 64325255864371) (lf 684626310076760080) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 1116998268757737500) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177901) (lf 136354475212896) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671562903) (lf 13087473688) (lf 765702107344224292) (lf 10671562903)) (node (lf 4228341803) (lf 927820693310488592) (lf 4228341803) (lf 4228341803)) (node (lf 2023575) (lf 7822239229252087496734) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 1008916274136809530) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 122606285078542) (lf 1006706695)) (node (lf 1466531) (lf 94568939208748) (lf 8560090984400371990570) (lf 1466531)) (node (lf 8486430125394151096454) (lf 7600869289869380583448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714764448) (lf 109962706092076) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42333143932939) (lf 3227975) (lf 1071944681372106760) (lf 42333143932939)) (node (lf 59926403964941) (lf 1008913531129298998) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 954857684640038940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 109963377180726) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114908697043081) (lf 3342709) (lf 130851279847436) (lf 114908697043081)) (node (lf 99517749035156) (lf 1116971880478375952) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966728) (lf 1144027563506122780) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 1144013269854797876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573028832560988168) (lf 1080971123154092056) (lf 1044928582776586282) (lf 10330573028832560988168)) (node (lf 3557138461) (lf 8855337954478412857360) (lf 3557138461) (lf 3557138461)) (node (lf 14564368537) (lf 9150485867354883948574) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 1117024657037197370) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 40134925950983) (lf 3490079) (lf 122608298491966) (lf 40134925950983)) (node (lf 8412526037914533249156) (lf 12215148598) (lf 11409457194) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 1143997876692008984) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 7379517379178834346028) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3457359) (lf 8560226073697495678984) (lf 112711552868493)) (node (lf 11611218065) (lf 954870336271843392) (lf 11611218065) (lf 11611218065)) (node (lf 114912858267791) (lf 17046683676) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063144) (lf 17046683706) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3408255) (lf 7674728318260832927758) (lf 1220629)) (node (lf 135801968418983) (lf 94567664025616) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 6641602572536254922782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 9372062981116543303732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946378251) (lf 112163272884252) (lf 1071961175657136190) (lf 1946378251)) (node (lf 140200686117047) (lf 927825091356753944) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 105564391079976) (lf 1007643) (lf 1007643)) (node (lf 2089211) (lf 8265096213702441074752) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 1148553160883421374) (lf 8855446073854818779212) (lf 1335431)) (node (lf 105014031999119) (lf 900827138461597726) (lf 6567806592340562624548) (lf 105014031999119)) (node (lf 46734412161093) (lf 756688304174596120) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 864783491727310888) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3309875) (lf 127558314950712) (lf 110511187370117)) (node (lf 57727112241161) (lf 16107462768) (lf 107764890763326) (lf 57727112241161)) (node (lf 7181279307) (lf 810734797835190300) (lf 7181279307) (lf 7181279307)) (node (lf 15638241477) (lf 8265060173910305767468) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124972175) (lf 3408225) (lf 1071944681640542220) (lf 113810124972175)) (node (lf 92487031301390908245950482) (lf 954875284275494988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 112155286781980) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224444023324234301610) (lf 136353133035596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813060) (lf 864770297587589136) (lf 801722105317441556) (lf 954862087250813060)) (node (lf 66524816023605) (lf 139647641436176) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 131951999451166) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 9371900852629469298742) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 1044957718224109576) (lf 9463472261)) (node (lf 864779649745617040) (lf 864783498371137576) (lf 127554355527716) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 109961363914776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089183) (lf 7527172394363048755240) (lf 2089183) (lf 2089183))) (node (node (lf 5033517067) (lf 3408193) (lf 7231754255613330292744) (lf 5033517067)) (node (lf 10994736881380184383522) (lf 1008913530995081268) (lf 129757942218856) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 900812289282998300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 100067638165556) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250834952) (lf 3244397) (lf 936825693676175372) (lf 1225023080250834952)) (node (lf 64324987412501) (lf 7822104113566684741648) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 1008916274136809500) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906480301) (lf 139654620758136) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 936838893184614436) (lf 12282159251)) (node (lf 8254873651) (lf 1143993478645497872) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 918821190502924318) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 1080976068271767610) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 1004407180038225934) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 918828887084204067) (lf 11408965674) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 7084369463003828371480) (lf 57729259986953) (lf 57729259986953)) (node (lf 876645) (lf 123156845821996) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3457353) (lf 91268592222216) (lf 42334217707533)) (node (lf 7315234829) (lf 116561319460922) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 1144008871808172060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 123157516910646) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715081) (lf 3424633) (lf 855771899660582926) (lf 10805715081)) (node (lf 1499191) (lf 86871082516496) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 1144050653250650140) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773452495) (lf 7822284277342989189172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954912905) (lf 107212987154460) (lf 11409817642) (lf 88520954912905)) (node (lf 35738356244535) (lf 8855364976076177129488) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 9371864810638310735902) (lf 16711885001) (lf 16711885001)) (node (lf 136905708339416) (lf 8855337980866691924032) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 1728672) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 548922) (lf 8560145031993947045938) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 7822284261949826400280) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 8264961094718503436332) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 130851011411976) (lf 7527046280383705464964)) (node (lf 16174653585) (lf 1080969474624847936) (lf 16174653585) (lf 16174653585)) (node (lf 8781650092566125297806) (lf 918833285130780700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052578913616040) (lf 116561118134336) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801155093) (lf 3539327) (lf 129751902421006) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 7379472327789397770256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 990910679573217476) (lf 7527046288075924013086) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1657386792527921232) (lf 954863182198292534) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671579275) (lf 123158389325852) (lf 1062957274937262148) (lf 10671579275)) (node (lf 139650863194294) (lf 1143997876691763224) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810635) (lf 116559507521576) (lf 1810635) (lf 1810635)) (node (lf 16779149532) (lf 9371954901322555981888) (lf 16779149532) (lf 16779149532)))))) (node (node (node (node (node (lf 90119) (lf 1933532) (lf 8855355999663247949896) (lf 90119)) (node (lf 10551960965571011592206) (lf 878294296917508126) (lf 114359947657296) (lf 10551960965571011592206)) (node (lf 1581121) (lf 6715326495137909162008) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 810740295796162600) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 1062972118612672548) (lf 79791760605864921497911300)) (node (lf 819747502366670982) (lf 13087801408) (lf 936853181466918968) (lf 819747502366670982)) (node (lf 128107668971721) (lf 7822320290746845429784) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 918828887084318764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3424599) (lf 6567707499954620760076) (lf 17043571204107)) (node (lf 105564660367504) (lf 1144019869408149568) (lf 105564660367504) (lf 105564660367504)) (node (lf 53331750412365) (lf 1144013269854748700) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960491) (lf 112163608428616) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235091) (lf 774698303698001936) (lf 87970862792724) (lf 117108257235091)) (node (lf 31339772813353) (lf 98965710602256) (lf 31339772813353) (lf 31339772813353)) (node (lf 729171) (lf 9150359766565317345310) (lf 729171) (lf 729171)) (node (lf 16175194321) (lf 7600923349557583544374) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1335443) (lf 3252619) (lf 9150593983432754987092) (lf 1335443)) (node (lf 8191210140077751713934) (lf 1080971123556745246) (lf 7010564478907416199204) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 94568200896536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 1080956277062320168) (lf 15101305037) (lf 15101305037))) (node (node (lf 6198790635083801870468) (lf 3178809) (lf 14966833214) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 17046986878) (lf 130854635290686) (lf 11342766245)) (node (lf 13893214411) (lf 918821190502694940) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 9371873825534146887724) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 3539297) (lf 7674584201973245181964) (lf 927820697673220230)) (node (lf 819754100241744018) (lf 1008922877850550356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53331750363153) (lf 136347495383068) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429720636300764741676) (lf 136353267253326) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 107762072190996) (lf 3691192343)) (node (lf 66524816023593) (lf 819734300911386640) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 7084360459103108497438) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 927847081589604410) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 1004392886252634124) (lf 11074117765)) (node (lf 303139) (lf 13087637548) (lf 936839987327336486) (lf 303139)) (node (lf 4899528711) (lf 131951596797976) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348696) (lf 8855355982071061905448) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10403045515) (lf 3547567) (lf 8781316786604770230280) (lf 10403045515)) (node (lf 1053936882281627786) (lf 1144021519816441908) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 1144006672784883740) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 116560312827956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956873) (lf 3441009) (lf 7674728317161321299980) (lf 9731956873)) (node (lf 64325255864357) (lf 810727101253779472) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 1008918473160097820) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 864790088797077556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 864780748853870616) (lf 11007164452) (lf 1253401)) (node (lf 4362559517) (lf 8855301925681393827856) (lf 4362559517) (lf 4362559517)) (node (lf 6510288921) (lf 1144001175226892318) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 1008922871206674490) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 14161133582) (lf 11208351879)) (node (lf 99517145063557) (lf 1008913530458210348) (lf 107763548586026) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 864774695634288664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106994141370981130044981282) (lf 810742494819418156) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 74774575775752) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 139648916504634) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 13422362652) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835899561) (lf 13422362682) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3187075) (lf 7010510423617259749390) (lf 1204243)) (node (lf 65424767508519) (lf 9150296708473952649232) (lf 65424767508519) (lf 65424767508519)) (node (lf 1745107) (lf 7379454321087469649950) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 9150485879449511854132) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 972865490711134356) (lf 1597468) (lf 114359947362360) (lf 972865490711134356)) (node (lf 69823350956063) (lf 10200776728) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 9372026940224896368670) (lf 1007709) (lf 1007709)) (node (lf 16712007896) (lf 8855355995265201438784) (lf 16712007896) (lf 16712007896))))) (node (node (node (node (lf 1106053) (lf 14093884496544365527102) (lf 8855392028460266979400) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 878296495940796446) (lf 127554087190632) (lf 86441664369572064459407374)) (node (lf 12953567392) (lf 7600770210677578252312) (lf 12953567392) (lf 12953567392)) (node (lf 2056395) (lf 9150395800859894513704) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432583) (lf 3162411) (lf 122606955462698) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 13826023502) (lf 1071971067906097208) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 8855392002071987912728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 1116987273641410604) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3359067) (lf 765699906978791436) (lf 43432789794823)) (node (lf 131954281611408) (lf 927851487487967304) (lf 131954281611408) (lf 131954281611408)) (node (lf 62127843434569) (lf 927841584031383580) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726091) (lf 131954818023496) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 10939924496) (lf 10738630676) (lf 117110136316053)) (node (lf 35737953558553) (lf 109960827043856) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 10603675678) (lf 680007) (lf 680007)) (node (lf 16175145169) (lf 9150449851752004452406) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 872488965) (lf 3326211) (lf 9372062998708729348180) (lf 872488965)) (node (lf 106113677910161) (lf 11274838056) (lf 90167738564644) (lf 106113677910161)) (node (lf 125908377215173) (lf 8264916047727113371672) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810637) (lf 7527136365566029725736) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793767399558) (lf 3178813) (lf 1071984269629177960) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 107214463778868) (lf 127556503011396) (lf 128104447402121)) (node (lf 13893197963) (lf 1080950779503951900) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118569510) (lf 9371900847131911159852) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187857) (lf 3260771) (lf 91268860657676) (lf 1187857)) (node (lf 1089971177395601554) (lf 1080987068958376032) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 954868679756480540) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177957) (lf 136353669906516) (lf 16175177957) (lf 16175177957))) (node (node (lf 3691241495) (lf 107212584484888) (lf 129752305074196) (lf 3691241495)) (node (lf 94300641436780481776877608) (lf 9371765723749927010320) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1826967) (lf 9371756724247253647390) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 1116998268757737530) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 1071979316256817164) (lf 13221798021)) (node (lf 1351843) (lf 819749701120606252) (lf 114360350015526) (lf 1351843)) (node (lf 13490512007) (lf 810731499703140376) (lf 13490512007) (lf 13490512007)) (node (lf 123709622460577) (lf 100067101294636) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 855771899257929736) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 900827140072210486) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 94561892663324) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500509225) (lf 139650057355316) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14026940559) (lf 3178869) (lf 114358605185036) (lf 14026940559)) (node (lf 7852171285) (lf 927820693310242832) (lf 7852171285) (lf 7852171285)) (node (lf 123709085524113) (lf 954876376337989660) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503584176538450182222) (lf 1008905279020417076) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573011789929414664) (lf 927848735823216664) (lf 93469226237994) (lf 10330573011789929414664)) (node (lf 4362510381) (lf 7600959357463881646096) (lf 4362510381) (lf 4362510381)) (node (lf 15101272277) (lf 8265006123018195828766) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 1080987063388209210) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122313) (lf 3408159) (lf 14161281080) (lf 1122313)) (node (lf 6641602578041397330052) (lf 1144021519279570988) (lf 127554758180906) (lf 6641602578041397330052)) (node (lf 99135754527527676485877768) (lf 954846689523875864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 9150395803058917769260) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3359055) (lf 8560145008904202862600) (lf 112711552835723)) (node (lf 130303739076749) (lf 927847081589604387) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 15033171996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 15033172026) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403094675) (lf 3416479) (lf 78073110659086) (lf 10403094675)) (node (lf 105015642841239) (lf 7084306408210998558736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 9150341752166807830558) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 9150593965840568942644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 105564055535644) (lf 1310776) (lf 1269787)) (node (lf 69823216672799) (lf 864774695634042904) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 98967321215016) (lf 679963) (lf 679963)) (node (lf 8523833403) (lf 8265069192104676802624) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597573) (lf 1148555360443678942) (lf 9150593976835685220424) (lf 1597573)) (node (lf 88521357582479) (lf 107212987383838) (lf 1310836) (lf 88521357582479)) (node (lf 1630403) (lf 9371657641756916432920) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 7527091329569755938856) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432581) (lf 3162419) (lf 14161362986) (lf 84122371432581)) (node (lf 57727112241189) (lf 15033720928) (lf 15972810808) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 756691601501437980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 8855337969871575646252) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431691) (lf 3539291) (lf 882793497290637324) (lf 113809185431691)) (node (lf 63225878470707) (lf 1144024269602144328) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843434513) (lf 1116992771199516700) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 116561923440716) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087250813074) (lf 878301992559493136) (lf 90169885884436) (lf 954862087250813074)) (node (lf 66524279136281) (lf 123154966773776) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 113260301500446) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 9150503894947532996662) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1004392885984198664) (lf 4630618117)) (node (lf 123705863905425) (lf 878301994170105896) (lf 8560226089090658467876) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 100065759117336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778271) (lf 8855301938875533361192) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3162431) (lf 720652915320127496) (lf 2885787659)) (node (lf 15637749897) (lf 918841538447507508) (lf 129756331606096) (lf 15637749897)) (node (lf 44535388872717) (lf 819747494782369820) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 9150666019036560490540) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 8707628891700623392780) (lf 10035389073414974177288)) (node (lf 3557187621) (lf 5829855753602429288464) (lf 3557187621) (lf 3557187621)) (node (lf 132505178595529) (lf 1144019866924613660) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057627309) (lf 139653010145376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 801730904363253796) (lf 10268893319)) (node (lf 8254906427) (lf 1008885487811117072) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002143725928598) (lf 9150404802561591132190) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 1080973869248479290) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1004392886386851854) (lf 1543577607)) (node (lf 1351717) (lf 900814488306286627) (lf 97867943788586) (lf 1351717)) (node (lf 1646665) (lf 8855247886883911794712) (lf 1646665) (lf 1646665)) (node (lf 1013431976714698912) (lf 112161729380396) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 15944059559941) (lf 3375433) (lf 10738532360) (lf 15944059559941)) (node (lf 3020201997) (lf 1144021519950659638) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 1008900880973791260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 112162400469046) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715085) (lf 3252619) (lf 9396191244) (lf 10805715085)) (node (lf 12148162724) (lf 1143993478645252112) (lf 12148162724) (lf 12148162724)) (node (lf 8265082710607389065360) (lf 1144030862041055260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192058063) (lf 7379562419573154644020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560971784) (lf 1116999920173121560) (lf 1062942981286101034) (lf 10330573028832560971784)) (node (lf 1423172670513905708) (lf 9150485859658302554128) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 15101272265) (lf 9371846796239801221150) (lf 15101272265) (lf 15101272265)) (node (lf 113643491687329514818043960) (lf 1144050653250650170) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 127554087092307) (lf 13745036271621)) (node (lf 8412526040113556504708) (lf 13087719478) (lf 936846584397103154) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 7379562404179991855128) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 7527091331768779194412) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3490127) (lf 114358336749576) (lf 112711552835717)) (node (lf 16174653609) (lf 1008911880586788928) (lf 16174653609) (lf 16174653609)) (node (lf 131405666967695) (lf 819754091852234780) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855486620552901755048) (lf 109964048269376) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46731190509587) (lf 3441023) (lf 8560226076996030562318) (lf 46731190509587)) (node (lf 105015642742935) (lf 6641602564839673528336) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 6715389548831227346974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 864791188308705334) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3959660571) (lf 116559171977244) (lf 12751994942) (lf 3959660571)) (node (lf 140200686117023) (lf 954846689523630104) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 109962437656616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 8855392024062220468288) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 8855392031758801862734) (lf 1597575)) (node (lf 8191075032088930599054) (lf 918841536971112478) (lf 7674611236765148987428) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 7084306412609045069848) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820749) (lf 900812289283145768) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001391241) (lf 3359031) (lf 1728568) (lf 92919001391241)) (node (lf 31338833158153) (lf 16107724912) (lf 8560226103384309628990) (lf 31338833158153)) (node (lf 5167996939) (lf 819741997224149020) (lf 5167996939) (lf 5167996939)) (node (lf 15638241445) (lf 8855355984270085161004) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3440993) (lf 87970326413324) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 1008918479804039244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 113254932627484) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 139651667968076) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 878307490117713936) (lf 97866467393556) (lf 1237015)) (node (lf 31339638497305) (lf 6715425569931664982032) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 136350046027806) (lf 1827033) (lf 1827033)) (node (lf 66528305913909) (lf 9150593966940080570422) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 9127485448) (lf 10000343173)) (node (lf 1008894837821472912) (lf 954870334661230632) (lf 129753378816036) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 112160387203096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826975) (lf 7600959370658021179432) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3440961) (lf 7674476113383164837896) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 1080962877555081268) (lf 130857453863016) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 954855485616750620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 12080070708) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3309933) (lf 9395699724) (lf 79724190736521)) (node (lf 3825639461) (lf 8855121781696298680336) (lf 3825639461) (lf 3825639461)) (node (lf 132505178595473) (lf 1080973869248479260) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855504637150434525356) (lf 819754092120686644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 83566776311832) (lf 1044925284241702948) (lf 10671546503)) (node (lf 34638576115755) (lf 7379562399781945344016) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 927828389891883038) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1117004865827602490) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4765048839) (lf 3473689) (lf 936826793389326350) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 918828892922937388) (lf 8560145027595900534826) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 7822239225953552613400) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 131952938975276) (lf 876647) (lf 876647))) (node (node (lf 42333143932933) (lf 3539273) (lf 765686707202113544) (lf 42333143932933)) (node (lf 11611234469) (lf 123156241842234) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898083468) (lf 12080021532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608430249) (lf 131953610063926) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114909770817673) (lf 3449251) (lf 936836692953399310) (lf 114909770817673)) (node (lf 34638441930803) (lf 6715326490739862650896) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609772716176) (lf 92369580261406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372026984762366017742) (lf 8265006135112823734324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307817394325) (lf 107213658325020) (lf 97867272749106) (lf 119307817394325)) (node (lf 35738356244511) (lf 9371873810140984098832) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 8855392005370522796062) (lf 14564270233) (lf 14564270233)) (node (lf 16712122600) (lf 9371846814931498893376) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 1826976) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 1597498) (lf 104465550524466) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 8265006119719660945432) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 8855256905078282829868) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3424597) (lf 7674485122781442850828) (lf 918828891648401546)) (node (lf 12953395345) (lf 1080969471201927232) (lf 12953395345) (lf 12953395345)) (node (lf 8781650092566125265038) (lf 954862082686615580) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1925227) (lf 123158187999296) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 878285499884830736) (lf 130851414065166) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 8264916043329066860560) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 7600833264370896437278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 1008906378532044854) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86871821664394) (lf 131954482479132) (lf 13154648132) (lf 86871821664394)) (node (lf 1144019871287656606) (lf 6198817661073102192664) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056413) (lf 123156577386536) (lf 2056413) (lf 2056413)) (node (lf 2048236) (lf 9372026958916594040896) (lf 2048236) (lf 2048236)))))) (node (node (node (node (node (lf 155659) (lf 2089087) (lf 7822347338732888768584) (lf 155659)) (node (lf 10551960982613777399830) (lf 774706000279396382) (lf 13959954512) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 711652307900809240) (lf 4362592313) (lf 4362592313)) (node (lf 1728715) (lf 7084360464600666636328) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 1071979317867429924) (lf 79791760605869319544422404)) (node (lf 1035927981128999074) (lf 13423108168) (lf 1062953972912341048) (lf 1035927981128999074)) (node (lf 128107132035209) (lf 7600977376260437671960) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 954857684640153644) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3473751) (lf 666609714423037964) (lf 17043571204103)) (node (lf 131954281644200) (lf 1144019866924638272) (lf 131954281644200) (lf 131954281644200)) (node (lf 62127843434573) (lf 100059450884124) (lf 62127843434573) (lf 62127843434573)) (node (lf 7181262891) (lf 113263120072776) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136283283) (lf 774708755769425936) (lf 882793497827508244) (lf 117110136283283)) (node (lf 31339772813337) (lf 100065222246416) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 9371720695450234617886) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 7822284278442500816950) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 3260675) (lf 9371954912317672259668) (lf 1597587)) (node (lf 88521357598865) (lf 1144021518340046878) (lf 801730901410463780) (lf 88521357598865)) (node (lf 117111747322053) (lf 6715389545532692463640) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 1116985074618155048) (lf 1843421) (lf 1843421))) (node (node (lf 7379382255801213173892) (lf 3211577) (lf 1071972723750453328) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 17047249022) (lf 8707800059272789360708) (lf 128104447402149)) (node (lf 15772262603) (lf 927828389891653660) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 8265096202707324796972) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764490) (lf 3162467) (lf 8707601870102859120652) (lf 927828394321764490)) (node (lf 1089971177462849698) (lf 1080980471888609364) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 62127843385361) (lf 139646432919580) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177963) (lf 139651802185806) (lf 16175177963) (lf 16175177963))) (node (node (lf 2080563219) (lf 1080971122617221136) (lf 8781587009179482718228) (lf 2080563219)) (node (lf 66524816023577) (lf 7084369458605781860368) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 7822230222052832739358) (lf 2023635) (lf 2023635)) (node (lf 8523817079) (lf 954868679756480570) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 122604942196748) (lf 13221601413)) (node (lf 319523) (lf 810742501865848876) (lf 11140530214) (lf 319523)) (node (lf 98531217785703672605851654) (lf 136349643374616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 8855392010868080934952) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 3178821) (lf 738678308946083848) (lf 11476787339)) (node (lf 128654337392778) (lf 100066497347638) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871693) (lf 11543085084) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642313) (lf 123157382692916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3457393) (lf 107761535320076) (lf 114908697059465)) (node (lf 64325255864341) (lf 79168729743376) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 1080976068271767580) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897103) (lf 900818886352912436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 31337759301641) (lf 878307490654584856) (lf 91270202982438) (lf 31337759301641)) (node (lf 3959857197) (lf 9150449830861283524624) (lf 3959857197) (lf 3959857197)) (node (lf 8120901705) (lf 7527136360068471586846) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 1080980466318344250) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 14966439950) (lf 11208417415)) (node (lf 125906229469349) (lf 1116987273641295907) (lf 8560226092389193351210) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 900803493190123544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 7527082324569524437036) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3375437) (lf 9127264264) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 139651063988282) (lf 11611185293) (lf 11611185293)) (node (lf 61028197523471) (lf 13690830876) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 13690830906) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 3219847) (lf 8560054940210190172174) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9371657637358869921808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 7527028273677414498334) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 9371846808334429126708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972861642219094152) (lf 107214463729692) (lf 127554087092280) (lf 972861642219094152)) (node (lf 34638576148511) (lf 810731499300290584) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 9372062969021915398174) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 9150503900445091135552) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 14093884494345342271550) (lf 9150539933640156676168) (lf 1138821)) (node (lf 88521357615255) (lf 13087522846) (lf 15570567272) (lf 88521357615255)) (node (lf 565315) (lf 7822131139562495524888) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 9371756729744811786280) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3195179) (lf 1044957720505810986) (lf 92919001325703)) (node (lf 1384489) (lf 14228414548) (lf 13959299128) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9150539907251877609496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 1144008871808286764) (lf 7852630117) (lf 7852630117))) (node (node (lf 81605370651179753903570950) (lf 3391835) (lf 801728703997820940) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 954873085252239432) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 954863182198259740) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726059) (lf 136352864600136) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 9664225296) (lf 6567779561946705330196) (lf 117110136283269)) (node (lf 66524816023607) (lf 112159850332176) (lf 66524816023607) (lf 66524816023607)) (node (lf 679959) (lf 105563719991326) (lf 679959) (lf 679959)) (node (lf 8255348851) (lf 9371810780636921724982) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 9150666047623862812768) (lf 2483101701)) (node (lf 123705863954577) (lf 13087604776) (lf 11006312484) (lf 123705863954577)) (node (lf 117111478853765) (lf 9150359763266782461976) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 7600923341861002149928) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399556) (lf 3195197) (lf 15839518828) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 864790095440904244) (lf 129755526299716) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 1116979577059786780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 8855446056262632734764) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3309923) (lf 6567806579146423091212) (lf 9346855575561)) (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 1008911876090232860) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823917) (lf 139652204838996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175943) (lf 878288798956634136) (lf 130851816718356) (lf 3691175943)) (node (lf 94300641436780481642561560) (lf 900799095143612432) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023623) (lf 819741997492781086) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 1144019866924613690) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 14161117196) (lf 7231862348606289805445)) (node (lf 1368227) (lf 878301994438541356) (lf 127554489745446) (lf 1368227)) (node (lf 15503843527) (lf 7084360455804573614104) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714764496) (lf 11543199788) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3293509) (lf 882793497022201864) (lf 1155085)) (node (lf 3020251149) (lf 918841538581725238) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 900814488306286620) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 12214288438) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 88520417976457) (lf 3228021) (lf 127552744914956) (lf 88520417976457)) (node (lf 64324987297813) (lf 1008885487810871312) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178546321) (lf 1008919572671741980) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735787) (lf 1080962874132086836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988180) (lf 954870333587488792) (lf 882798996190953514) (lf 10330573028832560988180)) (node (lf 4362510365) (lf 7822320286348798918672) (lf 4362510365) (lf 4362510365)) (node (lf 14564368585) (lf 9371810767442782191646) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 1117015860944044090) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13745036271623) (lf 3440927) (lf 14966587448) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 12080930868) (lf 129753781469226) (lf 8412526040113757855906)) (node (lf 99135754527527676485861384) (lf 1008889885857628184) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 9371756731943835041836) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3408207) (lf 104462731952136) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 927847087293972544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 16107044892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 16107044922) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013707411) (lf 3359103) (lf 8781505941087655018510) (lf 12013707411)) (node (lf 135802505322675) (lf 7379454313390888255504) (lf 135802505322675) (lf 135802505322675)) (node (lf 51132995510293) (lf 9371702681051725103134) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913489) (lf 9371954894725486215220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612379) (lf 107215269134364) (lf 1044939577892864062) (lf 2080612379)) (node (lf 11732696719620923932726) (lf 900803493189877784) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007691) (lf 100066832859176) (lf 1007691) (lf 1007691)) (node (lf 8255266875) (lf 8855365002464456196160) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1138823) (lf 1148555360443547838) (lf 8265069198701746569292) (lf 1138823)) (node (lf 105014166282391) (lf 864780749256523806) (lf 7674593222366639472676) (lf 105014166282391)) (node (lf 1663171) (lf 92369177608216) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 8264961092519480180776) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499205) (lf 3195187) (lf 14966669354) (lf 110510650499205)) (node (lf 31338833174537) (lf 15033172035) (lf 7674728344649111994430) (lf 31338833174537)) (node (lf 1663051) (lf 774706000279355420) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 9150485875051465343020) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3318163) (lf 936836692819181580) (lf 87420906365063)) (node (lf 92484965266054652776169490) (lf 927853686511222860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 1144014369366392860) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250155) (lf 123158993305676) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822230218758660702340) (lf 89619861815312) (lf 93468420816916) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 131951059927056) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 116558836432926) (lf 974871) (lf 974871)) (node (lf 1126035163082014898) (lf 8265096208204882935862) (lf 1126035163082014898) (lf 1126035163082014898)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 1004396184519131144) (lf 4630683653)) (node (lf 123708011454617) (lf 92369915953192) (lf 8707800041680603316260) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 10201022488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 9150449844055423057960) (lf 1843423) (lf 1843423))) (node (node (lf 5033271307) (lf 3350935) (lf 630578718380752904) (lf 5033271307)) (node (lf 1044928033423917192) (lf 954870335466537012) (lf 130855843250256) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 92362869375004) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577847527) (lf 9372026947921477763116) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851340) (lf 3342697) (lf 93467883945996) (lf 1225023080250851340)) (node (lf 3557187605) (lf 83572547584016) (lf 3557187605) (lf 3557187605)) (node (lf 114912858284177) (lf 918844280247222300) (lf 114912858284177) (lf 114912858284177)) (node (lf 15906676941) (lf 136355548954736) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 819738698689306648) (lf 90170691354660) (lf 12282175639)) (node (lf 3959840811) (lf 1080943082922786832) (lf 3959840811) (lf 3959840811)) (node (lf 1777753) (lf 864777994169171998) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 1144024264971190330) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 1004396184921784334) (lf 2617319431)) (node (lf 29140078370853) (lf 900814494413422636) (lf 855777391849963562) (lf 29140078370853)) (node (lf 44535120453701) (lf 9371756720948718764056) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976446263456) (lf 113261241024556) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 24740957921293) (lf 3408201) (lf 738665109437841416) (lf 24740957921293)) (node (lf 7315234853) (lf 112155286781987) (lf 7315234853) (lf 7315234853)) (node (lf 8707800064226900869260) (lf 1080958476085461020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 113261912113206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114909770817677) (lf 3375481) (lf 738678309348737038) (lf 114909770817677)) (node (lf 12148162708) (lf 6198817656675055681552) (lf 12148162708) (lf 12148162708)) (node (lf 8855378520966094717072) (lf 1117024657037197340) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735759) (lf 7527136372163099492404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929301) (lf 1144021517937393688) (lf 1071950180540858410) (lf 88520954929301)) (node (lf 1423169371576303644) (lf 7600977371862391160848) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 16711950553) (lf 8855355976573503766558) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543862660726840) (lf 7527172407557188288576) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 40133315338245) (lf 3178789) (lf 127557510103144) (lf 40133315338245)) (node (lf 1368103) (lf 475171) (lf 97864319959090) (lf 1368103)) (node (lf 128107132035271) (lf 7527136356769936703512) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 7600878308063751618604) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3539279) (lf 127552476479496) (lf 774698310208405636)) (node (lf 12953428113) (lf 1008913531800387648) (lf 12953428113) (lf 12953428113)) (node (lf 8781650092566125297862) (lf 98959939239964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 112163071557696) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 29139004497941) (lf 3473791) (lf 114358739402766) (lf 29139004497941)) (node (lf 135802505322663) (lf 6715389541134645952528) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 774706001218994206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 900819985864540214) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3959676955) (lf 116561319460892) (lf 936856485370658884) (lf 3959676955)) (node (lf 140200551833759) (lf 1008889885857382424) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827037) (lf 112161460944936) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 9371900858127027437632) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 9371900865823608832078) (lf 1204363)) (node (lf 8191210140627843104918) (lf 954852741804097566) (lf 8707628904894762926116) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 7822176175558769311768) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820701) (lf 918826688061063208) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187435657) (lf 3424567) (lf 936853181668393022) (lf 110511187435657)) (node (lf 57728185999397) (lf 16644333688) (lf 114361960628286) (lf 57728185999397)) (node (lf 7181295691) (lf 86865311154204) (lf 7181295691) (lf 7181295691)) (node (lf 15906676933) (lf 9150503889449974857772) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955783) (lf 3473761) (lf 10738565132) (lf 113810124955783)) (node (lf 100617462112403) (lf 1144026468625399884) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750395921) (lf 116553870163996) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722662989) (lf 116562057658446) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1677910035) (lf 900827137522073616) (lf 81371645542420) (lf 1677910035)) (node (lf 66524279119913) (lf 810727101656629264) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777863) (lf 139648580960286) (lf 1777863) (lf 1777863)) (node (lf 13724918087124272316468) (lf 9371954895824997842998) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 14161084424) (lf 11074084997)) (node (lf 1008911880453079192) (lf 1008913530189774888) (lf 11006804004) (lf 1008911880453079192)) (node (lf 1630279) (lf 113259898847256) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 7822320299542938452008) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3473729) (lf 76974940848136) (lf 10403029131)) (node (lf 94569476931722) (lf 1080971125033140276) (lf 15838642284) (lf 94569476931722)) (node (lf 100344827885064449117683724) (lf 1008898681950502940) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 105565196386356) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992845) (lf 3260783) (lf 7231979437793722482700) (lf 88520417992845)) (node (lf 3825639445) (lf 711647907975233552) (lf 3825639445) (lf 3825639445)) (node (lf 123709085556937) (lf 1117002666804314140) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 7084369478396991160372) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 89620398686232) (lf 1062939682751217700) (lf 12282224791)) (node (lf 94905178124557991190806554) (lf 7527136352371890192400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385241) (lf 954849988058759198) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 1144026463994478650) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 1004417075643023374) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 918841537910636588) (lf 855777395473891370) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 8264961083723387158552) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 136350985551916) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3162443) (lf 7674611221371986198536) (lf 42334217805837)) (node (lf 11611234445) (lf 123158389325882) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 12214255644) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 136351656640566) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940553) (lf 3473785) (lf 10738581518) (lf 14026940553)) (node (lf 31339772796967) (lf 711647909854298128) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 6715371534432717832222) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 8855301945472603127860) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 119307280490633) (lf 94568939094044) (lf 97867273240626) (lf 119307280490633)) (node (lf 69823350956091) (lf 711652306021744664) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711884953) (lf 9150539910550412492830) (lf 16711884953) (lf 16711884953)) (node (lf 16712122584) (lf 7600977398250670227520) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 1004396186398179364) (lf 40134926016521)) (node (lf 100616656707719) (lf 12885426211) (lf 114361155321906) (lf 100616656707719)) (node (lf 114912455598217) (lf 8855301930079440338968) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 9150404810258172526636) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3473749) (lf 78074720927756) (lf 918828891447050372)) (node (lf 16174817449) (lf 1080971125838446656) (lf 16174817449) (lf 16174817449)) (node (lf 8781650092016033906830) (lf 1008905279020367900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976939) (lf 131954281152576) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 89619861569552) (lf 738678309751390228) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 8855211853688846254096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 990910679573217428) (lf 7822194193255813709854) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107217) (lf 1116992771199549494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329101) (lf 136350381572124) (lf 1044949473497514064) (lf 1946329101)) (node (lf 139650863194270) (lf 6346391613663047041048) (lf 139650863194270) (lf 139650863194270)) (node (lf 1810587) (lf 131952670539816) (lf 1810587) (lf 1810587)) (node (lf 2048220) (lf 9372062987713613070400) (lf 2048220) (lf 2048220)))))))
set_option maxRecDepth 524288 in
private def p37243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227aa05c61b0b8a4efc0e79409923a501e4ae885aa80b1ed43d88684a75b25c49d65403917223044b8892310d6248410385e70c894e6e9cd896e929f25544a754018c760fd410f8611102d4f7e9ef886aa7ff13d43b047f98ad21fe43cb53fd823613e29fdc5650c5215fa9fcc5650afd4fde213857aa7eb15942bd53f3924624829f8c62d27df1c243be82e4864b05bc19253ed90ca21629f5d2f1039d02be0d093b8815b02b400680aea7d3189c3ff53e78b1619129f2c74f0ea61a129f1c5df03c94f861c38366a7af18cc9eb53df92e224629d6c63327594f7631e83f127b706fc10f53d98f461f8a9ebc645123225c49d6c86b12de4eb29eac5df27494ef631b93bca7a707ec089821ca76316fc2af93b09147231445153d19242248c46053cf8bb61ba43f153cd92324f2e4b8896ea79304bc10053c78c5a1cc440053c58c661ebc1f1880aa787246496853c18c661ebc1f6880aa77f171432253bd8ba2188c32953ab8c6e4eaa9ddc44909254ee631a83dd03ee081a9dbc0d900fa42d29dac46f11f723ec46bc96d11ad4ea62ef93a891fb257447e53b38abe16e42bb931325a14ec62bb81cf275f23ec4b68858a75b081c2cb880aa757175c9d153a9845206cc0f253a78d5e20529d2c1b703c921ce491887290cb25b443253a38c4e194a9d0c7d3273f24844918960a73b21ac9cdc97111714e661f0838f23c54e5e435897110c54cbe31b932ea72b1ecc9c9c5d10fbd4e460fd821e84bb00e412e538f8c52109c2be538d874e172c0e946bd8d7e1af42da538b8e2a1d7a9c4c7bf102d4e1e33e867100c20a229c2c9612707248c42f53818d321bca172c6990e790b1638780c105ca0b129bfc0c90c25040618180fd81fa003c080537d8bb616d29bdc70f0581223e3c486990d6a0aac37948838e120bba32dc6b505564d2a32cc05b048a196c13d86590cba096c9b480b88cb70914441888512ca259c43b888f04b6196c05c48338b3e168441948b1928222c29bcc7f30ffd4dde357875e817302e415e53758c4615fa9b9c7b726e3176c37787e0a6df031c161536d8c561ffa9b5c6ff0e49131630980c3098a03fa9b4c88d10ed233e48b88ce89a34d2443b44c7898e13443095367808606429b2c6a70da14d8e16f82c4900b1dac4025361889a00a2073c0b501cd1096207857108494b1638292c492a7094c00b801f051a19cc19641818ae20602417c5cf0b691f9641789528fbb1f742d087e49083259c420535f8c5a1ffa9aec97112ad4d6e448882517b54d6633c875e903f207c00548219042002a21ec413099e10f29abc5cf0afd22564b2889490c3074c41ac83510c124e630684d8900b1bfc35287230cca24e44b289268ffb1ff42fe8804a6ab104c21e535380d216d29a8c6af0de94d3e35786f2a69b23344a8c94112a14d2e032828892531994442896712514d264b28882910f093402686a304e520964128886a68f1c2c3868612a68b1a1401482830d0a00a43e081c107014d0e4428967111d4ce6152824d268609c4333866926714d0e006800f051219c416148998e1e0b0a414c82911314d06728933f85fe37a299ec413009a1a8c21c533b88260134351843a911b25944464897910a259c44b53398512005c16144dd8b460e0226bc4dd0bf6135a465c95511954cde126804d0d4609c243dc95510f54cd638c80cb05894cce4488705125720944958664a6631c54161532f8c4617343284bdb8492016c13d4bd990922f5e4b8886a82531a7c3fd4127824e005c0944bcd979a2f645eb85190a062f6a5e6d32f17ae2f4c2838bcca65f4cbc802850920154cbe2908515200130661d2838f074e3062996c3930752316a995c407253d2f66293851b0a1e40625ebcbd717b214345e54deb80ae1a9c13d4dd39bd61b2c74b4dd18f4e1f5c204895b12ba22f2419c6370c9a205430684f68df71bec6b28dd30d923742418c95f12c220c441988db10be11b42ca81d0a653252446d53278c6e17542a686508df71bec6b686c71ad51bee36586cd1bc51be637d86670df14c9631b85650b9a16d2991c6370bae194a990c6370a5a129427c52fb8c724bea240c48108e616d298fc7150ec14c7698c875ca6374b9c112849583f600a2247c4950b3e123a98cc7130e22184a98bc5dd03cd4c562ee81e8a627246c988c96d11f54c3e0fd80cca61b187c2ba820111fa4c2e4ae8866a613186c1008643260f21944b6891aa60b126425e5303895a13fa97ec7b50f621fdc34248f5906623d297cc5d50a66112497c92fd092612ac35786ed0ebd4c060c681e68b23165c2c8880aa5ff18e422484a50a5613e297ec6370a664bee22484fca5f3112431b853309f14bde31b853f0c4a193a97ac4a509a51d9638a82c68ec71d943388762a5e7074c978c86b12e2215a977c7bf07fd4bb62ef81e8a5d718d40fb87ed04124ba640581eb90e6248c4bc41e183d6168c0f052e7837207e411252e58e524b8e39b868499ab4b8c69083c319a94b8e1e283d11d114b8629092df81b204da96ec63503de4b4a96dc72b0e721a1296cc31106cd4b5e0518490a5ab172c1ca87d2a5a70f8496752d18c5e16e430b8644a59f06b410352cd8c32147c25e52cb8c5e14a42e28648a5931864317851f258f171432040c3817e030c30952c584920ecc15d52c382de0ca2960c24504b9) (ReplayFast.packedGroup 6 0x10e6209843889f318e427c46578c6e195a229c41508a50b1e12882c68583094416042c384a20b0a27dc63909f513de31c84f689fb18e427e44ff8c7213fa40ec63b1039205631d8814903318ec40c432b84a60caa196c25306590ca61298328864f094c19352c384a64b0aaa6c1b725d9088e31e8222843b18f410e421f8c7a087a110c63d0441205e31d8816903718ec40d542b8baa50aaa4bc7f3292d51be1f9946e8ff31ee43fc42c584a20b1232dc24f0cb54cd61289334a6730b7499c52f78baa4bda973c63d25cd552e0d881e2a9eb146ca7a54238fbe1f74a4f87b128455526067813a844b18f41125547889616d2aa2c2050be213aaaa1c4490a6e124aaa0c1a5258f171431781d328124b1aa9fc4a509b154f64308924aa774f4c014553980760292a4cc56529314e9e3de93a6aa6f1fcc9c4457b8d9a15ea393c72728b154d631c84490b6952760f281e9030a51829e9c63d27a550ae31b86250a7e19424a2c62f0722527246cc94511b1505e31b942aa77f1104982846711af235c474492180da04ea47dc1b703cd236e47d846490b718bc9df8921123a248c4ae896110b6545a42fc62f282d15ee2b280810b960ea442f85970b26074c42e894911b611ac20c857a8fab518c3ea41138226045c01455178b960ea404086cd2a2d19163178644aa6716c4249485f8aca172c1d486cd2a621f5c2ca895f12c2252449188db10be11ac0e5841902e615f2a98c5cb07520204366952f83a64e143eb552d84560792a95c6350342081aa94c5230ef150861269420aa4f4e6c204552582e64fe2a91c58b10d554863fb87f50d09547e2ff8611100554764ae88d8a987530c3ee551ba812072aa8cc5c903a553bea778464918b1fcc9e34869918a21a2a1fc627287d545ea7181d2aa2b544472855138c4e514aa88c3c51c9d543e3eb895712df25c4319896f1015543631b93a2aa174e7c3eb550981b242faa83c7ed0c660fa43d7880aaa0b186c3f681f507d64f5e9eb95038b16162497455018f6e1f8aa7fc0d9222d50fe31b822f287d538603f94e0a9fb18ec3ab881510321efc1fc54fb8b861fb41f593d6a7fb18f4224853727f953e61c994f78f561f5aa7ac6cd00fe53ce20d846ea87b174ca1e53898c7a0fdc9c454f18c7a1d5c08d88150b5e50c2a77c8ed11a953b607880288aeb157c2ba54eb81b2147c8a6442d8af64fdc216873ca9d3154411d54e782f24ec2a72c07f02754e7631a939c90d718d420488b9117a25c44ae886b12b6081ca71c5970fad5386a528139109723644ae884aa9bf1b243668e94a9bb106c95654db888211b2a6cc62128ed535e3bd895b128b25744a25449a892073c753817329ab1744a0c53f1a7e21ff2a69c38b081153462ef87dea99f09341aa54cd8f661f7aa65c41b08c952de1aa94b706ad532644d882b8016245c41554c78c3607bca09c63528254cc61289330a98b06840e7457f8aca18ac2bf54c38efa1ff2a60c3a523d952fe03d81d2a97b2e0c06c8ea0a9772ddc06c8e74a59f18d41f692cea9730a8c86c54b7809209c2a5ac5b103c552ce3eb87492947528c4af54b18df2483a427c8c5109d52be3c5880091db25c447654ad807603da44cc6270c6e08ac2ec865283ab094444c41cb83aa162c0e554aba80e22f2a0cc565283152a62af85bd02fe1e7430f8576a7ef15949fb54a781b2142409b538f8aca4e3aa52c6cd0b8e01fc220850f08d9528e3bc89479292251aa50c5a30b661f7aa4fc7b50da61f6aa4ec1a52815526e36487d6a91f18bca475499885a15eaa4bc63b0f66205a9abc5650c564d5aa4ac5bf289150f62b2862b287952460d9863d044e08740f481e502265242a49c22723d952460c19460a5f714d497d548fa8ae5112a46c62d1005522e2b2943ca9131fb4a43c3eb25d318cc974437b8b960deaa42c1cd2907188406c930b90b64c2c1005481a8c61f4aa3fc173039951f603e947b8d8e11b2a3cc62b100551de06c8200a8eb12943095473819e04d29d0c5c325a21e749d0437b839e4e143e9437986f216cc1bd5471a85e1f3a974d2e9040d51be3df944ca8db06dca35c5d303c9513631d944ca73b081c9ce8408a8d313d409353db8bfe17dc9ed5467813e4c52a32c637287d518e9888958a8c302540468028915725b4455545f8abe106c2b9535da6ba0d9a44ec97111394d769ae889ca8bb4f2c4ab545b8882240e4b889030b3151663dc87bd0d09515e9e88408a8ab17cc9e0457f8ba615faa29c6370a96175432748c3918a230aa28c97711e72524479544f8e62152426c544d8fe6205aa25c07d03a551260bc81cea88f036488f52d98f560e2496c54458b86186c32254438e921dcaa20c62f0f561fb41f4880b279a1912a1fc5510ca950f60c6857ea877171ca1cc6c70fad50de1a381cc8c8317042918640a86b1ad437a54338fea1ffaa18c53d09f950be2c9846ca85b1edc3ef542b8c4a151432754238dbe508c34254298b2a0732a13c07d0399509620d91f6a8471c9c3fb87faa8431a74137541f8c7a0fc4a0e805f0445507631e83f127ba4e440fc8028a83717042928642a83318ac2bf54178c364efa9f3c8b9118225c4491886b12424f9c1035415830600a29bac56526e9504e9df81a1124a081c43ac8c510e9504631285470ca1503e30887fea81b0d2c914489f92ba)) (q (ReplayFast.packedGroup 6 0x23cc4bb880ea76b106c30e93b50ae9583e0848930ac1b52042bb560b8e7e2022b04c3eb2a55581e0238438ac0b18cc0d287af11be25e4404560389d251444045601834204240e695ffa80e5702afec5b3043d57ee22081092bf65702ab1d5630aed57eea8e846cabf3547423348b188de11b42b89428904f22c441355bf8b92160c20c846f2b7e119aafbc60d09b557d63df83f7103957ce37786e5087155f60fb957cabc71e9caf1530d8342042498655f18b92106c0bc95950be22572af7c019032157b640b881507b21cfc10584ed2bd723cc43855e9aa42184aaf2c1cd0b2a57943ee55e78fc25796361846cabc71d2440455e1820604d2aefc6c309215776020803b09ad576e2e595ad10b24c443fd85750c1a576620c84d2abaf134c023843aabab188443288e9040217c425e55d389a6135c254804301ed57469d781caab9f1eec1908796ab9b13a4ae5c5ef101157262f9880aab8f2f5c9e59455a8aa4b3a9b1c5cd26c557163d38808a70b56b49c294f6ab8700f405341bb803e06420b8c1bb02e1570643788f1261956fe2ca87cd03a556f62e894d502e64fd40e684190b2a119aaddc5c50d8e11bc23685950b2607342b887ceab731c743bb55b78fda56d63d3880aab67106426b54f7872a53daad8c44909f156be25484d4ab5b06941ca81d2ab571b1ca3855a98bae195a996c1c12659569e2eb864eab4b06840f78204ab474c4c2b955a18c3619140f7959f92322f5c102559d84024e5e9cb8204aa870284aa1559ba79a1912aa1c5db0dde550aaccc5752b2f4c4448d8644ab2b106c2ba84bb11d623faac9c6170f3a55e2ac8c5752622563e48d864291b7187420d88db0ae923d6274877311ea252a46bc46511ae12eaac6c16d0439562e0dc8028ab13171418e54e18bb61bbca708490ab0f0f9c10355858d861f820b8c31f02e1560e067810302c55606a318572aaff129427b557d8fda0f9c974557b8be213aaabcc643262615daabbc1b902e155d635d828caae7160c99e8358aae31c743fe43bb877622daab7c7f3103150c63108179292a106ca18556d9056242a471c7c911c555ae3df8816aad31a6c21c55678ed613a2ab2d407120a172ca719494aac74ebc0e6555baab61f3a272c4e5116d5586363846eaa83550420c8582aabf01343518274aabb4e7c18e555b8b261192aa2cbd712320c72aa0d51d120a1b1c23285930fad53f63f98814a9f7126427454f586a20a9c1bf54f18c36554aa70c5af0fc1527647684e8a88b4fd49fc818f087151060258438a8634ebc2ba48a5903e2292a0fc74909d1507634d8434a8370e44aa0540b807a01042be540383824f9e03185b4a76710c49fa537b8d3e1f6c2d7848aa6c7188c327532d837600a298dc4bb09d223b4473530d8c625512984c5d3293910b62b2842ca603177ca6652eb8a1e53826f5d4f129f925c60df941c92db06fca0f496b8c5e502a4b4c62f2805259e31793e69063172441849658c7a4c6a4aec55f2619256e317930892ab07dca7d49498b7653d24a0c617276524de2e1944092630fac975492f8c7250c2496c62f2835097634b825c924f18bca22492384a24dea48bc25126c502e612380b8922b0e949964913853637aa324c5d32601082631a820884f3091c13c431d8c5e192218dc24b06350c661258318862f092c18e42bd84960c5a13dc24704f5092612482bc8577092415d4423881e108a12dc24504b50986122826089d718c427545778abe15da2b9c55f0ae5191e3178646901718cc405420d8c6a0832102c6350409082e31a820a901b18cc40648098c662022408c633102113c631884f089df18c427744e98c6213a2276c63109d9097e122825e84b3091412c49079246241a46fc92311bd111e4aa844690472554411482192ce2082464c967119122be4b388ae90ab259c42a487992ce21e2356c9490d5923ae4a488ea909b252442648e192ba2382482c95d12b523964b688e482d325b40b448e992da23a245bc971120920b645b882c922322dc49b48d1916e2342469c91711a520ee48b883a8fe325043f848a9928222a2486c9651219128e4b284a2903f259440f48b592ca22d2422c96510891fc64b587f0921f25a43f846ad92621ab2332c92d0cc924364938664921724bc33245f5922a17d2484c9110be9241e48985f4920b24342fa48e5921e17d22ccc9070b31238e485859891c324142cc48df92121662251c8df0945234e47184a290a32384251482d91ca128a223c8d3088d05a64288168801720b40054827904e002a411c823001555663d394878fda07dca4355578d4e09f6123827c8c8318bc3205555835a081e31a8206aaa71714321c62f0c8555461608679057e007c19553f78b9e18a49fb480f8c66203a96ac7ab25a94b4e31a92d2a93318aca4c53a78c764e9aa08c6372821553e2ef9500a72318f49c8432584a60c929d1c63b27454dbe128936ea697093c9a553038c724c0a3b2c2510ec909d6126827484e709341394435882610d221dc41308751e5e2b4879682e315ac0b8426f849a09ba138c24d04e109b6126826c8517093c145428d849e0a3215fc251057d195631b86548ca718dc32946518c6e1942327c6370c9d0a261278288850f093c1434285849e0a122c1c5650b0515f62b2857c8b0315942c044af882e12ba21bc413086d) (q (ReplayFast.packedGroup 6 0x22bc46484230c5e5924b6a8d7703ea1fb473856d592aa0f52b24c62f1b0e3a3c0f794c7076a39c610084b3116d292e20c840f25a22474a03891911da04b40bc896b039655942ca819f0346068403680310d861b1c36486c5140e361c6bc8085091e20dc28085370a86207c4868d7d1af612743a084e89413361475c96c71d190c563728c2b198e0c546128e511cb628245258e4c985b24ac4284a4b872a397a504c22d25a22474a038c2d02f22824189861f12364c442ba840f10ca246431781cf0396165c0d2819f034601d45258e712bbf4f2c30f855f03ea1fb410088b7101203640688ea78e921d04b244c2d96ee58645c04a09a5a2247c4a3822d0fe60fd440c944d0e7e28246168529184d30b6adc87fc984f2ddc1ca8b80941316bc2d081790c3e246c988857508322474a0381cf03960694753806d00fa39fc73995df2ac90c5611e8315185a360473d8eb12c32215c5eb8a08862b4b4448c8bd7062a2ffcb6c8c26862b4b4448e940712322f5c0968e5102f23a9c4b583152daa39fc1d482fd1bd15b561ca96371b090c5674696191ce10c4e75c96191d0101761f487ed03ea1ebc31981a502f2187c2af81cf10ae216444e93cb12062194988836706d22044100857506260c5402e86ab0e82035406886952ad9515634c87fc96f71f743fe86990ffa1fcc3d987ff102a18b4b1146e59ca2331c61587690dca2dec0df87b707e20e043ee87df0bb6512635a87fd0d320aac37a4b7b9ca21b945bd8c2d1b0206840bc946f1d661edc30f87df0bb63a4c744960910da21bc98894070aea51240e694552df52dee3db8e5128de1f743ef86c30bb62dec6148bff2a0a30c25bdd2d1123e251c48c8bd70ffa1c74b6a8b7b1af15b56b6a8b7b8a461dea372c6e5045a2dec6168e7b034a05e4b668eb316fa187c74481f52a0e25cc4ba897710ca501c4a38201039a04ccb1a4b7ba5a224649e596cd16f6309c618950718515ac634c87dc96f75b3472692d112364c4430f81790aea247c4a3891d280e2464317855f034a2514a4a81cd1bd25ac43ee8b7b2e071ff436185292cb15b361fa94968dcb187c11e86e5185a360473d817903422824436886f2622501c2ba81cf039a0e446f4945594c629943fe87dd0d321b6cb5895211d261ffc20d862d1d352826b1b8e888dcb04b430f92d112362474988940728aa2ffc5048a0d1aea05e4753894512d607346f496b10fba35e437286db2cca54849af8d7aa8ab4b4448c970327962f5c61394552d9a1ecc618570382f206844b582fd1bd20e447265701877e1c1c12456ff8e82242a5bdcb8316f61ebcb7ec45912055bee0408de8adf357ac27756f78bf6193ab7ac3a127415ba6b7487fcade71fcc3d994c310295bc6a378e60abcb2474a8e94072bc90e1e1c381cea97f0ea4a5f56efab8e2462b76c367113a215ab75c52f09f55ba63c487dcadcf01049aa56e5882e184ab67d6cf0c895b8e03f8138adc324944278138adbf185c32156dd8eae13dab6dd3df25a15b66b1b8c28adaf0f64a9581f71c9d5b5674c96091d055b4e5eb9636ab7714a4add56d180fa1b1c9c25587a7962f5ca2a8e8f03ee561ab67c3e703ee24645eb9554ad9b5154618944d07b255540fb8c28ad775aec21156cb9142227c43996c992ea5152b63c1f707d61fb49eb56c5808a09d2b61c7a70fa55b0636e86e70d095afeb048e70ac6b1f74b1a87fcad7b1c2434256bb91962142b5cc90b119e108ab5bc6e70852122ab18c1092c6213b209ac10902695ad60848ea4ad67042410256b180da0724b1494e0ac1307dcb0456af84e200341444ea7834a06845bb822d1ae930aeb578c2b0b8a3a9ab57c5bf0b7230b2b56c07b28351d6e46888808eb31d6c3ac8684ad574fe49fa87fb03165aa634f8438ad4f00a4b52c1fb023a0872b51c6c70b8e1e9c319849908821d2427488f111e659fc4bb85eb10114b3e0f792cead4307bc103569f88a616d2acec1092b3955f60d6957cad3b15cca3187cead3722dc473569991e225d4ae6567faa3a2384236819d2cfd5a5e46f8960ad2b1ebcb49c8e112e958eeb1d8204ad2315c4237568f90ea258ab46d3070c895a2e4b09689a7e61912b43c1b501514576084915cad0b1cc43968438ad0702f407b568187121f4ab3fc06d03d159f60db81e8acf7112427b5679a5ca59dea9087faaceb4fcc32347278e5a1c9ab39c499116d59c62d085b303c559be0238436acdb16cc0f2566b82120822b34c44129f5599e2ef86eb0fc5599630b85b90a2e106cac85663823200a2b30c6eb0fb9565eacb8576acbf10ec34f84d8acbb1b34a7c55f7abee200a97ac52f25e951c603f86cd28e1596e3d987e2acb31c743bd5657a7be190ab2ac09d03c1594e3f996518f662052b27c09d03d1593638e87faac97167c2d881e6ac9320b400556478dca1a12b22c5df03cd590e3519354ac8316cc0f4563f91e6247ab1ec1b303d158ee2ca84eaac731414a7d563787ce07dcaaa56358e3a58b2b19c74909de13b42ca96318be20812b17c4490ab158b6361877aac571234b14c4190ae9589e1ec8816ac4b0f6439f881cac471c2439e562181b2106c9df561f88324fd2b0ec8650401574e2e7862b0e6215049c784272ba5586e06c95d4ab7701f4add5619834a0e54a4a561787ee087ab0ac60d1005584e20c84bcac23) (ReplayFast.packedGroup 6 0x5e4615861f0f6e4f3c7498a6314ca1f7436186eb0da61b7c6f4952101024f1c74d841b0aea23fc4809329106a50a4235419b8c5a1cc42694195833600440ca405d80ba08b4b74817905fe282c6f48b7300f6546c9684a0b85fe1ff43c58de90e620ea407e8e9f29d62e02457cd7b2c123a12223c1790c3e39442238e7b115e3ac4b0c885710b22f5c43292cf1b021ff4116873116fa3a6c06c8985840207d474448af834a22bc1c896611bd122be5318a650fba1ba436986df1d265484a1893c71d35111e7288447115e08b44c281a514961ff439880fd297644f24c2c179130a21045058a4b9cfe0ea499f4a0b872a1ff43988e8d1d3e07d44c4c51f01b2256a4c2cc2712d522be02e8e50908305e44b5444780ba08b40bc861f16e6111c3ee86eb0dd21b4c36f8de91ce6296452b952100f64f1ca0d851f1d211fe60018e5c8627331c61580031ca22104457831328de3acc75c805d045a0fc4a378b8305fe1ff43c58de90e6226141d494bd01fa147c89d4313862629945318e7b1d623acc0d283950f5658643f98857113a1ff43968727289a20541ec93e506ce0c3c3fc431380ba292c4c48a0b07ea0c4ca03891d25a1282e52a8e811d720e545054a558fe62064528c7810ff92626116898713122e0c1fa8a06949706947264a0b8c3e5254a03891d0ffa190c28f8984940f513439387fc930b1cc47508a5d14be1c9ca2648af9ca2331c0018c2b108222bcb798eb2915f39446638003185621040bc861f115e08b4b668b83088e3a6437487dc915f39446638c2b00060174420c1790c3e3abc75b946f0fe639f44208eb52c322164a038865262224742ba86430ffe18b474e851f096a2dfc100822d03de360a420c40b292d111e03e892d0a4a579203ac5db0dd2122a02ec3030479000e72c8e510006331c6128075047208c402e84471ae21e9c0f781a12912393a223c44710d230ba223c1f310d236120f9c5bf02f2189c30f81a116e621a474684472c123a5c420886e80eb0174a37823104721da46188b831b0e05e42df885103e63ae431387ff0fee1ff4118946f1b0e068411c8b830ed222bc97b80751d3216842d1864d0a4e01f436392b1039a261442b8bd72dad2616a248380915f52f407e873d227a1a643e6914e90d3175ca164851834207bc2df81790c3e558c2bb88f912022f5c43493c904092106a03942680bb0174612482782fe1e741c4960c8dcb586442b8bd72c6e4de4747405d8b7e05e430f823104721da40f88009140e282c6ba8b590f5e1b946c283952c1a01746bb46e58c4e569c2808d770cc3541c4bb8315928e58d2004c5bf02f2189c30f81ef03420c5433080091ce601f40e6940710de5afa330c1a103de1ebc1f692e90fce1ffa18acb770f5e52245bc41f18c4e08c40f893791b0d07c60d081f10f8a4fa43f98e810626561c42b4009834207bc2ea864f001214cc10083151ced07c60d085bf02f2189c30f81f103e639fc2238e9700fa073442b8bd72c6e3a32223c1ef0baa4bdc3278e9f0a660364ace8ea2862b04249cb41f3834207bc2df81790c4e187c11c85d72b4e2dec03a94bd1d4208044ae841b10c63a645eb85332d6a08120f8c23917022e0c0cfc5d729990026a5d862525ee193c73985010a5a01f40048e7680eb189497b864f1d321404296807d1d4a002622096008007000c72c400782ee0e844b54003984a396c7288cc718560c54a3788af045a01d430f817925a2246c98885770aea1a543cc86e50f9a0ea43e494a9081e2494427891d280e5474482886512324f2c31781bf1ca20fc42af8a4b000e067c0d181c703e207d43f68e71040222dc4048003001219844c280d90e9256ecb5d41f196f2294429481f104020f5406a882683e307b40f8822501aa5782003c61f02f24b4448d93110aea103c48e940710ca24649e5862f0abe0734481845900b2001c72781f50fda080445b880901b203443a487450e82111c42841f18be607c40f987451011001e018861f0abe26140428b79107207d43f68e711082080445b800709660392525c61f02f24b4448d93110aee15d434a891f128e2474a03951d120a21945c18e8f0a5256ec0fa820101aa036421188cf127a1dec9b587788dcb4b4448d931129522474a038865123218bc0bc896b039655942cb819f034601b401886c30d8e1b1420c840f2796187c3728a4b03ea1fb473882011012261452a80d90e92123c52d852b14c1292e5bc8a5103e608041ea882781a2209a0f9c5f303e6202441596fe8dcb103c5c18a691d1e07d410080d901a2108c468800a80eb331c0bc8c2b0c3e4b4448d93110aea103c2bb8e510dca0c54a3788af045a3ae45c0807514960d047364a4b94ce187c0bc92d112364c442bb85750d2a2474a038865123218bc1ad832f1d1a07d410080d501b2292c0e68597033e068c7384a4b80f601f41d684231192229a03ac22d170251bc75c8a6725a22474a03891b10ca2464317817912d6072c2cb819f034601d4aef8e8c9413011407b48af998e0c543728c2b047a396c09681791ca251bc30f855f0c5e4b4448c891b123a219498894070aee15d434a8a0929521e6452587c9075222bc0cf81a30342281c6c38d771ce3103c9e5861f0abe07d43f68201116e202401a80b709663a9a457c62f1ca251bc0e689030062116402c80851072)))) (q (q (ReplayFast.packedGroup 6 0xce41988d211a3e170cb064f4b973e33dc7a68f4b28b63d22881c2c90c56189c89892830c5a489c2ff944d0b66440c10f8229220e31345cf8cf71e9a3d2c7a4817928b5440ea3787f310320b247b6862722624a0c31692270c2a51342d985a1221a103411e81e7055e440c75e510d8f464434883c3370662441a886cf3d173e3d347a48e050a3e0e4c7ce913b0f0a3d3a885d10d0596442a881c337066a440a913d22707a6528e5a380db1a3544c631682c90fe620648cc94a325060f1c1d883cb076e2d1467d80db2261528e3f988190c5a189c7b6873f289a1e8ca3782fd0606528c1888ded1d863b24763919b87261b2428e919aa9473aec31586151bde3b6476e839f0d921e743ea817f19bd3db6a4b946f1eda3b7a9d0c04504d94a0e07e92778c5a4de2913ccf701ae2e7a911c3e71b1104a6315812927e90b4e88f921105a6476a1dec3bd23b5466e2e194a30fad29a653487d6a3331c54160518f8132023c0144f9d8b861b24a8586449edb525c77883111d95340e6818d2506223452524cf6d1f9e0c447ce434f9d124e847434347868e1e0c52443478de629221a2c34f068a489c1a3918e868b0d141a1919a869f49dc8cc834f2445292693c92830f9a4a024c9ca4913ce035c4c957078e12131c07b81fd2e0e088ab84c6c90fa95c1e08d8760ae0b1a8413756ff80260054a2c56fb8b861912b77c7f326d95b9e315872d0ff55b6e27696d98bc6190a505c6ed14155b5e30c8642adab186428e8642ada3047c08e8028ab5b1714292807d063a5024ad656bf809201342be56bb8cea19ec3b056b58de25a5e334876094bf06b43d585c307da297cb3bd6ef0c895496a039524aabb170c291955d287159264a38776ac4321c4479886f0c6a042422088e10bd213aab00c5cb039d57f62e686230ca557c62e596d0aa4b172ca9255cd8e921104ae655e58bde13a2a92d525039d57862e686232bb74fd4aed93f8abbf4fe49fa816f2bb7012c0c855bb8d7a0a320dec5b1037a13e4acec4ad00514e3e2e7938eab2f03648a144958086011c2be4113a9ce044ca738223044206f424a4c2b808a30aaacac0bd0249563e2e2864491032444440558b8a221baaac3c41b0c2e4c14474958eaaef1fb437555678b4616c424851b5adb655528c1c451023213e25c1c7a717053a568c183371d29460e8c183492369295ea8388a314ad558ea838de0a9cf07e40dc821ea97b185cacb475b8eb6108aa4fc1f92aed52260d0896aa5c71c2497154818c5a51de39d8800a8b716e430f851f01b2190c4ad891b0be223a4ab884c0a89306944b55431807603e2a14c49909d93a6639988009d273a4c74c9636a83f189c9bc541b837a562aa06c51909321104a0f53eb8a321264ab395949d4f189475353c98792370a748c1790b7e07bc7485397835a516a9b5c5bd0b8e321299fc7ab0f4e345a97ad2f50ca616842d19400a6275a5c3eb52f58bfe17f41fa95fd25b30fd440b4bdd8c6618c45ee517f8b42205a812c63128b529663128a589d6f17542a686568b334ca42cc47d58b7a1f542bb4eb38c3e0694a734eaf8e661ff2753c5470ca93a962ea854b0cad3a8e2e5807d2b593a86036848c9d3b52042b94e93835a3a4a74dc6790e7912be25786129d3321cc4504e97adf2083274ac33522fd3a4e1f392d89d2306b49f595549b0b11046c2487b90f6210a740ce811b160fac7674e8187d20fb46c64e7d9dbe3bc41f38d9c890b170c2424e7783424faca954e7380964d52738d45d0fad361603e96009b0317943224c8b901e4f3432144858b7a172c6454477890a11dc2da4d7d8d661ac42da4d7b8a324ed2647cc8f0b8a409252dca5b0672503252dca5b247d35e63d786eb8dd6190a615c6a105da09d2613c11b04392e0e30b960c96ff06940e74b7b8f3a1874b064a6b883615d2534d39f0c85299e2e58905280e1f5c2cb81ce94c7003c1614a618a72195252fc5e70bca4ba252dc3352505228e451897a94b3151432a4a5787d24b62525c5d50ca5282e2248535092526162948646915f170c4ad46e581460e1e0db93148007000c72c41f3adce122a0f8c17712d501760bb83868007000c61240098e624bd2001ce5100ba08c411c8cc7000607c4a89800903e62d646bc87fd0c3e1c743988d7b01b2146caf841f3aa265bc40f981a103de16fc0bc861f0dbe2de4741807d039a1ff442b88590e622f5c4329477115d1b7e3d381a103de5222004d5130c4e16fc0bc82310472187c36f86e5001235d46c28b591af206941ca807d286235ec2a287312bb51b96a8986270b7e08c411c861f0bae569ca0b85010a721b945ac8d791af635f403e96208dcb1b7c11c80088dbf544c31385bf04621b7c3728d871aea36146bc87f3034a0e54a1893c71af51b964c286e526f23a024c2d3791d711b7e31385d72b4e527c3ee94cd0dbe1e1c5358a6d2ced07c62df8179046208e430f8b7f1b0607bc0d08e8b03e25824436886f10ca501c10081cd01b201f474e92f71d2907c675b946f03e1017602e8c248ff31edc9e746eb92de2462223c95518510c4e98994a880bb30ac6638e5106261fe402e84468da70ea4235c07b0395017602e846b1d6205e430f87fd0e623a6c369822d16fa0bfc06c8de9075201ec0e5885910ca2612369c05d08d63ac43d38d8103de0684a448e8888d7) (ReplayFast.packedGroup 6 0x449e283850d2005400628885232001448e28285172015443627b84ff028e15721a1d1a924720d0c94751038ba23f3631593f48eab1d5422784f69e9704749874eb58c5a57a2758c73f09fd0d1e2ef818d27f60d1c2c041358a1204d274fc5c10a16190a749c16d018a00a2705c5c10639201634388049c13161c2ca864327be081a6e9c1bf07e208b41114d138a221d2459088090b12164c321963f09d12c864bb897911e64fcc27485870c852b0e3a4940d0f5e584251ec5d3012a062c0f148198b82148c37543478f6e06dc3f081e7068b010434d848308710b7638786a105c61cf2080c9fd0d8e27c207dc7fd01f6040433d866d26f218b451e873d05e2525c3f98819289a1ef455c93790c5a03ec080866d0cf628f439e85b30bfe0d1c55686270826105c011801d05ba1ee42d785a128de1d8417b812109f21574248840d03b60d121a3d3790c5a03ec080867b0cda1fcc40c910d26f218ac07d8101004e00540c982dd289a1ef43dc87f31032525ca378345804e19b417882e906b20cb41a38345158529760c98352947b1fcc3c08818934728f451089a3161e297459049cd936226bc4e689c912fa297608492ea93bf170c4ef831c9487251c48f49dfac92247a38ac62b0c5a4d5207dc0fb05ee290c181825104a619f412680250026008433782dd289a1ef42d385b30fe6206431d8f4b0e2a200439e81552e0d1c5600980210c5a03fa07dd44d0f7a1fcc40c94970e2a03ec3c18f6c930f115437847158e2a03ee1788251049a004c010825305ba49dc07d8f4b130e29744ef80d9227128e6009802101ed1c5616e825104a609345158a390e2a29e251ccd13049e094c14a8a389a270944129927b24a60ecc53c4bcd8d3e1ff25c0cd3d0d9232ea591c5172b0d2b4666086c719752afe70586c71c110406a2687bd0f72209c3f98b2315a22afc0804ad18c5a1cdc4004abf96462b443f9944d0b4204a4570840c94ab0ecc7274a339bd2537c6e98eb482032c8c568810114aa51343dc946f1a262f343f9944d0b4204a416e949728de1014a0f840d000608a455f8b81227229345198e931ae12e0666c8e9f1d622e048818eaa9a272c8c52a944d0f7251bc193944d0f7251bc5e6c7fd0d42344c18441018fe62f349e382f902012f363f9944d16461ef43dc85af10321ff4334873925c603f43ff814102b217ec27c876095a32c8c334944d0f7a1ee42d787f310320b243fe92e30e4e1ffc2fd8bcd15a203f27a5cf4b05960b548974f4ba4360b3c8914bcd8ffa1a845e68e759cda488416a91369cdb0b3c16591289cd70b3c16591249ccf44cc16a921c9a2722b4681c359199705bc1964bcd8fe60b248cc881896ef05845bad11f05aa4712568cad10ec12c8ea2687f31032516438487fc95c72b8c16782d5243d2b8e89a82cb224d2b8620282f70466000a51cc29f24851c5691283b324350d3e168913285bb0c3c3f98819289a1ff451c82dd0e121c541aa834e95a305040ac84f894731fcc40c87fd0e120d3c16e830f05fe28e2560c00d0032064a55ed26d059648ea55cc77d27012aa610880c5024129365bc8ccd01b23a1251cc8ad26be1cf2456c26706a91c5635096ff04e11bf6350827085bb1fcc3ff82c9069e0cbc187944d0f7a1ee42d785a10fe62064a4b84050c56189c31694cf149a098c134826b26aa0b749f294590eb23db437e871505ee15642458bcd253e0ec41ea88ad111a0aec93542dd869e293413186270c2a51343d1949728de0be416e8a39076229461db9260947328e45708ae31592489c56f4a4d869e0c3c1aa4a47965a2c442868b2294632b4456d963714411f562dc9578869f51343d1949728de3d2c9bc86150c4e0d3c3fe87d50e660bc45238ac115522ae451892271579291e126830f14b51f565268a46869f1fcc40c8a5126f218b4313862b0bfe3d2ca2687a30b66525ca3784050faa103417882fd2506000c5568abf2e1e0d3c6658b771cea39e48818e7a869f0c441c4834e957f39947318cc916ea399c9119596946752ec66547d5ae1651343de949728de3db43ea8abf14660c441e48d031a261b2465a4abf87620edc92e4a33a92e51343de8f4b0f7228cc7368ac3104d29264278924946751343de8f4b0f7228cc7358abf104d28ce7a5944d0f7a1ee43648de91466209e96d87fc8fab4de431686270c5618547a5944d0f4651bc52487d5104e3f3417b8e8a94934de431686270c563d2ca4b946f1492340c7a88e8d05ee5c323ead497289a1ef49bc86270c5618547a587b90f4651bcb8487d507120e7c7084aad8452087a3ead711155a1f5419b9709ae123cf2556c79d0ffa399455692daae233f147e38f9d1c415c3e5248d0307925c367de8bb922063f22b85c7f31032466417087fcae133d447a78e05244e3d32a51c0d90275489e1c98f9c94a7186c7ce4a4d949a0c44529519b8a5a193a7a5cf4b26f144ee11b950ca2631c24164910d8f021cf2883d4a301be035c5d84827904e1b247024fcd9e9e348c7e68fc7176e3eec881c17f28b5209e3648e231c2232dc71085c3104d3db6a2a86f29e9744c431686270c5618547b687f310321cfca2687a328de3d2c17e830322063cf47a68f491c0a466c7a7510387a60ce419b83311a3e32dcb848d229e9744c431686270c5618547b6944d0f46440c0b98f4b07a6)) (q (ReplayFast.packedGroup 6 0x18ecbab4ab98d5e2ae27a5c62523352ab60d98aac895b12b47a5536b8b964daa12ec1bf2c2d0916122825caecb0b8449155918b72185cac850558b9a415289dc5d922754bd611892f4ab4f189cad354998b9e5262bb1c7ed07be56d2bb0c7492bca2032acec4fd09f61144ace575f8c82148cbaec91f128e1dea417c565105d13a6285844109d15d6e031847508a54c6e24c931aaeb3089c0d981e927a65182babc567082a177c3d985b49a271fb4689575587ce29d2ba9c6750cda1bdcb9a86f2aea3027437a574f823613faba6c5cd0c464fd2ba0c4170cf6105433a853b2e815d2e20984150cea19b42ea854d0916123405086f2ae93175c3128652ae8f1ecc91257458a86561aba1c7a72aed5d063af84f6ae7f1d7c27f573d855e09c24eac9d50d8e2722b9dc749154d5ce630b86eaae6b153cac3572d88261054ab3c5dd092139aeab393149ccf39ac733571787d65c3640596f58b2e081a963c07b258d5b7600a802301ee03fc2a4819aad5f095416b8ae2a5af177420984150dda4b5ab35c63b0ace1054b23c7bf214958461f5966a962f14bc0cd4b0d8a0201d40cd8b170a0a145c5864b17962e142c585419b8826105c0cd558788261054aa2c09f0bba1232a5dc413082e18b439884daa827105c20a96dc80eb104c20a8074a7ff177ca1653eb856252da9c3c2b12e594de62ef8567082a1edc852c1b70b69426e0d993e2a12f05ec0bb89f6a12706fc1c0509185c21cf2847c2e90ff9245e575841b15e503060608916a11b0e9cb00508784c60d5246cc8d90ef542163d396f4a0ff045425684f8a0af110431085c9083605e42ba88db11f223b49f550558c4615f2825c6db2c8d1c4635787110d09411e2ec93a2a06340c472b50458c6e396a81bc85f279a541a819c64727be0822818c10916e5196e2f285f3282510f6023869f087917de5dd83e7175916b61dd9735214a0f64b8b8d6327fe551432d85ad05fe0bf415285f720620b2c82a503187664de22fbc6390c761d8c31e905721265c949bc94bb0e920fac6ca45ad87764294b9a83d91ac64ffcaa2865b049e16ac2d6837d06425c5cb0885f7206640c4846907f053a424414f9037211e4e1c84d5031ac22425c81882cb07660b3c9bc8151208940c681a82cb0c7218ec84382d1076642147798ee90f121d2477745f7a14a180cb9a83d92c220eec9ff95452e2e17dcb57903104e21a844015031808a00fcac3904b20620a8c1679046a0630b3c818504b859e412aac3d037211e0a8c846465b8c7218f4b86812705fa5844ac3934b0cb6199c1389034ab0f18e431e800d001e04aa84bd587212d5abe35a82a50d3a5abab9ac3bb12465cd2826d04d05aa421ab9bc2b104e15cd62fb86031001429681d90a4ae2f0eec31d863d1ae239841f58e4ea0e74204b8b9072ae6716b42ce964eae630afc160800f2e61424616582d72121244e1238912a15f25a420446598596196284bd09705a242ba37ec0450df95cc63348270a0df41bc839572f81820afab96c69d2e5701141385729829e0902859c40521655c860a4812685771c1415d56df8d6a0a1a84dc6b50d32565a840d09b080a5b7a591c5c7164540e601f8270a06b40d481c9080a1375c848525039a0720a8484d487f907621fab93c6710e79414e0849052aa5f5474a6d5061834254ba82cc6bb050d40ce147905920aa0a7c14e9061250640caabcc74919d155162d585ad0701419e03282849ac75c84b8b43bb8776358c31e86392af1358e1dd8d63051e55141869067029241f2aa2c6390c7a0bdcaa257258c7218f45cb8d9b02123c8a1ddd03b07764292b91cd8f1df204245c543bb8c7218ec31e97212e2e0bdc17c937929761d8c1f58d950776366ab90c63b0c7a5c8477983e51b195c8631d863d07ba0f7c6cf564987d632629ffc63b0c7a4ffc6cf96491dc15c6e64c8cf321075b1c670503bae365b7a81ad03505460a748415035a0760a7c81a571f807a02a2b8ec06105115c6e205907ca507018435a82889ac7358c1789282aafb1ebcabe571988aa154a851c4d100b5358eb6f97191ac541be203906e9ac7358c85990a320e55c66179971920f942ceb8c907287771d2485943b987720eea7ecc5c11fb1428e31c863b05e60bec0b081491ac61d8c85190a120b613846fc57198c6e18f41205597851200743424d6f80520a0c1bf4d638c7618f4acb863b0c7a35bc6b183eb1c7135be31d863d07ba0f7c6b757178c7618f4b8acee31b1e0fac781571387fe0df2b88c05729bd5c3e15480610d760a22b86c6390c7a0514093570b80ae09f2b84c12d024d5c1e09680f880b7016ca6f56df8c7618f41ff564987ce3bcab08c63b0c7a57a66f88e0307d63572acbce1b1ac20f9471455878c7218ec3c08762aaf30becaa2c12720cd4a0e9418df0a9bf1aa413d54bb8c7218ec31e8d9f1e4e04245cd53ff8c7a3a029bcc6390c7a3634774810917114c3e0638764a5d707bc30d8200a5c7246494fc5b92dbd4a0e31d86370c7a380c6ae8dfd2a0a32ca93dc7690ec5494e35d934aa487176432952258bbe1f8a911c02f2581487e38782e126dd486e38486bb0efe4ffa8d4c033258144e60af8656a26b176411a9410a26704242899545041144be220850b09d52c6658d8b190051448e2ec823703c9406689190050a164062800c51d2001) (q (ReplayFast.packedGroup 6 0x21ccc3047d38fa6255c4b08bd727e66186969985f8bce1912c2ec6252485616e1d394c4b0b304247745857879e0f0467058558d8e171c482961f0b2650eac29c5510cad3ed628c8fb4b0a333740bc8c32862f1eac1f08316b09f0e947ce57fbad463faa332c4990cc938ae7b083891f1d059e36486c71c5502260b380889203213c480555b88824c4a7dac61d08361b1caad4e1d9c3a1b247da48ff8b2a081a475c8f911fe4f2c47597fb1015282e0518a0ab09b1f04aa3584ba816079aa91c6c9074a548ac24c69f0869556e2e3955ab08f1fcc1fc8816b08b01b40f05843889214dc93f5841836e60fe0519316b07b171c30e841b0ae61f34232583b821230fac1cc53926c5606e22485330baa07ccc0d8802ad3b16f4b4e58378f4e0fac3f697e92b6a25d448283410f9d20964128842b06b1464a654c7bb05231eac19c7211ca160c60b98358b05f1754299864eaab715cc47f931126522564aad582d87ca3122c15c509260960a620d941cb04f1b1c4695361882a4d82c12c45b11c1608e4248138b04318743638a6b11b64c442c989592875607e4248136b03b54843ff41f38a6611242ea81f32f19606e34f86990915606699697dd2a69587ea8e961f08c9605e45e8408b02b0f947794bd997b204daa0ed1f7283a47fa419c7570a722984419864eac0318d4b00578b8b1a2392b76c7bf1029580624c81090a125e2c102858d11ca21b29aecf452ab23d823e9c7ab071e1f4a96ac6990de1423624c88289f3f22f418bc3a7120a501c44f88d325aa42349c6836706d21e440b38316912f0f941f08f9e862f0c5c44b891286f70f843d581a106f60d3419c96ed2c010dee3d581a125aa4d741bd578397ae4f2cbc1433b8f56172c45c88bd113a2414a03836725aa0cec0e75813aab23feac08c0a10925603e24c88ed116e1634a7d580db01a3ea41f28fd0b01b0f741f58ffab0173bf4c04c3dd1dd9601e36691e6a45b0d2491658058cda19d437958038cea19fc3e18b80b00319b433a86f0afff35f4378573f8cea105433d84172e7d5ff633786770de558362de960caff717bc25e57f9836e0e029aec33726b95fde02f8120afeb0e041bc87bb06552cee60f807f16755fce364920eac870134b2157f18d8e106c8fc57ef80fa4352bf6c0ad21a9242624c844111c22422bf5cbcd08695fa63d387ed07d6543abf3d3a71ed95f9633486710de55b2eb6583ed06cd418603d9060890f121c37c57e382e6284a681cd0306a95f8605e8120afbf05bc1955279867249e2beec7c10f764b6a738c7a71ce256d2bedc66f0cfa1cf29bac6f923cd39c63648e7080cf0a1414380670d793a6e2e693748197032c16344c38cd63a6a25fc4bf0bc6130abecd3cb2b695f5e19b9278afab1b1c958538580f61b249c257d387d63cbabe8c7690d922afaab4c47d2ad154c63d381a12a615f3e2d085a306f95eb62d185a106fe5d4cbd6437b83420deabe6c10909d517de2fb97cb87d60fb45d257c9875247b2be3c1a12d650db61b7836d0b695f161d48dfcaf871efc40d57c1aea65182bdfc5052dad5ef63508274af773cd41f58eecad9321bcb6457b9872a1eac44f8367061e0d5abdbc7f310015ed63d39792af6718e4224882eaf63146c220978aab031b3430e841b2b015ebe3d39530af5b09fc01457ab9eee01f45d244dd8b421372bd4c3eb2b6d58be248962f091d5e9e08184fe9ce71a7c73957a5889241fab40c7ab2d015e8e20d92aaaf4300ec1c0815105525e7e03080a8ab47145c20d95a30c855e7627d84ff08921572ab9d3f90b9e55cabcdc6cd08dd5e661268352885b173c216579782e6585abcac3eb2aed5e4e0d09486af231b1cb3f4b6f8d8e1b245b7578f801a003c090578d8baa14cc9dd578987ca5e1c2c58dd0aa4707dc1ee95232f115e2e24c8109040a57ac27554d7a9ae1f5abc2cbd727965e12bc4c1f707ba4e721c1c32b07055e1e3d383e508124e7445c85f312dd5e161f29783ab6a17cca95578187be549cbb1577f8b960e9c3eb50618b96418274ece9d2efe0e243638f8aaeff171c30e841b0f3a5a72bbec49908825daab16d62d056d5dee3d587a71f1d2e0620a85670b692b465c086cd15a15de630c8640aa97174c0c2954aab0316f4ac05777a7021a64b93566d8b4259b2ba9c253049e0dfaa5ac59f296952ce226806aa93b027cba9972ca4ff124c24689f58d364d524f5d26b076e49fa414c55f0c3a23923ecc9f513ee00a238fc9eb13d200a2332c74901161de42c3949d1285022e3d394b281131e6c3cc831710521992000c0890002022a20ec5190e3e107425d47d18fa216243ec57758a321b1c9da57738e92203ca289428ab0356043ec5771836e593a509c26306b128465088a1300515dbe0da809103c53a762e3861d08361e7474e576d8a6e56c2bb5c7a70fda1d24b0157698f7e1ee419457678c664f2c48185eb2b695d5e29d86510b3e168c27c860f0439585e30e8a6aab2f093cacb55938c3659da913c7ab244d29368838a4c9707170c5c1405d834a0172a5fc5cb297d35ee2dd8d7aa8731704a1c53858b964e12a7bc5c32b254ed62dd93b491b716ec46d537b8d324dea848c70f212140668009018a24f144489347d58c2e1f52647c485191d234e2e594f682d3158c0b444118822234a251c411094520b6208882ca337) (ReplayFast.packedGroup 6 0x52347424279a9c634f413c83a7078a0f441798c2884f334f433285c703de0c5c13c989508b61b1c435445bb12a519462281ef0b8e116c73b817302f23a6c8154279862e34f4a718665025a15848f6838f07360e9cc168c4301071b1c90781ef051e171c30d89270a46246448e8e0917ae2414a8e820708ca11b42cb81ab00621f3c0418695106e20e49a4887904be4714153827923951586a718d3d0ac20f141d3830118e1158618b8d3d0cca1584621845b078a3f422b0c1ef0b8e249c1e2891917ae4f2c2b094c71f26081c1e8859718e631c461489bd138256d440787330fd220148f44561878a1584c1643178cca11543e287f312521da436383170c4e483c9d392d50ff50c5eb5a866512521b1c69e81ef29c60a3c2e3812d062e0e3c1cd83a72f0a26dc4dc861b124e148c48c891b123a2f5c43289052a3a52cc7048207041211b423285970356069c01887cf010620dc41c881f10aa02cc0c092ea862f5ad433289290fe634f4c5683c5062e5a3c62f431783de0c5c76d58adaaba1e8cc5656b58cca24a436387690fe611543e287bf3162189c32a920f102a14ec9d396b4b16334f4c5883a711fd62c63df866512521fcc69e98ad315f0f1477658ad8d8e07bc2e389270a46247c7c9894707b22074c55c73f0ef15e161c783a718bd5a4e1d38c34925334f4b498445878a3bba20ec445088610744945663acc613e269ed4e319c20f0c1798cc684ff09fc035445b8342171c31a87a707ca5e1469e895710ae17b42f9845b0fad62a646093f31c1560965eb852330496276291831cad270c04a71538d8b3e13e267ec95719fa258222dd38d2b6a116cb4958259232382ab47c7ab2d174b74b44d68f287554a63639528a9c75304a71950f878a37c2a71d4c119654e662208e0b123223b4b1c52e9879e3b327c9c919123a2f5c48294e3040d3e461e28ef29c875a244604e418f4e38f43eb85e52d1538f63d3950e84db01241364e3b87a23abca8a4d3d874e06842e386350f4e5e141f292e912ae215ca9585eb0fae4e34c12886e91ff0f1461b47d3ab9e4b944014665892a1f4c2ec90470c4e4c9c332809d2ee2080c1fe81e9273206747bb95591f2519963e98627092a1764328853b0a024c9ca329047226a19940f788ff074a44d482394650c4e4c9c2ec86510a0214ec33281ef11fe189c2ec8651264e51948238d3c91ff390c71e8e3b1c821e9c1f28749101e25dc4bc88f310e623fca7d4d3d8bb234f40af967c9a7b34f4bc4989d1f2134f60f7986f1f2519966a08cbb1a7a2b4469b8d39074a1992c53d89b19d962961e78f6eb14743548e282932395627e4ab85e52fb162760d69786b1370f3c7635843b086045497f58758f4616d268fc5dd0316013a67ed3cb27e661d23e9c49531321f4c68f8387078a07dc67e8d109a3f177404f967d1a4207bc7be8cfd871e61ba3e9d899092a1f4c68f989b0782170cc4e86170c36186467e93f719f56276322891917ae58dc1e28cf4b13750f4c4d838f28ce06749dc8bd71232249c9688d0eb13707dc1e2986f07ba07dc687861712ce102268fc3870929346e1e283c119b91f4e24a83871a361f4c7674d1b892a0e1c2e185dd013e6274a1e98a31a36150c68f891912362f5c988989f0c2e519c0f085b102e658aa68fc92725a2347a68dcd1b31363de2c51c495070e170c30c864512322f5cc51838f28ce341c0ce81ef080e081ac51c5c30c32191449288c3070e1024c50c3e11d9d627e68f92dd1ef5627679e8cf731374b749ef8926af131b24bc458999dca0f14672589794861de2a32c62728c962561ec83dd302a624e9d185a1289931561e78c54a9670f8461a4495892a52ca450d3f718d11f4e1cd85c307c21f4c19c88a0a96730dc1e28be48cb709fca5945638d921de21bdcbcd26a90c5e969886f074e0dec18b45618cb6349cc0a94c6883f18acab9410bacd213ac2b08563083a11943a387430216043420f589180da6222c47d1351df95a762de855f0f9e5a744ab896112064fcc22b8642b11b058c0818205033a519ac45cd310d9232e2233c4410a06119a1c3c09f070d62260b981e09c0f3d5470394df1e7d621e021819291ef23dc43a8204883f107cab6412b895212940955885888655b2c41c3951da162062a78492ac271264b09587f81be61f61798e50b0f71f1437c920f30f31b1c3668e3498cb386c42d8c64a00f401c291850b2039401e8068511200d61964ba89050f9d608617d8e50af830e7cc32565d836e0784b3697c0a5e706849798204ab03216c6f94a6b8a326082044c61d0b7a157c0d687ab0c6a1b34ac094df2fd24c4c4ab8959088622749e5931106ce56d453587eb0111537e2e3965c925324a4a6f587781b2106c4ae58759b0256d2b2fd65f09a961ce04c987183120782c37c3e1035a4e72c36c547265d2536486894cb0d70ffc8fa586981d6058a5eccbd90411619e1f291f5080a080c1ff431783420c5ac2fc17314cd614e90a920f0f9a47b2b5fc5d930a5502e0fb961084c31a5c1304495874e47b2027c42f28161254b5f804e906720cc3ab85390bf617f427b85af102959a628196688cb7170c1f287a703425e1432d891930be4ba2c32c6cd0fa1618e3a3956c9c8b618c80286cd1c89618e36486c71c7561862ec8650abf357e448e48a18f5606b41b388a127e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2354a8e88ed123a59a443c4c7f82e634a4b328d2c9073020c77e80830ac220e42e18c7f2b263c0a63fc083000e37ac04f85dd2cfa3b4242ac5c30c36191448c8bd710aa564cb1b8fae90ab3e3ca828f74907315840418deb1dfa20e400385dd013e1fcc0f7943d0106170c30d86451232247c5eb894718fe2154913955507b2386cc3994670b6216cc93f881d0a021cfc179877730663bda70dc0831be52156003809f0bba59f442a4c7f81063bfa63dc3cb1ca131d636494f898cb020c77e48b58362060c0f1485581063b4241cc007013e1774b3e943d0406153cc2385dd0b5e59c40c4927e8f9359540b995308ccb50f469640079072199475380068ccb020c77e87c901063bf42b0866510bd15de0bc85768ccb2474a0388550cca15842e581a1000e020c7438e1b02f2150c0e6806d18f5215633281a1000e020c9fb8e1b29661f2604185610cca186c63281a110be24642e580070c6a0c0442a9079242a47b429187c9240e240c298844120e919960418efd0106158463a88b518fe19941798e510c36217c48d891d10ca2414a038f9322fe1b1c4698f8702f24bac16d975ea2ff3e2cb0c8ff49f271fcc9e3800698ff22d42b080830f7e31fc1798e511f263f461e58fa89f271fccb1394c698ff1fcc8cc48b598fe020c2b088b51df931fe041856118ea31fc7c98fd11f523e2418083950f5658dcb448ff89fa33e4c0418561310658927c9c083000e158463a8efd0f7e1fcc316885f298e247c1ec8947103a1cfc7c986c70a4659343b94f93865e3f4477f4c7f8b9606840f793e51c660ea404081d310ae2f5cc05952a98eb001c2b0808318ea3bd42a18c7f0142020c7c98c7b10be3bf27c9c0831df531fe04185610fe631d48cc4c7b82f2187c0d081ef1232246c5eb8865040a560c1004c75800e238e04193f71de915ee00980250321001e04180070c4e5194993857b18ee31fc63a85190d8e238c6418f9318f214ec9978c7a9f271e9c3638519093211043a488f52c061c743f3880291c7189c9938c7528ca31fc36385190fe64e8c32a85a10a76205463c873f093211043fd871d11e915ee0418ef70ac2001c2bd808328ca189c99388e31dea06847438f9308361464363941d20ae14ec83a457b8ac2001c47181a1010615ec7f495591f4515ee8bf80070ac24cbc29d88e30342020c2bd90759fe255647d2457b810651940d088e31f261b1c31a85cb265e14ec2e686270af655ac22090752b024d7283ad32f0a023a6c0c7974d083255a42329075241a479c46a87c9120555ae71c8e351c5e1e9c7d0517f800e189c9938deb81063bd2471c5cb0342189c99381ef010618d43f993a3312657f432a90790b420f6429d88152a561cfc436886f10e221d4988940711e637ac7eb8fe11fbe187c0bc94950882238c2bb4deb8b963bd4b348feb02f2585a41cc08318710fbe3f98dea800f020c61c80831dfa158441c83ef000e068442f891b10ca020ca9881791d0d001e0418efd0342020c0038ebf10be246c432862b010654c40b9957290ab3ff4a828faa87df20e42e5856103de020c1f7885522fe3f8c7f98179083661fc4ae517f810655aa42ac5cb010645fc7f188551eba56061d081772b02531242ac32f010645fc7f18af515ee18ac3f985cb034207bc7d4968b10aa0e547c48fd12b9e3fe428c980b2a5621bc43883cb280e251c4018e51039a1c7413192db00da0a04b1648558b9607bc42a568b865e18ac2e581ef02e64fe42c185a10832602ca95886f120a5474b458ff90d8e1464232859308de07243eb568b84063f44c23517f90be246c43280832a62531c1ec862b0fe645fab12d4c707b218ac3f981a112d645fe0b9917f27f10fbe41c83ef0ac1560631081ef10b22194c3f8200916b06840038ebe87df020c1f788b52ad7217c48d886523d254c697582f31ca20f2c06f8fa2a3d305e477d43ef81060fbc45acfa9079661f21f7c083034207bc42f94c71232246c48e8bd710ca501c1028ef523d20e54403828f0b960684096935702e64bac0e68053005a021417988371ca222d41e583eea3d306844b5886b82e64d5a41cc1a10ac2020c8f4883908aa21ac31095311c665ebc7fd553181065602a71c45530f552cec098fa898cb319442d95051c7120e68f485610106172c0d088391c3652cc0b9817926ae3a1aa59c1a103de25acc068e76a3d3158404191e92f9238ca9f2c61b2b0147a63f991e9298d4b561e48fa8a33346648f4c3d92ad619928ccc1a103de54aca63886f1c663fcca0383a92929199633291ec9fa31fccb7387bf102e20541ec94c715ee2bd47ae95cf27c93e8628c940d0e92126422088f12c0617ac4704f939ffa55647d54e879fee55647d34e1b9fba55647d04d3d8f4658924dcc5230a3a3f5a4dbc50b1fdd24a634f935490f34a7c7f0486b9fd23f5c716953118ed2156c058e76907306841d48e392ab2386a332c915183a0e5470945618106338a22dc2fb23321e047288317a3b60b4490842798106519469840838cca538c69e831712520f3c1e8845b01060bcc73140838cca538c69e8279062e24a422d83d1079e071409697710bb247b420382f3010639a222dc7ab071e5a2a18bc203062e47b4203986a862f199469e94e304f224a436383d1078a411c3f9965502e650f41798cd51d0e186cbaf96650e3a) (ReplayFast.packedGroup 6 0x4ac0c081b700ca0ffc1c040b1818a02246f58543000e02c413c40c5818a020c003988f0111031606281ef000e37ac04f80890a86091c3e285c30c36191448c891b17ae21940f1817325d6033cc4641e3813e177445a85432e8a5954bb781e3296a0674249848d040a5ff4215810330d200a2062c0071bd6027c2ee88b52cfa02242a19745048e02c489a80830c6a19946988d091a5e27b430b81ad0f9205cc0c488792e66519c2d485b1036a124cb5b80290dba12a40758eb5018a058a43cc7ab0b7a157c6988cb931160e4c63a931312b210fc988962a8f9316f44f691351a5e027c2ee967d1a1222d42a197452caa5dbca5a8cb9091a31d4215896100524fccc21929f0a2234aa20ec4a52cbe04f427c42798bba027c0f094670b6206c4246842b0331091e0038247011244d40418561118a3a1c77e4247800e06dca338dea821759f49d28095011a060c01484a901d6597a058c8e30113001c041863518fe042c20e85c701123f8c7f086270bb2411ca3286510abe3fa47f285010a761e9c7ef84410e925e44b4c4089883a042c00380830f9202c431385d9208e5194328977b0a0214ec0448e9d1fee5fec7fa4089800e02c42ec841d208e189c32885010a7609e431080830f925deca3285c70216022436382471ff621e4b518feb1f0a595420d83ed02e6585cc3f88ea90f33fdc7f88b072ca9091e36388792d463fac5768f8515e2091a43cd77b0b8e18d47fb8f8f1fe2157c0d683932ab502260588627000e1764328853b01061f24823977b28ca10742e3810b0c6a3fd47fe8f8b15fa2be47f783ed035a110404497672ad623e4bcb965481631f2463f810b010602c47ae8d2f1f123fcc1c487ab10f11f2620e810b000e020c3e48b030c4e176482386512ee2140429d8f931c561b1cb518feb1f5359f49d2806d02e635ea715cff51c6a38ac7f74f939fee38e47f88e2ba74a1b34583c44102e6236a581c41d021631fc04180b11eba3fe47f98a578f3a3ed23e4cc7f0106519477e441d81061f243138fae821731fc00380830c56174c7c9907920ea042c7f18f83208e519499783891fd23f94280853b07da61547ef88f112ea1104bb0410ba0ea171c83c8083000e31fc7c985d31f521f24823932f2ef6140429d82790c4245fc1478a5712ae25644af8905113a4f2c474932902162c0cb518aed1f0a2bc40d6838907da4f04bb38369101e17bc3f587e908392c0eb648f8a821723b4bbd85c7160e2c0c7fe8ff120ee1b1c22084990215295e9978501208e5dec2e9943d1c56295ca1d96a307123e1252bcf8b035a295c7d54e2baef638aca1d8ffca2ff020c22a87c50df23fec1cf9806a0ef18d47c793971fe13fee2e386351c2606b4ab54fa998fe41e404180071f2651947c481ad20ee3fec52b8fa8a0ef41d422a9077000d41e6041800718fe3e4c2e9862b2ee241d483c8fe31c5a411ca32932f073e3fa47f285010a761e9cc2a8fdf11e225d4ae65079800e174c83a9771010631fc7c99079231245fc99785010a763c0c77f96a31df109e6003808304f234d4b518d2aa2ff171c8bf5199889e16d28c4d079000e174c83a85c72ee2020c63f8f9328ca45fe7198ffb073e1b34bf48fa8a0f3001c0418c7f208e3bf283bc7f30ba618acb555075810618ac3e48fafa64e3bd27c9c5d30c5650f47ae8f57208e5194993932f1ec23d7c7aa85010a765a8c7ac431386264b427bac6cd073e1f5a743c08310a9386e70d8d089c635f04b408e1298ff18fc3e44b7b871207840b9885290f316f40bf8b7a90a73cfca7b8f869073595400347c98162020c671845b9d7e0fbe1e48ee2848f0fb4044c393011102c60418efd016220e40038083048e0fbc04e94e287df020c77b80b11072091c003943d01061f2463f81e0848f020c77b8007287a11541238095086e027403685c70106145c30c8643123a547422d841b07dd116e2e3846f08ce47dc366853d1c5d0fbe2e38ff70f4e5e547d3424781063bdc2e386190a2e190c48d8865000e50f404181e102e631fc97580df304106062d096408163319441c85c708aa001ca1e80830f8a21e430d8645123a241405894df0302091c04a809d086e38b471886f92fe238d2123c007287a020c123965502e63becb328ef6848f38b471898892cc906061808df2816321e430d88390b8e191448e951d000e50f404180b11f0e3e0cb32841b0a2e05ccb2a8e130d9a611423740b190f2186c41c85c70c8a2474a8e891917ae07bc31d8455000e50f404187c50c6a06dc3df845b00da027405886f903023f847f28e45137211b42379077087e16542c985b52d3a077c2b891888303171c28b81810d8e11bc20d8efa8303171c7fa8e3508365e6a058d43d08aa025421b809d011a1efc0db87f30c760cbc0e283ef102e205483d91fd07b21d4c2078917040e114c14481ab034e16d41bf91cb03be0c7c123918d2cba00dc058881f242a214c0c0445b8f7e020c22d8ef70f93186c2e386451236219400381e102e64baca1e8455031210dc04187c52cca3fd436387c91fea115437c91f909725d7a22dc7f308b6205243cc839000e020c43c4e1ba9be32e243cd43d18fe0784036966d2caa171c22a88791a6226e43638d292dae2474a8e846f083634b243cc7f30b8e0fbc40a873f1a56142c220887908da1b3465c48798a16)) (q (ReplayFast.packedGroup 6 0x25a49e593f31b021642743c6cb2ebd38fe48c86469c6b4f7c3234b7196e201f471f4e33809209d2718d4090399136e20b841309b538bea1b81d2929b25343cf4e2b9e6e1d247924e1b80da538270ac44f09f1346603d8d189c0f14a4b564deb8ba24fea69ac7b706aa1f743ef869d0b46176c1bf94f5286934b6b3a89789a330e440e94cfd91da2f5c0848cb9841608242ca957a98ff170c67e4c658b620e025bdc6b70f851b8629b97a48dab1b8436a4b0788365582581c12f21dd0d4e13183528dab1b543424afd972614a47954af98ace5b92578c529063926de4db8bbd0a523f6a577c6b90ec12bb636387729477136c26b84a50ab527b60db9712936f14942918bc491d7094cbcc48e381224c5a46fc71d0ee9231625284fa916b1e74b4048798b860e3c1f081ad215d15ce30b857290ab0f74c5048538ad615a419646ed8dda122a41cc4a52dd51f4631c94748f9323b45eb85f30bde58ea219c4330af91bde94982d124b5199608496328bc3170c363989d0a462474c2f9540883b042420e456187523e722a4c3f3186913ae03e95aa88af1294295827909b21cfcadc441dac6216542774279894a14acb3d424780fa04e20ecc87117ae23cc48c96d909d5022640a88170e7e0f6404482090bce17c4321963f09d9054e28986190c8624645eb88ed018904562f3864282171efc1f9881a818b1264058c1092c7502264388bd711e62464b6d408387520e5470a40078f8a020c0038089226a02c422a80c5022a02740858af715ea3d7471986cd073e054c13c81d91a5e091c04e93090952115c9ba4279a26a38cc1cf86cd1a5e1bdc123cff30f3a52a4a3187d082a744d40798d2f07a63942085c10b0a92001c08a809d012a01b406280b10b8e1154044862d01061f140a986f930f2091c2918279083a0c4c77d441d883a32e213ccf5b25a209e448e85312a3a536c7ac41538c5a1cc4b0a84568217042c08a81530a92001c04e80c50162115404187c50df261e4123852323fd042e041808901e639440038115013a031408583d307963d122a4c007022a027406280b10b8e115404480830f8a18d42b085e1107207642a486f930f21f2468481ad0cc920e600386f70111178637b817303b2178237bc5d327f515860038115013a031405885c70112020c0db856102e61784a71854988aa1f142a4873108ae066c26b84a509524c242188677155e28ec57786f70d9a0e7c285928a8bc3033c075812b13de27b49844561a8da001a22bc62d289d077e28595f91d3d04560038089226a319406280b1000e020c0ef8457022a15840b982470a46214c3d5955d16f63afa2b0c8390ac1091e45a8d30822b115c2b081df018a02c42e380890c5a001c04185d32a9659540b9818b10aa091c4f789ed0bc214c42529183005203ac08a4247810602c42e381df048e001a2f0c5c70c6a34246988cf91a5606b43d586c707121104b0f9313123a178432048558a02148c42a8d3115fe2bec252812b2306033c0148115822a058a22bc56103be0314058800701065dc4b2a85d302e6115c43c48b59ebe0c4c7fa48799a6233e4696852329ed215629189b68f93171c22a861b0c8a479c48e89051c0e0d0471846658f8a61e422a86f90b8e342470d8d3119f21eac1c489610a464a2c84c88df0a6211046954561810602c40ef94e288af3bec1898ebe883b34b43ce929f273e5f020efc30101121cc42a480c50162171c3168083021607bc30d8645123224745eb88ed120a077c0b184d90206125c2528205225e165c7ac8f751c5d077e08580b10b8e001c06781de82e343cc91a82932495042e04480c50162171c04188c519f232e469a86cd306e3462062c007011244d40418efd000e042c04e806d018a022405885c708aa020c3e2845702e21be4c3c861b0c8a2474482951d083a148c8ff94db0a623e14a6f8e2e88af115c462885488af02746848e1b12ae4f2c68c9507118a34d2085c007011244d463280070162171c041810b02e2091e30d8645123621940f08173048e4baa20ecf8b29be38d213cc45523fe597c291850b094a3fba0b8c0c5000e0224a1e80b10b8e020c31a89ef1a1234b44f68d31035a1eac2af86170c82246448e8903120a10fc2208e1b1a565954c398531094a41fc0c19662821703140038089287a02c42e380830c6a2314bbd830110aa3424696810b1c3606b40b9817083bf622409541718c2e157c4ab895912c2240c98893f30aea115c94f410b83c2001a062c007011244d40418efd000e031404e80b10b8e1154044808304f2538c04a943d0c5a1524398819b083a597c26b860f095210ec337810b28c2077c0b8441d819e03ac09581732cba0c7c1ab4279800e031404e809500da0224a1e80b10b8e115431680831a5a32e430b86cd04f234c42918641123a5474a6d846d1a5610fc298841c84f3020c003943d011234b430b89ed13de031404a80b10b8e115431685490216167c0ef88c51a6a1e9c13c965f0c1e12a40b8965c84f327bc075813d2cba05c468c860f2f2a13e42858d2a818b001c0448083311e03142b0800703c205cc05885c70106186c0958247a9c60bcc72882db07963eac0f1c6c72ebd03162b0800703c205cca1e80b10b8e1154044862d226a020c10188c5018a033c77e812b8c365a3497540c58a9207840c481632cbe) (q (ReplayFast.packedGroup 6 0xf2c676478d9e16310c3ee878d05fa0bc415a8b951cb60b0403e90dd0596435a3c6c78d0fb9428e3ee82b10f1b5ba437a44d78f261f7c2ed94d118861f74339866b065e5b3c26b82b104de0be437a44d78f264e4c79494d1188605ec19787df0bb63c2c3ee86730cd646440b78197007a135c6fe82fd172a01f4872834b21ad135e0e2832f051e428c3ef93930bb63ca40cb8f0b0dea012c02180810f1a1e2487184d708363c5a851d0a30ff95b3e1ce8dfd05e25b2e72d83c71dd94a9e39687fc8ea31d44b3d4e978882143c0848e96a46f08ac9a6523384325c82268c02f2e16134496046938d2648dc34892328d271a5c34992a6ad9323b49e596b9a9f6164c40456b78f4e4e7ab5ac7b706f95aae28e8646ad474f54aa6803d03315a7e11e840ca5871ec4961569d872a50eab4cc5d70c4e1ff4b589680ad1f1684749568d8e4e1e04a7e568b874a5e22b44c06905115a1ea7b8918ab93170cacd97629b0322e46c0896727961624ae456818ffe1f743ef86b12a4102460da8091262959fe2e187a70d8e4e7cc4f87ce839f06941ca81cea75b4eb48578918ace71cc43fe41df8b8211040ef545181da03d4014535b8a0a5b5ca288918a317103cb5c4c7b878a31ea642d35b01712f3e3d9881a96e32dc48c2834123152dc619f834d23d5109634a842496772cec5b8808100f62f3a59dcb3b19094d362ec86568f430b2439e44258ae210949a687a0ace31774c2650a38f124e0212fd0a304bd598e07b80bf0439448600b800f01492b8e57182db05a2448213dc7910635001613d800504912dfe1c68b7eacbb08bc75b564d8a9a59062ea864eac7f08d4921544b8b92512ab1dc5dd26c200a4048848cac6704b403e97ecac63012c26a43ed87da2b0ab16c11328c261c2b15c3f501f5051e0a3962783f20872b12c21d00be5c7ab10c23724855746ae88718ac3f23b45eb81ef01893fce29d8ff2ab5f06d411381170439347e04f85dd0c52109c9c785431a3e12340c2936101d656bab0bc1e52d0e0782b08c7af2d95582e2839772877b47d41de91e0a32b57b419bd62f0ab90cd619a9195066e48a219ac349066a4672afcc44b092157b62ed85d70ab957ae00c801f024957363a494f6ab3f07bcacf864694d3170c53455bd8b865682819c1ef206556e61179326ab57147c06d9583a8ea56065248136a73f170c3638641273e1f3aa00c22903661ecca004e9383d2079402f803d1d253d8e01f869d04e52afebe88abf0d9a3d8a106c1f7035a0f9c106557b8d16244c21188c91109031e06382c6aae7162c2ca846caad701fc28d90f4aac317242ca81c708d9522e2e9948aaab74bd41188e612ab6555472e404f8b9e013aaadd5fd1cb216f43138a4b1ca61b1c72787ed29de39341ca83e91c79555652c9470aa83550472f8e51046e30940d095591c9d550672885d70c4e194c11b917f00054f9672d8e4d1cbe4f946b8500b8a26402aa98d503279a5d8aa92c59712dd540e2e1831ca9ef23b49e584eca9eb05cc74d54ef87e21032a71c7572ca552ce35e969e86d31ebc1b447178e2e0b02a48c1b304524c52058c8ed17ae02c2a3ac6190a3e191aa28c6310c3259ca9bac62b2f6d05b60b681908b1b028cbc642478a4a091a271c58d09c623927fdc7bf103913b627784ed0b26572a7f9c11b26ea08bc2fd85ff09f213c62d8821c883b144c20e89191fe63fea105c20b041216542cb85f10be613c4a288810822b246408a4205821207bc1028871109a529a8cfc461084546468cf834b232151c6a328b731caa331c07e9446a6d7189c72e936b1cc239549938e530a321b1ca3a8e570a7651c2a3ac5192efa393a9b5ce5d1caa411c9d187f30c4e57f475b936b0b42195472c8e53102a140429d86c708361cfc72b9669088253baa38ce531caa4cbcc148e58a8c752440fc9758a89f1eccb335437aa0a393a9b7c70f26dd4f9652f8e6127ca03eaa0ec1791ced4fee1199770a7cb4f946b88cc70c36393c2e189551cc251bcb678e4ca7cb0fc41fa8e4f1c9a398466393df8c3624da4b6c229036e4c5404d896ca783186c32253bf82f2331a7d5c3e51f554ece0db87b72ea54eb60fb87ed2a060c727d5d3cb17ae3eaa08ac20b0412162c08a441d91da2f5c20e4ffb8c8e0c742f18ffaa72f144c83accfd123241d29bdc5d127654dd61179756a6bb176c9bd45738b7215ca38cc5bb2c2d032e38c80caa627171cb3f52c78c5656f2945c3952a4922c62e488b0a4ff171ca385139847244e2925c50f2c4106f60dc81bca46b140c9df50578a0e415a805c5290a4a402a90ac39d258d07661f581f70212144c0ec520d8db21f6a0ecd6111c1207627f0c5c11fc146262c988109fc314940848fe08e37129c38d517f8ba250b289ac6cb027211b4081912f887e164cb0584fea15f07dc9e58bd70fda5c5a84cc3e50e923a7283fc1091e4941e62898faf25c541de1f083e51f3541d608485131f160c742f385e30b0e0824af597cc9ff7162c47b4ff38bce191a47bc10911ee13b2044c81707b2042428980890b16161caf685f11d2d38feae38e3e9fdf0aac1864fe1888207627dac3e527593ebe2898cfc9f57082410585f30b213e4e2928e0a9f17144c3238cfd12311f560bd87d49e8b1444323496f92de22e274ecbd72796203440785f32de936061f288b91182) (ReplayFast.packedGroup 6 0x472617e86f4a3634d8c74d974d0d36012cab4847d0a8a1bd2156c2ad2505002631680089fc3472414f91b0822b04247f08faf02295e663158565220653543ee939308261a6c025857b0b561ed43d8816d0d0a5484bcc573799960cb41ac80112e6d4fae9f5835489871fd49af84c2afb319cc3e0832b06f9508e31585d128454fb69f694948cbb00c432e564f8466593a93ac09d0481070e00e802703862e021c2c311070a49d2a8cc0812a315f460258436a83b07bc2df941caf9b171402e4d198b8a069468c5059850e41643de94fcaf83088c11085b30c224b62bd7c023004e07f457c53b5810205e49da56ad8a3e5ab2bd2d7050ff907469d781d0af3708d49a653bf80fa4efaa74d5fd29d24d8abccd3470ff5131602384c4a63b184c3f9931ca86b174c9fa507fa0fe367213ec0570d4e0a6c13e51bf802e03da468c2ab286920f6468883d010d46ce8d982d1237d475616b82cb23a90b963c482e4ae7b00fcb9e579780825aa2bcac2cf05aa46cabc8c2cf23b55e2616791d2af0b0b2407e52ed88aa029a7cfc09d25d90cee19d8f9eaee708d4003576faae6512a19dc1a506755d9ec398028ad4f06ccc39947103d207942ab808f03065a9a0f8c39903e15d860c68e9aaebf069494553b987ca3a72276c87512f621c447981090e9213b22c8c97310da1fb42c893b8997323bc4368cb8aeaf01940925733874e5e02afac25d0c2257d2b90d41b0b6909de3d7889f11c20da421f82770d815c5e3df838092a30d8c1b288e0919b1fb44064663881e1a5421188c7119a25443cf86630f2205a440f5687ad0e4a7ab89c7af2aed5c2ec548408ab9f1fd4ae755cbab9613a2b7ac1790ae95bc61f294c68347014c0d181ccadd708e499145778c3e15da09ac0d92c3e212409a404f831e013ab73c03b014e005c07c56e58832586ab6dc61f02f208028cfc6ef233d5b663d99370adaf08c4a8656cf8c420364c1555bfab7e05cc0e581cd0f9a5582b65c2352755591e0369316abef177ca31558d88aa106c28d91172cde47da062c509018951863da87b125b5026604c81e6828f06cc11393d3028e5182ac2d5810c8d556eb0f8862aaab1264b4d9304aa8306841d39786aa37501cc0b48f9afb223e290bc62d0e7657da8cfc5db09252f6e27a876286f3094c12783788cbb1a2c8cf40058d521c1400240b9a69222345ed865d017105c6a8d9217053605c2a8dc255054205c2979c1ef02124bca860d0c122e9498e3d3880ea18343042309172a1bf498c23090dea90b18a421384d2a8e3028c98a5421a3362c229f3d51b0c894f663158e9b26c65d343fe87ff031e1a7c26487f70872514c39e537d825e0732045c51501154dae8f687fd0f9a5962986c1ef30dd12ee25d876b08c90186030971ea5a706cc10e485590aa362c1ed8d8ca46b18ecb2350ff8f7e16d25eac6cb17a93a460da93e69cb73b8c6c783e71da12bbe2da931915dd194e72d8e91184a176432990318c4e193a329c653046e08ac11a85d9198e35c45b99235024e40c418594171caa03f487f52358a720c2a87fc0d921fd3a467488e5aa0c31b241d490609d23331c9868e5f0bae4df49b58e510ca648d41178d71261a397c2eb81ef071a0f849698e9110de3964a0393630c4615349fc8e5302e617245bf5235a61a397c2eb9235034a4df6a168e4ca46b4c3472f95a726d62dcc9868e5f0bae14049be8e530b9201f49ec85450a72395472b862101b24efc91a8e590832440a9ecd36b06154efe22086310b92157c0bc81cd10ae217448193290f465614a6d537d8ca6192ca29830aa6d707143298405047208c40018b731ae2331c9b181a126fa4c3472f93bf038a194c202800326c6140466382311ae207bc0d0823916e6175c2e4807d26d614b4a428e54a77f0714329840529ea000a9b5cb7300fa17240d08e572d6657ec92586c327b14c360e28653261a101411c823100062dcc6b88cc726c606849b5937d9ca614cc29f8e57040a39529b5c1c50ca64c34202800326c608c46b8936b1c9a5504b78536b8ca608e45b9807d198e08c46b881ef0b960e5497990310a7257c472e530d9ca254446634653a6fa30949b5942b0c4a394c2e495551cba3a9c329865516e6175c280852d00fa397c72b86c70882536c46a8bd711da4c346b8955b06154daea388e5526fa309472e93ab1cbe4dac5b985210c4e57f45258e591ca61b1c03e93bf27694df63139242a45b1ac46be84810876174437c51918dea1bcc3db937ca1cb174431596808823046c6e940d1840253640688410a1af06cc0f49759028a56320fdc1fb0439135e3d398652f510c86190908f09ad11e6008832c8643435c2d6840b06b20d540b9832123221e3472d82f105f237f4798922d08f2439479944799bfa1f141c983a90df23b6c62185dd2cfa11e483d836ca45b1f74bf98f32a323102c8f650e58d862a6454a87fd25b61cec3da86d91e2e4e4ca688f0b1e52310c0408d7aa1c71fccbf350dda3220d3491650d79d8e102c86b8ec721ba1ff417496caa1bb296c76350d796e20c84bef50a385625082190c32109af1e3472d432189ae3ccc339866b08160bc417c8dfd1e621bcc36491e707260e7c76d83211d8d1e3686b8eec89af1e4c33c86730cd61f7ca6885db1886135c76383211db63bb4851878d072237f41788e5b21af)))) (q (q (ReplayFast.packedGroup 6 0x5ba419081b3011a0fc41fa83d924964ef49f18cf119e627844f28b4319d6170c99f87ed0c2e1bac28985250a3e33a46728ce725fe02442ee9491023a079401e9414a7c70f649f182f9281b0f2c72f53e38c3644e477082ff1c060e4c8f653bd831a51aa89cc7ed2271492e17c924b198e4a561e38cdca4970f241e58e4a88a7114c6795139ab6a4f34b7d4f23986a3c8c62450d79dc238ac79d4a9fadd20fc41fa8321153e3b8479d8e2b18912a7e54f8c351e472f949ef8c469daf2e1c5a193df17312a7e17f8a9f23da0e541d48dee953f2a7c76f4e7187963962715c39523d92a3e1e48b84828f508c2099102811b02340a3822d07ea2a3c79a8ff32dae50fc79385d50b9a3ce47538f111e5e3c7482b8cf2951f051c11683f5151e3bb47f9943f1dd21d8c777874924252a3e0468147045a0fc41ec8a8f27563b6c45188f91d8d2a3e0a38321287e3fcc3f6808d045a0fc41fa83d90ec62e0cada8a8f12e64c44b6b85d50b9a3a9c7868f2b1e32492c6774b8387ea1d8c1f88edf1e4a38acb6b90b10b6e1754b0284411e1d2a3e1ec95b512ea25dc48288f31d6e3a9c5528a8f1daa609c7824aa59dae609c7834a8f8e9250347698395252902360a3808d045a0fd461b8c4918863fcc61f93ab2dae50fc3138c470baa31147538655187630f4280977c94a730dc1e48c32828f294c0468147186e30cc1e4808d17ca051e529814707ea2a3c66e83f5028e294c5478cf307ea051c5298a8f07b2228c6704a8f90be29cc48e9037280e5f3475e4a7388a63bca515ccf319de28ac6594a5385fa0c0c1f888f9028e02341fa83d914a6311c7788f3b206e33c2529c7ab14e6312479c8e0319e60e545294a7394e637c49ef8cb294e7170c1c98a8f14e605cc0d297b912ea2474a83885f19c12a7e6238e01152b0e448f64a8f8b860e4c539894519c233cc5158cee94e730dc6248c4514571fb473848f98ffa0bdc18196b10fba130c17e97370f3b533ca5b414787e2051c75d8ecf0792337a0a3c3f1028e3b7c53987fd06060bdc3ee96b109865cdcc154147811a0fc461a83f51dc23b3c3f683d92b6a25e49f9885f19bd02361f883f507b202343ce8f2311f228ac0a38ecf1dc23b7c53a87ed0f4e16f4a3185d92e723b6a0a3c8f91e4606cc1169467011a0fd41ec81470c2e16e45478a952e263bc494f891d120a537c17e8df0952b0f641fa81b3045a519c79188f9028e023430b85b9151e3cec94f891d120a537c17e8e02951f3c44b898ee4828f0c8451588f903660fc41fa863d0bb2600c0a34a2b91f23c8c0d9822d28ce02341f883f507b22a945398a79150e278454f87af0fda16ec30f95070dd625d454a89050bb2537cb278a2a91f33c8c0d9822d28ce02341f883f507b223e45528a7314f22a1c4f087af0fda16ec30f86eb036608b447c85df03d244e454a48f9845a06cc3ce8f2328ce02341f883f507b257dc53a8a7d154e2a244f287af0fda16ec30f86eb22762a623cec08d0ada06cc11693bd0f3a177c9f181e9012a435c01381988f3b02341f883f511f23b3c7798ef11d7a1e741c48ce102fe2e0c89d8eec91f302341f883f507b22a3c7708edf1d761fb466f88f929512a3e547945d9d960f246784a8fa77a2a3c538945d028e3b1aa2ec08d151e337430f83f5126e3b32547c3f5079233cc547808ca77b02341f883f5154a29cc53c8a6f277a2a7c547c5bd151d4ef60128013011a15b40d9822d03324f8a547d50728ba22d2229c3c91d990e1676283c919d50236046822d03664f4c1f883f507b23c8c22985c1070a3b647978eeb0f5e1fb4375861b19d50e16791822d03664f4c1f885d32c9e07940f4818d064a2a3c9848a7314f228ac537815f07092a3e53e89e5079229c2229d467150e2a249848f08811b08b404684532bfa3adc7844453811a08b40d994671e15023611681b327a6023454a8a9926123ca2046c4550c7a0fd41f8822d03661764c218ff303d202340a386770d022a3c2299325277a1f0ac21ca91277a600a0a3c22d036617640f481472f3548de79d93ab1e693c8e91b9843036608b4a3383031e463c1c2888f0c9e47148c2858f22b08714040d9822d07ea046c10e860f03f213e427d859f082a113cbac867d06061d7a91bc3210a0248dac16d82d1dd960ce1e48ec6b05b3b1c1e48cecb0571ff43ee96b127d560a66be87e0a5034a04948835f249d3e7e0d98f9eb0430e348f658178a221d24b4348a38f5e228ca835813843a183c9fe57818d8e38f2a55c4092956512abb7d51b03a50cee1ca81a50f560f8cbc0833b081157963a49294946728cc9075383888214343a495e52b89258603e86c70a4e50ec4af896126524e0cbb745778aee5bd44a6c695129960361d490e6b01705e4a134bdb97b6484a9f0c00f04e9228e45181a506224f82c03c18d0b014f0e9dc93c2a61b0e3c98657fd831a37aabfdc5152ff5445e0ff9116826b142409a57fb87ca082abc5c7492b8a13b6bb5978b12e5082e3a484ed0212082abf9c3e5283908160d08204a49705e438c45eda49623842f696b2afe31544ad3555b83de556ca6c57e98476101400154278b92509abe1c3f72f8557fe084850f08820684aff944aafcf1894b1055fb8b9201f4afd54b38c7e194a9a9c3a728394a0e9a994b29d670e34759490182f201f438c89012945) (q (ReplayFast.packedGroup 6 0x104c00a80270046007488187d897070fdca4b4b81878a2792552c4132e992a7e2e887b7170116062e88580953715140cd4a8f8ba615f2543d2f514571fccbd7498d8ba6601a456c675003a22b2159c2b31ec525de8ea91b291a70fd420648b581761032341c0270cfe0cb434187fd1a060ba4c1548ad85fa0a22451c22d29de23e244fc7b70c7a06fc5c0474b8c12180c2da470794820ea44eb46eb9492091a356c1091092529a331c6250c9d114e0d095fa88874c542ee953284ef186c7ce859712d507468d281ff228d02ee205807080df01bc331408d809209c2038c27703a20fc41fa80bb00e23cc476e8eef1e724f7c677407180e209dc05d862b03a202341f883f507b2110c0d9943d305a114c7678ef319c23af43d7861b07123e74aae8df128e23b92229c6ad151e186c2e185290c8624649e595b708a51ab62e18cf319be33743f683891c7a28ac363947119c9110e3e283d90dd6110c7918c3688871f141ec86ad0886435a356cb892596247476781a52be21ab477244438f8a56dc2218ed68dd73b6c7768f35172a310c3f681a52be256d478589750d5b173c94540bb80e202ec13b808d07e20fd43568ef11e662e6476f8f3b2a0e25e49f992cb188e50f4a2e46ad8c560fc4a6a910308261ffc5e687f5199643941268a5b06aa29ba05dc07103a23cdc8818a9d15362f34872407184ee074404683f107ea01c47988edd172e3bbc54d8a9d1e5602ec79b8cef0ffa1f743568f1928b605cc0bc909b18891ab639d87290612130c82540bb8c2e24dc79c407184ee02341f883f500e23b845cd8f351e5e14a42dc80bb1e764a7c48e890518ea380c1fa846d9de60bc473083cb19e502ee1fa82771e6a02345cd85290d5901c603880bb011a0fc4375846d1db21ab476f46eb8a0214a428e8523132226345cc8b8f171a1ff431685db26ba5a02236c46d2a0e3bac77886ada53e0c5448f446d92ee25e44a393f3253e58d479641af8796393205dc277064101c613b80bb00e20c8404683d9035e3bac5c995b708874f3496541af8f4e1f1404683f107b2185c0d787ed0dd614a476b41af87e23b3c0d2839510823382038c277017602341f883d900e22e247678eed1dd630dc30b852903664a7c48f9227128e37c4a388ee526d659fa0d4d789223102ee2e185bd1e5101c61ec95b712f24fcc13b808d00e23ca45788b9280e30f64adb8975120a1fb43d38277011a0fc40388b95170e2cdc30b881918ea06cc5c6947116d101c61ec95b712f24fcc4ba890504ee0fc405d929f00e2187c67640bb8a52149c76d8c431e1631d40d994711bf901c62af83d92b6e25e49f989752a3a24144b988ab12ee1fb43d3863304ee0fc43218edb152e2a4c62188b518ea06cc7638dfd28e233b478581f50d8e50ec47287cf0f361e64038889f0e0e02ec22188e108da06a40d7836300ee002cab6882d0e961ab2221c441088630b244fc1f5077e0c3c1e5835504c6194a038c9752a3a25cc9888719160e60f424e849b02ea05f4038988484ef09dc385c5d52a1909de1ec8a9f154a0fd47888b8303a23c34adb8975113e24141f88ed30f5e09dc89d96d70c4e30ec2db81a5072a228c63a83671d8237d418787fd0ffe0bc4456870b0e7909de5c18aa5153e07441f883f507b21894a158f0d1da63c445438a890f5e18ccadb8975120a227c89d96d7187616842db85cd0caa06941ca88a311a631d4784852d06ce3b043618df50abe1d8c18782770ffe22b4a904b83954a4eac78785d52dad2a9631f83f5154a48dc1fa8aa5011a2e6c7518a9f17063c7489d8c4927c633ca5c1c3f5154a18945c1962118912e0e1f883f5154a3b840e88f39011a57c45cd4aa59d462a7c0e8808d07e20f645c18edd170e149c2dd8455275644ec3138edf186a1954adb86c700fa25d4482951d160e536c76a852d15492e0e54f81d1011a541c4ba940717062e5c9d5913b1c563cda5c1ca9f2a0e25d448287af1e0e5a744b99311153e1fb475185bb03a24eac3138b830caa14b478d841b0c3a5bd46784f07953e541c4bb8947011a3c1c89d86c7166e1ff429396589e0f44ec9d58c469d4757f454f81d107e20fd47958ed91e5e3a8c89d8c409d471ebca838975120a5a749d58f2c9c573a8c6224bdd87923b2a54fc3f11d9e0744777808d171254342ec85d70baa30dc77895f11dc9074617f8599153e08c4752808d1be2074461b81b32c4217642ff81e92c4a07920e8c08d0b322e2454f82311d4a3b9403f95fd1dd6296477383f11d9e06941c88bdd0b76074438c4bdd82f23382484cce519ce106c6754599953e08c4752808d0b3206ccb1091230bb217fc0f4821d00be0bfcb8f4599953e08c4afe8a591d4a02341f883f527565b5c3138a610b6e195428089090b3231245f28c3b187a310461f86330fda07d430e80d90836157caaa459997ba33c46798cdf19ca339c675933f19d218cc0d2807d0836157c220859908cd2f765ee8ed91c563cb25eec1f517ba3c3c7698f111e0e3c14b0c86330fda1264414885897bb05e4c3b8ed51c563c6a484cb8717362d0c59b8b93171a2e3c5ee8b91034a1fb43d781f50abe187c48453e383ea172420d80d902f225729ded3bd182e01f46fa53bd80f601fc61d4a9f88162a7a925c3cb18492a7eb748a9f1de20fc476791ed05fe0e4c6f84a9f953e) (ReplayFast.packedGroup 6 0xa2e696950683d32bdc28983e720e9045610685df00de2e045468023003a04544ce8acb26f2227c50c81230482414a08ac20d0bbe01bc546867b0ace10540118675003a07a408a828b246a4de43db889f2cce048c3b385850ab61074523850b0a2614445e9458581461bbcb96441da152417cb9d972485170f645468015004e008c00e8ad3132a144c589411583d208340378a8d002a009c011801d27fe2b4c4ca85130516513c96b859915aa2b3450883eb02290a2e546806f041a07a49ff8ad3132a144c00a867b004e008c33a801d1dba10745089401045206cc56a875d28e21d242ad920283d308342ef81e90b3250b433a801d146a0a2c2c245998046007411481b3024a088a2c2c99500de2b4c5468015004e008c00e812314225d54084851322d245947d78297304507a654d820d00de2a3400a8027004600741ec93ff15a6265428981e90b6606cc9e78a11022a2b320f4c20d15364ffc4ca806f15a60f645468015004e008c00e919b15aa1fb40f480a900ea150456785850b3228422c2c6190932144c31881f7021232e40a9858511c907a628985df002a009c011801d03d208a45088115159a1ba4b964a9b841a177c0378a8d0ace105454d8b2d134a2b4c28a9235113e2c645978a2307b2082a54dc20d0bbe2a3400a80270046007454d8b191dba265428a841d1422500411481b32c7a088c56a806d02061d24a7b9822883b41d420e83eb0e7e2f3c56a4b198cf619fc33a866d036e1edcacb838095370f645468015004e008c00e8a9b1dba265428a8b13a0ea02ec5084a9b8cfe009c33a801d036e4de43db828906fe16b419545f5acae5a82106c5f5151a2e04037820d06062a7251fc4132206288247cc06f153123ce7ce89fb0c3e38aa2faca8d162624642fa851111f24a7c84d45f58bea01bc4798b2e91f32c4c48c8f45151917d6589891900de19ec33a8769151a2e0410688070e921d7447c8511253e426c288929f0c821da451f97450be928fe2099103161d23e64fd8a3f079223e455d4a3f8ed208cc2ef86750cda06dc9bc93fb28ce28fc37a8b110d9642b2479ca8d170201bc106876915365d144794b13951a2c4c9e585df2a0e3a8c1f58a75113e283a589cbd700de1da45468b81041a23ccba28a9b27fe2c543b4867f004e19d4336801d065a2b54b1b8a271f3e0a2c52086f50d964a0254dc6750cda4724ba344e58c6240f486184e521f523de0fb81f513b523ce3b48a8d170201bc10685f58cf619b417b873d0ff908362098af722062bcc30b820d15d25d14b9a8aeb15fe126468993011611083657b841322062bcc30b85f517ae4f2c479820d143123ce2ef889f03662b2ca8394208beb2bdc28592e315e50836b1b96c7159606dca10406f97022a3403788f3041a5b2c4ce420d841a286411593aa89df08acc2e420d8c6e4de456586310826080c0fb8109041a21d488186272b4e27bcbd78af30a021f9c3f9855f0c3e2c242fa84ef09322bfc7918aea91e744ec037caa515222a340378b8111e623dc54d8499096200545528027032618dc31880230abe18749d582310472276c07c898303ea05e428480d929b24424431864b116e1f9cbd74a9b8bae5b5c4d748f7951a2e0403788f3154a2c4c47b89cb153626ba589ca2116362a6e118974891ef2a340378b8111e62a9447b8015004e064c31b84170ace008c33a801d1536189479192f72646029c11881fd13b6260cbd78a25143605e43f9807d263a289c3a490c49537175cb6b8a1c91ef175c3188015004e008c00e82392dd6504475b85ff143a2c6458593dd25ea157c2df8441159e3b5c58f48f38bae28644e3889f154a27bc5658af311e62bac47b899d045e504247bc1a51e462bfc28a85d72b4e14fc9df8ae891e72a94579855f138e27bc0bc861f03ea175c44f80270cfe0cb400a81930c62008c258849910e2267407c80d929b244141dc886290e308bc9d5406f97022a34209806f2206189cad3850110e2271c57988f3133a59342a889ef15d2415c57f48f38826440c579861d034212640fb84a111ee1f9c3f6873f2ca22c22438d3ab0c4e104c88181f7040618dc11c97af0fce1fcc43888e1185a2e4c31084a091c312640fb86310c3a20a4250886d2c1226a2438c49903ee18c44e7897d13ae20a4436940a90df280c5958b3120ae2c52250c1a12c0101be10185d70c6e2e0454686310826440c9d586272b4e01bc250854725ee25f44cf8b9303421724220855f2f5e1fcc4d4960910de2384428c7a30fbd12865758239134101bead385010c4e104c88181f7040618dc3e28a8d0c6200540138023003a21c44e58b190342157c2df96b32f5e27cc436886f0fce187c42881792622501c1e488e52dea36140e684a1006201ba438c1f715364bdc86b81a12d6621bca03887116263d8ca13817913f921c6ad385010c4e18dc0fb81a12d6621bca03810904065ebc3f387f309de280c71e980b162913be43a897b10e223cc3a483eb231213ba86bd2f715360424ad385010c4e080c31b89d313921104bd787f313ae1d24b7c940a9f3f089c7cf509b8c3630b274fce9f253e2724280851100ea274a7cec61b0c2e30b27b1c41322062c9a589cf2325ee2c4a791c5d7282d3c1e2a780749daf0694b4a95069d471fb43a4880c9c7b104c8818b2a9c57104c8818b24985b))) (q (ReplayFast.packedGroup 6 0x12c42aa80a50a17005401184b101f22c944fb8b930a0a53fa052c083151a104c2e9862b0afa05cc18889830a120292188c2a700de18f40d9962b300606461f88598814b23dc4ed8a2301b222ba041c2a72276020a044d3dd0a15020e153808304725192041c083054e2a3431880a501120c444d689af139627244be81f50c424bd4118849913ae57f43f689cf0abe106c0c84311814a005400e80a70112008c07c8083054e0c4439a8231141d1cd600a801d014e104c01380232bfa064c39a89f10fb2260420d807d219d1cd639a8b93276e2c3a39ac41302f2461c880841b01b2267a188ca1d1616268411897ee851327cc36f8b1e81072a9415382ff0cea007414480150cda0be4138867b00460b0c39a8239040602944e6840b011203e431b8a8d13465fa42c2878b0c4e03ec81897af0b42168c3f3838111c22c2c04183108e6b07dc10182a7151a00540138a591d4a57f40c9830305fe268c4e681a1231a05e44f889f32f62260208ad637137610744ca40a58826005420a801d0baa04542a580a48ddb089c374c1b328cd1a0e07c94468b031d2495e44bb8a224a7c48e951d123623a430b85c10882126420d84bb27311516053807d21ed142e0d9980286232684aff8a1c854f2e0454241d98ace10542e99234814b029424641c3845e61b20c8d69b2d9d045620984150baa152c37640898826005420b80230c4a505c97b85450b9a597c269873501ed01be0ec87b30c76064408a806f17022a34a4b965307b21cfc0448af713a251bcb668ad31446070c0d281f70bb63a5c588408983b2594c39f87f30f66064408a8b81151a0a9c542946f2d9a5aec17f89b30c3200540138023003a022450896ad14090a9e54685132ca61fcc20991030c760a9c4e38aeb15e618b494f8af9123607b443289ef2db65aec06794ba854f5b3454581e98fe618ec31697ae83b32a340c885810a26045420981d922061ff4b7489cf0e3a1f744e986171d3e1b0cbae41d9951a06442c085130b8a0c7448f894703b21ff4b74871d0fba1b0c3bd89fc83b32a340378115032207a42c085130b8a0c7448c90af062207643748413002a009c1e587830c7a440cb748683032652841ac850b0fba1edc1f882a707011e0e50e8a0d041b1cec3fe41d98b0204545c089c70b8a0644546851300de07a4209910315e6185c94f81d9123228649e595071596227c2ed8ae9041a27ba374c581151a01bc08a819103d2186424c8d130a261fb431886e913a6554c48d8f63105207d44fe46e989622a340c885810a2601bc08a81e9025a005400e96610fba029437485550f0626c44e4807f21e91e0e3f685c50a2642ac87a935b00fa07d44f847678b72568a2c0ca8d00de04540c881e9025a1ff42c08b1d0a121d9cb748b2c8ecf2a3433d86750ed21d243ae8559256d1606546867b004619d439d8731058629943ae8b2d0a2a1d2495b9271099a0b3c8a9431180de16041888aba8b032a340378115032207a408a8581136a0f244d64581951a06440378b8111e6160455983c913dd1606289841322061604aa9891b10ca009c33f832b025a1d9c4f381f52db605e4a6c80cf1326485c55a47678a2617140ec8015004e008c00e83c9212e1f544ed8767033a069438f80bb2d691d9eaa9891d280e17142099215284e38bc4ee8e1b13e1160600a8027004600743ec83c9156d07a64eb8b2f0a2607a4501441d83ee5f1a0f4c5c5082607d4a78891b10ca1604a6c895b163e0f2c067921714d906460f4841d032226a450183cb05ee29b22c0c41302e605e42c08b2a8a17159c20a86750cda52848c887dc832310744c893950322042c18196ba832304540c88015004e064c53880270cfe0cb41ab4191822a10743b3819086230f244fd4191865e009c33f832b002a0644285946f1376273c4d6831102fe46723b3c41d065e009c08a80150322142ca3790970792009c33f832f06560054011801d0e3e0c448ce450b8f6618ec20985d10afa17f440b92d907e6070a20ec1e91702267458481151702271c0378af7151a27bc1068ae91e0e5aecb29420d8826142c881841c83d304540378b81151a104c3f681e915ee271c4ce85c5041a28643b38acb0f5e0fa44f788f32b162bfc5868f072206107457447678c7a2bdc0df889f153e176c574850b083a27ba271c9192f7d107657985c5082607d40bc895b2b22033c48b921718f5083608a8b8103d2271c037820d15ed07a627188f9083a07a4403811500de2a3400a867b004e19d43b3875d0f0626544c18981134e06fc44f863d0a221d2454f85db1726064c2ad8179234d1e0e5078a750c7a06fc6e98a9d153e040c28887492d0e2a423b3c3031321138e20e81e911f226444f2806f151a1fb42e287af07d223ccac58767034a18c40fa8b0d2aa6246448d93cb1022138c481855f147e08b405d90708ecf40dc4fe441d83d201bc54c820d87d607dc2e2952b17ae21d448c897b151a3a8c968831d161a3d8a0f4c9b3022b08340f481150176166208ac06f11e604541068a8d0ece1e0c08a8767083a01bc10688f3151a28d44d289812a0a26a251ad63710ea25eca838f8b165d1e0e5118983144e144c14543b7a3b60edc8f04767ae8e594c3c196ba8b0b5abc571441d87ce0fa451341e997022a340378115041a26740f48a190366508457b851311e6) (q (ReplayFast.packedGroup 6 0x172496348e186f24d12467c6331f4122be313981a913f16f458346658a2a199243ac5bd14d521be318980e908b171c7ba4841835a584240bc5c1313920462e294c48cb7024c32d47d98c4e3a622fac61b0be91f5628f95828eb706cc51e81128e4b00ecb414697919e24f439242458d2e1d6c122478387f602ec20144338c5210ca3b6d0e7052648ba3aec845107d1cd60df97f48e0f484c8af84e1240d167690992070eda48422ccc68d05960a8496293692445160630d90328adf08d4b5f417d8bbe08a4b1e40d58c3e03540be82008aab06dc2e9964e8a8b189c32a90310bb208ea285c3d1296513a62d094fc89cb24ac487413781ae04da271c07d217d136e4788975270512de1a88582894305e4a5e441d84723ada105c51504150ee60f78208862326cc54e973515110a260b9894484ef1704b3488ed09c507a630c849916425b2440489190b12190a0c8c41b1511048e2ed8490822b1d24ae54003800629f2052c4071081020e96e85111c6901be0bc8b7e800701bc0018aa080e308e4afe4027a7e65b52001c9e5151a0a9c03885c3002a009c30d80830a22190c48c891d17ae4f2ca038089000626cc1e483cb014a064c08a961902f2048ca378a7482472b14536835904c629043838276814b01c4153861b151a170c04185110c8624649e580890c5602945534115965658aca378a3082030ea413b4003951a01c40418511054e000c31f867b0cfe009c0118101022a51bc05282c7065a18b42ac89ea822b040454682a700e2020c30d85c30a22190c48c93cb01122474a8e89a9079629b408a8b15294a0bc45204115951a000c03880830c36170c288864312324f2c044810113520f2c5368925109e07d431f806f0cea19b408585590c5a1cec26d80cf115e05cc1e48ac514261bcc490972c82171774209841509161234051980482030a9c037810105fa5272080c101054e000c038863f0aa618b408580a58c760292085c071151a186c2e180830a22190c48c93cb01122a9a080c2a7151a01c404185110466481a044c7ed2bc5020e0018a9c80e32a64153913b0006020c4fe82a7002a009c4e98aa502462c9c0c98b3102f21b7c512823129de01c476e83e92345020e54682a70106000c89d80890cf619d4080875d154a2cac3d387492f26484c1188a208203048c1534089954a273a041c08900060a9c0378a8d020207d400a856d004e02240c98003054e01bc546867b0cea048c3ae80830216175497b96d713960a2450e410bb002042c0bc89d713aa1602085d1ab235e1b1c3a48b148107048c00a856d004e064c08584990a0e020c08a886f13ad048e3138637150d045631386370baa5d2cb6b97af02461f9c3f988e113ad040600a856d004e064c0858637135a189c08a89f302021754ba596d7130223dc4ed97af0fce1282080c413300227c408094dc822b26b400a801d25ee60044f881010a1a4ac42a385451301042e209861d0c3e27cc97b9801020246ac2b792ac811344ec15340838c621fb4bc5400381062a6415383031322279430d85c301120a9c54685130c8624645eb8003021606444eb962b28de04544d741918c36170c2898643123a501c48c8bd7079610740c88015004e008c00e962b28de2884b0c8a108217186c2e185130c8624645eb810b0796107431580b10b3a048cb1581919d5e29b2091ca2b144d042e4eb863b0c560296b158a2a800702244d989e50c362a3428987a70b86190c48c93cb0fda202439f83cb01060224b6393df124a213c0fa82a7014a042c2028eaf000635c4a778a4e8217173c05840a5802a007405380a4816318ac20993f4814b029403e8a88814b2a3487a84e50aaa040ca3994ba8113022418182a68113020c54c8089054e2a3405280b113ca048c1ec80fb0c36042ca5d82f92db9048e28985c30246186c321891919fa28740f49743144d048e47b85c32266276a085cb1f12aa2872058c0b1054e08a403840b18b320a9a052c2a7011226840528983045202c44d489810c3624dc0c889948163008c00e8810814b260430d820312aa07a44d4408981062a3408585dd011207dc05285c30c3225540a997bf13522464b3587d4814b07dc24c89fb134a036428481090162607a044c10b0bba022418889828113042c2ee808301120c4451140898246042c2ee8015004612c407c8a8d09320a9c03786310cfe159c0138415003a170c30c97bf1232246c1dc89db0c7a12dc04481ed105202943ec408981120fd455644b78fda58ac50143b983ea03648219041077222dc88783b5065a0db48894123854e08a44ed83cb05f22832085c4b101060a9c5468023003a1554285822911ee048c08589db1306286c51180d916460294510410b802a008c25880f90932104c0858509021202c487e9173123212dc06c89f1125a27ea085c499130226944cf861b0b862554bdf89a912322f5c476963709d2265439f810a8a1712c40418555151a104c011801d0a161cd410181230f0626944cf850528491cd6285856d0962020c2aa8a8d0e6a205c4ed8a1b01b2563240bc2a7004600740d9812500e2088a408c3f5024a5f0239ac413134a267c28297a28a1712c40418555151a142c39a8a8d0046007410181230f0626044d2861b0b8614144aa8643135224640ec87d597ae58dc4ca47838a12457239aca8d0106) (ReplayFast.packedGroup 6 0x35e24f3c3cf1d79227ec48889e91ef501c47b8173039d2756941837e8d2f1a4434b89d493cb32d41d28d1493bb274c60c83a3071631824edd04b0fb9275eba694411d35275634880350845274e4e98c1d1832308a4e9c9d31c260e5471b49d3871a306470c49cf8d1a0a8496040b58cce5c9a053c0b505260b3405349cd8b6a052483d49cb8e76264226cc62d09b127260a095948877174421d49c78d3a0ac437a46f38d3a0ac437949bb93763c642918f049377145c28f8b8c936b18b426a49b38a42481a242cc8f090a16e42df8c9293634a246198ded07223aea4d7c3112fbe296a4bac9750df126b617886f493530034af749a785020e020ddc00f03752696ad7953a934748b437a49a18d364fd2375c6eb13410e1e11983869343186c49649958a5a1294aeb953e93270d0419f894093230104494497b88aa02b24bac69b091924ae149825e91e711844ca48ad8e121d82382c04b032513ce33386690ebd008e29285292009007600e80230241050e10c840b0286086420583f90432102c0a4823b24661c1412085d909e651a40db874b09c5220e2dd945e901b177405193ba8eff1dfc290851d17a11dfe5e5852920051c1610c81490816151412046838bf613da33dc60709ed160694783412571159e204939b1019138e1fc96ed07fd13463af938b11050c4686e833f067a0d048c942a7805e096443f808683371aa4268419188aa5aa20a1d2ef07f1029e38280a681f31edc3d98400814f5c449a1824880eb05bc0c94015833604dc00180750a7a26442978a8b002a105c20a802313ca03e406c80a7154e1d5cab784ff0432447a053c07502862a640c88aa1014e2a14280953114f9029e09b800300ea14f44c8819b0a5e2a2c29a8a89002a008c00e89e501f2036488f82291366029c271419b83222a840a18a99000604dc03a852f1516186429e8417082a008c00e8a0f024213fc3ab85808323000c09b80750a7a105c20a8023003a064409084ff0efe1ff20c8c143153201d4280841322062a4409b80030a6a2a242978a8b08360644542959102e64ea43414191800604dca718aa700ea14d4544852f1516104c8818a91083614f44c88143153218e400a801d1f2647f448c93cb0322283c0cd8a7526f226cc053807d21e1066e0018413082e10543d783e32536203c10c8eb08323000c20b84150046007410193b902423ac203ac143153204dc0c8867b154201d454485170acd064609b890f154e050c54c82a7150a066c545861903222a842e1864312324f2cbb18a7c832304dc0cd8a8b0826440c03a8a9103224aaa153c311054e050c54c81370826066c545867b1542440c03a8a911512106c8fb959104661a0e4d9817913c919ee0a18a99026e066c54586190006105c20a84f9054e046c507890f0b032a9c4aa8a7c8623000c20b841509f20a9c08d8a0f026e040c0a18a990ed2066c545851715120c4403a81a1154256f44f2456791f22a2a153c9e502862a644c88137002a008c0cd8a8b01f253aa0a1c143000604dc20b84150a7213e431f8413033660e4a898a8b15222a2420d92ab0a362644757813f0ca6279406f91468287000c4ba8137800604dc1538a8b0a5a189432a8003026e0a9c545852d0826105c31284d5082a4c840a186390ace007409f8aa90fe6184a153c143026e067c09b8a9d0cea19b45508581152219ec81885d5054d19ee5508581152204dc54e80030cea19b429982a795121bc4363841b054d16065528136854f104c95642478d8e43420a1c003026e105420b867b0cea1d7c27b8533151224ac4c8801d002a050c4d980a700fa000c2968a8b1322005401189e501f254220a1c1371256000c20a84170cf619d43af84f70a5a2a2c4c8801d004624f4090801504561a0c4f24137854e04dc54c8003082e050c50782470a6e5db4ac38103136617140d095a113c9091e0a18a0f026e19d433d8a990006105c20a82470ebe2a9c27b853115161864b638a7c848f2a645448a9d0a46050c50781370006105c20a82470a6213e44f28103132616040d081ad07b226cc53a88ad12f5091e5448a9d15322a2c4d29778828704dc001811b134104de15388f30cea19b454e8a991322050c5448817124a213c48e9407120a14a44d0810313ca04dc522824715421bc436389a30452483a4d1ca891366545c1788a2e848f2a644c88a89102e249442785290272091c036817d13652686b15893c91e72a7454c82a702862a2440b891917ae008c00e8121134224f20a1ca9913222a742948003082610544d18aa10bb6269c08189e511e6050cac2892501b2213c54581390a563a824d3ca9913220a9c001893d25fe2a2ca3a89a592322f5c4d049a3854e2a6454e89910a52540c48c892517ae213c4f289a1000619ec33a875f127a09e408192df15152686b15946f14fa283cb1b8a74854f0a9c53e41438c8e2a6205ec0bd028613d4bab442587ca360201bc0370849267e42a8e5a932b00c4abd49938c36567a44fc519113d26061ee93ac92fb170c720424580720912250c5b90941073e2e581ce92f706dcb8b47678b7e5bd23a8c6190ecd12ae255875092eb189c530465b8382196a49ed73f000524aeba08002922f0b9c9c346fd85da1bf2314c62926f5243ea09800291f32c5c00147d38c5a1f4a275c5c709d523de0d297b891e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b64b68eea95fb54bc26d496d99d608344b683cb29652be66cb81a12ab23cb24b6c4b112da3ca24fbc2391d4d25c6be98d9692db001467545eb8b8617aa469d0af12322bc42c58589290d231631e93b326f257da156c5df0fc2079c156838084bb097430893888e97186c4c240059dd62c3c57e80050e9608a4469474b9dd62bf4002946f26023cb4493891917ae2c3476c403b85f239c2002cf151dd62bf401d8b21163a06cc11488c5172609a48158b2b165240b429483cb124e3ab4492884f000a0fc49ee896d29ce088c80881031d2616841e483811ed6019457c96e31c910016816902b0c363e6c913800484d31d2c79683cb1e561fb449389192796578c1f88379036608a411180151cb23c7c08f897107923b140c4826906b11d2e30d874b126e3b623a5cf990e9640a2462c2290366186c58f89f720563e6c81685c3118a190c48e890518ea0bf472448c5a056140428888c5203d2c7e58f814d1ba527de11481b30c361ba42e18b2312f24fcc3218501118a1bb480348c5a7a6129408d9183127a087427c88c503f227dc35c875f0cfa00a2591d5071db11ba63f682290c363e6481483e90f5e2064374900e96433c547758afd00762c745918b21164b08a4a774b2387960be47564b2196420be41e58e789643186c49b82f907963aaa58fc23307e24f7452793db0c1e02540789630963b2c6c6cb474b8a520a2a01dd6730c362c745c9874b036608a4a77817d041a00ec88f80d71d523ab4294828b1cf11d2e58d862d0bbe186c6ee8de1143e288429483cb051635fc6d9873b036e553c3db88010e9651543599520963b0bdc0cc8b1d079635fa58ed50507963ab20ccc2331146066258dd5051e5d2c6604f9750962f3e64b1b8dde96273b74b1b8ddc96171e9c2b04b07960e36cca828f9a95fb3bac5878b1316163baca37861b1e2a31047958f2f0b8a0f2442f87ed2a0a3b1448c891d1b2e4f2ca8e9407162a3cb43d395c52bc6158439f8f1f1bf6104413c8b9315fa3c241e586c72aba01f4ab08e592fc6073258ac0bb11a12c4eb398f1496173bac78a8ed924ee2c2a588c62d0e765eda587c3c51df52c36b1b8d969617310481b8f2e960f186c322891917ae4f2cb1b956295f306cc9c8976695ef0f3c6d3480da03a1bbc4064ae3acea230256ac69d0fc12b4e1e78f68959f02b48734acd879e3b12562d4bf0b2e158255dc51129ed2346a5088d0956f03aca764aad87c60e342e28aac956b3f1c1818fa691a31edca1696e90ffa1f741c085db2d622342559c925109e27ca556caa90812179472145eba8ae2bc22f4c5eb0bd12aa69e2838d2a4d2a9e31386548bd317a4b014aa187d63a8a276c089093213b254ed05509964d8a54dc5171c1503fe8c184a501fd28de2e293e6925f0f1451b44f1823614f427d892f0c1e13c254cc2332ca92a46198833f23392a36bde87fc81ff003400b80fe9517167c2d086c094b3105c52c4a89882a105c27b800294c7298c13848838c3a220a543c9230e2e2002542c62b2865296620a8a59000529f60dd801f001e18acaed85830b9e5aa253ad1391b3929c60098025032623aa536c1ef03424fb4b6d4a6baf7636623ddc63121191e5e30687552a410c8e34087bb00520c8c3cb43838ce61f041c14a659c9e392c1e48cc694c339a47378cc91cca54146b94a598a7a13e2527c3790822000c0894a478ba62902392d4050fbd120ec288ec4807700ec3929662833302ec9d4817d007a06cca7382230332017c0a291030fba0ad4241971e8193032410e4a458b86190a520d55f1f99160e315858294770b0415f866927c11df6384877d26ed28d675e83e91d7503de00f801101ed28ae9ff89fc943b48248fd845d240112be0dd816d095d281635a971d145522364468fe1238d223644691e7052246f2446c295053246da274c4e92a190fce03694a2876f1b2ca794247876e0bc417c82f7048e02e21dbca1d000a0be4178840d07e60fd41ec83b70a52223464a861b0c8e247c4a396351ada438cc29488d911a32dc65a81f70fe64db4502488d8c36191c48c8df12da637ba1dbcedd1ad633040f791b50fe64db47234339834217142fa40b985e237f2002c2f11be228741788a41146a00142948dfc800b0ce42068a3b065e0be490387fd05920ba417582e1238a447c8ed83b7006609641b5887723964d2444680b9000a2f6c8af4a4185f228fe1788dfe947b01f46b24a3b881a0f6417b82f905e22da46ff8e03017637bc6ae95c7123228d46fe8529102e51d483a92071bea37dc2958df8946b0bc417b82f9048f2da489d93ab048e3802518c5292dc24b2a517c5292b024b2a515c1b72a9a4c5437c4a25abea494c1114a238a521dea385c18d03c1091e6ff870b015a1be46fa93bd048d287617b82f116d1283e1748d0286730bc46f68273941e09cc19c83310682477a19cd1dd067247aa50dc6110bfe51da50cc11d26050ace15987dc942319cc9ac4a0f941e0d2c1a091b6941f47ac19e91c284e72dc402497df0cd609ca39ad4e7037e088c39a97d926950256119809503c1238e0da88e2941b1cec3168a3a940b46d465e4a03a92e3b824fec3270f2653424fdc179290652524fbc60f0bfe03c4298811b09aa01040b149f381ae53924f8c927123e251c30d83a5309e158c69e948e93df463c0f049eb87c6) (ReplayFast.packedGroup 6 0x56444c4840f15ae253245fc3e306b642042ef861f078a2b7456f8b2f29023ee406c852111b6388ca6988b9117622fc9e58865109a4f14a5185f300da288410048db95be2b7459794811f72098c5098d0302e615a43d885b526e21f8421f8fb30d86236a597c6090fee1fd4681826b15935484a0298289387189c2eb8ac9078a142c3fe89bf13862b9e39c9680959321a4ad385010c4e175c1e2850b0ffe1ff43fb87f50e761ce45728a2515922b1c7bc92db280a24043ed86d91eed2b9639c873b2b4e14042eb8ae715ca3efc96d940512021f6c36c8fb6965b0f1463949c1879e315a4dec41b03a126561e78f52901f4b4449288c312324f2c62689c1137a1ebc1f193c529a6203c3f587e918361d145098173129922760df821e9097106c94d47918c4a2652355c5210b7601fc365841b2946212c23745778a5a55fa1b4c5b50d7a5a221b3c6330abe06942df87af00de215c48183e3071a22741b486ab1d660d9c3c8885926224f2c30f83cf0aee4f1258dd4050fc128961f1806f071a546a4a6d2d112364c442dc8941129a15d24eac1b30bbe1edc46293d52d461bb42b5816f13a901be2df806e8aef1fac2bb43f7836e1efcba983f71636089c1118a250236000c4284b2b8d9611ba594c5bb30ed2c9e06792169647110428188da8133062404c425d84ba2c62486c747121a20da590c52d2a7d2c7e30f9495275e1d9a58ec2ab16371efc1fb909296330f147784b17a9fa1caca2c476587a25452064c765261e0322589c3d11d5e52ca587c3c507a23abc6144af9878a0f3c6d14ac19582317a12ed6f304b92b061c58c20956b189cbdb46798ce619e2490c17303fe2484b224a2182e6591250fc3cf1e9d27461e289e6925f089c7cf85df28c658f43378677049e093458c888d125d25b6305821c91df17fc10e425da602507c12e48dfa6e60c32467c3c51d9d120e1e28c6e84bb23fc241825d315e05e420282430ada46340528ac1299a0f142ed8b5f2b865fbc6dc4761a84e149cab0425d880a090c12e88ce8907120c43888de8cf319e43b048df890623fc5c188cf8b7e05e4c57885f123a501c1e28b7f1d9d120e47784830bae25b4a4b83d91b26233c61e44838906525c20283f88907120c6008405047e1fcc3d9856d02f246340ca95cf29421f74ba993a7078a36ec50a8a1e8907525c202823f07b2233c24183c518e1120e2b688df032a120c8c648dfaca61cfc3f987b3285a573ca5087dd0b6e5d4c36193a713a24f0448f894711be1ff24e8c9d11912287e972948c890705fc241496d8a8e198a052c1a1014a531a477c8ff292e0f6446788ef2b4e153429d8d9b1b2a415c6c848ef82f2525c25884050ada08fc8c683f9285a176cbe891fd08360f146dc48cfa83a531c1e283d10746067c74482f31c4521861e28d8c823f5a9408f802890a3089cbb8859f2caa02740db93d330e6060c08997ad00520dac08bc11700d51d6600a87591e3d1ba61e28fc48cc317d413444ed8fda18cc27645f5878a3baa134c0271df507a643088dc804f009c67541c78a3a145c80641999632060201dd21105d6447a013c02706062e4c01d819912da3c5406c822906062c3a04ac18901290666775802703320f2c17c8d7e833300ec0cc913b16363ca20ccc02706062e4c4b68f150c4251bc0cc851f0c8e24645eb96371db10666467803a804f3cac775803b0bea25b478a8027172644ec29081f5045206640e394ef275205cc0f4874b260e53620f4c6611f2d071e0cc913b04d23ca20ccd62b2276148406c81f50452409c3a5891b124a219442794d902e624840f04027807621442fa896d1e2a233c28e8199038e2c8c37489790b86009a0e3c7ed100e3c5420881c703d23c7a467d13b1e5121462fa962b1e5d17d67758d97007644ec2fa95051e5117d6795803b1dd621445c9896d1e2a365c290913b1e523cbca3780fb1db20f640d685f50b864c04796485187960bdc72c45058a0a141c811403b807633aa235c5330cad071e7978a1f1e3d00ee01d862712da3c54202885125ea08c4b6b93ab154e292c2db850111de31b47e58fc91f621e9c2358ff3156a3f0436384db119e2414a8e9573038e50ea477c96d1e2a00ec477943f172603641188b0e91df07d401d86270462292c4b68f150c4223bc5c980d9223e03f4b7390d505e22cea477c23125ea3fcc3b18f1f154e140431884991e5e1fb450f90b111ca23bc4b996b8943f1d2479548519dd6310401d8af90bae067c5898851143e2884b4c485190a25e4a589c03b16562ca4b4c4af995f23cbca0f803a8cfb19dc33e876088d73c545c980d900fa447cb7390d4873b0e742354b0781b21f524b8d79d0ab11e5e0b08155229900ee6758eeb18823ca401d896d1e2a0f244b88ec52c560f2c2e281f50ffa228c5c9898902e60d6458a82e90f2d25c64b68f1510be247c4a3891917ae17143fe87dd0e3a1b0c4b88b072ca61cfca618b130a3a1dca4b8d46f12e112162fd83858c1a1ffa01dceeb070a33ac01d8484961f447c586c2f901f912166758c41090a3ca23cbce79206e3ab2242c7971e5a25b478a83cb090a396417b8b931e5607d44c481730c323cbc3d38561142637ea4b8c971298e365a3cbc85f123a24645eb946f2c5603ec58b83d9298e23dc6d9452f8c5a1ff439b9680801314bc0048bcd0f2d)) (q (ReplayFast.packedGroup 6 0x2bc7e545b7878a36fa282c3df1b7d09deae784052ca61fcc98094cd0e7e45fc3ee85db14e24e9c1e882770a0a19b4413951484ef09dc0024505aca6137c3ac4483861e120c2db850491434b6ca02920c912f0e8ca44480d90be0e8ca2b45b7a87a16dc40694c7165a225c4f58edc912f186cb6394c7287a3164a1e861b2b8e24643ad480d87b20f841f28a028b6f0f146d794d502e650f45728c008a0b120c187861b000a14142db88971e5516de6d98ddd1bc235a428e83e315c6534a282c30f0906001430d8d9720ee531c2db88971dba40ac71f85010a0a20340e348978c360014314c51d0c8e24645eb92dd1db116de6488c8d18ba147471f44838fe64db42029301047e525c1ec830f0c36001424185b703de186ca63896718ba534c60f45b79b6637746b48c0f0a3a534c9e8955289070014a4b83d92602186cb6c94cd038e16dc321891917ae120c6d99821181d120e19c92dd18b91006843948104a65482187c98d15823ca46cc889703de50f418788a108022284c378c5e880307bc0d0939c861f3cd46cc83d1078a50f42008483061e22ec7be430f97522df41c6830f210d10066cc83d1287a310c44b8405287a08fc20091e305e618a2560c7f326da3ca2554c3d9070126368bf8f2890e3177c0c697fd131a0784b368870953f000c31c8a9e91432cec56047fb94de3b0c75d8d1f25ba60947604433831610ca041c61b18a6020c625475b8c8e205c28e88a118cd18a61c68e7a83e306840f845f5826e17d43ad94d52206012c44c8aa52b4e189c2eb863d0ff615ec31495690fb61ed43d88aa88ff72a943fd4aa9904e142a314c62915911fee31395a70ff6261612994ce91e313243fe47fba9aa440c02587fb2ad21f723fdd1030c5213243fd92fd27251d6e4348899033e2f6c31383c50ffe31b47bd87e707c62aa2374c44f264117d63ad8137165e1ba447885f5078a2e248818419082615940d985df0c7a2b1c3db93b30b6a1f84a11843f0d86120477783c50c3614a44c2891d1dca54742e08464958f50f44678aaba9aa05cc1e291030832186c1e78aab07a2051c7328f4f0a52261448c891b2796586c9e28c191e9123c63748bd129aa05cc1e29103083245fc59c8b0f18b22b1c42f891b123a5474a0381471dba14a4b0d8f7927ee3ddcbd588f0961f0f1430d8ae507a22c3c6148c710a52261448c891b2796586c9e28c6918331f9ca404b39974a2b9459c4bd18dd22e4c0029475078a31b4492884f0a3e2ab476c94a300f601f471093731f611ba6c4d86e91e5245fc1e28f7c8dd3306437483c511772f440d2838d29aa05cc1f194ab155210247d985f311764fdc43294d91f7130661e28bb483a701ec1d181d2965f04dc2fa96ef165e50f49744b2f983245fcb7794d502e62cba60cd6ef1e692b26564935e97b70f147e54bcf878a2e22438c3450fc11d6e438875a96ff51144d0950095870f8c561475b96fe18f409b85f5179e2f6c3ad83c511fe06cc11393d3170215b23adcbdb2206104c403840506b60f141e78c4d1556089c1fd875a97b70f14a1e8c3697a350f42414bcf826e2dfc2fa83c5315e2ab48bf8ece97970f7c7754b7f96fe3e425c0d3b326f24c22597cb2f16592dfe09b8b7e84ef3c7c13b8f0896ff5bbc2fa4b7189f2000a59dc38d0746385a564c7f729aa17442b295db0af605ac5644b319f020f247a14b2f95ca0f147c04ae5871a5122480c5a3043923be4778650826f04dc58c48418a362402187c30f10812b7e04e963c95bb14b4aec4a0b8bfe503a4eac71d2a3d270e0f781f51b85263e2ee8a0a931749d447d494d879e36a2497c5172995248604e88fa917f037c5c743f38a3e0fca3f5c015005115b61e78f3c826f097409b444587a230a212ec4051c7504de09b825d13a224849d595a7080a0d9e0b0823a84bb04dc43488711132097422289c3166e2e1c4c5898f06cd11164388899129a2e6a09bc445026e2742156c1b30c7a177c113975913aa07e461341378ada0974c578137080a0ffc968891b2622219448c8bd70b72187c7c888bf0f6e06dc15683c502e6363453b8a7b128215d497581ef07ca4f5c9e18fab2d421a5401a80b30fd61fa43a281ab034e55b245fc3c51b1a203eb3b8ece826f15b40d998af25a2247c4a38925109e177c12e8405026e24bc7c888c3078a29e45c48529117e3b3c3db95cf0fc21b0c40787790ef63b9c39f87490e3a4b8477481032f3a2b5e2fd961491870f44a88480fa9021fdc825830c8adb23fc2b698af014a21822b6c9d111fe2b5c40798af0c3e4b4448d93110ece10641e28925118616fc0bc856d171214a41e88e4f15ba10241d18df126e6284c8438ee500ea599402192171dcd2b760df87b7080a090c1ec840729ce0e049f3918523ca621c7f7806d242e4652407c80f119d2b5e40798af078a3b3c30f92d112364c443b38419078a05e41e88e4f141e3b9cb328ee50bb650b2510c62d2cf1283e0799216901f0cbc12e8a0f0c3e28841e283d118de203c6144a2182f20e340d2896b152e2a4c1b34a0f989205e41c681a512d63cd24f5cc712afa30424a6c627078a142c3ff87fd0fea1cac5728c72924321a4a6887b10a16283c3fe48db87a23a3a45fc32f0c3e1ebc1f188bf0b724b4429489eb0516322c49285f30fce1fac3f48745109e520449085b90c3e) (q (ReplayFast.packedGroup 6 0xf442f985ef0fce37c4727943d1dd60bd477794810a523b9c06c92cd131213042b8876b0f9d0aee31480830c3657240d982bb0a820f641f18015171229e4767822727a60c7cb1642bb8106130c48e89050b865b0c31481b30a8250f45e587990106186cae484c312324f2c2e187a7123a24143eb8a7b14ee0f64b61868907a2393c505822502062c1c773873b29021f9c3fb8809018e1a94402925926660aea314c0830c3657244f3450b8006046c52c893c863f060c18f949e89cf044c77644b58d9a404a1fbc3d108ee3e4447f83c5096a139c5c483f713cd139e25a808317123b3c1c79492896b0f14a9b8e4f1d9e1fcc04185c313a2520477380d90a3e0e3c53c80150c3606cc2a0958507b2040c50382251dde07b49138767131111de08998ae879f1f3492b43b98e922aea1bec38f0bd5072e23b86f08227020c08981cb0c6a07bc1be86610abe16f430f866d07720e9c0d083c50c520f3c53697f3163e215c42e87990a1610645eb8947283e283cad28f1d097212cc25a88b70eee1dec38187f10d8a1f1c49f890309ce1d321dcc3c5010610140e5837d2ee630da1becbcf03961d3c1f28083100e07bc089840507725fecb4586610cde0f1428589d106fa1f4477487d903de080c1ff8c371dce17640db80d90a4202645ec81030eb23b9421b884a8fb3072c1dc874f01065a2ca8747d18b7a189c39d8ee90a5a129459084d3019e10644ae876782e61d6e5098df086fb072c1e2837d1d9d1d6605192f887730f14777850b078a072c3a783e50106080c20285450fb21f9cada897910e661641dc45458a7215120e5c74f039621823a9c72b25b65b04afc41cb9132072c31383c50ea656e477247538226198404188ff0cda0f141d381cb162616f43d388070c4e18dc7728b890baa289476781bf0a161d6429987531006520438e8ee7115e148436194d68eb3201c77487632bc91d5e286825c8397072c7f980830226198447f83a7078a19b4363956509b63ba20e5cb130226198404187a70c4e23fc0bc83a7078a072c5db86c707a250ec43a9565296625645d884db26221ceca408bb309d6183456e41cb8226198404188ff078a0e9c0bc8b130f4e258403e81cb2ba2216442e8835262221344b1850b09d65dfc20c845d1f76552490b425d8d8e09723a9c6090c1a1fdcc26875f2cf50f3e30f83cf010519be9a980828c53020c2de817930b50f3e0bc83a72762165cb064113878a0f3c089943d1d790ceea1e8d8884bb1d243bc894311da4f2c9c141c3ac264152089c08311fe0e9c3a783c504ba363404185cd13a223fc3a7833b078a2a942b286370226526476781bf309a142cae78a79015f5484057411391fe1d3c1e280830cda172c1d389d11d36063c5898aa50386275c3378629045e044c1ec850b1ba20bcc3638e1c8c53020c47f866d0e9e0f143d383a70c51070e04188ff0cda1d3c1e287a7074e070c314474fa83e3e42336c3c516263bba314cb8912c23b922fac5092ab517c6544959c8b6f10144ee4591827e5a0a2b6c5092c3d1506a4780828a0b00bc4e744eb8c3e1d9a219c5d3086512ae29a84aa8987249c04144af8ea61d3c3ab80030d09120e56f96a6864f5cdc19344818b8e56fa068c5f101a1114e22a9632888b149c275440189861ff21bed30d010505c6036817086cf0fac2c843478a1e114a187c38f2d25097604185cb03de0f94a7a8e7683e3557cba641eb83d62a820b6c7310a8205b4a4241c78c721f048cc416d89524e3c2138541030a58ea09bd68d0f16243a058cbdd1de102be96d947881072c6404180af0162569ca6a91030fba062c4789568816302bc04185f5080a57f41b39362815f020c09b86270bae0f142858ad915b62b9c3fe408384ba17d409b80af010605b40e380b103e22be41e28a1f079e53541e281ef0ba21edc3f081b70c36440c025862b0aca10147a983e527ae0f443f38a61100652047a496a92ad2147424083ff214109de24089a283e32be41e787b729aa18ac2e895df0af6440c209804b03764cb40f883c5189907c6a6383d906f9071ea6a81c727fe15ea0e3d4d52206012c209862b0ba2159431d96530fe64dd493b812927fe588c39596a914fa6064257416d815e2b32041c5f5026e02bc0e382772dde5354881804b01062be41e2856d2dde0f144ca861b079e38fc5558f4f173e14743fd40838c3605cc315856502da0c3c0f783c503e20f94b7893d718aa1f9c62c96f10c360f3c71f80830a3a1f4462841f1938207c45728f42861f0c3c1e78da0861f0f3c5728c0284ef5bbc4a698a51db60f3cabe8f4c838f02bc0588af7000a186c3148ad28163629c057c40521020c3c30d84830f6e09dc05785650ba2535488183472a0202c40b9818f030e071c20081ef078a11141f296f127ae31c44df87e70eb60f4448c95151f564ee484c948102061cfc63595692b39111663988971c51100630d83c51ac2301c1d185c527ce25ac040819d090236e20e3d4d5031e1744a80862b13420d1c05891030c3657cc36d8401038e1414b6396f1088914161e288da838f17440588401078a0f446bb40af89064ffc057830f090609dc0e385052de23102282cc91298e0f747e541c784ee37846b48c0f0a0a2032057c30f09064ffc13b861b000a4dcc0e3864712322f5c2db80af2d8e5bc463640af9922) (ReplayFast.packedGroup 6 0x148c5c78b9104f22e32544d40d1de1104630d82fd08222a247708f3b244e380a544c61b14da40dc77892271be1104617e822d10be246430d8dd30822040c5448f3b2f92380a544c3b91e4a2c2c6fc41398e96247c4a38925109e14a460b81390d92040c3bd89d5044929f61e58c3694db3b7c5858dee94c7395c13c8e5294b32e245208b8682732c1c09c8c3d04f24ef204dc5dd0135119636385b90c365a84704859708ca15c49cf49038abe05e4275890308b207322c9c7ed0b25293e57f8afb2bed164e2918641103224743d185932a3a579a271c7f309c510961f284249483566ca834a3d9f1201bc6884a39996201bc6e74a2b99b230bc81b8e7e8bcb144c7ef40658006049403285e48bcf37340378caa8bcb0de4b478380884b22e42128bd72796179c2f2970c944b0fc404a8a4e943f0ea4a4d49e58b723f623e5c5d12a0118769fb8bee89030e4c94844458a4e01f4482951d280e120422244e389c655ba233c41b0c3a1f2a1c5c9e507160e3c661409b836e062404d81e683d30e8c04085c903d2119a3e5c441263518c60ed93f88bdb01bc5c543478882143c31885cb03420424aff83472b821f2c2f64a0f80fa149c87a4a079fd23f9cadb8fa280c7018c9904a039fd2541c7c149f18d8e143457e49eb8b7e05e40e649e780de33824eec06f19b9275e5d38c7516d927466e5806f1951273e5de806f169127062e3947a937f1764b3e4915838a24541c88f8c934f1764b1e49a39ab634941f58cae8987130c78148318a4e1b1c03e8831287526862e3978083d707acb0449958e922fca4c6c1bf2ea6047c10e476780de1d9a4c5c06f19cd25f60378c9892d701bc6794967922a274a4b1c06f19e125861f28c9892bb01bc65949598a3a2efa4a6c1a10b8a568249fc2e906112136266884c92731bd4392c5db0e49243e38782e30d42298a0c3c18726ad23fe284851f1fd9236e46d89f891e34064809901b0a0640820fec0f703f91d76800875c91b701bc57a44178372589a20ac415082e2dc2467c62d070b0e144da48c394724b9407e47278e4e53f245dc739162d22be00691be902b0b24161471b902a1c6ca2c489f88aa157244bcb8b10ff01bc5a143d187a233ba43dcb5100de2f1243ac057010921ce2fe89388eff3bf40378cec8e271abc3b1875f09e61c4cad893508eb3117c3bf47118a4e1dfa143d3bd0eb22cda142c287050a199c006827081571fd4a2a8710802f005c00780aa90c30b24160485d8c7a5c8239ec73d1931016e059805a90af15dc2cf8f4a810b00b404248259fca3fd47ed96651ff1048628f8f3081cf115421c40e3825a048202dc02d025e016a019c03310f646a2019c03301cd016e02d882501c521469b69642909b056417580fc8047147c011484b8d420ba4b9e482782c20c22406c69f2c0d20165a4841b17251fee5a08be100fa32ea070c0b3025e03823f8c3612aad1fa627a931e8fb3339c674850319c91f466718ce107b6337a3e3cce30ecf33841ef8cf288d717542354765aaf233ca3aed1272012146480b410f8eba043a2f7c5ef1e691d3e3a78c0b00fe2ff23accb8d01022da23a7c07b14791d366a58d410a06354a39ecb430e33042467446c5995a32bc3638ca28d4b352c20d8d408d13376c6f0841b1ba919be88091150ae24472336cfad000e36da314c5d9036654b22f9c2c9061517be3a48f208bd34d1c39e45e18bbe29045158a5a8a8360bc7934505913e1c62276cc5b1f1a5dcc5d344e78c42141c27644c39dfe1d2477c44af894a521223bc06f1dc50976293825c87c71e9c3a483e3088217a21f1c7a70c661b1c26d844126250f460378efe878b033cad942bb80de3afa089cc3900df0f4403740a58f82269a037c06f2a21020ea4c85cf309a02ba037c11309862474a03808305760e9c03783c5014a204433081730c564d5c7578eef0bc23b92037c06f10c1044e1f1811330120f8c04182bb034207bc1d3939c87c70f8c037c083022601bc23b8405141606fc15d83a7038a15041ec821f044a0524121406f878a279c25784e71d9e130c48e94070fe60aec572806f02e61984a40841e895f139c76782bb155a3bca203c7ab071e1f5a15dc8c3080e0bcc46182bb0226101412088ff080e141423b84c3123e251c04185ef095e0f6442a83e507ba1b947728ef31dde1fcca94873f1ff512be04184770b86274447f8407098650f415d8113080a09042f7866112322f5c28281ef123a547410384af033a16543f99471078a3b9477786c7306a17ca2f7c2f5080f10143b285ef080e11dc1e287f3010637c477789f10a3a17cea408ee68bdf14140418477057610141ff85ef074a37c4a828e028bdf0f14c0a9288880f10143b285f313a2573c47f81b705921ccc2f787bf0fe65d4c20388148bdf141423b861b0576020c20283ff0bde0e9470195c91be117be0f784c31232020c1e28a7714f617bc77945f388ee130c48c8bd70a0a4b7446745ef87ca3ed49dc897d0fd2201494342bda9920af2282c3c505763632260c5d3131651b2257c40530d5101e95384ae87ef027cc4043e382263662043c02f010e21fc28242bb91fe0fdc23b80830c36572431482bb074a0e3c1f18015171229e46f888511d9d0f8e15d840701060aec1d2862909862474482891b11d224649e5861b2b92170c3d392632b6a)))) (q (q (ReplayFast.packedGroup 6 0x20c3ae86db0cc23abc3f994811dba0bcc3ba828982e6107a13bc0c70fe61d74041818f0176013c13b948105e601bc7c68e370512107a13bc06f1f1a19840bc894505e638da110d4d91405031e041818f0176013c31f83fb04ee11dc399850b048610e4a73866128f2282c3fa87f704420cb406383bc8a1702ec027818f010609dc17d847790be2474a03890500de1a6c7fe8f8f1ffe609cb0c81cf1fba21ac3304277831e013c041861b00de320462d89371905020e027808308ed087e0378aeb29b22672041d537017606fc0c7804f0c7a18fc037875d04ee090c21c86611416087c10e83d90206142c5828b091792020c3758fdc8a17186c03787ca8873217c48d931110ca24640fa861b0c5e01bc2af81792db613ac0678419242e142c21c8f1c84ef09dc17d80ba8f9744e4780450b8fda22dc2598ef684ef063c027863f03ea06fc05d806f0226217c48c891b14161ff49e588650e7609dc121821f07b2281c285841f02e653645c5450b90be246c43281f500de19844578179087353645e4427780de013c05d8113150209dc315850b0ffa1cec39c871d10be247c4a384852b9e06fc31e806f25b65f7404194450b3e10e47fe8fff1fba26e4576873f2e9e07f221cc61b00de3c0442d913905022aa213bc06f0cc222bc0bc8ffd1ffe04041798e38831f02ec02782770eba063c23b432384c6421c681879326e1063e037832329aa440c2e896ef02e6063c209869b160a3e3c4a28e3904c6421c4068d030f265204335937108711a6e03790371da10c8e757806f115e0c8c3f994810ffa1c748f4885f123e251c03796530e7e18fca6687dd0bb61b0c41289b90ee50c8e0fa885f123a501c48d931110ca24649e585c500de228c7c781792db613ac0d28945039a033c20c8e3900da485ca708a032cca3f7213bc0bb1d5e013c31e806f037e09dc4588ee284ef1edc2b294d522061f2c191818f0d3609da458c0bb17061d74027806f1e0622be0378efb0fda217c48d931110ca07d430d862f00de157cb6d84eb11ca033c20c84b3242e3bda451c06f1f0e40dc7fb485b9be63bd442d8f00901b1fd43fb8d032096099c58d47d380de3e0cb0c8fe68db7217c48e940700de3b44b0c8f0088631fccb2987ff27e21f72191d3730f6e5d4c3159103153e1f2c19184310db654843e9477580de384c0808f8c8ebb013c08940bb809e01bc72883cb08ed013e02782ff01760be402740bb809e02ec03785bb0eba4d041d487fd23da248c205925b14aa4a223aec3030ffa1cc43c480fd079629343a2d14f227a1f348aa40bb8176013c3a2875d01f65ba475c475dadd203ec1e58fd48e8b013c3a2875d2dd228ac746475dadd20f2c7784745809e1d143ae8775162a397a404d2c9149218c23bac85f124a213c1e596e91c4e01ec3fe86310e623ef23aec3032dd22e623a2c04f2dd2311a25bd337096d0f1698888652db60f1427546318a3e528a2ddd24b186d013eb15804e8987174c31841fd8ed2130a05fc0bf03f910562dd983482db23e40b6400980124f1a0dec41503791c461168a2488cf140c23346d38746245234bc75d11e109fe096871081c300b407041c1838209fa1fbc5dd07ed03fe07f88ae8cb708ac4d3446d804e2742229d43d148d10ce267880c82db10cc0b64445836e2e02156d3b30559002647c800888232814b6f438b838a114a191c5d116fd0a4e33f832284e712e434b41ed865e09ca0cdc293033504e6037838a815f217c48e94072a3a241448d93111232171431785230d8e50ecab08902809f013c05781ed082218f458a83f1037e04e40684411845a53bc0f6cedd1e7240dc777413986f23cdc5cb8a3f002a217c48e94070c36216c3698f0d02f2020c01340d19cba0f2c77740af988a013e09c841110be2474a03861b088a013c5cd8ac508da380a027c7c5009e034417881ed0cb5013e3e280af009d111642f891f128e111479d8b9b2e061f72222c85f123e251c22288090fba1ff4361877d0e3a1dd43bd87491541111622281ed14f23bc43ee840128aa17fe19393ea888b2c544048a88882304e44518410827311142ff861b18922cdc09c8c35126e30da09cc74b12324f2c05d81bf186e1fb41e580892b8a309461f873f05e204e22ffc445188e2cdc3ee87fd0a521d2c361871d2eb9111653e82f71849020e2b295cf0105034630d87a70ac2217c48e9407120a29b4c1381cf2c3217fc6fa40af8c361e9c2b080bb037e02bc1788df0815f0de430d87a70ac2217c48c93cb03ea1fb404495c50e821d1417895cf002a217c48e8b69145228b46fc80d1004e18ac2228df52f6652643e080ae81a3217c48d88650c3618bc2af817909421e6c3cc88e501a2242a404cb9910123b7c81b8ef0901306fc40482f11c01202629480bb10be2494427807b1462528c0818f1b1436089232dc85f123a501c2e2861b14b23b3caf881cf2c323b942ffc17326ae009a0f6d037035d013e00a80bb10be2494427891b10ca186c0df837915121e9c2b088091c9e2e246f880d70a5228bc09d810300fa089477285ff03da196cb6d8965009e009a404c61b0f4e217c48d886512324f2c48e85c503ea1fb404488090e7e2a8455283cb1162395406c89892db605cc20f80269163501ca8e862d14c65adc363807d088a22c40134aa587962dca550c51d0a52) (ReplayFast.packedGroup 6 0xa602781b3011e60fc00c811300de00a404dc6c91be500a6037804f022600643e2808f01520c7c04d88e311d6042c2ee8927123e251c492884f11f601b420f82ad07963944106842f00520d643fe82e305da1c7425681fd0ee510be037863115d50ab608985ec82171404294851101da042c5e08029023a4bfa0b3c2ad0ac503b629489588153013c376808f8032170c0fa8113009e186c03780ed02e60634330842f136e190c48d8865262215d420c81672cca023c7f283cb04022c9c728408f8032013c076818d0cc205cc089842f00de26dc30d85c30c86246c43293110aea10640b396650d8e023c05487f30866520477b40a98032186c2e1806f022626dc321891b2622219448c93cb000a02a20b3c1f50c3601bc5de83cb29b208047288b271fad023e076817300321f14027818d0cc2186c2e1806f022610bc4db864312364c440b389850aea106443281f50c7e2e2c21c83cb29b26004a2a8e51011e3bda0b3c0190f8a01bc089842f136e18fc37c816708731ff49588c7b0e761572219c11318f510be217811305e631ea217c04f00de044c00c87c502ce089ca58441fb1565f0a1d0c60f09f503b631f81130032013c1d0806f136e107c1e58a131ca1023e18f81b329021cec50d862d141a1834a9084d301da03d43e08281014a156c014898d0432113c047806a883f1f1403786f902ce46ac95881ff0aba453c26687fc87431f1403782272caa1be4907816782ce61e47ed4019822601bc78083a100310c8e03f9690855b1dec37f8272803300640378113073900661568018844307d403782210151006620f8019022631ec191830c883f006408988de8033013c08981b30c7a186c03789b70c8e246448d93cb10ca4c4420f943d13ca02a400283cb02e639441ac8263003100160fa861b00de080463d80cf29b2280c0029629242d02a65e49507174d00662ef964506b20d5c01f80a900320cb42b487b11d21107e9ff804e855b044c03782ad1e010fbe0149361022d0ab615683a1a602013a1cec3c91d7d0d7e32085230d96625a156c113009e01bc156824d0d022c049d983c91a062aba156c11300de3c0402781b3044e044c30d806f06be0ab41e48f3f1ebe3d84a8387af07d21fb44bc881927e63d541ce8f590236604a1cecd130a22126494f8f5727ee3d6a156c1b3044e4f4c31e844526f20ab21afc5df044e21c44628a4f2bee2bcc376963d15962c2457485b900da0fa42c942b38c361494559892c84ef47b48f0835f2395079618491ed23960acc8e28291048d05de5b78bd480cf18f4833896d00cd044e02782291169031e85f913d0546453a05dc7df0ffa1ec44258d0281071ed4aa34065845206cc1f8939104464f740c4860f03ca59b40f0859f0bba0e04bd0805f2e1e0aa403280a9061244340208a0c80bb08a41f887110105013e027805d00de0fba02ec433009f58ac13b80bb0b8a044c027861b10be246c48e9407018e05dc1e4805d1f022e941ce8f7f210a0e840138a372f564fdc2e78f791f9a106428f961a873b5e6401381950527264c8d040c78176217c48e940704ee1714089804f0c36142c063841f073a10e42b0861b07960be4149441facc2217c48e94070b8a186c20f83cb1d5e0a4a20fce051a323cf21cec85f123a501c7b98b312b5a586420f8f66818f186c02780bb0b8a09dc089842f05260bc430d85c50a16217c48e9407073a17a40638f428bd317145208d191c1d158679e95ad2c323d1c20fc0270b9e107a285cba3173a29045cf442f8796031c7a9439d973e3d3c7028e071e790a4e7318e65148239ba13bc29304ee02ec089885f07922474a0382ff1d5e05dc21783d3073a37a2217c3d316f10a4e08980bb04ee2c5430d804f02ee0f2442f891d0526142c178842e8a17217c48e940702ee0e7448d83c90c3618fc7148e251c4e14a484283a10f4e299c4188027146e1b0c70e806d27ee173cb1796e51c3d10be42f891b02ee0f4c48e83c90c3618fc7468e8b1d1e42141d087a714ce20c42948027146e1b0c741806d27ee173cb1796e51d090a4e48281bf07e218f431f8999132e2ee45dd8bb7210a0e843d38a670ac2009ca1d8a370d862dac2b2862b175e01b405293f70b9e5264b1795212bb610bc4018019003e07e414992db0bd111de973832a84ef013c13b82f908b70d045324277809e09dc1a082f114c90d061e58ebc84ef0d0405d8b15009e186c42f891d280e09dc7658ac51bd90f161e2802688733d445208f4087f701ec51843418226013c5c2418f8f4e5adc1a09438822710e422d818f00de044c2e283fb10bd044e0c7811288b7013c15d818fac56063a21cd537031d0fee48e940707f510ce02782ba883f18acbaf43fb80ba3b420c7c04f031e0a26037845a831f02ec027818f14e6217c48e94070b8a031c1e4805d1d9d09de77783c91d91063e11694ee818f3aec81b8ebc8177013c529408385fa1cd2027c04f00de3b8c041818f0176013c31f81f5018e1d7442f891d280e1fcc13b824307f60a240e7961902e619849ab858328f2520475789bb0aba10cc88b42898fe601bc1448bc687f71fcc0378ba705130a24b7786608513217c48e9407123621940bc94d929021f4a13bc0c70fe61d7442f891d280e020c0c780bb009e09dc36d866129020fec14481ce87f702ec063818f009e)) (q (ReplayFast.packedGroup 6 0xd64158893e805700d40158003025a000430d8403004e16e431f864512324f2cb4f81c529a207343d881cb19961f744c28d0328aa074684793ea839b191448c93cb1802068c0e5cda31b5a541c6d041a38bbe1f743fe87df06b20d5ca2a87b105d20c9a015c003025a009c000861b034607140bc863f047a51bc01385b90c8a25048c6804f123634d403a87dd0ffa2344988836b06a200acbc7803d0efa15d48e591c522be628c909869504bd068e9ff8c00833301fc89a4169a36a3b3a08ac80f1de504066249505186d039648e94071236219448c8bd703de05e40d095a526fa5b6a057c0010c7e013a042cecd2b263aea027c195047a4632001c003009e0c0c5c4404f8006009c027808501f60f64a37830303ea46d45c340858006013c18181ca809f000c000830316b5000e0428003004e186c05780b703de4b4448c8bd7260251bc07d83d9236a5a847bf8ba51dba06741199467009e3dda057c0850006009c05781ef28de03ec1ec94c7236a3162057c027010a0004968891d280e000c6038179006a370c0e7946f1b5d02a60008d88810b000c013808501524b4448c8bd72c6e51bc76e40a980022d8c17b83cb1b0502160018027010a02a405792d112322f5cb1b946f01f60f64b50819d170e08cc17b946705fa0f2c8718a32815f0214001800116b651bc00082f705fa438c6ce83cb1aea37a43648480815302a401392d112322f5cb1b800301f60f64a638548815302140018027000202bc5b28b3502f2040405440afa8de009c00080af02f2217c48e940701ca25140e782fd1ad903960138179000236d408082fd1abd02bea3780010c36304c60283cb17fe489c1788bfc810b000c01ac7b32ca61f743ef86af28aa10c42ed89ac8007009c00180e5006a3bc41898ebc806b039477980e51dde000c07281991de200d404280270b72564c5c483871d9d021601392d112322474a8e891b26222e243d393cb11da08cc77286c70a4604542828985012a08cc00a8ee91dce18b429884a5230647fcb2f86f9156e060c54c4035804e000c07281991de20cbc057845525a224642dc9593123a501c48d931110ca2f5c0f7861b186e29dc53d817909420684ad28b0b2db613ac3cc81cd034602cc0428035106e225440f831902d102be01380e500063bc43d38c37015e3b920ccc0b701cb03940cc81cbaa0a2e6a0ccc2f72a0a059e1e58e60821700046cf40e581ca00045ad40ed80023672072c2f700020f2c6b840a987962d5c1788b588007009c00180a901ca03b40858bbb1ea608cc4c991ec8217009c2dc9593021608cc9ff8ba482174ffc8f689931e7903b607280a90006009c0008da316be05fc11993ff13fa25048f6833323c103960548003004e065407292d1123a501c61b81791022264c75e40e58002301c6d18179052502a600180a92a0a29ca054c00107923622001c00301522e243ee94d105ee4ffca2a89850f6217fa05bc0011b1902a600185df004e16e400081f50fba53449ff94550f461ed405480b716ce2eb42fb91b4816f2614000861b2a0a260c5ae8b630a5e0fa45b0851d2aed02a611981988007000453887dd28aa000c0548dc518e62eeca6383d911a20bdc9f580ab88020c9a054c02700024b4448f8947090a1ff438e87dd0d8629c461b80b71b822d7c50a80a901ca14bc31685310b3e1ffc05584f681cb36ec28e9634816f0004a6383d911a23a02054cdc11b7a1444a21400394e2009c00081f50006137c05b92d11232246c5eb931101ca0f2c27580ed144e02a2072c4850ffa1f7460a963718c62344a1683d90b3e1df4bd38208816f07d419787c50abe186c31787ed0216128442f891912360f2c45b886526225b6c2758035016e12cc34a80e5108620fc4a784a30cbe1e7a085d50501370004600400394e2009c000800301364b4448c891b17ae4c4462483cb09d602a4076d4c72c6e0f64468840d15c22eb2054c7dd28aa1ff46c3820d0e561c94344409b83ea1ff438e87dd0d860cbc3e2855f0002186c31795050fda026c250885f206e246448d83cb11da4f2c45b886526225b6c2758035016e12cc34a80e5108620fc465894f08461e7c32f87ad0946202c08a83d911a23b7204dcc0d182214443a4929f14861dca047c5292b09013eab881e2805305fcb32401980fe2caa002c1b3044e2692000c06f02263b8c08980011d5e31ea000c06f02260e74089806f1dfe02a4027808f0bba115400c85c30f8a07d408981b3038a18f430d863f00de50f4330800502e600a414780a3124e250448c891b123e0f2c63d87990f3623b49e588652622251c1319087130a08042ba80cf081e106490b80ed043e58bc36186e70dba026c681885304421ee4a9a81cb0b6a43d421f800113123f7c3bd87790e8609ca000c99b177e2f0400096390e86243204dd5cf0ea61ff2014c04f000a05cc00c943d0cc2023c22a81130052170c0fa806f07961d2c294898912b65644728891f019e10644a392171c5a1b240b3402981520ab2002c04f0366023cc1f8019022601bc04d806f022600642e180a9009e06cc047983f0052249c48e890513ae0f2c728931700da50f400287f3290237cc4938925109e247448285c300de31d43188f82800b249c48e890512364c444328919279619842e1806f2ef61f3c1ac80050ffa0bb42b889cb03a1) (q (ReplayFast.packedGroup 6 0x140408586150e760242223d0af17110246048953e888b0684a5f82468863297c79c42e38046080c201840c84ff2e1c5ca8b9914be2e6a011d46f048e0bc482c80230c4e09fa011c2f1048e2c4417c802284ff5edc17482e2804751bc2228431299a176caf69207004609fa218d46f088a53342ed85df088e2f4c59e84311db9111e2e885db0bbe57b4bf580ad240e47f43ac90d4888b4164871920f23da0a648e5427f84fe404c28d901a88731b24a584433b0625992218c28f07220204567442fa48e436c14e9218864b296c192831088472a44beb91a0883f5f2c5ad440f86b205bc1aa43f391a633821f4c1991ddd0eee9c987dd0f6a46c2148c291052e0a7492786f324310a4686d90f705221bcc86c439d87520e445d543578452310a19ccb47039b2d540e68b5286670a4486c432787d63382191d23b25220a7487b431988ae33a2189c7f92fd9045603d83a921964484bfb9159062604548f34313815a41b4244848728064794a9c813122210bb652f8cf285c7472c8e2829123d9024604897e125fd0ace634960b18d50ab630495210d722172149c72b114109ae3a790f684bf0684a5f92f1040d05ae5f097b51929020e0138c2d0aca1744315910329aa2a143ff87fd2bb615ec02592db0c061cecb54816b010508866908b471a462fac68385c51a325024578421f94a249f2104cfd51efe3f4c5dc8fcf0a52000430d8e3f1b85078e1e48ba083a3170c364950b15e1073659997b5167d06be7408ef283470fac1f48c9c833b34945f58b471a4e348c64f81998f4e41820a9c15319bd05a696594091589059e67a8be71a0a1714520415399c20fa4679413ba49a0a6c95841158d9233ba085c5110a522d32076c58101d9007600e893c81db4ac4072cabf1c1a3dc43658f64816f17140d0953d2b1d02c603587ea815317140d08e312b1d026e26982c509a9023ea828ef0810b42bc75e4003810a000c047801905f207bc01385b90c36191448c8bd701360394b1b81ae8137186c0b38114811f000ca378ef30032000ca3783cb05f23982001c61b004e16e4001864500322464096808503de42bcb398ee70a3e03640a9945b1dd205cc5868ee7229a14d4bf589bd1dc902160008d8d003200041e582f91ae100ae8578ef08033006401385b90c36191448d9311013651bc07d83d9005652a404280270b72186c322891b262202a4015c0fb07b251bc013802b0002023c4e180e5236a0f247a040a9a95202a204dc027005600642dc861b0c8a246c9888001016252a40f18d88811f00049e48daa8033000c01385b90c36191448d9311016e07bc00c812b0aea262406780d70832023c0678ee7242e393a047c61b004e16e4322891917ae5414b1b808f1daa03b45888ee0811f51bc78e92171cc1006600c8eef004e000c05b81ef0032039404d802b011e3bca072d46f01f60f640b4408f82ea05cc2dc861b0c8a246c43281ef01aa2494427891d120a24644768bd7065e201c33295c7022a3bc477481b70f4e023c727875b0a5205cc2dc861b0c8a247c4a38925109e2474a8e89050ac6039439f8ee504f24c5c1f98ee6811f29dc53d8529038a186c03780d7011e04ec083810500da208498b88a71dca0acc1d59438803302dc30d80270b72191448c8bd72a0a58dc00c8edd28de3ce2072c5b90a4a49fc3668322803302dc04d80030a52009c2dc861b0c8a24645eb9637123621941e5950502e607bc06a8925109e2474a8e802b01da0064a3780fb16223b7c1ec8ed52d4211940ce8ed307e64c5a00cc0ed02e6009c2dc861b0006191448f8947124a213c48e951d120a246c988802b1dc206dc00c8f1d01ca284c70140ed9cc251bc72640e58d5618c4b238f108033398479d898500320bc4701401989622a8c29485b90ac61b2451186ff003215cc93f87cf0d221ea43d2918a803306dc1dd801502e615c41ac9481003209ac30495212ce23c4205bc027000600040d180b728b61ff439d8d92816f02dc0008d9b034603940b9861b000203b40cc810b28de362c91382f11ab903b60fa81a30006009c2dc855f0002186c58880ec8333000c0fa80270b72186c3228919279604b42af80010c7e18bc3f680891b2622dcae28d9501b2125c39f979d02061f52076cd9f0a521914492884f123a547448c93cb0c5e1fb404488b72b8a365424b873f04f236440cc8a131ab9039601580ec8137000c01385b90c36191404d81ef01ca0404a3780fb07b246d461a409b80060744178802b004e026c2dc861b0c8a2474a03800102f2516c3fe873b039a37620e8c0270b72186c0018645034603942dd41cd9bae2b146b341cba272361a0d1c0011ae20f2c6c640af985e111c618408583de46d475d40759b4636845208dac80575ba4015404fa9a251843fe4035a9a21f74a2a94048057009c015832f006a4ffc4fe817f1282264c93c4035804e000c015817f065e04b4057402b806a00ac013804f00ea16e49ff808480eb1f749ff898529a2068ca2a87b119960744681404f804e16e401581ef000607344c4812d000218fc027863f0002000c096823d004e1f743fe81cb081a12143be83d9080641e4a168d350b3e176c0b78075310e5e3c02584ff2016156c19c89b5190d07360158173039a068c0f1cebd2a0a3b320d1d3ff034507360138179020200aa0e5c7dd0ffa) (ReplayFast.packedGroup 6 0x42bc4a18c4502ce30ea05cd2f7305e60ec49882b318e1023e03d980c8057380cbda8df08017002c0cc802b05f23cc4178808f00ca002c0158b9505f206fc01182290c7a5f1484e8dfd00f61b248739291015a3db4244984c811f002c0158357004500ae032800b004608a4015817d02260be467781132596247448280850f4e02440e84085822601d2041c8872869002e05c800b1e660194a378f3b011e3672005c0b9004608f4032808501760be45ca946f14d6008c11e82c91b321e9c31981c506b610140f78a9715263bb479890af2f5255643f689312c1e255c431894312e625e42c5858f034e06ac08181051e4222acc19832f287a009c30f80d5120e002c41088231056125c45388911136020c78b979d0a42126c39f82490ac60efc1d5827b2d85020e79084b125fe20b40418f0a81770194a378023047a02e479a808580ca0be4001943d28de007408f81e3010a36241e48d8c810b1e9c493891d120a24644768bd7287a170c0db81ef2a0a021453c8eef017619946f88ee9031e3b9405197b3262e5f740b9817713123b9a0c7c61b031d078e4938919088e2d6a08fc003287a29ca05cc06528de02e2004cd510012352205ccced05f233cc5a18c9907e633ba03ad46f19e5019608f80b900ca008c1188d8a80cb02e40328edb0226337a032c06500e906bea198d028173045408f8065004602e41188d9d004608c431382f9035e2d6c6cd82311b3e0e54af88d91305e1d8caf28d94835f008c1188c0081730194011823d01720666799811319e102e60cc81af03c60be479893850171078e17c81990046019411e8113035e33bc089938503a30bc465941af8046019411e802b172906660118065047a310c0bec11317c905a603e85272945059e29386c72cb21ff208fc11f00ca045417c8edd05e230d45c38edf1dc25ed40cc8e10823f080c0328167023e100c73e928905e2311c1c88e00823f507c08f41678406019408a840302ce0e5494483e7035d059e624957d186d047e1018075847a008a032c06500ea008c114811e81071c043a0852715d901d6032913b1db60454032913b1e6a55f47764065804608a489d8065022a020c00182f900ea362a041c02300ca08a464c4065a276045417c827f0106019208ac023081603ea03ac0751bc604546f240758c36059c29480751bce0a2c10440758e96246c294943d0c56186c2e187ab00ea0e24aae857f286a05cc20c83c92c3636e49fb8dba82cf2d945ae8b67126e2d7a05dc39f03a1020e041861b0e9624645eb80bb1dbe3b844aa8ece81774b3cb1b8ef28107337c1768cf080cb3cdc2188edc804701949d5840d00460c82033cb4f03c62ed2011c0650046019ca7782f105f201de3fe87dd130a423c39c872b1a0619cc33f893880cf019403380232c5653bc08982f9048e4eac11080770106185c0b3407785e207b2011c065004601dc8bf816880ef019c0328247004610348f680770722300203bcc9d00065bbc03b406780ca10349d5832100ca4ffc2ef82f105f2088c0d9817d00ce02ec0f2422380ca1034011930100ee05a60018c988123172c50f4065916a024401182f902d201943138a4b05e202b437c86fb04d5019603280231b3105a60328023023f44ec6cc4115a7be3702032c2f9022a044c6778115022633c40488169022a044c08f83f1037e091c11182f102061cd41fd8065004e50f45f2406587e2091c0df822302060fec178873529ce0de4089863f05f2605c00a8be500ca33a208fc1690122045408f824682ef14ac257411f8f4e044c66f839303a10196032811e82d30454089962b19e5045601182f91b36045404880231b3a008c3d38c990006186c12385292a062474a038ac503a230041cf833a822b008c17c8d9b0046367401182f91b3e091c17886c921c6483a048c02305f22d6c048913b0c4e292c123840d05e21be459b83f1152a0e7476e8177252102465ca802316b600ae0898b428047024410180230056103403b93ab022a0c8401380030c2e420a08ac203081a01dc9d582f90642009c00192d11ab2247c2948314812300ac20693ab0642008c0158203081a01dc0018b4280ef45fc201402b80ee00ac0488f332276189c5258c4705e20e2c787402b80ee008c17c809102163cec015950512321d2c7e9410b9a4a355c4698d5a81232e6403bc02305f2024403b810b1e623bbc89d97b51889042e17c8f3880ef042c04882e306b6008c202811502d25eec79a8eed152e2a4c3d397b5215e55644988c4312ae23542c581a70356041418d8dfd0dca3c2c29386c7287655ccc1b83ab00ee229218dceed2f5225cc45587a712620414aac81ab034e163c2c590af10c65ed462187ed15262a5c0f7835b0c6a0b2414786c903da135c763943d004e187c06a879911ca20ac449889b06365c020b4c2f90c4e292c12382f108710456085809105c6080c17c8ced0c6e543489d85a117ca091c178811482170244011810197362e545c4913b2f6a2cda048c2f900460b8c048810b020233bca828eee8203170c4698af1123a2414a038ce1088a000c30d8101287a174c75e967d03da028c0c78ee48217008c17c8f39004633cc001861b0046091c178816903da3124a1e8ecc8123008c17c8b9b01222d44a828bb68123170c101844712324f04b6a88172a065bec19c8b4b1692))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec3e093250d7218dc6be828106fe029433b86750ce619c4a1e862b056e0354bef832b0c52007c1ff82c70fe61c6a06ac55709864cba05dc5d30e76155c81840b98f8206dc140837f000a174c2b281c70ce650f405c95eb065502e62e9862b27f20014185828108a61b5c15b87c1036e0dfca1e9551051e076c8f691c52396476c8af833d0cb100163e08673036e174ca1e8005050202ec4904005836e174c2b281c70f8219cca1e862b01060014005946f227608cc00483032cfa51b40a880b901775f7c1bf40b98ec61af4822904d0bde3cc2002c5d3283250f431581b70cee19d404285d30aca061405d80b9000902ee3e092350d7253f205cc0b901761cec18340bb81724ffc315963f0df2174c2b281b7038e50f42a9869701d902e60c280b90c560214b429434817319d433b96ef010a06dc2e9943d0c561594002c8012a3e180c00286bd07fe0e0a057c0eb09521362048c95d1be50226000877e810b06dc31580ba80ef05c487a4075a17e44a4150914e809f180ca3c402ba39a46040e490c88013002417e802b000645fc027807700ea02141ec861b0112541453a4089986e531c6c640858c7e013cb4f80758056000ca1e807507a60d0203bd46f005601d41e58ef2805751bc6798ce100ee013c64c8cf100565b1a03bc7ed009e00243d38085060601dc0278199193101de2aa8387004e185c03b8cef10323392042c0851686013c0448919215e3262044c5c315e233ba042c7a7009e002464c8b43215e24c40cc89190e323e4c4c78ce4805745fc0154075809e002ca378cc71ae250dc730404f8016044c663800905fe044c6778b1529de08a4116808500120fc417f81bf022618fc02782250c1e33845f28cf116861fb42e292cb0a52246448e93cb2a3a0224ae28ce90e7e44bcbce827928fa3392027d4ef045a044c5a1810329de08a404281132b5614a45f28ce7259628c4517862d1232247c03e83b9128e033c18c8ce4801351bc0278009022633ca027c0090016013ca77822d0611013e027800902265ba4678404f8012044c005804f06062c94663811317ca32cc00583a91686023c89094ad057e44f402ec2cf24b5013e004811319de0024027811302fa53bc116805d25962d0a02ec7a7123a24140488cb2809f002c02e8308801351bc05780090606062c027807519e202e43d380d519c201dcb8d95b718fe186430b897901222fc401393f3102e187206accad17f25e4c6914075815e01d2004d46f015e063c085800901aa04540ce8cf300ee44e20cec617004e50f494a4009934600245a9410ba7fe03560c78115015e51bc005863f047a068c0858309033a5cc406a410b839a268c004cd5b195e27fc08596c7272e186400441a38c7e08f40c780af28de33cc05780b903325f245ef4199af6a2f920c7c0af19c1062e9ff80af19e233840578c99015e51bc6798303070e02bc56885c300ee60dcbd4897927e633bc3f6838719ca1e9c2918819253e185466e948b004d045600580af192e3334a378cdb1bd218fcb6390af0c32185c4ab8cd119a645fc66c85c30f4e5ed45f1943d14c207b4c1b884504661b2466795d319ad02bea37800b0006186c8bf862b0316068c1818a87022a37a40578e5f035606641d483b324b504560d1818b0606000c8bf946f0c56063c3fe800b26da1fdc21686f90796186c5438c370396531c1ec95e9022a10340ad8155018e074616a82cf2441072e6b08dc51b862c2c6e041ab8c3637a40578e5f0332531c0e5418f8c360f4c1e5818f1e9d068e0c580030c5645fc30d946f001618fc11e91ed06122a1c0ce8de91cbe0ea4057419da3b60c5c16782cb0e5a447cb9591c4815f02bc5ff419998523a2c7468b0b1d1d063e6268f531c0a2c2c7a8418b800650f4005946f0c7e05dc1a08a6082ef002c1e483d31c9d013ea37804e82d755c450e40bb8ba602ea08ac115096e5f3a0b4d07f1731059e06b88be823f0b6c95a4115a66e4fd2082d795221504068e2921105b2447a06ac7f9047a47b48e28313053a1fea030c06106fd02ee0c5984a817305ac65b404fa2fe013c0134077864e592464f404f8c2e5c6a015c617004d008e0d18d1707ce32c2005c2f700150076315981c8017002c02788690046013c118800b05f20bc420580fb003a01dc1dd802a80ef013c17c80230462102c07d801d0016175c3ee87fd0fbe515439582e901765012027c00b0046013c20588d0809f002c17c82f100ee008c20582f1022a013c11487fd05d20c9405c8a351361013e0118115047a0be400e800b0ffa013c17480bb864a29ba05ccd0500023dba032c41f173500ae89d8a712d31002e011806528de002c118802b0172035417c8d9d1e7602ec1f58ef08177189c7788f3719e242bc0fb9609041621244368f25305e02ec78781691e35035689d8c4681732e64015c0650016008c118913b28de0be4178840b01aa02e40158c9902024a241d48d5c820308c4af4808f075202b489092f7286244f406c8d928057008c032946f001644ec11882f905e2035405c81012f6a04140f7811f04be00aa08fc3e92bd104160ce8cb68203008c032946f001644ec11882f905e2035405c862719e600ac2e5807b011e0ea49798541015902e66008c4901720fac61b40d58c7e04045ad40bb8e7614b49b183c481731e9c31380b9186e) (ReplayFast.packedGroup 6 0xb043fe86a100161e7406693370dfa09c4024800f03aa160c013801d0156102c07d93e90ffe18b411182c3000600240a991428587002c35090390dfa4cdc06682c70796388c7dc82c306061e2c3c48bb5091e55ac7d942c780161a8481c86fd266e32fc6a282c306061e2c3c48b4f091e55ac69d42c3aeee031a055c40b00165ba43ee88d10155088e2c180270016033416782228583002cbd2401d8cde0b3c8e791810ae2476200ac01500390a4e00a8292855b005415642bb802a5142159c0152da10a7600a83ee806b005401a4297802a230a148c0150e4d0a2e00a88ba850b005455b427b802a501213bc01513b509b600a89ee84d700545104257802a120a12ac015283508ce00a97dc8333005475a4177802a5b020b6c0152a41039600a88e0812b00544b2408d802a4b9203ac01525b501c600a8684803308e49d5800b019a01d41e58303011a02547e1807500e2009c00c8303012a31140bc841d05fa3c3479b8dff0d9a27dc5918f18812b107418182fd00e208e49d58aa713ee057c86a97eb296247f42308094811b08e404640959bea1b247874075847201d4046c53b154d01d620e8075060608e49d58ce519e233a43ab8cee80eb1074038802700322fec2df83031ab20bf4662800b019a350404086cb13ee352c35285190e422364237401985fa01d489d8dfd0606025400c808c812b50f40cc8177011b32cc03ac00b02da01d411985df03c20a3c0c0808d06060a2a046cad5011901d603a809502da0c0c14782330016033414582710cce1a8434e80e525764a441688291267249b2072c23300160a3c181807502da0a2c99b809504e21a7473581e106a21c2c066827b052e26fcbf3979b050a056406380df1c8a09dc7ca407580ea056412b816d0466110c12b82550606002c07280cc80eb095c12a816d060608cc00580cd00ea0a3c00580cd266e09b4a5a956701c901d603a8e6d03da0b54bb2922084af05b4181828f0466002c06690a30df209ac73681ed2eee150c0cc816304ae487c910426b86060a3cbf2800b2146033413580c1818202e212ac28f0016033414e8255274248ea12ac25505ae2af416292ba853b0a3c00580cd229e0b6c16a92bb2e0a48ea14bc27b00320a5c36586c9202905b60a8828f0466002c066816d02020b4c0059730852f12d4817416d909608cc20681510016248c0b6428b851e0884208827f864609fc14f82a121cd09fea5c922e81cb0a3c07283d304f70a3c5688d570d9634fa135d3812eee1be422584cf099a551212fc0ed05f60b0a124d33101d9091e6e3806f194908a622a86f4844749cc8cb857124c90886217876d052e0cca105c00b041203320b6c00b02da03320f6c1ed22520b6c91e41ed85ae07b2104d1c50596476a0f6c2d522a107960058a3a83c7002cb9741cdaae24802010c7330199006e01280130042006c4d581cd0e3d076603789d8839b4ecc4ff41cb80de27fa0bec17d00de27820bec17d1501071e3c580ec835701bc500417d94de0944126825302fa0cf419892288347199cb4b419d857633720ccccdd0016116a0c7c00b1245062ebef8795100503560d683e10b7203520bec00b019a48bc165925a82e300243c1416d88160412094cd030f3a11e41384115802a5a62089ceaf0199042e22e90ec81fb133433140ed85de1614066c653198e01bc72880cd000617442b280ed082618ac07e87df0ffa2f3450589850b564d1ca0240fd998e01bc7288003019a03f400094b314c21784bcc40fdadde000a076c0fd2206033666380cd198e03b4a59806f27ca394207eccc700de3944001865281db331c0378e510012194a06ac96929a503360008652817302e491e82d1244102e616582d724dd00163df81b72ea60012042cfe300de3512033c06f1a850186288851d1e2500163f987bf29fa07642e98005025218ac4008a852d79013e7d6806f1a49001600287c10ce606dca1e804f00160e1c03080672fbe0dfc140830880cf0e1c005984106110186002804f070e002400585650ba606dcc2686050c0218ec31b863d038e19dc3388085287a18ac0b682c1024e29ac07e80cd00c215f40f3946d08fe102c850806720b604c482440618f8219dc33a8673036e0614bef8d6e809f013c002844b0ce619d433886770daa0fdc2b285d3036e61340e3863b0c7a0ffc0938d6320b642ccb91404f809e15942e981b7000a613431d863d0f8219cca1e862b00c25f7c4f640618aca174c0db984d0c7618dc31e84c1271e41ac04180b521160bac1a4905103fe33ec0768c9b1a0a33fc67b8cf90a3a2602027c5650ba606dc002804f3099001603080b9000a035418240ed9a6234041e08d2281ab018405c80051d5e0c3205dc77f00023372030c0b9000a1f043398085036e174ca1e80d5081602ecb3e80612c2d0356004913b287a18ac05c8083000a174c2b281b70f8202141c086bd0d6a5e7c81a8dfc8177102cbef961681731f0433981b7287a0a04052837f0172102cbef946c817306dc05c943d0ce61f04140837f01765f7c26040b9a87a19cc00281b70f820a041bf80bb01aa0abc05c82f50ba615940e397df01da01bc00092d51eb903b62ad8cdd06862d0c8058cec81ab174cbef88fa81771f040db828106fe19cca1e932501760abcbef964a8177199c2e98565036e071c00280b905ea)) (q (ReplayFast.packedGroup 6 0x4c488f44c391fe0212260d23905aa453224bc7b7092d00be017892a80bb01743a244b7a5260b6c89e439d9116244444288c908c21974390839c895311844998935119220ec32e80db10e9074600584a90b421ee43de8ab5001203f418381d1049a023225ac30305a512be8bc82d122cd12b639b80088953002c31397b7289a0024183840b154e1334253c4a7223d0d5e1ab8b36894f5e4400544a3a57e1f3495d44a185fa5e1224bc5d70fc512264c2811489070ac4177446b82aa17ca217c6090bf21ffa211c5a50b36150cc08432b8f0e0b72105c32b084606720c7c9dd189d0026005820b031e002417f846a8013120c004800b0416063c167842f060a02d473a86a11096000c0b680ab054a0ac4428924124da2d0c93280db11e5121e28e85291695120e0c7820b0906002a217c009031e082c00583cb085e120e17e846b800639d2217d10700150cde06d8804801310bc00482ff00050026217800300120c9615887dc801311ac205842f049a120c00580b502da4fa400580fb09061e84386842f049a02d40b68003064a082c243884b054a0bf44289153229e0344005876f228644f4896914d06c225c419b801d0012040c26e95ab1db5121e00580b50de610ba004cb43172a00240008064885f063c105842f0015120e00586a1031e082c2174481a45e48fc3e6923a88f3296c0ce446baeca002c1058467af22447a105c00b2f0a082c17e86fc88cb26545fd420b858a002cbc281550415116e4098b7a88af4254165908888a71f0463286c0889f063454740bf817e131a188c35906210dbe1b787c286230c440ce444787d20672072d5cf01c900c6230865d006220f21e7c2cf24be0f3c92e4445a3a20b2c8dd4443a37a0b5488c40b18b5216942b580b080d7167c2d1806a8873452c167926884e31a840248270886b5e248e9911905961bf48de442d83da0cec05c41d183a2002a20ec627083908e617f8003047259cc0059465154e5e1421681c688630b448a8423985fe08e4b39800b2f0a000c21681d183a210be736913683a30744005442d8c4e0d6c00542bf85ee0c249bf82be883f277467c441d86122002209d0c90596431a16bd21105ae4712208c3a32a310d061c69456833b0d040ce4401ace65e121a0c34119b90fee30c96aa870f170449742cd8cd20e1a019c2cd00650fde1f7815287e70cbc4d74299825a1cf2130c2990fe100e601c8260862b0c5400543ef930a05f21b3c76501a102b616c80ac84bf01bc5a197f100de59cc1b3887f0aa24d8c4be822f0cae168cb2e93d304be24241f7425fb092590cb3784350cd2097a1f7c22f23f90d9e1b389632a820f94101806f0aa24d8c2b78bf52ce62fc440384052a265fac5f7841b07fe4a6a1b3c9632a82080c0378b33168e1fb40fb836707822d14b39806f16961014a1e854517261eec5a643eb92ce16dc4e986d319010d5ec1d8c008187030c1ab43e98622296c0ca816f2bc10f9e2fd938c87c35e140f643d780de258467943d589fa13ec2cf96f687a30ad40a2830c80c73e240008d0880bf017c03141978bbe065a1e2c3c51786148479843c58a3e14745e243bf8f12553a1ddc06f17f50ee639f8466833b002c0ce43abab5211ac3784259805e09621cfc3d700de0f521cec6870d4e0a6c3674223844634c208bc255022e1faa1c8c2f31fa234ba1a9c06f06a50e2e29185111a710c763bd8a4306390e2612a821c870f19c4253819886a70f0c67042c982da01d440140cd86a60332124c2c904910aee15d80cc8017002c066429785920a5a05fc2c9017d0e0e16493ee86ff0b2471941f1859207c2106c20d019900ee01d80cc85170a2c066437985922a3207fc2c901fd0d6e1648a86816b0b2405a43578592282207bc2c901ed0d4650980cc86770b24b97433989a20332199c2c90b21075616481d4864f0b249b742e585920b92192c2c92c450c8e164840086370b2426243198592557a18ac2c927b10c4e16490a286170b24b62430985921c5a183c2c912450c1616497da846708cc066430385925cc217dc2c92d050be6164933685ef0b2499a407580ea033217ac72b01990ba617480cc84eb0b2413a42e785ce0332175c2eb019903d607a80cc85c30b8406642df85be0332179c2c919a9098e13180cc84df0b241374271859209c2178c2c906090bbe164830685db0b2418442bf85920afa171c2fb01990b6617a80cc858f1ce406642c38e5e0332160c2f3019903a607480cc81df03bc06642938e760332143d3630c461734a6a9103150a0a1c9f487fd00961fdc26496a9052610b2143cbcd2e9903ce07980cc84470f0c69140d187a233bc00580d083f707ec3f5415384f61f82094c627100502ae87082cf217d007685f9147225a23cc8a7400380161ff43508271001e075499b80490b060b043ce90390dfa09340668027003a102c24280fb0156000c2fe816d025208dc00c815328a659cc3c587550016033414390f50fb20f2c5268df11de230dc1d490b682a7002c06693370ffa1bf435082710092003c0ea8583004e0074094840b01f60064184412980161ff43508003049a05b406693370dfa09c4024800f03aa160c013801d025202d441388ce8253002c3fe86a1019a4cdc37e82710092003c0ea8583004e007416080030fea04a4004879d01561cc411182c28007) (q (ReplayFast.packedGroup 6 0x1ab20b4c797240e056488f413f82e623ea003c003000d018e001830f00c60e5426a412780063c0208bc5272fa903fe0018ee281fb000c4f38ee2817b486c05e40fb8006225a07bc3412b1103c6c4c80031de903ae00185f281af000c121409180060242063c00309a5030e00197288173000c261851f0bc902960018ed0811b000c17740658362060c0f34057800626e428e852306450116001877e8063000c1f284092f0e10940d68a3c8057000c101802b04820b0400180d112d65a2c048402bb0ce25aa013c057006100960018ce28047000c3f9825300260094126817d03964c049b68a5c803b07fc2ba401980060fe2005c751069a5992004d31f01d9000e00e800303a20062001c0090006002c05c800b0676008c004c0030016082c0048003058a00d2011c00b03da000e001801d0056099c011840b054a0bfc1588027049a5434553804500121ff2022c0a50a5a03aa013c1d10039008e005801d0056099c13282b1055e0bfc1528023060e1072011c027003a1034118800b0046049cbc68045001209d2022c6251e9614b425285cd2cbd008e013800b04ea00740e88009008a007442b92f7096200ac12683150fba029499d8453003a103411881d10016019401187451cf901960329171079e05a2032d12b217244fc4799140808b09343b18a110dd20232013c01d081a08dc0e8802b0c6e093400581e3066603dcbc2862501860c540b68193004e133407e83b901d5009e00e840d00560c5401392f703a20344118823700161e443b1817b0dee011487d917d03920d5a022c0d106ce05e41ab84af0ed645ea011c00b0046035c032404385b64aba00ec0f1003a002c0638275008a0de400180430941031e07881e303ca16b400582b9085e007418182bf04ca099c15782b10e2a031a078c01d085a002a05fd26b059e4532011c02319c1007600484b1001602fc00182a5055e0ac41478043063230ac00e827c817f002c00483070069010e005862d06b6010a052c62d00d705b43ff4043806a000c17f82af05fa0a9415880430816029403587dd00160b3c16880bf07663bb47788b891dde170c294831d13be1b1c39f82791dc902fe25880be814b010c20580fb006a000c15887dd05fe002c15282fd055e12c403582cf05a2029405fd0ef254249249519143099e23cc94d40a587663bb47788ef31dd22e2477785130e92277a035c32f00060a3c202925b24da4904870926112260d8444488a9075a013e3e69272808700d420680030b5a0bf4217800b0c5a010c3f997b707ea02fc2534043881a05c41904035806a08241064035841a39d41ce862d035e0554106803506fe1cc41ce95cf009e010c2d68457017d013e1f8822d037e0a5c05282ec80870e74ae78035041a0dfc02784cf0e6e16b431686090c22103c1f7835904d6010c078988727ea01ac2d182fb047a0fc4112406b850a04fc0a7828300d503c63e081d703ba1af42058380809f44ec4fb831501ee621c1ac4035873a013c156872907d2133c881840f07de0d6401a988681d71d8c545404f87de0f341568737078e0e742d6820d009e0a8c753404f8722013c73a8457099a133c07880eb02a205040aa82cb000e10c411180ff157a223c08b8ca10786327a08bc255082e0a7408b97fe81ff1b0c24786c5082e0e2c07f8284886301bc00083cb0cd90fa673a820c879b0f1c2f9820c855b0f1c076820d08d60ab21e3c20d0e6202e21dcc4a51c290e760ce820d073a0f1c670439d87a608321bfc0b904190ab64bb820c8547055473a429b879a277214ac7672e2900c614d803084df13cc3af86b70559072e0e58b0084c31a3414a936484170c1c73a40c78016031c99c82a2818f002c25b8261018e0b6c10590f884c3002c13782db228e453c85f912d00ae0e7488f82610816450a13ec00b001212c418380ab226e499492d92410522197402b84a9118e00c49a4839504f90076167801c866f451c1679264852349b4167914e847359cc11c837f1066544c55a89cf052201bc19b42918e3a2d2c4bf8b4d2dde0a441dc8b9286ff2e2c03784c6866f08e45c5408981121f4205ec6bb017a1fa4076432380de34da18bcf210a0e3c5a165d239059649aa185c30102a2245c17c848e85af055416b427584ea0a8e93782db226d09d6167843082431484090426fa1f24abc95d915124a2128c254426d82c20c5a105c2a3257507c60a882f082f746b48d7876b2355030624182e880b75dbca928408807f0cdc02d402b833a44ec1f4800b07a607c4afe80c102fa0dfc13a826f0616003c008803f004e07941368be502f600ac167910083e308dc10586230b9a40c421c8009099215f40dd8323001607c40ea8e748873082c00581f103da0c8e105823703a2006400580f7098a5e12105c439046e0654060800b04de09d417f80110646082a21cc237088d030606086a10ff903062568669001603040f6800a809f013c1e583c31a650d3e21c82db069d04de09b87fc84ef1ca419182768217042c875929708c24a72085c10b21d2118c94c410b88be042a254c68b0951030e21780c289ab2fb40008c7c89a73bf40008ce2848f179c28e8246822f167c08b44d18cc2343a263c25f16a9070e28481c28953118435384a90da113169b38a9c80eb573c03a41c38c4203642fa856d02e6239c0e14131a2be) (ReplayFast.packedGroup 6 0x13e01f8169019e18ac3169643179a39d43c59090806f05a416a803f019e00dc73a90d9243e458c0978b7701f500de0b482cf007e033c316811f009e1e1c19580b524e61bcc4e382b106261f1422a8271065e00dc8cb411f866e1e2c16e404f8d4205a401f80cf0c5a1e2c848804f05060584233403f82d2033c315862d023e130405f964310961a84387933905ba487c95590f522620b94926801722ee04ec95b848f02ce00fa08fc11f02d1064e0aa81cc82d318b40b497850ffa0d848a6404f864a013c093416fa28a42f48a4848f068105ae0f7814f82e653640a6c2c101f504e629980f0826f08d407d411380fe5c42082c16f020a1f84a8092c2820b17440cb41018a36252446e884f13e6044a07fc5dd01e1037e35986af09f902ae64e806f029d00c60378bde800f03440038246803f006440d4017806203fc037801f002e02ac06f810113f227a443c89d8820304dc018c0ff003e005c1808101008a01bcb748127027221e40188d16820302ac4be80ff85c600941e580fe81bf008c09b401f80ba15442b780ab057259cc00b830101220b8c09694652a26569c0ad815501e25fac18780df2a260174b39806f04be507c08583d70e9a4a1200bc301012202ac171812d002e59cc2b782b90aa2017400f94652a26056c0aa80f12fd6037c037825f1e3a32c46aa86a504722fec0d081e881bf09a4012833101be106c85d91450102140c11b401f802e02ac17887811569005e180809101560b8c08087890f16041400b82f9121e212c24780f1029a0efc11f8192802f04043c483010122005c0ad827e802f0b8c05581010f12041473a81d50f161e04128801f064e0c04048816302d6005c3fc8127000e1c1c118416baa9e027c09380f10d9a110a082c1010f161e243c0830105c605540f881410dfa0b142228379086a104c97d846301e10406171810105ae0b8c1808159019e024448b830b05ce1f741ac410185c607b4171830102d502ae171830102020554055810502d70c0c13a4105815604040aa81ed05c502ae17183070f120b8c080815b060205540b0810505f2123c0788291017e118c055414d824e1b34148410585c60a8c080c2e30602053408087810f121e2c278816b020a07c40a083798122104c2228379054210d21bcd15723821384095410582d6053408282e286b30d64078416b82021e2c0a682e3064e0b141bc410185c6053408082d705c5053618082e305f205340ac86fd122e0c2c0b580f0829b0dfc1718381028a053418082f90f12487c24780f12dd2024409386cd08690e061bf878b1096058a1bfc301096a0b8a1bcc16302a22dd41714123824603c21b3c6172b3104ae674806f02550d863c580ea83fb0d9c03781fc82ef16942b4817709250c5e24880f080c3018418b4225844a01bc6a7435da5ee03c21acc6cd024d0d5e2a780f083f7105c0fd42e785ce0a0c17c914f02b205440aa848f01e20d5c1ac845f23f10d661738283229e05640aa91fe86af0b9c141914f02a2055486842e785ce453a1a6d15b025e444a1a0c46101e109963f5826506b1024e04980f0867f515cac4433b889203c2094c71d02510bfe36186c70b1a03c2133c5d501e10956b2080f084a70bfc12a82530a52099a118c23100de329a176c2ed0a360cce6a3806f04cd088e5f8806f044508e66a9806f04710cc64c581c686470b64048405d80ba1ff2044c22b30c1000e001808883e3000c0f8429580060a52123c003048d030600180c08643000c839428980060a2218cc00307a10c56001841e861f000c1f5430d8006179a17fc00307890bf600188da810b000c04242fb800628f2178c00309c50bbe0018a3883fb000c0fe42ed800621ea168c0030fa10b3600187c68587000c27642bd8006267a07cc00301f10ae600194e8855b000cbbd42418006090214ec00315050a5e0018a7e850b000c50b428380060bc213ec003061908fe001823e8477000c11d427980062712137c0031fbd09ae0018f8284cf000c7f2425580063f8a129c003177d092e0018d2a8487000c7f5423d80063d6211cc0031fe108de0018c788463000c6e4422d80063e12112c0031fd9088e0018c768413000c62d41f38006320a0f2c0031a5d078e0018d2883af000c7ae41d180062c120e5c00307fd071e0018ef68377000c77e418f800630e20a7c0031b61050e0018d8e827b000c604410b80060ff2056c0031e0501763c48003106614e4b39805d2f1a03c49b198490f020f540568149028608e408586270c9e17643e387670cc230e44208fa307960082056c6570caa167c341405d80ba14e4b39813d029e0b0c9b181f3109602b429c934d03b60c420a7c84b0f0214e41ea921f1ce9007e3878815064e003c00f85f0827b14e43c0814507a9017629c805d027a053c32b83e70ca9017620082ea809f1d14167805d009e0a420b2c5db087504ae0018ef88177071c7334049813e03c2016d1ed005a471419e819c805b00b419f819c805b000c0be918d032a26a40dd80492bfa1fac0b2816f23c2092c19880bb13ba107c0c78f5d156236942e2861b0256531c4a680a9005a0d741d8805301660af20e4c48f01e106c60018d1d00de3e920c9d20f240e11748fe4183814603c2093c963024d05ee3b192b682e350ac078411d823a1294159856b0c260b34137416d8ada)))) (q (q (ReplayFast.packedGroup 6 0x25e04b80fa84db0d5c07d4049809203ea079c0f301f509ae2a380fa84bf14f407d422f8a7603ea0a5c14b01f5055e0ab80fa82ab055407d415982b203ea0a4c14901f5056e0ad80fa844f154407d415d82ba03ea0afc15f01f505460a880fa833308bc07d4119823203ea08dc11b01f503a607480fa81df03bc07d4145844e03ea06dc14501f5005e00b80fa800f001c06d412182420662043c2a1010d01d6013807484a716e41b3400380060af2126c79306dd092601382d8847b009c1a84237a0760c8211ac0270419051e0a38286846708b426c402180421ff2116c027052500860138020844b009c163421388aa10da107c4550df103c624980f08417122c0784209891a03c20fec53501e107c623e80f083db11fc07841e9884e03c20f1c54301e1076629b80f0812f025c07841d788e603c20eac47101e1074636e80f0839f10a407841cd8dce03c20d8c6d901e106ae37180f0835311ec0784197889a03c20c9c44b01e1061e2ed80f082ef09ac0378d0a82df08240378be8806300c409e4169846e01bc5f94167845a01bc6864165877607ca0b0c27900de26aa0a9c1d9050905060d581d082770a7403789e2826301741d541298a1a0f8a08fc02705165eda01fc03f21e903ae28e833081cb01bc0a140b18d9202c2067c0f12b7203ea060c6ef01e102fe078854d01f502ee0df87bf2f864e242fe86090c222bba05cc7a708821b1cb0188f50fce04a205ac54b01e1027604e80fa815f049c05794f5039d02c617f8090815f01bc093961904d100264568008814714fc07840a1a2862c0c8b8409f804e0b2204dc1fd01a1020e31d87bd0b6900de020803701361a8cb21933d0e2a50f40518082813700dc1a280270ffa0bd4163802113225e5c2bf85d3013e028c23f81db01220fdc997812701b61204947829f256100de3fe89912f2e173c04d81870b5a11d423f85650082009c163871500420bd4046834507de0d541fb8127035e08cc1b6882f01ca06fc1b88037014208ec90291ff0f9a4792050c0a102b622340484037815e03440ad9327006d02be11d865101b5026ebcb8041004e0b1c38a8991011a173caef8478811b009c17487fc80af083c05c4037806e1b84030404fadd2049a026c34d2199010e2648928807f4ac423092aa804f010c00b8401007e009c05f802700861e2c13a40278086009c18494af0612009c401803f0086005c141804d055e43d418482b10e62487c428804e809b010c00b803f004e0d6c1e397850175010e0758043015e00fc0268193069d013602180af04d9010e05780b1006a030402180b101d602bc01a884b007e150c24784cf017d010e07880af0162048401f80d1009a010c13b81270d8e0a4442692b080870134068804301e202bc058803501221bf436581a8809b02bc04d80b0808702bc058803510961ca439b8121004e03ac068816102aa010c15882f90709010e078803f00ae0234363804d0086049a058c0b10d42009c18280b500d502e61088213012902c6057803f1cea2134165404f81f6013c0b780f1025e4302057c309004e0c1c400408d80ae05bc16790de80af45241679266808705940a9403f811a015c01f80f1011a03ec021803f01e2023407d850f0a36149c176805d00cd0236046803f002e03c406885190661019e033826e8137030401a408d813614043318ea70b3e0524990808c8137005c01f80f101a2148c3c6408d807e03c400b80d10a1a04aa01fc0b9004e593405c8017011a0284280803f013600d4158848f015e133c06780b125fd033e05c8017019e0342058c14908cd02be01f8501004e02bc4398802815f00fc05c801701a2009c0aa8141264e4bfc067409b807e02e400b80d1011a028408f81210a02009c17b809b085604c42cd85a90b4e16942118177139a0aac38780af016104c601380b9002e034415f811f8c6e18e42d6811e824309341288034823f0a6c08f83d3047a14440eb411f849614440f240cf8f1a14440d883cb0786092a05cc03f00af59cc075403f807e015c05c803f05065e1406d833101f6142428f8225131e12ac06b886105a502e601f82832f0a03ec06780db023e01bc05c898f060e035c233411f819e00fc07d811f03c6147c0f2411f807e033c07d83310a3e0bca06dc0fb04a604840378085090e0cca067c03f00af544c075403f804e593400b80d1004e018401f8149090a5db201fc017007e023406880612eda183c3068607089218e428080a12a86058c093831b000e2404246403f802e0344030811b011a001caa18126804f17ec3168627004e140401f801701a2018401b976d27fa11240a48145000e02348cf8126807f18ac316803f2c86009c280862701f6010c078804f85060abc158848e8087149428d8084807f009c313862d0bf6010c01f804f02aa39d490f801701a20184bb68036809f5e141054043804e1404313862d0bf600fc021801701a2018401b967b2eda44c41c18145179a123a021c0fb2f0a39d490f8130807f009c313862d0bf60f84280801701a2018401b967b2eda1b840a08248806f03c402b85190109009e0b480cf006e07b401b803f02d2189c315862d2c86013c16d811f02c203ec14180d701b60ac415281c525764944021802721f1047e0b482db006e4842027c15f055e0a0a01bc03f009e00dc3c5815f01d5) (q (ReplayFast.packedGroup 6 0x23c0cc80fd03ea049c03780ad0fda573c0138061031e0fbc0df86370256026c3b195e3235e4a348538973007a0ea42da886501221f04a6c8263018a024c0e3820b00ae00d40e780cb024101d606881f500de02b43f6802707de10fc0c9833b2eb601d4095809b0ec64aa4af1976b093e4acc4b985e304e65872047c00100e60664093806f0c4e01840c78079011e0342062c0010c4e07340e8809e8187034400081990c4e009c1f7863700de148428a81c7052204ac07a833b2afe02de15282110239023e3278a0f04cd01e6013808f064501ce03780012a6e02b4030818f024e01cc03c80b72a1902a60518139015102debf7826680f3049c07e80010c4e009c037818f0b960a2c03d80d1016e194403c8081058102de0fa800100de09ac11780a9838e139c095407380de0004a9b80ad0c4e01840c785cb00da01cc145807b01a227c403c829f025501ee1138aa680f301bc00085cd04d2167c4f886c71af604ac0e3811b264101ce036806f000254dc056802700c2063c2e581bf00e6167c2e6826704d209c442082630492071c01a80d1019227c42bb812a80e75434000406191320002020c489000301bc0dd80c7028600040e380fd2a0a49dc056400180de06ec00080298a3e147400bc01701a100060378001031e02a403780c7028607bc0dd861b0c8e246c4328027008202449888001031e00a40ce82630866060c030402982fe52a401494d9024e01242ef85b90c3605fc01485750182106491285af062d01860a781e104820532020c061008201b403781bb0c36031c323891b262221940a181ef0c5e00040c78297027601ec13485b900e603fc03c8201128215d425984b910521e3c00b80d100de01ec13489410c36191c48d93110b7215d434a828900de01ec134802702860cbc05b81270f3e4c043f280ad116654141cf40b78b721b2418e407980de186c323891917ae050c0b988fb014a58dc07e40738b72009c30d8647123a547448d931111d201e403996650836220c0ff8175097e4c1425e868f09361274411893b108e1c8c08886cb2b42165420a406180820a3c03781bb0c36031c323891911da2f5c0a181ef0482031403f9207025607f411d404180de06ec30d8647124a213c318806121ea01bc0dd80c70002063c03d8269240e12c402480c30082599420d829a80c301bc0dd861b0002063c03080d104da097c09581df083602a603d826880c301bc0dd861b018e191c48e951d12362194000818f028601ec030826925d616e40b980b7014a02a41db80fe816f186c2dc806f244e564c0939301015902a647d815d2749018606980dd0c36191c48f894712364c4448c88ed17ae07bc317806f052e04ec0ff806102ba01ec134855f0b7225042ba96650842106425984b901fe076445b812b0f1e1f2408680a9016e1dccb1c86c3087e0c5a05bc7030e921d1c27240a9876a1fbc1038e09034e618ca7d407ba87a0a22030c15f21a9000603781c5008a000430d885f047e24645eb816b0122050c4a68103004e0184068823b00f6071c28e920702be056405b80a903fe42d205bc1c5008a000411f885f12322f5c0b5809100de050c4a6810300c20344013823b00f6071c28e9207010207640958045038a000411f885f12322f5c0b5809100de050c4a6810300c20344013823b00f6071c28e94c707b207bc30d80fd052a0af41da87bf10de1cfc40d407b80de00040a1894d020603cc03d806d0102078c07d407b80de00040a181a110be2474a03861b015202dc4f5817307520a8c134406180de00040a181ef002e018403d97c7101204ac41c81c682d7011442f891b10ca000403780270286531c14a8289047a1fcc0b5935f038d04ce0c980f0807f149c01f413181a20c5c2938277007d03ae1e483c10049039e26480e680c31e1403040858d5e08a2033c2b50475018601380612b52481cb7480d100ce02140758044810b08cc306935e80cf5ba406885290a420834042406180c20344b39806101a2005c01382d9240e0cc428f850900ce01bc0dd805d0255019e03080d100ce079402e824a80cf0244a60812680c3049c9038027154e018490787710d924844048822d029a14a4290808480c32a9c0138769240e019c38e822d00c204cc44782c505d204c419d809109fa0c64c51413380ce481c3b4871d28aa009c9a781318076053415a813321a9019ea2a802720fa41ec3b492070b3a2b5ca8f86af269e053409085290a2a1484033813101090b163b48527041e009c0a642c1829a024215fc3bd01f9095605a8254806f082c01b80f08573099c05186508563020440b85230d962474a8e94072ae61042152c4a504f10a8e6f5812680830104109428b84ce0a2a150c33b03b213f214fc22f0ca10a762ef88fa8467009c0798232853707fc8a2405b80b610242c4896e85270cec27e428b817e194207bc9e705160d4c14980f307b60344198851d01ed0a4e2e283db071a034407b84090a02144428e88c127e6191430a829182560cc4116953e851701bc068852901ee0f6c67042878182061c19d80f0850b03c44fa820885071e4c194427d80da0c5a13cc33b09f104b609692ec84ef04b444f4275825a1562092c12d024909c6096897a848304b4120423b825a09f206bc12d01ad058e096823a81f7058c07d41e383c603ea0ecc1d901f5) (ReplayFast.packedGroup 6 0x1c2435b96ff0671029e8349089069241ec0ce809901ad00ee008800d0076026447d819d05060cd201dc5a70e3a035c01d920f21aa471490982e123b6029c2cc91cb23ea0ddcadd40d98482034e01d90d5025e457a00ac0b703da07c406581fd018a08ec04682b704761a7c04680150af20c4200ac24f150a005414083f3035e0672065c0c509921e2c13a40c9a5424a943b592a2818f023405b81ed03e209fa062c0b7029a07c40f6808d04fe0242061ce0b008902de05b808d062102de02587fd0d3e039a057d04f207e04bc8324071a6321adc03840ad8fc2075c2da40a988d2161c23740a581fe099c11f400180021192019c0010065006e000801a8127000414c408f80020382044c00105a101fe00082cc80f3000466f407580023532039c00117c901be0008bf680cf0004679405f800233aa02ec0011931015602a80fc80b309dc0c380c10fc100fe01f81c880ab087c1d983b124a901460c18132809f000418a819501ae3a52012c001004901060c981d1062d00d636586cd009e0342000c00105110076ad381572755005e09b92428003009c000805d006a01bc19880750285000600b80350082000431282b902c6028c037805f2ce6034402e8067083201cc133832f07de050c134812b04765c24084861f0a2a0a3c0c18263218645ac8b0806504b20a9c43e805100aa016445482bb2b820ebc87e88fd0b7a007202ec00100820d74000805d01a2010409c806700e6017c00b8035065e01bcb218143031e071c11d80d90a420a3c0c1808b001a003c02390f501c643f48928107054d019e000804104ce005c03c807f011204e419d820900ce082a044c12b000201e41988041014601fc0688017006a01bc28a80890122098c0a19709021245841229172811301fc00b828f047501fe0379673038d01e601a806f02860004020826700ea04e419d82090416000402e8067002d01d600b816d025501ce02f800100de188c039844f031d01ce020805f002e00d4000806f03d250f40b1813d04464cbc0e1813902d10106020805f00de01cc0208e9b000101ce0c6818e808300d40378143046a01040938017000201bc039809100fe0cc409a807500ba0404121407581a21aac330407380de071c00b81ef00de09a4594806182e60d4202fc017038a017c258806100ea01bc01a814300c2005c02f80d90c4200040f781a11d3605cc985942680c3000400b8035038a058c02f806100de050c102812a80c3017409c89b301a1017e00b8035038a058c000806f00be01840938017000201bc03c834700e6034402e808e80e70184093801700f20d1c01a81c502c600040378527240e04ac29681c680c3000400b8035038a058c9d5405f82e2071a00bc0610002017c09b801700de063c01a8143024e02b436f80fc802f000400b80bf2b4d005e01382c100e61b2c00b407380be02241608001026e01bc0c780350286068403981c70a0602042e493b529b609a446e8e9b106a51fa039d27700020224b39807301a2143413584df0ec6026c95b40898002017c09b806f0112063a047d67304dd022e133833b050902260308001025608bc000806f006a050c05695a7024e5ed407e4079806a0392030d41f0001017e000805f045e04ac000806f00f20184823818e80c301e4000805f017e11040308499044e03449d581270d8e171c280803500de01ec17781f30bb250f4330855f082a3ea446a82c3055a06b4812407b8e9202e203cc00100be02fc030822701a208bc28090570cc217349d1807880c3000402f826b0661017e037805f038e0004313807b0516034428c920680bf0004b39862501a20ae4903850d025612941194035806a017c030803500020664280826b044e02fc117800100de071c55a807982561264068800100de02b404d93ab0172049a030c001006a06649d580350002018405f81270b8e089c06886c7045e09ac280871d00de071c09586210932110446b841908365d341344061806a017e0008199154d00f60cc86510bf6046c27c85b111dd00d611a806f038e0184000806f006a05cc01e4035806a008402f852100c2000403c84192e9a0184330407980de09a406c80012baa21641f78147000201bc0c780af0149018611a8331006a00040378061014a069403c89fb072a1224093407983ea03f203ac06f031e09a442081c680e70d74000406180be01bc0c7405f800213bc0378035014a0fbc000822b0bb200843b481c72756189ca1e93a3024e198404480ad0b7a095c04886c9072653e4045895f02564ca44a48138804300840684035800221a401a40578ed208ea01ac06100de063c01a800100de05cc0bc803d9d3609a201ac0fd03ea01bc0009537015a01840c7812700e6066401a864d00ae034405487a7000201bc41886c704ba00f409588671e9653640e34057804e01bc0c7800100f2015c05a4035800201cc0cc8627004e0184047803504aa015e16c8270806b023c0008073033203f40fa806f2a6e02b4093806101a2015c133803480af1e9c037818f000220c4363825d025600f443394d9038e08b4aee805f025900f6a8e94070ec100d6047800100e6066407e81f500de54dc05687ed0c4e0fbc0938637018601d401a803d0e7e57144b9886529b2071c11695dd016d00f6000857705260c6401b4035800254dc03980c301a2))) (q (ReplayFast.packedGroup 6 0x1342023c01901ae09040d98009073606741a98263008a0344a81891f128e2474a8e8039008e4adc0288063022e03c2031c1170305014621f805100da047c0c14051856e01a435f828d2f86026c08b833a808f026439f8107030603c40e48649067601bc06c4009808a034401c801901ae09040d9810307b2015436180cd00a2060c07881c90b5e0cec0cb808d00e2002403189c9008e0252038c81b013601c202ac5c32ae2048201cc01901ae09040d9863d008a03441a980a3015e000c19d80ff030602b418b81270d86170ca81891d120a101c03c83530006006406b80af01fe028c19d8183062e09040d9863d015a010402a86c3008a03440939503123e251c065873f1432247448285c302421c7401c839b033a0c7c04c813b01da094415981c10fd500e63eb909d30e900b6c2b819c803301140689207015e00b407f801900ae060cb1e4019808a034490380af005a03fc051833b06a6000c02b81832cfa0c5c42a80c10032049a016c04501a20d4c90380af0006028c19d8057005a1254093402da3fa1f140c380c10106483c15482af005a472c8e2832f04c2220401c404d80960234070804d026502b62ef80c103060d4c09180f1039216bc2d280ac8247028c001833b0245024e19d80368043024c010403b80760082004c0090041021604280208033006401040b98172008205ac0b5004102be11a80af0041029e0108235014d02c605880208147008411a80a2827708d4b83407b80f6008209ac2b1004102860508020826708d4109409b8136008201bc235006d00fe01f8020811302240104087810e008202bc0570041020e11a80830041022e11a808a826308d40bb412d846a27d2003c235000e0082019c033004100ae0158020822f045c010407180e20082094c021046a091a000c001004101be037802080c7018c010412587f60082090c31d0041047e4e08020823b0d7c01041198a0a0082088ce87004104360f5802080b30164010410b93420082084c1290041041ea948020820b2b0c01041038bd60082080c3ed0041015602a8020809f013c01040438086008207cc4db004103de25d802081eb205c01040f394ae0082075d5230041039e2b1802081cb615401040e3aeea0082070c2352be503763a4802081b308d49aa40d38a320082068c52900410336363802081971de4010407d80da01f414340c98042148405d40c78b8601b4024809d1536145c048891d074a1b34a8e942f14d103160de80c5043a00563078014818b06f40fd40bd846a064205dc235066102de075819c81275c2404982950216026c93d916e80771da401d40098ed20022042c769010902d63b48228815f1da413b40a78ed25c62051c76904e902863b480f681371da404d40898ed2261a043c769041d020e3b48130800f1da4003402b8ed200aa038c76902f501be3b481a280c71da433e40598ed21c4a02ac7690de5013e3b4934e80871da44ba403b9afa08a2019c0450a2204aa00fc08d04fd0056228811909f1000e05b81a9000602340f681d503e2005400f80332a1a02d405f823b01a204e431b864b02c600ec55a807f0192085c3c185b506ee0ada01dc6370cfa1d8c0d18679033e02ec044803b0b6a020c038845b263e07e41968054807706e410b8215065a028416f80548067007c00a80b7000602fc09c80b503aa06a401988ad0ec6020c35b93a3289a085c0b1403385d602dc00180b5017e04e40f685010066192c38e80d107de04ac08f809b00ce1ddc87d9153128604bcae6403385c20bac38e80b7000602d405f823b051e034409c81f103da140404684e901361ddc8eb920b2382434c88d89430d1a04bc4768033285204aa00fc6090bf220042b280b7000602fc09c81ed05d6010c006800f024a02ba00ac0b7000602d405f823b000602dc05f8139016a028c0f881d503da06a40468015024e196c15b9709012600ec2d981b7036a55d400f809b22f900ee0f3804b090200ec0ce976106f500ee19e834b22d9005631b819f01361d8c32d970901260a548b79063021603e48524003816e07c40f6808d08320314063809105b200540128003048206cc022803b024e59140b9825300be0136025818d033a041452d403b808a00940018241036607b40d487c503ce0fbc12081b30c7a07c40ea81ed035210640b9804b04a60adc02f856503d206340c285b50d7a09d40ce8a5b2ed21e4c159824d08ed000e02281ed035259f400180d10832006409381e1030205cc02c825303d2017a00cc37d00f10056012803b018a035c063809105b2034405b81f1035203f411b8015009a1e0c00c83c1033a596c0938063081217ac45e806f11ee0bea026c0b703da07c40638091011a0adc06281d503520dd41b583770b6a15ac2b2804f0e0a033200ac03b016e07b40f880c70122023415b80c501ae005416c80d123c643348f891ef23721dac8f980bd22b60134029804709960b7c0439707057e0e9c4a9837300b2049a01dc0b7018a035c1ec802520de00ec07e83dd00b900ee0ea81a900060f6444e81bf00fe182c87f4015816e1c7406281ed002a010c006800f0076038c06c403b899200547398043087a02dc06581fd03da18e434f871d018e03140f881d503520234048803b0366035c90790d5238a034c17084f50436476c909859923e900ee05385b50076) (q (ReplayFast.packedGroup 6 0x60008005008a009c006800b024e0534048804301f9002e019800b007e24641018067052a026c74e400b807e2464476802f292e594c1ec873f01fa04ac0fb8e09007900160008073004e001c0018005004a049c881804500be001c00681d9007205cc0148091047a002c0ce4029801a001c0ec803902e600dc07a891d2a3a140401a8055015201b414e8078804b009c0154005801a001c0ec80050b42177c2e98127004a024402280f512362474988951d00be014c02381dd047a0672012c7f3000e140400681d900520094073873f103a0f640248044804b001c280800d03b2252c9f980c2800b00149808126800b003400381d9008a00bc0128031000a017c09f80388063013c03c4001801a00c42ec8063000100c6032941f001a01a41178001026e0044095810900cd0006032801f283e059400081690062013405c816f10d2049a034c01f283e003431380070ca2569c09b812702ca05a4018807a80cb0034313828b026e01ca031c22f000d009605d80c70049018609a802480b702840124059867e0092015c02b0049002e00580ba80af0e1c05d405581aa0092029c1190175014605d81050049013e43c8024809b040405d404b81ee02ea024d70b0049011e07980ba808703ac012403dac7202ea01dd77f004900e6b3280ba806f106c05d4031893202ea017c619017500b61d1802480530e940124023874e009200fc0d30175007601480ba80370f7c012400987ca0092003c0250012001a00cc62b0ba650f40ce8015024e440ca6a808d14b6012c05e818a802b02ec01280d307360392003c0150236052400c80070252481a00ac02506a60534048801502b6007400d82a104f2007c55c8ad6803b009405d801502aa056c1a9814d0122001c26f80d3006a007401194550109008e8a490f322ea014c04780b3021d00760128353029a024400a815b0c72011c27e859f0b6216bc1b4801d09f613f40238639006e2b5a00ec0bb01a6023403b40158176006401c80148033001c00c805c802b02ec00a80fb000e0c3417e80c5005e025a00ac02501760d4c0a6809102a203bc00e934d002a1864016811d00461cfc1d092d2805b00941a9814d0676006c15080ff0e7e00b2011c0bb000e054c30c8035023a2a6c39f891d09fa17c4a8e843f2a960e1c2364015800e0054186401d8122001c01e8015061a00c400e86270516021c0114015804a0d4c07780e90032105c17e87eb002a0e2201bc5b10b3e1a6401d40238176034c01a8036800f02ec012800d06a60534048800701a600d401192b0806f02048794023804a001c0068353029a008ca2a8048804702ec003800d01a605249034007804a00341a9814d01220cec0038187006e06c400d80db26960234110401b8676061c01b87c5054209e402c85fb0046006a003c025009a0cec0068353029a080c0938007014a010c01b4007800e481a021c33b001a056c0a48043009e0a82026c2672061012606f80b4808f169433d4041809258f201fc125017500f605d80398052481a017c0d3240d00b605d80290c32049c522891f006e251c36180ca8043201c03f88cc8033046c00c860f045e4e3401e4019845e046c480803c8027029c9034011a756049a007c7ed021500360128009805a00640048489024e50f405d805706a60d440b9800d00da060c071805e801b0064004941f0912049ca1e800d0cb60f5c0e5800f0cd619ccae78021005e02c404492a0801f0024a0f801900ae0d4c32d83d70912049c006800f044a1ff2007d41f0cb6072c13183ef287a189c2ec80d9013e010406692a105561ac4bfc8d02801b015c00c802d0022004c007800d03120992017c1390115006e0d581b100d50066039801b00121224004801b0bae0064361817d27d21ff43ed87f7044a09ea00dc00900321b0c09380cd003602ec1d385cb283e099c064835301fa5ccc03f8409117200bc21f8595006e5dbc001827c805f08e4476809b29f5006e13381390125006607e800906a6006c00c8091005e049c68d8073074e507c03f8409117a0184533402f833e050408a401b8012006c0178091007e0e5c01c403f805e02441ef87ed081222e445e93cb280e202c2cb858903a601ca017c01b07be1fb4004802f081222e49e5950700e6102445c93cb1016165c45e94070ace0374004805b2896030424b8167027201f2017c02f073200e6244819c805f058408a401b824e5ccc0394019851e015a004c0570012006406b85df024e03fc066804501a20152004c0390032035c12081b30c7a002409380ad008e079c026803f008e006406b82410366615c0ce86490012049c032809906a6098c31e80ad03ce013402280f5123e251c2e08039038a0344361812101961c7437f869300c601a407a891d12320344155924d0e7e067413185c1051e0344317806f043200bc00d80510be22c7404d402f8d521704068862f06ca0d8c87a8071025e00bc642912505be4872038d17320ba5bf2037d0eb213e4a5c918845912a2066a034c3d92655018e14790e724560aac12d924510ee4d240894047808a006406b803901a2076c023819d055e0d0a023c35306a1002601c801901ae090402280d106a6170ca81891f128e00241c7839b033a011c361812101961c7415a81b30132098c324812d0d2648e487a82ab03364932028c1310866) (ReplayFast.packedGroup 4 0x40028003206100060008005001a02fa001c00104ce0012000c00f000e00040058003019a1e9c01d8957120a03e411880092f05000e0078007000a002c09380030462014443480aa8007009c0078005000e049cad380032206002c4038009002201d401b929b10d2100a008c0010016043407e400b8016019a007c00d00c60012005d41f0009001e002941f00ce001c0068005000206640088023019e03f400d800e800f189c002c001001a0114003800500c20244013800d0299001e07e8045007e24649e58007013600840334007801a004c00080070016049c01187f3271208fc8f640138002011402d80788017009c000949707b20534048802d008a007402c4007838a00060398001000e00343138016800f03f40058007008a00340a2801302364b4c013802f001a053404889d50221004e00f800d028a004a003c00b003e006400980270032002c18680f5123a001c001802508da18aca1e85d32206067400a8126804b03d448e951d003e00dc01c8173004a024401a98450151009601c8173001a02740f04019804e002c18680f5123a003400c846d0072012c0b98231000e052c012809106a202da012c0f5123a54740178035023a044402b873f0e3a10fc56b84fe8017017400680ff028a0102002c1d9000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37243 : (runProg 6 (evenMask 217) (s37243,get4 s37243 0) p37243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h93 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u126 (R Z3208 u94 94) 126) u128 128),Z5789,(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R Z4186 u78 78),(R Z7384 u16 16),(R Z693 u16 16)⟩,⟨(R Z1623 u87 87),(R (R Z4923 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2319 109),(R (R Z5337 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z161,Z3496,(R Z6312 u92 92),Z161⟩,⟨Z971,(R (R Z4382 u23 23) u87 87),(R (R Z7726 u64 64) u128 128),Z971⟩,⟨Z1877,Z5018,Z1877,Z1877⟩,⟨(R u113 Z2519 113),Z5453,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3715,(R Z6901 u16 16),(R Z299 u78 78)⟩,⟨(R u88 Z1246 88),Z4578,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2049,(R Z5123 u78 78),Z2049,Z2049⟩,⟨(R u49 Z2687 49),(R (R Z5548 u23 23) u87 87),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z483,(R Z3980 u78 78),(R Z7175 u16 16),Z483⟩,⟨(R Z1411 u92 92),Z4810,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2205 u122 122),Z5217,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨(R u88 Z2870 88),(R Z5662 u93 93),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z5843,(R u65 Z29 65)⟩,⟨Z774,Z4232,(R (R Z7422 u64 64) u128 128),Z774⟩,⟨Z1748,Z4947,Z1748,Z1748⟩,⟨(R u45 Z2338 45),(R Z5367 u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z186,Z3578,Z6608,Z186⟩,⟨Z1005,(R (R Z4412 u23 23) u87 87),(R (R Z7811 u64 64) u128 128),Z1005⟩,⟨(R u45 Z1905 45),(R Z5063 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2555 113),Z5487,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3762,Z6933,(R Z347 u87 87)⟩,⟨Z1284,Z4652,Z1284,Z1284⟩,⟨Z2065,(R (R Z5143 u78 78) u93 93),Z2065,Z2065⟩,⟨Z2750,(R (R Z5567 u23 23) u87 87),Z2750,Z2750⟩⟩,⟨⟨(R u43 Z519 43),Z4020,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u43 Z519 43)⟩,⟨Z1429,Z4833,Z1429,Z1429⟩,⟨(R u107 Z2229 107),Z5235,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2972 u62 62),(R Z5708 u93 93),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z6037 u16 16),(R u65 Z65 65)⟩,⟨(R Z827 u78 78),Z4312,(R (R Z7500 u64 64) u128 128),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z4973 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2456 u64 64),Z5386,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,Z6742,(R u65 Z226 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4458,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1967,(R Z5084 u78 78),Z1967,Z1967⟩,⟨Z2626,(R (R Z5512 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨(R u88 Z382 88),Z3823,Z7011,(R u88 Z382 88)⟩,⟨(R u30 Z1320 30),(R Z4752 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2087,(R Z5164 u78 78),Z2087,Z2087⟩,⟨Z2789,Z5595,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z558 107),(R Z4079 u93 93),(R Z7304 u16 16),(R u107 Z558 107)⟩,⟨(R u30 Z1520 30),Z4861,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2247 43),(R Z5264 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R Z5732 u93 93),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,Z6152,(R u65 Z117 65)⟩,⟨Z908,Z4341,(R (R Z7611 u64 64) u128 128),Z908⟩,⟨Z1853,Z4999,Z1853,Z1853⟩,⟨(R u49 Z2501 49),(R (R Z5430 u23 23) u87 87),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z268,Z3665,(R (R Z6817 u64 64) u128 128),Z268⟩,⟨(R u88 Z1125 88),(R Z4540 u93 93),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z2006,Z2006⟩,⟨Z2666,(R (R Z5531 u23 23) u87 87),Z2666,Z2666⟩⟩,⟨⟨(R u88 Z399 88),Z3863,Z7076,(R u88 Z399 88)⟩,⟨Z1365,Z4776,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5197 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),Z5616,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z612 u92 92)⟩,⟨Z1578,(R Z4905 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2298 45),Z5302,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3102 u92 92) u122 122),Z5762,(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3232 u64 64),Z5797,(R u1 Z13 1)⟩,⟨(R Z748 u16 16),Z4194,(R Z7388 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z4927,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z5343,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z166,Z3503,(R (R Z6346 u64 64) u128 128),Z166⟩,⟨(R Z985 u87 87),(R (R Z4388 u23 23) u87 87),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z985 u87 87)⟩,⟨Z1883,Z5031,Z1883,Z1883⟩,⟨(R u49 Z2524 49),(R Z5459 u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3722,Z6911,Z309⟩,⟨(R u88 (R Z1250 u87 87) 88),Z4588,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2053,(R Z5128 u78 78),Z2053,Z2053⟩,⟨(R u113 Z2708 113),(R (R Z5553 u23 23) u87 87),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z3992,(R Z7183 u16 16),Z499⟩,⟨Z1417,(R (R (R Z4815 u23 23) u87 87) u93 93),Z1417,Z1417⟩,⟨(R u43 Z2213 43),(R (R Z5222 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2879 88),Z5667,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,Z5857,(R u65 Z34 65)⟩,⟨Z809,(R (R Z4257 u23 23) u87 87),(R (R Z7443 u64 64) u128 128),Z809⟩,⟨Z1769,(R Z4955 u93 93),Z1769,Z1769⟩,⟨(R u109 Z2360 109),(R Z5372 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z190,Z3585,Z6664,Z190⟩,⟨(R u88 Z1021 88),Z4422,Z7820,(R u88 Z1021 88)⟩,⟨(R u109 Z1925 109),(R Z5067 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),Z5495,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3767,(R (R Z6945 u64 64) u128 128),(R Z351 u87 87)⟩,⟨Z1304,Z4690,Z1304,Z1304⟩,⟨Z2069,(R Z5149 u78 78),Z2069,Z2069⟩,⟨(R u126 Z2768 126),(R (R Z5572 u23 23) u87 87),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u43 Z528 43),Z4048,(R (R Z7282 u64 64) u128 128),(R u43 Z528 43)⟩,⟨Z1433,Z4844,Z1433,Z1433⟩,⟨(R u107 Z2234 107),Z5242,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R Z5712 u93 93),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z6072,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4320,(R (R Z7545 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z4978 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5407,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R Z6766 u16 16),(R u65 Z237 65)⟩,⟨Z1095,(R Z4472 u93 93),Z1095,Z1095⟩,⟨Z1981,(R Z5089 u78 78),Z1981,Z1981⟩,⟨Z2646,(R (R Z5517 u23 23) u87 87),Z2646,Z2646⟩⟩,⟨⟨(R u88 Z387 88),Z3830,Z7022,(R u88 Z387 88)⟩,⟨(R u30 Z1324 30),(R Z4759 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2091,(R Z5169 u78 78),Z2091,Z2091⟩,⟨Z2795,(R Z5600 u93 93),Z2795,Z2795⟩⟩,⟨⟨Z579,Z4088,(R Z7315 u16 16),Z579⟩,⟨(R u30 Z1525 30),Z4867,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2251 43),Z5270,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3056,(R Z5740 u93 93),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R (R Z6230 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z926,Z4365,Z7619,Z926⟩,⟨Z1860,(R Z5004 u93 93),Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z5438,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3672,Z6856,Z276⟩,⟨(R u88 Z1134 88),Z4556,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2017,(R (R (R Z5108 u23 23) u78 78) u87 87),Z2017,Z2017⟩,⟨Z2671,(R (R (R Z5535 u23 23) u87 87) u93 93),Z2671,Z2671⟩⟩,⟨⟨Z429,Z3869,(R Z7129 u92 92),Z429⟩,⟨Z1385,(R (R Z4785 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5202,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z5639,Z2840,Z2840⟩⟩,⟨⟨(R Z616 u92 92),(R Z4142 u78 78),(R (R Z7358 u16 16) u92 92),(R Z616 u92 92)⟩,⟨Z1585,(R Z4909 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2306 45),(R (R Z5313 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3117 45),Z5767,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,Z5806,(R u65 Z21 65)⟩,⟨Z752,Z4206,(R (R (R Z7394 u16 16) u64 64) u128 128),Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4933,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2327 109),(R Z5352 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3521,Z6436,Z176⟩,⟨Z991,(R (R Z4400 u23 23) u87 87),(R (R (R Z7762 u64 64) u92 92) u128 128),Z991⟩,⟨Z1887,Z5046,Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z5473,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3737,(R (R Z6922 u16 16) u92 92),(R Z323 u23 23)⟩,⟨Z1255,Z4604,Z1255,Z1255⟩,⟨Z2057,(R Z5133 u78 78),Z2057,Z2057⟩,⟨(R u113 Z2718 113),(R (R Z5558 u23 23) u87 87),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3996 u23 23) u87 87),(R Z7192 u92 92),(R Z506 u78 78)⟩,⟨Z1421,(R (R Z4819 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u43 Z2221 43),(R (R Z5226 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),Z5676,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z5956,(R u1 Z39 1)⟩,⟨Z813,Z4262,Z7462,Z813⟩,⟨Z1774,Z4965,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5376,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3602,(R (R Z6705 u64 64) u128 128),Z194⟩,⟨(R u88 Z1028 88),Z4431,(R (R Z7836 u64 64) u128 128),(R u88 Z1028 88)⟩,⟨Z1943,(R Z5072 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5500,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3789,Z6963,Z357⟩,⟨(R u30 Z1308 30),Z4720,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2079,(R Z5153 u78 78),Z2079,Z2079⟩,⟨(R u126 Z2774 126),(R (R Z5577 u23 23) u87 87),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4060,(R Z7293 u16 16),(R u107 Z542 107)⟩,⟨(R u30 Z1467 30),(R Z4851 u93 93),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2239 107),Z5248,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),(R Z5719 u93 93),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R (R Z6100 u64 64) u128 128),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4325 u93 93),(R (R Z7563 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z4983,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,(R (R Z5421 u23 23) u87 87),Z2483,Z2483⟩⟩,⟨⟨Z249,Z3641,(R Z6774 u16 16),Z249⟩,⟨(R u30 Z1104 30),Z4492,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1989,(R Z5094 u78 78),Z1989,Z1989⟩,⟨Z2652,(R (R Z5522 u23 23) u87 87),Z2652,Z2652⟩⟩,⟨⟨(R u88 Z391 88),Z3847,(R (R Z7033 u64 64) u128 128),(R u88 Z391 88)⟩,⟨Z1341,(R Z4764 u78 78),Z1341,Z1341⟩,⟨Z2095,(R Z5175 u78 78),Z2095,Z2095⟩,⟨Z2816,(R Z5605 u93 93),Z2816,Z2816⟩⟩,⟨⟨Z589,Z4104,(R Z7326 u16 16),Z589⟩,⟨(R u30 Z1533 30),Z4871,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2271 107),Z5281,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z5746 u93 93),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z148,Z3464,(R Z6261 u16 16),Z148⟩,⟨Z932,(R (R Z4372 u23 23) u87 87),(R (R Z7631 u64 64) u128 128),Z932⟩,⟨Z1864,(R Z5008 u93 93),Z1864,Z1864⟩,⟨(R u113 Z2511 113),(R Z5443 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3683,(R (R Z6868 u64 64) u128 128),Z286⟩,⟨(R u88 Z1238 88),Z4563,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2022,(R (R (R Z5112 u23 23) u78 78) u87 87),Z2022,Z2022⟩,⟨Z2675,(R (R (R Z5539 u23 23) u87 87) u93 93),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3881,(R (R Z7151 u64 64) u128 128),Z455⟩,⟨Z1400,Z4793,Z1400,Z1400⟩,⟨Z2175,(R (R Z5208 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2852,Z5647,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z625 45),(R Z4156 u78 78),(R Z7373 u16 16),(R u45 Z625 45)⟩,⟨Z1604,(R Z4913 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2310 45),(R (R (R Z5329 u23 23) u87 87) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3127 u62 62),Z5773,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u128 128),Z5819,(R u65 Z25 65)⟩,⟨Z758,Z4216,(R (R Z7410 u64 64) u128 128),Z758⟩,⟨Z1731,Z4940,Z1731,Z1731⟩,⟨(R u45 Z2331 45),Z5360,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z181,Z3559,(R Z6549 u92 92),Z181⟩,⟨Z998,(R (R Z4404 u23 23) u87 87),Z7798,Z998⟩,⟨(R u45 Z1892 45),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z5480,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z333,Z3758,(R Z6927 u16 16),Z333⟩,⟨Z1276,Z4626,Z1276,Z1276⟩,⟨Z2061,(R (R Z5138 u78 78) u93 93),Z2061,Z2061⟩,⟨(R u113 Z2726 113),(R (R Z5562 u23 23) u87 87),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4008 u93 93),(R Z7238 u92 92),(R Z510 u78 78)⟩,⟨Z1425,(R (R Z4823 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R (R Z5230 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,Z5695,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R Z5992 u92 92),(R u1 Z45 1)⟩,⟨Z823,(R Z4272 u93 93),(R (R Z7478 u64 64) u128 128),Z823⟩,⟨Z1780,(R (R Z4969 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5381,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,Z6723,(R u1 Z206 1)⟩,⟨Z1042,Z4450,(R (R (R Z7842 u64 64) u122 122) u128 128),Z1042⟩,⟨Z1962,(R Z5078 u78 78),Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z5507,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3810,(R (R Z6991 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u30 Z1314 30),(R Z4740 u93 93),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2083,(R Z5158 u78 78),Z2083,Z2083⟩,⟨(R u126 Z2778 126),(R (R Z5583 u23 23) u87 87),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4075,(R Z7299 u16 16),(R u107 Z551 107)⟩,⟨(R u30 Z1472 30),(R Z4856 u93 93),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2243 43),(R Z5259 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R Z5727 u93 93),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,(R Z6132 u92 92),(R u1 Z92 1)⟩,⟨Z904,Z4336,(R Z7593 u92 92),Z904⟩,⟨Z1841,(R Z4991 u93 93),Z1841,Z1841⟩,⟨(R u49 Z2490 49),(R (R Z5425 u23 23) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3654,(R (R Z6792 u64 64) u128 128),Z262⟩,⟨Z1114,(R Z4530 u93 93),Z1114,Z1114⟩,⟨Z1993,(R Z5099 u78 78),Z1993,Z1993⟩,⟨Z2662,(R (R Z5526 u23 23) u87 87),Z2662,Z2662⟩⟩,⟨⟨(R u88 Z395 88),Z3859,(R (R Z7058 u16 16) u92 92),(R u88 Z395 88)⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),Z4769,(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,⟨Z2099,(R Z5189 u78 78),Z2099,Z2099⟩,⟨Z2827,Z5610,Z2827,Z2827⟩⟩,⟨⟨Z593,(R Z4122 u78 78),(R (R Z7330 u16 16) u122 122),Z593⟩,⟨Z1572,Z4879,Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z5289,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3078 u64 64),Z5755,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z157,Z3489,(R (R (R Z6289 u16 16) u64 64) u128 128),Z157⟩,⟨(R Z957 u23 23),(R (R (R Z4378 u23 23) u87 87) u93 93),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z957 u23 23)⟩,⟨Z1873,Z5014,Z1873,Z1873⟩,⟨(R u113 Z2515 113),Z5448,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3707,(R (R Z6880 u64 64) u128 128),(R Z295 u78 78)⟩,⟨(R u88 Z1242 88),Z4573,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2044,(R Z5117 u78 78),Z2044,Z2044⟩,⟨Z2679,(R (R Z5544 u23 23) u87 87),Z2679,Z2679⟩⟩,⟨⟨Z472,Z3885,Z7163,Z472⟩,⟨(R Z1407 u92 92),(R Z4802 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2199,Z5213,Z2199,Z2199⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5655 u93 93),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4170 u78 78),(R Z7378 u16 16),(R u109 Z657 109)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z4917 u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2314 109),(R (R Z5333 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),Z5779,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R (R Z3209 u94 94) u122 122) 126),Z5791,(R u1 Z6 1)⟩,⟨Z724,(R Z4188 u78 78),(R Z7385 u16 16),Z724⟩,⟨(R (R Z1624 u87 87) u93 93),Z4924,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2320 109),(R (R Z5339 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z162,Z3498,Z6332,Z162⟩,⟨Z982,(R (R Z4383 u23 23) u87 87),(R (R (R Z7732 u64 64) u122 122) u128 128),Z982⟩,⟨Z1879,Z5020,Z1879,Z1879⟩,⟨(R u113 Z2520 113),(R Z5455 u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3716,Z6902,Z300⟩,⟨(R u88 Z1247 88),Z4585,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2050,(R Z5124 u78 78),Z2050,Z2050⟩,⟨(R u49 Z2692 49),(R (R Z5550 u23 23) u87 87),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z488,Z3984,(R Z7177 u16 16),Z488⟩,⟨Z1412,Z4812,Z1412,Z1412⟩,⟨(R Z2206 u122 122),Z5218,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨(R u88 Z2873 88),Z5664,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z5853,(R u65 Z30 65)⟩,⟨Z775,Z4236,(R Z7434 u92 92),Z775⟩,⟨Z1754,Z4949,Z1754,Z1754⟩,⟨(R u109 Z2356 109),(R Z5368 u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z187,Z3579,Z6620,Z187⟩,⟨Z1009,(R (R Z4417 u23 23) u87 87),(R (R Z7814 u64 64) u128 128),Z1009⟩,⟨Z1913,(R Z5064 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2558 113),Z5491,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z348,Z3763,Z6935,Z348⟩,⟨Z1296,Z4656,Z1296,Z1296⟩,⟨Z2066,(R (R Z5144 u78 78) u93 93),Z2066,Z2066⟩,⟨(R Z2756 u62 62),(R (R Z5568 u23 23) u87 87),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u43 Z521 43),Z4028,(R (R Z7271 u64 64) u128 128),(R u43 Z521 43)⟩,⟨Z1430,Z4837,Z1430,Z1430⟩,⟨(R u107 Z2230 107),(R Z5236 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R Z5709 u93 93),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z6040 u16 16),(R u65 Z66 65)⟩,⟨(R Z829 u78 78),(R (R Z4314 u23 23) u87 87),(R Z7512 u92 92),(R Z829 u78 78)⟩,⟨(R u43 Z1792 43),(R (R Z4974 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2457 u16 16),Z5389,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R (R Z6747 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),Z4460,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,(R Z5085 u78 78),Z1969,Z1969⟩,⟨Z2628,(R (R Z5513 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨Z383,Z3826,(R (R Z7015 u64 64) u128 128),Z383⟩,⟨Z1321,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1321,Z1321⟩,⟨Z2088,(R Z5165 u78 78),Z2088,Z2088⟩,⟨Z2790,Z5597,Z2790,Z2790⟩⟩,⟨⟨Z559,(R Z4080 u93 93),(R (R Z7305 u16 16) u122 122),Z559⟩,⟨(R u30 Z1521 30),Z4863,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2248 43),(R Z5265 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3047,(R Z5734 u93 93),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z6158,(R u65 Z118 65)⟩,⟨Z920,Z4350,Z7612,Z920⟩,⟨Z1856,Z5001,Z1856,Z1856⟩,⟨(R u49 Z2503 49),Z5431,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z269,Z3668,(R Z6841 u92 92),Z269⟩,⟨Z1128,(R Z4544 u93 93),Z1128,Z1128⟩,⟨Z2008,(R (R (R Z5105 u23 23) u78 78) u87 87),Z2008,Z2008⟩,⟨Z2668,(R (R (R Z5532 u23 23) u87 87) u93 93),Z2668,Z2668⟩⟩,⟨⟨Z401,Z3864,(R (R Z7081 u64 64) u128 128),Z401⟩,⟨Z1368,Z4780,Z1368,Z1368⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5198,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),Z5621,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z613,(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z7354 u16 16) u92 92),Z613⟩,⟨Z1579,(R Z4906 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2299 45),Z5307,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z5763,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z5798,(R u1 Z18 1)⟩,⟨(R Z749 u16 16),Z4195,(R Z7389 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1659 88),Z4928,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2324 109),Z5348,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z167,Z3506,(R (R Z6348 u64 64) u128 128),Z167⟩,⟨Z986,(R (R Z4392 u23 23) u87 87),(R Z7754 u92 92),Z986⟩,⟨Z1884,Z5042,Z1884,Z1884⟩,⟨(R u49 Z2525 49),(R Z5460 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3724,(R Z6917 u16 16),Z315⟩,⟨(R u88 (R Z1251 u87 87) 88),Z4592,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2054,(R Z5130 u78 78),Z2054,Z2054⟩,⟨(R u113 Z2712 113),(R (R Z5554 u23 23) u87 87),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z500,(R (R Z3993 u23 23) u87 87),(R (R Z7186 u16 16) u122 122),Z500⟩,⟨Z1418,(R (R Z4816 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u43 Z2214 43),(R (R Z5223 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2882 88),Z5668,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z5859,Z35⟩,⟨Z810,(R (R Z4258 u23 23) u87 87),(R Z7447 u92 92),Z810⟩,⟨Z1770,Z4960,Z1770,Z1770⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5373,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z191,Z3591,(R (R Z6669 u64 64) u128 128),Z191⟩,⟨(R u88 Z1022 88),(R Z4426 u93 93),(R (R Z7822 u64 64) u128 128),(R u88 Z1022 88)⟩,⟨(R u109 Z1930 109),(R Z5068 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2591 49),Z5496,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3769,Z6951,(R Z352 u87 87)⟩,⟨(R Z1305 u93 93),Z4692,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2076,(R Z5150 u78 78),Z2076,Z2076⟩,⟨(R u126 Z2769 126),(R (R Z5573 u23 23) u87 87),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4050 u78 78),(R (R Z7286 u64 64) u128 128),(R u43 Z530 43)⟩,⟨Z1434,Z4846,Z1434,Z1434⟩,⟨(R u107 Z2236 107),Z5244,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z5713 u93 93),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,Z6084,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4321,Z7552,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z4979,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2476,(R (R Z5418 u23 23) u87 87),Z2476,Z2476⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R (R Z6769 u16 16) u92 92),(R u65 Z239 65)⟩,⟨(R u30 Z1100 30),Z4476,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1982,(R Z5090 u78 78),Z1982,Z1982⟩,⟨Z2647,(R (R Z5518 u23 23) u87 87),Z2647,Z2647⟩⟩,⟨⟨Z388,Z3831,Z7023,Z388⟩,⟨(R u30 Z1325 30),(R Z4760 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2092,(R Z5171 u78 78),Z2092,Z2092⟩,⟨Z2804,(R Z5602 u93 93),Z2804,Z2804⟩⟩,⟨⟨(R Z586 u16 16),Z4092,(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z586 u16 16)⟩,⟨(R u30 Z1527 30),Z4868,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u43 Z2252 43),Z5271,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3061,(R Z5742 u93 93),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z139,Z3460,(R (R Z6232 u64 64) u128 128),Z139⟩,⟨Z927,Z4366,(R (R Z7622 u64 64) u128 128),Z927⟩,⟨Z1861,(R Z5005 u93 93),Z1861,Z1861⟩,⟨(R u113 Z2508 113),Z5439,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3675,Z6857,Z277⟩,⟨(R u88 Z1137 88),Z4560,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2018,(R (R (R Z5109 u23 23) u78 78) u87 87),Z2018,Z2018⟩,⟨Z2672,(R (R (R Z5536 u23 23) u87 87) u93 93),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3870,(R Z7131 u92 92),(R u65 Z434 65)⟩,⟨Z1397,(R Z4788 u93 93),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5204,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z5642,Z2841,Z2841⟩⟩,⟨⟨(R Z617 u92 92),(R Z4144 u78 78),(R (R (R Z7360 u16 16) u92 92) u122 122),(R Z617 u92 92)⟩,⟨Z1588,(R (R Z4910 u78 78) u93 93),Z1588,Z1588⟩,⟨(R u45 Z2307 45),Z5324,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3119 45),Z5768,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,Z5807,(R u65 Z22 65)⟩,⟨Z753,Z4208,(R (R (R Z7396 u16 16) u64 64) u128 128),Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4934,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),Z5353,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z177,Z3524,Z6440,Z177⟩,⟨Z992,(R (R Z4401 u23 23) u87 87),(R (R (R Z7765 u64 64) u92 92) u128 128),Z992⟩,⟨Z1888,Z5048,Z1888,Z1888⟩,⟨(R u49 Z2529 49),Z5476,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3739,(R Z6924 u16 16),Z328⟩,⟨Z1266,Z4608,Z1266,Z1266⟩,⟨Z2058,(R Z5134 u78 78),Z2058,Z2058⟩,⟨(R u113 Z2719 113),(R (R Z5559 u23 23) u87 87),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4000,(R Z7200 u122 122),(R Z507 u78 78)⟩,⟨Z1422,(R (R Z4820 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u43 Z2222 43),(R (R Z5227 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),Z5679,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z5960,(R u1 Z41 1)⟩,⟨Z820,Z4264,Z7468,Z820⟩,⟨Z1775,(R (R Z4966 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5377,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3604,(R (R Z6708 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1031,Z4432,Z7837,Z1031⟩,⟨Z1950,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z5502,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3794,Z6965,Z366⟩,⟨Z1311,(R Z4733 u78 78),Z1311,Z1311⟩,⟨Z2080,(R Z5154 u78 78),Z2080,Z2080⟩,⟨(R u126 Z2775 126),(R (R Z5578 u23 23) u87 87),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4068 u23 23) u87 87),(R Z7294 u16 16),(R u107 Z545 107)⟩,⟨(R u30 Z1468 30),(R Z4852 u93 93),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2240 107),Z5252,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),(R Z5720 u93 93),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R Z6108 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4326 u93 93),Z7583,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z4984,Z1833,Z1833⟩,⟨(R Z2484 u128 128),(R (R Z5422 u23 23) u87 87),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z256,Z3645,(R Z6776 u16 16),Z256⟩,⟨Z1105,Z4496,Z1105,Z1105⟩,⟨Z1990,(R Z5096 u78 78),Z1990,Z1990⟩,⟨Z2659,(R (R Z5523 u23 23) u87 87),Z2659,Z2659⟩⟩,⟨⟨Z392,Z3849,(R (R Z7035 u64 64) u128 128),Z392⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4765 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2096,(R Z5177 u78 78),Z2096,Z2096⟩,⟨Z2818,(R Z5607 u93 93),Z2818,Z2818⟩⟩,⟨⟨(R Z590 u16 16),Z4108,(R Z7327 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1536 30),Z4872,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2272 107),Z5282,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),(R Z5747 u93 93),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z151,Z3465,(R Z6264 u16 16),Z151⟩,⟨Z933,(R (R Z4374 u23 23) u87 87),(R (R (R Z7632 u64 64) u122 122) u128 128),Z933⟩,⟨Z1866,(R Z5011 u93 93),Z1866,Z1866⟩,⟨(R u113 Z2512 113),Z5445,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3684,Z6869,Z289⟩,⟨(R u88 Z1239 88),Z4568,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2029,(R (R (R Z5114 u23 23) u78 78) u87 87),Z2029,Z2029⟩,⟨Z2676,(R (R (R Z5541 u23 23) u87 87) u93 93),Z2676,Z2676⟩⟩,⟨⟨Z459,Z3882,Z7152,Z459⟩,⟨Z1401,(R (R Z4799 u23 23) u87 87),Z1401,Z1401⟩,⟨Z2176,Z5209,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z5651,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4160 u78 78),(R Z7374 u16 16),(R u45 Z627 45)⟩,⟨Z1605,(R Z4914 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R (R Z5330 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z5774,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3262 u128 128),Z5828,(R u65 Z26 65)⟩,⟨Z767,Z4220,Z7412,Z767⟩,⟨Z1742,(R Z4941 u93 93),Z1742,Z1742⟩,⟨(R u45 Z2333 45),(R Z5363 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3560,(R Z6552 u92 92),Z182⟩,⟨Z999,(R (R Z4406 u23 23) u87 87),(R (R Z7802 u64 64) u128 128),Z999⟩,⟨(R u45 Z1898 45),(R Z5060 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2551 113),Z5483,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z335,Z3759,(R Z6929 u16 16),Z335⟩,⟨Z1278,Z4628,Z1278,Z1278⟩,⟨Z2062,(R (R Z5140 u78 78) u93 93),Z2062,Z2062⟩,⟨Z2731,(R (R Z5563 u23 23) u87 87),Z2731,Z2731⟩⟩,⟨⟨(R Z511 u78 78),Z4009,(R Z7246 u122 122),(R Z511 u78 78)⟩,⟨Z1426,(R (R Z4825 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u107 Z2226 107),(R (R Z5231 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,Z5697,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z6012,(R u65 Z62 65)⟩,⟨(R Z824 u78 78),Z4274,(R (R Z7482 u64 64) u128 128),(R Z824 u78 78)⟩,⟨Z1781,(R (R Z4970 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5382,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,Z6724,(R u1 Z213 1)⟩,⟨(R Z1064 u23 23),Z4452,(R (R Z7845 u64 64) u128 128),(R Z1064 u23 23)⟩,⟨Z1964,(R Z5079 u78 78),Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R (R Z5509 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3813,(R Z6995 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨Z1317,Z4745,Z1317,Z1317⟩,⟨Z2084,(R Z5160 u78 78),Z2084,Z2084⟩,⟨(R u126 Z2780 126),(R (R Z5585 u23 23) u87 87),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R Z7301 u16 16),(R u107 Z554 107)⟩,⟨(R u30 Z1473 30),(R Z4858 u93 93),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2244 43),(R Z5260 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),(R Z5728 u93 93),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,Z6140,(R u1 Z100 1)⟩,⟨Z905,Z4337,(R (R (R Z7596 u64 64) u92 92) u128 128),Z905⟩,⟨Z1847,Z4992,Z1847,Z1847⟩,⟨(R u49 Z2491 49),(R (R Z5426 u23 23) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3656,(R (R Z6805 u64 64) u128 128),Z263⟩,⟨(R u30 Z1115 30),(R Z4532 u93 93),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1994,(R Z5101 u78 78),Z1994,Z1994⟩,⟨Z2663,(R (R Z5527 u23 23) u87 87),Z2663,Z2663⟩⟩,⟨⟨(R u88 Z396 88),Z3860,(R Z7060 u16 16),(R u88 Z396 88)⟩,⟨Z1360,(R (R Z4770 u23 23) u87 87),Z1360,Z1360⟩,⟨Z2100,(R Z5191 u78 78),Z2100,Z2100⟩,⟨Z2830,Z5611,Z2830,Z2830⟩⟩,⟨⟨Z602,(R Z4124 u78 78),(R (R (R Z7331 u16 16) u64 64) u128 128),Z602⟩,⟨Z1573,Z4885,Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z5291,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3099 u122 122) u128 128),Z5757,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3491,(R (R (R Z6290 u16 16) u64 64) u128 128),Z158⟩,⟨(R Z959 u23 23),(R (R (R Z4379 u23 23) u87 87) u93 93),Z7707,(R Z959 u23 23)⟩,⟨Z1874,Z5015,Z1874,Z1874⟩,⟨(R u113 Z2516 113),Z5449,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3708,(R (R Z6882 u64 64) u128 128),Z296⟩,⟨(R u88 Z1243 88),Z4574,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2046,(R Z5119 u78 78),Z2046,Z2046⟩,⟨Z2680,(R (R Z5545 u23 23) u87 87),Z2680,Z2680⟩⟩,⟨⟨Z475,Z3886,(R (R Z7169 u64 64) u128 128),Z475⟩,⟨(R Z1408 u92 92),Z4804,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2202 u122 122),Z5214,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5657 u93 93),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4172 u78 78),(R Z7379 u16 16),(R u109 Z659 109)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z4920 u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2315 109),(R (R Z5334 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u126 (R Z3205 u122 122) 126) u128 128),Z5782,(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z5792,(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4192,(R (R Z7386 u16 16) u122 122),(R Z746 u16 16)⟩,⟨Z1625,Z4925,Z1625,Z1625⟩,⟨(R u109 Z2321 109),(R Z5341 u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z164,Z3500,Z6336,Z164⟩,⟨(R Z983 u87 87),(R (R Z4384 u23 23) u87 87),(R Z7742 u92 92),(R Z983 u87 87)⟩,⟨Z1880,Z5023,Z1880,Z1880⟩,⟨(R u113 Z2521 113),(R Z5456 u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3719,Z6906,Z302⟩,⟨(R u88 (R Z1248 u87 87) 88),Z4586,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2051,(R Z5126 u78 78),Z2051,Z2051⟩,⟨(R u49 Z2694 49),(R (R Z5551 u23 23) u87 87),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z489,Z3989,(R (R Z7178 u16 16) u92 92),Z489⟩,⟨Z1415,(R (R Z4813 u23 23) u87 87),Z1415,Z1415⟩,⟨(R u43 Z2210 43),Z5219,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2876 88),Z5665,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,Z5854,(R u65 Z31 65)⟩,⟨Z776,Z4240,Z7436,Z776⟩,⟨Z1755,(R (R Z4952 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u109 Z2357 109),(R Z5369 u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z188,Z3581,(R (R Z6628 u64 64) u128 128),Z188⟩,⟨(R u88 Z1016 88),(R (R Z4418 u23 23) u87 87),(R (R Z7816 u64 64) u128 128),(R u88 Z1016 88)⟩,⟨(R u109 Z1918 109),(R Z5065 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z5493,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3764,Z6940,(R Z349 u87 87)⟩,⟨(R Z1301 u93 93),Z4676,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2067,(R (R Z5145 u78 78) u93 93),Z2067,Z2067⟩,⟨(R Z2759 u62 62),(R (R Z5569 u23 23) u87 87),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),Z4032,(R (R Z7277 u64 64) u128 128),(R u43 Z522 43)⟩,⟨Z1431,(R Z4838 u93 93),Z1431,Z1431⟩,⟨(R u107 Z2232 107),Z5237,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),(R Z5710 u93 93),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z6044,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4316 u23 23) u87 87),(R Z7525 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R (R Z4975 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5393,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,Z6761,(R u65 Z231 65)⟩,⟨(R Z1093 u93 93),Z4468,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1976,(R Z5087 u78 78),Z1976,Z1976⟩,⟨Z2633,(R (R Z5515 u23 23) u87 87),Z2633,Z2633⟩⟩,⟨⟨(R u88 Z385 88),Z3828,Z7016,(R u88 Z385 88)⟩,⟨Z1322,(R Z4755 u78 78),Z1322,Z1322⟩,⟨Z2089,(R Z5167 u78 78),Z2089,Z2089⟩,⟨Z2792,(R Z5598 u93 93),Z2792,Z2792⟩⟩,⟨⟨Z565,Z4082,(R (R (R Z7306 u16 16) u64 64) u128 128),Z565⟩,⟨(R u30 Z1522 30),Z4864,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2249 43),(R Z5267 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3052,(R Z5738 u93 93),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R (R Z6166 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z923,Z4352,(R (R Z7617 u64 64) u128 128),Z923⟩,⟨Z1858,(R Z5002 u93 93),Z1858,Z1858⟩,⟨(R u49 Z2505 49),(R Z5432 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3670,(R (R Z6846 u92 92) u122 122),Z270⟩,⟨Z1131,(R Z4550 u93 93),Z1131,Z1131⟩,⟨Z2012,(R (R (R Z5106 u23 23) u78 78) u87 87),Z2012,Z2012⟩,⟨Z2669,(R (R (R Z5533 u23 23) u87 87) u93 93),Z2669,Z2669⟩⟩,⟨⟨Z406,Z3866,Z7087,Z406⟩,⟨Z1369,Z4781,Z1369,Z1369⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5199,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),Z5622,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7356 u16 16) u92 92),(R Z614 u92 92)⟩,⟨Z1582,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2300 45),Z5309,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),Z5764,(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3235 u64 64),Z5803,(R u65 Z19 65)⟩,⟨Z750,Z4196,(R (R Z7390 u16 16) u122 122),Z750⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z4930,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2325 109),Z5349,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z172,Z3517,(R Z6412 u92 92),Z172⟩,⟨(R Z988 u87 87),(R (R Z4396 u23 23) u87 87),(R Z7756 u92 92),(R Z988 u87 87)⟩,⟨Z1885,Z5043,Z1885,Z1885⟩,⟨(R u49 Z2526 49),(R Z5461 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3733,(R Z6919 u16 16),Z318⟩,⟨(R u88 (R Z1252 u87 87) 88),Z4596,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2055,(R Z5131 u78 78),Z2055,Z2055⟩,⟨(R u113 Z2713 113),(R (R Z5555 u23 23) u87 87),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,(R (R Z3994 u23 23) u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),Z501⟩,⟨Z1419,(R (R Z4817 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2216 43),(R (R (R Z5224 u23 23) u87 87) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u88 Z2885 88),Z5669,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z5861,(R u1 Z36 1)⟩,⟨Z811,(R (R Z4259 u23 23) u87 87),(R (R Z7451 u92 92) u122 122),Z811⟩,⟨Z1771,Z4961,Z1771,Z1771⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5374,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z192,Z3598,Z6680,Z192⟩,⟨Z1025,(R Z4428 u93 93),(R (R Z7826 u64 64) u128 128),Z1025⟩,⟨(R u109 Z1931 109),(R Z5069 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2600,Z5498,Z2600,Z2600⟩⟩,⟨⟨Z353,Z3771,(R (R Z6958 u64 64) u128 128),Z353⟩,⟨(R Z1306 u93 93),Z4696,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2077,(R Z5151 u78 78),Z2077,Z2077⟩,⟨(R u126 Z2771 126),(R (R Z5574 u23 23) u87 87),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4052 u78 78),(R (R Z7289 u64 64) u128 128),(R u43 Z531 43)⟩,⟨Z1435,Z4848,Z1435,Z1435⟩,⟨(R u107 Z2237 107),Z5246,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),(R Z5714 u93 93),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z6092,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4322,(R (R Z7556 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z4980 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2479,(R (R Z5419 u23 23) u87 87),Z2479,Z2479⟩⟩,⟨⟨Z244,Z3637,(R Z6771 u16 16),Z244⟩,⟨Z1101,Z4480,Z1101,Z1101⟩,⟨Z1985,(R (R Z5091 u78 78) u93 93),Z1985,Z1985⟩,⟨Z2648,(R (R Z5520 u23 23) u87 87),Z2648,Z2648⟩⟩,⟨⟨(R u88 Z389 88),Z3842,(R (R Z7026 u64 64) u128 128),(R u88 Z389 88)⟩,⟨(R u30 Z1326 30),(R Z4761 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2093,(R Z5172 u78 78),Z2093,Z2093⟩,⟨(R Z2813 u23 23),(R Z5603 u93 93),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),Z4096,(R (R Z7322 u16 16) u92 92),(R Z587 u16 16)⟩,⟨(R u30 Z1530 30),Z4869,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2269 107),Z5272,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R Z5743 u93 93),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z141,Z3462,(R (R Z6254 u16 16) u92 92),Z141⟩,⟨Z930,Z4368,(R (R Z7626 u64 64) u128 128),Z930⟩,⟨Z1862,(R Z5006 u93 93),Z1862,Z1862⟩,⟨(R u113 Z2509 113),Z5440,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3680,Z6858,Z283⟩,⟨Z1140,Z4561,Z1140,Z1140⟩,⟨Z2020,(R (R (R Z5110 u23 23) u78 78) u87 87),Z2020,Z2020⟩,⟨Z2673,(R (R (R Z5537 u23 23) u87 87) u93 93),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R (R Z7135 u92 92) u122 122),(R u65 Z437 65)⟩,⟨Z1398,Z4789,Z1398,Z1398⟩,⟨Z2155,Z5205,Z2155,Z2155⟩,⟨Z2843,Z5644,Z2843,Z2843⟩⟩,⟨⟨Z618,(R Z4150 u78 78),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z618⟩,⟨Z1591,(R Z4911 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R (R Z5327 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3121 45),Z5769,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3258 u128 128),Z5808,(R u65 Z23 65)⟩,⟨Z755,(R Z4212 u93 93),(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4936,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2329,Z5355,Z2329,Z2329⟩⟩,⟨⟨Z178,Z3553,(R (R Z6446 u64 64) u128 128),Z178⟩,⟨Z993,(R (R Z4402 u23 23) u87 87),(R (R (R Z7767 u64 64) u92 92) u128 128),Z993⟩,⟨Z1889,(R Z5057 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z5477,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z330,Z3741,(R Z6925 u16 16),Z330⟩,⟨Z1267,Z4620,Z1267,Z1267⟩,⟨Z2059,(R Z5135 u78 78),Z2059,Z2059⟩,⟨(R u113 Z2720 113),(R (R Z5560 u23 23) u87 87),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4004,(R (R Z7201 u64 64) u128 128),(R Z508 u78 78)⟩,⟨Z1423,(R (R Z4821 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u43 Z2223 43),(R (R Z5228 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z5684,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z5972,(R u1 Z42 1)⟩,⟨Z821,Z4268,Z7474,Z821⟩,⟨Z1778,(R (R Z4967 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5378,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3606,(R Z6715 u16 16),(R u1 Z200 1)⟩,⟨(R u88 Z1034 88),Z4440,(R (R Z7839 u64 64) u128 128),(R u88 Z1034 88)⟩,⟨Z1956,(R Z5076 u78 78),Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z5503,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3799,Z6967,(R Z375 u16 16)⟩,⟨(R u30 Z1312 30),Z4734,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2081,(R Z5156 u78 78),Z2081,Z2081⟩,⟨Z2776,(R (R Z5580 u23 23) u87 87),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z547 107),Z4072,(R Z7296 u16 16),(R u107 Z547 107)⟩,⟨(R u30 Z1470 30),(R Z4854 u93 93),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2241 107),Z5255,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),(R Z5721 u93 93),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,Z6112,(R u1 Z90 1)⟩,⟨Z883,Z4333,(R (R Z7587 u64 64) u128 128),Z883⟩,⟨Z1837,Z4987,Z1837,Z1837⟩,⟨(R Z2485 u128 128),(R (R Z5423 u23 23) u87 87),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z258,Z3652,(R (R (R Z6778 u16 16) u64 64) u128 128),Z258⟩,⟨(R u30 Z1112 30),Z4512,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1991,(R Z5097 u78 78),Z1991,Z1991⟩,⟨Z2660,(R (R Z5524 u23 23) u87 87),Z2660,Z2660⟩⟩,⟨⟨(R u88 Z393 88),Z3854,(R (R (R Z7036 u64 64) u122 122) u128 128),(R u88 Z393 88)⟩,⟨(R (R (R Z1355 u92 92) u94 94) u122 122),(R Z4767 u78 78),(R (R (R Z1355 u92 92) u94 94) u122 122),(R (R (R Z1355 u92 92) u94 94) u122 122)⟩,⟨Z2097,(R Z5182 u78 78),Z2097,Z2097⟩,⟨Z2819,Z5608,Z2819,Z2819⟩⟩,⟨⟨(R Z591 u16 16),Z4112,(R Z7328 u16 16),(R Z591 u16 16)⟩,⟨(R (R u30 Z1541 30) u62 62),Z4873,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u107 Z2273 107),Z5284,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3076,(R Z5751 u93 93),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z152,Z3467,(R Z6273 u16 16),Z152⟩,⟨Z934,(R (R Z4376 u23 23) u87 87),(R Z7691 u92 92),Z934⟩,⟨Z1867,Z5012,Z1867,Z1867⟩,⟨(R u113 Z2513 113),Z5446,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3686,(R (R Z6873 u64 64) u128 128),Z292⟩,⟨(R u88 Z1240 88),Z4570,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2032,(R Z5115 u78 78),Z2032,Z2032⟩,⟨Z2677,(R (R Z5542 u23 23) u87 87),Z2677,Z2677⟩⟩,⟨⟨Z466,Z3883,Z7158,Z466⟩,⟨Z1403,Z4800,Z1403,Z1403⟩,⟨Z2177,Z5210,Z2177,Z2177⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z5653 u93 93),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4166 u78 78),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z628 45)⟩,⟨Z1608,(R Z4915 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R (R Z5331 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z5775,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3263,Z5839,(R u65 Z27 65)⟩,⟨Z772,Z4224,Z7417,Z772⟩,⟨Z1743,Z4942,Z1743,Z1743⟩,⟨(R u45 Z2334 45),(R Z5364 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z184,Z3572,(R (R (R Z6566 u64 64) u92 92) u128 128),Z184⟩,⟨Z1003,(R (R Z4408 u23 23) u87 87),Z7803,Z1003⟩,⟨(R u45 Z1899 45),(R Z5061 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2552 113),Z5484,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3760,(R (R Z6930 u16 16) u122 122),Z341⟩,⟨Z1279,Z4632,Z1279,Z1279⟩,⟨Z2063,(R (R Z5141 u78 78) u93 93),Z2063,Z2063⟩,⟨Z2734,(R (R Z5565 u23 23) u87 87),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4012,(R (R Z7247 u64 64) u128 128),Z512⟩,⟨Z1427,Z4826,Z1427,Z1427⟩,⟨(R u107 Z2227 107),(R (R Z5232 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2962,Z5699,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R (R Z6025 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z825 u78 78),Z4292,(R (R Z7485 u64 64) u128 128),(R Z825 u78 78)⟩,⟨Z1782,(R (R Z4971 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5383,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z6725,(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),Z4454,(R (R Z7847 u64 64) u128 128),(R Z1065 u23 23)⟩,⟨Z1965,(R Z5082 u78 78),Z1965,Z1965⟩,⟨(R u113 Z2616 113),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3816,(R (R (R Z7000 u64 64) u92 92) u128 128),Z380⟩,⟨(R u30 Z1318 30),Z4747,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2085,(R Z5161 u78 78),Z2085,Z2085⟩,⟨Z2783,(R Z5587 u93 93),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z556 107),(R Z4077 u93 93),(R Z7302 u16 16),(R u107 Z556 107)⟩,⟨Z1477,Z4859,Z1477,Z1477⟩,⟨(R u43 Z2245 43),(R Z5261 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z5729 u93 93),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3436,Z6145,(R u1 Z104 1)⟩,⟨Z906,Z4338,Z7607,Z906⟩,⟨Z1849,Z4996,Z1849,Z1849⟩,⟨(R u49 Z2495 49),(R (R Z5427 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z265,Z3660,(R Z6808 u92 92),Z265⟩,⟨(R u88 Z1122 88),(R Z4534 u93 93),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1995,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1995,Z1995⟩,⟨Z2664,(R (R Z5528 u23 23) u87 87),Z2664,Z2664⟩⟩,⟨⟨Z397,Z3861,(R Z7062 u16 16),Z397⟩,⟨Z1361,Z4772,Z1361,Z1361⟩,⟨Z2101,(R (R Z5194 u23 23) u87 87),Z2101,Z2101⟩,⟨Z2834,Z5612,Z2834,Z2834⟩⟩,⟨⟨Z604,(R Z4128 u78 78),(R (R Z7343 u16 16) u92 92),Z604⟩,⟨Z1575,Z4888,Z1575,Z1575⟩,⟨(R u107 Z2277 107),Z5299,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),Z5760,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R (R (R Z6292 u16 16) u64 64) u128 128),Z159⟩,⟨Z960,(R (R (R Z4380 u23 23) u87 87) u93 93),(R (R Z7711 u64 64) u128 128),Z960⟩,⟨Z1875,Z5016,Z1875,Z1875⟩,⟨(R u113 Z2517 113),Z5450,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3710,Z6895,(R Z297 u78 78)⟩,⟨(R u88 Z1244 88),Z4575,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2047,(R Z5121 u78 78),Z2047,Z2047⟩,⟨Z2681,(R (R Z5546 u23 23) u87 87),Z2681,Z2681⟩⟩,⟨⟨Z477,Z3976,(R (R Z7171 u64 64) u128 128),Z477⟩,⟨(R Z1409 u92 92),Z4808,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,Z5215,Z2203,Z2203⟩,⟨Z2867,(R Z5658 u93 93),Z2867,Z2867⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4176 u78 78),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1621 u93 93),Z4921,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2316 109),(R (R Z5335 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128),Z5785,(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3211,Z5796,(R u1 Z12 1)⟩,⟨(R Z747 u16 16),Z4193,(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u30 Z1626 30),(R Z4926 u93 93),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2322 109),Z5342,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3501,Z6340,Z165⟩,⟨(R Z984 u87 87),(R (R Z4386 u23 23) u87 87),(R Z7744 u92 92),(R Z984 u87 87)⟩,⟨Z1882,Z5029,Z1882,Z1882⟩,⟨(R u49 Z2523 49),(R Z5458 u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3721,(R Z6907 u92 92),Z305⟩,⟨(R u88 (R Z1249 u87 87) 88),Z4587,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2052,(R (R Z5127 u78 78) u93 93),Z2052,Z2052⟩,⟨(R u49 Z2700 49),(R (R Z5552 u23 23) u87 87),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z495,Z3990,(R Z7181 u16 16),Z495⟩,⟨Z1416,(R (R Z4814 u23 23) u87 87),Z1416,Z1416⟩,⟨(R u43 Z2212 43),Z5221,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z5666,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z5856,(R u65 Z32 65)⟩,⟨Z808,Z4252,(R Z7442 u122 122),Z808⟩,⟨Z1768,Z4954,Z1768,Z1768⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5370 u93 93),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z189,Z3582,Z6662,Z189⟩,⟨Z1019,(R (R Z4420 u23 23) u87 87),Z7819,Z1019⟩,⟨(R u109 Z1924 109),(R Z5066 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z5494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3765,Z6942,(R Z350 u87 87)⟩,⟨(R Z1302 u93 93),Z4680,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2068,(R (R Z5147 u78 78) u93 93),Z2068,Z2068⟩,⟨(R u126 Z2762 126),(R (R Z5571 u23 23) u87 87),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4036,Z7280,(R u43 Z525 43)⟩,⟨Z1432,Z4839,Z1432,Z1432⟩,⟨(R u107 Z2233 107),Z5241,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3005 43),(R Z5711 u93 93),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R Z6064 u92 92),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4318,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,(R (R Z4976 u23 23) u87 87),Z1807,Z1807⟩,⟨(R (R Z2459 u16 16) u64 64),Z5404,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z6764 u16 16),(R u65 Z232 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4470 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1979,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1979,Z1979⟩,⟨Z2645,(R (R Z5516 u23 23) u87 87),Z2645,Z2645⟩⟩,⟨⟨Z386,Z3829,(R (R Z7021 u64 64) u128 128),Z386⟩,⟨Z1323,(R (R Z4757 u78 78) u93 93),Z1323,Z1323⟩,⟨Z2090,(R Z5168 u78 78),Z2090,Z2090⟩,⟨Z2793,(R Z5599 u93 93),Z2793,Z2793⟩⟩,⟨⟨Z573,Z4084,(R (R Z7310 u16 16) u92 92),Z573⟩,⟨(R u30 Z1524 30),Z4865,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2250 43),Z5269,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3054,(R Z5739 u93 93),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,(R (R Z6168 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z924,Z4357,Z7618,Z924⟩,⟨Z1859,(R Z5003 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z5435,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3671,(R (R (R Z6847 u64 64) u92 92) u128 128),Z272⟩,⟨(R u88 Z1133 88),(R Z4552 u93 93),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2015,(R (R (R Z5107 u23 23) u78 78) u87 87),Z2015,Z2015⟩,⟨Z2670,(R (R (R Z5534 u23 23) u87 87) u93 93),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7102,(R u1 Z414 1)⟩,⟨Z1383,Z4783,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5200,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),Z5624,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4140 u78 78),(R (R Z7357 u16 16) u92 92),(R Z615 u92 92)⟩,⟨Z1584,(R Z4908 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2301 45),Z5311,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z5765,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3236 u64 64),Z5804,(R u65 Z20 65)⟩,⟨Z751,(R (R Z4200 u23 23) u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4931,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2326 109),Z5351,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3519,Z6432,Z175⟩,⟨Z989,(R (R Z4398 u23 23) u87 87),(R (R (R Z7758 u64 64) u92 92) u128 128),Z989⟩,⟨Z1886,Z5044,Z1886,Z1886⟩,⟨(R u49 Z2527 49),(R Z5463 u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z322,Z3735,(R Z6921 u16 16),Z322⟩,⟨Z1254,Z4600,Z1254,Z1254⟩,⟨Z2056,(R Z5132 u78 78),Z2056,Z2056⟩,⟨(R u113 Z2714 113),(R (R Z5556 u23 23) u87 87),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,(R (R Z3995 u23 23) u87 87),Z7191,Z505⟩,⟨Z1420,(R (R Z4818 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2218 43),(R (R Z5225 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2898 49),Z5671,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z5863,(R u1 Z38 1)⟩,⟨Z812,(R (R Z4260 u23 23) u87 87),(R (R (R Z7452 u64 64) u92 92) u128 128),Z812⟩,⟨Z1772,Z4963,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5375,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z193,Z3599,(R (R Z6700 u64 64) u128 128),Z193⟩,⟨(R u88 Z1027 88),Z4430,(R (R Z7829 u64 64) u128 128),(R u88 Z1027 88)⟩,⟨Z1939,(R Z5070 u78 78),Z1939,Z1939⟩,⟨(R u113 Z2602 113),Z5499,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3773,Z6960,Z354⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨Z2078,(R Z5152 u78 78),Z2078,Z2078⟩,⟨Z2773,(R (R Z5576 u23 23) u87 87),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z532 43),Z4056,(R (R Z7291 u64 64) u128 128),(R u43 Z532 43)⟩,⟨Z1439,(R Z4850 u93 93),Z1439,Z1439⟩,⟨(R u107 Z2238 107),(R Z5247 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),(R Z5716 u93 93),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z87,Z3399,(R (R Z6098 u64 64) u128 128),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4324,(R (R Z7560 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z4981,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2482 u128 128),(R (R (R Z5420 u23 23) u87 87) u93 93),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z247,Z3639,(R Z6772 u16 16),Z247⟩,⟨(R u30 Z1103 30),Z4484,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1988,(R Z5093 u78 78),Z1988,Z1988⟩,⟨Z2651,(R (R (R Z5521 u23 23) u87 87) u93 93),Z2651,Z2651⟩⟩,⟨⟨Z390,Z3845,(R (R Z7030 u64 64) u128 128),Z390⟩,⟨Z1327,(R Z4763 u78 78),Z1327,Z1327⟩,⟨Z2094,(R Z5173 u78 78),Z2094,Z2094⟩,⟨Z2815,(R Z5604 u93 93),Z2815,Z2815⟩⟩,⟨⟨(R Z588 u16 16),Z4100,(R Z7325 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1531 30),Z4870,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2270 107),Z5276,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z5744 u93 93),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3463,(R (R Z6256 u16 16) u92 92),Z146⟩,⟨Z931,(R (R Z4370 u23 23) u87 87),(R (R Z7629 u64 64) u128 128),Z931⟩,⟨Z1863,(R Z5007 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2510 113),Z5442,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3682,(R (R Z6862 u64 64) u128 128),Z285⟩,⟨(R Z1146 u94 94),Z4562,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2021,(R (R (R Z5111 u23 23) u78 78) u87 87),Z2021,Z2021⟩,⟨Z2674,(R (R (R Z5538 u23 23) u87 87) u93 93),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7149,(R u65 Z440 65)⟩,⟨Z1399,Z4790,Z1399,Z1399⟩,⟨Z2173,Z5207,Z2173,Z2173⟩,⟨Z2846,Z5646,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z622 45),(R Z4152 u78 78),(R Z7372 u16 16),(R u45 Z622 45)⟩,⟨(R Z1594 u23 23),(R Z4912 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2309 45),(R (R Z5328 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3125 45),Z5770,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3260 u128 128),Z5818,(R u65 Z24 65)⟩,⟨Z756,Z4214,Z7405,Z756⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4938 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),Z5358,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z180,Z3555,(R (R Z6448 u64 64) u128 128),Z180⟩,⟨Z997,(R (R Z4403 u23 23) u87 87),Z7797,Z997⟩,⟨Z1890,(R Z5058 u78 78),Z1890,Z1890⟩,⟨(R u49 Z2532 49),Z5478,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3756,(R Z6926 u16 16),Z331⟩,⟨Z1275,Z4624,Z1275,Z1275⟩,⟨Z2060,(R Z5137 u78 78),Z2060,Z2060⟩,⟨(R u113 Z2725 113),(R (R Z5561 u23 23) u87 87),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z509,(R Z4006 u93 93),(R (R Z7226 u64 64) u128 128),Z509⟩,⟨Z1424,(R (R Z4822 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u43 Z2224 43),(R (R Z5229 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2942 u122 122),Z5693,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,Z5980,(R u1 Z44 1)⟩,⟨Z822,(R Z4270 u93 93),Z7475,Z822⟩,⟨Z1779,(R (R (R Z4968 u23 23) u87 87) u93 93),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5379,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R Z6721 u92 92),(R u1 Z201 1)⟩,⟨(R Z1039 u92 92),Z4448,(R (R Z7841 u64 64) u128 128),(R Z1039 u92 92)⟩,⟨Z1961,(R (R Z5077 u78 78) u93 93),Z1961,Z1961⟩,⟨(R u113 Z2612 113),Z5505,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3800,(R (R Z6970 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 Z1313 30),(R (R Z4737 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2082,(R Z5157 u78 78),Z2082,Z2082⟩,⟨(R u126 Z2777 126),(R (R Z5581 u23 23) u87 87),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4073,(R (R Z7297 u16 16) u92 92),(R u107 Z548 107)⟩,⟨(R u30 Z1471 30),(R Z4855 u93 93),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2242,(R Z5258 u93 93),Z2242,Z2242⟩,⟨(R u107 Z3035 107),(R Z5724 u93 93),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,Z6120,(R u1 Z91 1)⟩,⟨Z894,Z4334,(R Z7589 u92 92),Z894⟩,⟨Z1838,Z4990,Z1838,Z1838⟩,⟨(R Z2486 u128 128),(R (R Z5424 u23 23) u87 87),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z261,Z3653,(R Z6783 u92 92),Z261⟩,⟨(R u30 Z1113 30),(R Z4521 u93 93),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1992,(R Z5098 u78 78),Z1992,Z1992⟩,⟨Z2661,(R (R Z5525 u23 23) u87 87),Z2661,Z2661⟩⟩,⟨⟨Z394,Z3858,(R Z7053 u16 16),Z394⟩,⟨(R (R (R Z1356 u92 92) u94 94) u122 122),Z4768,(R (R (R Z1356 u92 92) u94 94) u122 122),(R (R (R Z1356 u92 92) u94 94) u122 122)⟩,⟨Z2098,(R Z5187 u78 78),Z2098,Z2098⟩,⟨Z2821,Z5609,Z2821,Z2821⟩⟩,⟨⟨Z592,Z4120,(R Z7329 u16 16),Z592⟩,⟨(R (R u30 Z1544 30) u62 62),Z4876,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u107 Z2274 107),Z5288,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3077 u64 64),Z5753,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z154,Z3488,(R Z6274 u16 16),Z154⟩,⟨Z936,(R (R (R Z4377 u23 23) u87 87) u93 93),(R (R Z7695 u92 92) u122 122),Z936⟩,⟨Z1869,Z5013,Z1869,Z1869⟩,⟨(R u113 Z2514 113),Z5447,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3688,(R (R Z6877 u64 64) u128 128),(R Z294 u78 78)⟩,⟨(R u88 Z1241 88),Z4572,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2043,(R (R Z5116 u78 78) u93 93),Z2043,Z2043⟩,⟨Z2678,(R (R Z5543 u23 23) u87 87),Z2678,Z2678⟩⟩,⟨⟨Z471,Z3884,(R (R Z7162 u64 64) u128 128),Z471⟩,⟨Z1404,Z4801,Z1404,Z1404⟩,⟨Z2178,(R Z5211 u93 93),Z2178,Z2178⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5654 u93 93),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4168 u78 78),(R Z7377 u16 16),(R u45 Z634 45)⟩,⟨Z1617,(R Z4916 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2313 109),(R (R Z5332 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z5778,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z5842,(R u65 Z28 65)⟩,⟨Z773,Z4230,Z7419,Z773⟩,⟨Z1744,Z4946,Z1744,Z1744⟩,⟨(R u45 Z2336 45),(R Z5365 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z185,Z3575,Z6605,Z185⟩,⟨Z1004,(R (R Z4410 u23 23) u87 87),(R (R Z7807 u64 64) u128 128),Z1004⟩,⟨(R u45 Z1904 45),(R (R Z5062 u78 78) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2554 113),Z5485,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z344,Z3761,(R (R (R Z6931 u16 16) u64 64) u128 128),Z344⟩,⟨Z1283,Z4648,Z1283,Z1283⟩,⟨Z2064,(R (R Z5142 u78 78) u93 93),Z2064,Z2064⟩,⟨Z2746,(R (R Z5566 u23 23) u87 87),Z2746,Z2746⟩⟩,⟨⟨(R u43 Z516 43),Z4016,(R (R Z7255 u92 92) u122 122),(R u43 Z516 43)⟩,⟨Z1428,(R Z4827 u93 93),Z1428,Z1428⟩,⟨(R u107 Z2228 107),(R (R Z5234 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2968 u62 62),Z5701,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R (R Z6026 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z826 u78 78),Z4296,(R (R (R Z7488 u64 64) u122 122) u128 128),(R Z826 u78 78)⟩,⟨Z1784,(R (R Z4972 u23 23) u87 87),Z1784,Z1784⟩,⟨Z2435,Z5384,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R (R Z6730 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4456,(R (R (R Z7851 u64 64) u122 122) u128 128),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1966,(R Z5083 u78 78),Z1966,Z1966⟩,⟨(R u113 Z2617 113),(R (R Z5511 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z381,Z3822,Z7009,Z381⟩,⟨(R u30 Z1319 30),(R Z4751 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2086,(R Z5162 u78 78),Z2086,Z2086⟩,⟨Z2787,Z5588,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R Z4078 u93 93),(R Z7303 u16 16),(R u107 Z557 107)⟩,⟨Z1492,Z4860,Z1492,Z1492⟩,⟨(R u43 Z2246 43),(R Z5262 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),(R Z5731 u93 93),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z6148,(R u65 Z115 65)⟩,⟨Z907,Z4340,(R Z7610 u122 122),Z907⟩,⟨Z1850,Z4997,Z1850,Z1850⟩,⟨(R u49 Z2499 49),(R (R Z5428 u23 23) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3661,Z6812,Z267⟩,⟨(R u88 Z1124 88),(R Z4536 u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1996,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1996,Z1996⟩,⟨Z2665,(R (R Z5529 u23 23) u87 87),Z2665,Z2665⟩⟩,⟨⟨(R u88 Z398 88),Z3862,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u88 Z398 88)⟩,⟨Z1362,(R Z4773 u93 93),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5196,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),Z5613,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z606,(R Z4130 u78 78),(R (R Z7351 u16 16) u122 122),Z606⟩,⟨Z1576,(R Z4904 u78 78),Z1576,Z1576⟩,⟨(R u107 Z2278 107),Z5300,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),Z5761,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3495,Z6300,Z160⟩,⟨Z970,(R (R Z4381 u23 23) u87 87),(R (R Z7722 u64 64) u128 128),Z970⟩,⟨Z1876,Z5017,Z1876,Z1876⟩,⟨(R u113 Z2518 113),Z5451,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3712,(R (R Z6900 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R u88 Z1245 88),Z4576,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2048,(R Z5122 u78 78),Z2048,Z2048⟩,⟨(R u49 Z2682 49),(R (R Z5547 u23 23) u87 87),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,(R Z3978 u78 78),(R Z7173 u16 16),Z478⟩,⟨(R Z1410 u92 92),Z4809,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2204 u122 122),Z5216,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z2869,(R Z5660 u93 93),Z2869,Z2869⟩⟩,⟨⟨(R u30 Z688 30),(R Z4178 u78 78),(R Z7383 u16 16),(R u30 Z688 30)⟩,⟨(R (R Z1622 u87 87) u93 93),Z4922,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2317 109),(R (R Z5336 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128),Z5787,(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37243 ok37243)
