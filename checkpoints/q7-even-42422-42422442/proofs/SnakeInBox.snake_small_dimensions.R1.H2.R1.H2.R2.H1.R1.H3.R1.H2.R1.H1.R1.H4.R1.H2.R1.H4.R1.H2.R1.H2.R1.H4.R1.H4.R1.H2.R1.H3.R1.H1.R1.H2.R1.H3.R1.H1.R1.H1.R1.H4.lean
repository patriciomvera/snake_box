import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 7010501416418004992014) (lf 57349)) (node (lf 97318121824421) (lf 1080973874818842696) (lf 7231979457584931782704) (lf 97318121824421)) (node (lf 40136939708425) (lf 1080956277062221864) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 950356287525617672) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 3522875) (lf 104465013653546) (lf 92918464454789)) (node (lf 62125695688745) (lf 1008893187614048286) (lf 1153049060707205182) (lf 62125695688745)) (node (lf 100949364644900102929432590) (lf 918839882200645678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 116009483075620) (lf 1925227) (lf 1925227))) (node (node (lf 1243006692703223812) (lf 3457393) (lf 17181868148) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 1135039057157390448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 9150449853951027707962) (lf 729159) (lf 729159)) (node (lf 141303419363505) (lf 1071972722139840568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 855775192826740774) (lf 10551960965571011592206)) (node (lf 35738356146207) (lf 8265060162915189489688) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 8265069196502723313736) (lf 2056403) (lf 2056403)) (node (lf 13872496542763149099064) (lf 6272631650169745866760) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3244303) (lf 828740400788733966) (lf 1597587)) (node (lf 128104984289417) (lf 13691543628) (lf 1153049059767681072) (lf 128104984289417)) (node (lf 114912455614601) (lf 9150422822457658785832) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 14966439950) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3375433) (lf 130853695766576) (lf 1269899)) (node (lf 1080969475564830864) (lf 109960827043886) (lf 1153051260938453072) (lf 1080969475564830864)) (node (lf 62128917192783) (lf 1135030259721961518) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 1044951123167608870) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745045) (lf 3187075) (lf 8781415881189735350308) (lf 1745045)) (node (lf 12953526455) (lf 7822176175558769311768) (lf 12953526455) (lf 12953526455)) (node (lf 1827015) (lf 9298086856935755857978) (lf 1827015) (lf 1827015)) (node (lf 9445818463007429755056) (lf 17181597756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351843) (lf 138551552344110) (lf 8781442906086034505770) (lf 1351843)) (node (lf 35738356260921) (lf 9298275989428408090648) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843421) (lf 138551887888456) (lf 1843421) (lf 1843421)) (node (lf 9445854497302006923448) (lf 7674611221371986198536) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1153014973027663892) (lf 13221666949)) (node (lf 7315267627) (lf 1135030259721961507) (lf 8707746009480191049784) (lf 7315267627)) (node (lf 7181295691) (lf 8265060171711282511912) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 116008409333780) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3473749) (lf 12751192124) (lf 9961593105863866925062)) (node (lf 16443138213) (lf 1135009370343440442) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556937) (lf 9298023804341949300790) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135039063399366860) (lf 1071979318270083114) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12282159239) (lf 123158389719136) (lf 882795691481989156) (lf 12282159239)) (node (lf 136902151184553) (lf 7527091320773662916632) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973286937) (lf 8265042170506912530496) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 1062977070374420584) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88859811120685952352403462) (lf 918836589504331834) (lf 1098971775351881770) (lf 88859811120685952352403462)) (node (lf 140750441922736) (lf 7084387480700872769566) (lf 140750441922736) (lf 140750441922736)) (node (lf 1585320401457348696) (lf 116562057658446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 936823494652952584) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3375405) (lf 130852890460196) (lf 13356032135)) (node (lf 61026184060943) (lf 711652313672171544) (lf 1071971067906097212) (lf 61026184060943)) (node (lf 14027432139) (lf 9298275998224501112872) (lf 14027432139) (lf 14027432139)) (node (lf 128108608430249) (lf 14161526846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 3539297) (lf 127556503011396) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 927853683088670796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679955) (lf 8855392018564662329398) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 140752455073840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595987) (lf 10939990040) (lf 1153035864822644772) (lf 2080595987)) (node (lf 138001260109995) (lf 7822284261949826400280) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 9298113881832055013440) (lf 761883) (lf 761883)) (node (lf 8121147495) (lf 8781289765007005958152) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786663433) (lf 954868685058244672) (lf 8781713122063677227050) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 112160789856286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 141304224751809) (lf 1153049057083326472) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 747675607495917582) (lf 1106053)) (node (lf 101716705222823) (lf 13423108168) (lf 9002866888664269963312) (lf 101716705222823)) (node (lf 44535120437257) (lf 7084369471799921393704) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1004403881100640264) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3440961) (lf 129753781469226) (lf 110512261177481)) (node (lf 7583834161) (lf 10604380190) (lf 8707800059272789360708) (lf 7583834161)) (node (lf 113813078204559) (lf 12885426222) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 1004417077119418404) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876947) (lf 3195253) (lf 747687702123823140) (lf 10268876947)) (node (lf 35737953558553) (lf 6198817661073102192664) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 7600959380553625829434) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 116011630624828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 86441664369572064459407374) (lf 878301994170105896) (lf 1153029267886997542) (lf 86441664369572064459407374)) (node (lf 34638307647519) (lf 8855364980474223640600) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 8265096218100487585864) (lf 2056347) (lf 2056347)) (node (lf 141303956283625) (lf 7231862342004387381256) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 1044913185855340558) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 1080977173353726030) (lf 1153055656837546032) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 7822284270745919422504) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1004396184921784334) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3375437) (lf 104465550524466) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 136349106503726) (lf 9003074085033454960744) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 16912449582) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 1071979318001647654) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691192343) (lf 3416479) (lf 7010555471708161441828) (lf 3691192343)) (node (lf 106115288719529) (lf 92369177608216) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 116560715481146) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 1071979319612260414) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 918834384642424867) (lf 1153019372550635562) (lf 1351717)) (node (lf 11806208975238779568176) (lf 7379454321087469649950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 8389615723) (lf 1153014972222357512) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 936830091722719252) (lf 2617319431)) (node (lf 4094042149) (lf 15033720928) (lf 1153051259327840312) (lf 4094042149)) (node (lf 13893197963) (lf 112161460944936) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 140751649538068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431687) (lf 3424599) (lf 15838576700) (lf 113809185431687)) (node (lf 16443187349) (lf 1080969473349779520) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556881) (lf 8265042165009354391606) (lf 123709085556881) (lf 123709085556881)) (node (lf 110620845065368920025317422) (lf 116010288382000) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573011789929414664) (lf 1335440) (lf 1071946878650122276) (lf 10330573011789929414664)) (node (lf 1531963) (lf 100065759117336) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 7822338327135587500096) (lf 16711885013) (lf 16711885013)) (node (lf 16443662549) (lf 140753059340392) (lf 16443662549) (lf 16443662549))) (node (node (lf 127005875298439) (lf 1008908582051905594) (lf 8707718980185845383210) (lf 127005875298439)) (node (lf 1614019) (lf 102265185058846) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 9298276019115222040654) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224768237) (lf 140746615652360) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9740061028098481635332) (lf 3195187) (lf 96768163708966) (lf 9740061028098481635332)) (node (lf 34637770743823) (lf 918817896531591192) (lf 1071984262045827132) (lf 34637770743823)) (node (lf 14027432133) (lf 864791188308672558) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 14966980688) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456905) (lf 3309923) (lf 129756331606096) (lf 11879456905)) (node (lf 93696104730989123407757334) (lf 1135019265948090444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 9298167919530025418806) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1044951123972915250) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 819744752982736926) (lf 8781713118765142343716) (lf 1269907)) (node (lf 1126004372998013082) (lf 9298023787849274884120) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 123158187999296) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 96766150443016) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241161) (lf 1080969474624847936) (lf 828759092486406192) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 113260301500446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9298276037806919712880) (lf 1892547) (lf 1892547)) (node (lf 141303956250849) (lf 6272559595874242691086) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7231889366900686536718) (lf 1597573)) (node (lf 101716705222821) (lf 954875276826345507) (lf 8707746005082144538672) (lf 101716705222821)) (node (lf 99135164195684672269221896) (lf 9150404808059149271080) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 1044951121154342920) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 97868346441776) (lf 7379454313395251101828)) (node (lf 132504104607913) (lf 918826692624613416) (lf 8781713136357328388164) (lf 132504104607913)) (node (lf 8781650092566125265038) (lf 954875276826345518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 1071979317867429924) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 3252619) (lf 6494019616045590200356) (lf 10268876933)) (node (lf 66524279136281) (lf 8264852997332330070040) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 109963645616186) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 127557509644348) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 999903581552459926) (lf 1080971124227833896) (lf 1153052357631524902) (lf 999903581552459926)) (node (lf 105015911309471) (lf 9150539907251877609496) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 116561655005256) (lf 6510321741) (lf 6510321741)) (node (lf 141303956185305) (lf 747672308961034248) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1122437) (lf 3424537) (lf 8781505941087655018510) (lf 1122437)) (node (lf 3959808043) (lf 1080980469741125716) (lf 1153025970157371442) (lf 3959808043)) (node (lf 7969930299079227113608) (lf 105564391079976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 122605076447246) (lf 15638257863) (lf 15638257863))) (node (node (lf 1679499) (lf 3359055) (lf 12348522552) (lf 1679499)) (node (lf 12550824083) (lf 954863186225037366) (lf 1153055660864077932) (lf 12550824083)) (node (lf 132505178595533) (lf 9150422830154240180278) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 1004399485335765034) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893331) (lf 3383707) (lf 8781442902787499622436) (lf 10268893331)) (node (lf 136901614297241) (lf 918817891967942680) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 123157785346106) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 1098994320709419076) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1026913085091496068) (lf 1008913531129298998) (lf 8707691958588081111082) (lf 1026913085091496068)) (node (lf 1441187618913452080) (lf 864777994169073694) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 123158993305676) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 8560081958509419560968) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 96768029491236) (lf 9597689991)) (node (lf 1351139265060618276) (lf 1135039058432458864) (lf 1098982770468175932) (lf 1351139265060618276)) (node (lf 59928551710789) (lf 9150539916047970631720) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 14966669354) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 711647915559436422) (lf 3440987) (lf 107764890763326) (lf 711647915559436422)) (node (lf 134152768077972) (lf 918844284810657864) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178546321) (lf 7822338321638029361206) (lf 132505178546321) (lf 132505178546321)) (node (lf 131957436268750) (lf 950373882396278832) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 101715094462601) (lf 864780748853870616) (lf 8707718976887310499876) (lf 101715094462601)) (node (lf 34638576115755) (lf 7822257240352062128152) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 9298077853035035983936) (lf 15101272217) (lf 15101272217)) (node (lf 16712114405) (lf 1099008065611399276) (lf 16712114405) (lf 16712114405))) (node (node (lf 8486322021408760414342) (lf 1135009371618508858) (lf 8707746001783609655338) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 8855301933377975222302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 9150593983432754987092) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131228) (lf 1153025967338799112) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9740205152083657170948) (lf 3359031) (lf 114360350015526) (lf 9740205152083657170948)) (node (lf 61026049777679) (lf 1116976280136253464) (lf 140753326932028) (lf 61026049777679)) (node (lf 15906611405) (lf 864793387331960878) (lf 15906611405) (lf 15906611405)) (node (lf 132506789159081) (lf 15973638254) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 3228009) (lf 129757942218856) (lf 3422724115)) (node (lf 135802505339063) (lf 1117005966950203470) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 9298276005921082507318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 116010825252920) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671579275) (lf 918841536971112478) (lf 765703200144965670) (lf 10671579275)) (node (lf 8389107771) (lf 7822320290746845429784) (lf 8389107771) (lf 8389107771)) (node (lf 1810643) (lf 136352327729216) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338833158153) (lf 1135014321366990912) (lf 855780690384879664) (lf 31338833158153)) (node (lf 13893181639) (lf 123155906297886) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1004380791356112904) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 93468018163726) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 9002776797980024717326) (lf 1597575)) (node (lf 128105521160357) (lf 1008918479804039244) (lf 8781587024572645507120) (lf 128105521160357)) (node (lf 114912455614661) (lf 7527109343968265453608) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 1071972718918615048) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3260741) (lf 107763951239216) (lf 1138699)) (node (lf 131954281685160) (lf 1116985076229275688) (lf 8707908152260916215888) (lf 131954281685160)) (node (lf 53331750412365) (lf 13825065006) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3449251) (lf 7231889378995314442276) (lf 117108257235077)) (node (lf 66524279021593) (lf 6862945483724127797272) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 9298077849736501100602) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014928) (lf 130856044576828) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 303139) (lf 13087604776) (lf 7231916403891613597738) (lf 303139)) (node (lf 105565935583390) (lf 9298167903037351002136) (lf 105565935583390) (lf 105565935583390)) (node (lf 8389369933) (lf 9298239987019668127816) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360920) (lf 6494019600652427411464) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1220741) (lf 3359007) (lf 114359142055956) (lf 1220741)) (node (lf 128654337392778) (lf 14228676692) (lf 1062950674377441336) (lf 128654337392778)) (node (lf 8560262142083443753096) (lf 8265042157312772997160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1062972117136277518) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159850840196) (lf 3244369) (lf 127555697705016) (lf 112159850840196)) (node (lf 12416606373) (lf 864793392700719162) (lf 12416606373) (lf 12416606373)) (node (lf 114912858284177) (lf 7527136373262611120182) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135039063399416036) (lf 950373881993625642) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671546515) (lf 102265521307706) (lf 8560118002699601379364) (lf 10671546515)) (node (lf 12416524441) (lf 10200924184) (lf 12416524441) (lf 12416524441)) (node (lf 6510288969) (lf 138550948364346) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 1071972723750453328) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88858040197222780681601030) (lf 864793387331960867) (lf 936842186350624810) (lf 88858040197222780681601030)) (node (lf 141300197695665) (lf 7084369466302363254814) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 9298276018015710412876) (lf 1826975) (lf 1826975)) (node (lf 2072701) (lf 8707691939896383438856) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 107763145932836) (lf 10134610055)) (node (lf 34637904994343) (lf 16107724912) (lf 1071964470836232252) (lf 34637904994343)) (node (lf 12249124497688531386436) (lf 123156577386536) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803303) (lf 14161477688) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927828394321764486) (lf 3440993) (lf 130854635290686) (lf 927828394321764486)) (node (lf 34638441930803) (lf 1080973871396290632) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 112162400469046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 1062972119417978928) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822186296669536392) (lf 954870333587488792) (lf 8560172045895129923620) (lf 7969822186296669536392)) (node (lf 138001528610995) (lf 102264782405656) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150593986187708924056) (lf 9298086860234290741312) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443547861) (lf 140753864646772) (lf 16443547861) (lf 16443547861))) (node (node (lf 31338833174565) (lf 918839888039215168) (lf 1153035865225297962) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 8855337962174994251806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 131955623329876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 1153029265873731592) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 92919001325703) (lf 3211577) (lf 96768432144426) (lf 92919001325703)) (node (lf 3288719401) (lf 837756401773658142) (lf 7674728344649111994430) (lf 3288719401)) (node (lf 61028197523471) (lf 1116994970222805038) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 1004396186398179364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 134156257230956) (lf 7748434236364146507923)) (node (lf 135802505322675) (lf 14228258900) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 7527136375461634375738) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 950367285863284792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269909) (lf 1080971123556745246) (lf 828753594928267302) (lf 1269909)) (node (lf 35738356244527) (lf 9298059816646293913624) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827027) (lf 8855355999663247949896) (lf 1827027) (lf 1827027)) (node (lf 13872496543863466164312) (lf 130851011411976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728186064937) (lf 954873083104755784) (lf 1062946276330930224) (lf 57728186064937)) (node (lf 13893165191) (lf 819747494782418984) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 1004392885984198664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157561459784024256) (lf 127552879132686) (lf 1157561459784024256) (lf 1157561459784024256)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7674584203072756809742) (lf 155653)) (node (lf 101716168335525) (lf 1117002671837872200) (lf 8560145030894435418160) (lf 101716168335525)) (node (lf 57729796874311) (lf 1134999473395974184) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 1004399483054063624) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3350935) (lf 107763548586026) (lf 92919001325701)) (node (lf 62126769446959) (lf 1080950781652107294) (lf 8781713133058793504830) (lf 62126769446959)) (node (lf 131405666967755) (lf 954868679756480558) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976939) (lf 122606552842276) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 6272640672762163413028) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 16107307120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 9298023806540972556346) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 1098994319904112696) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399830) (lf 13087522846) (lf 882796790993616934) (lf 10551960982613777399830)) (node (lf 34638576148527) (lf 8855355973274968883224) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 8855365006862502707272) (lf 1728667) (lf 1728667)) (node (lf 141303956300021) (lf 6493992579054663139336) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 855761998687207438) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 13691805772) (lf 8781713125362212110384) (lf 128105521160329)) (node (lf 128107132035269) (lf 102265856147496) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 950349690858405902) (lf 7449944167) (lf 7449944167))) (node (node (lf 1400971) (lf 3408201) (lf 134152230699056) (lf 1400971)) (node (lf 1466419) (lf 116557896908846) (lf 1153052360450097232) (lf 1466419)) (node (lf 53331750395977) (lf 15033172014) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389533805) (lf 1044957720237375526) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295408773) (lf 3219847) (lf 1153014974101405732) (lf 14295408773)) (node (lf 12416639145) (lf 8264898033328603856920) (lf 12416639145) (lf 12416639145)) (node (lf 2023647) (lf 113262180548666) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 17181696060) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368227) (lf 1335342) (lf 9002803834970951778346) (lf 1368227)) (node (lf 35738356260913) (lf 136349643374616) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 8265069198701746569292) (lf 14832804045) (lf 14832804045)) (node (lf 9445854496202495295672) (lf 8560054936911655288840) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 7010555462912068419604) (lf 13221798021)) (node (lf 4093992997) (lf 1135030259721961539) (lf 8707908139066776682552) (lf 4093992997)) (node (lf 13893214411) (lf 8855355982071061905448) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 950367283447365652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 87420906365067) (lf 3490133) (lf 13153894460) (lf 87420906365067)) (node (lf 16443138197) (lf 12483428410) (lf 16443138197) (lf 16443138197)) (node (lf 132505178579145) (lf 105565330604086) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 140752455024682) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 131954482741360) (lf 936838887815741476) (lf 6715326495144419672198)) (node (lf 136902151184537) (lf 7822239225953552613400) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901657) (lf 9298059838636526469184) (lf 8120901657) (lf 8120901657)) (node (lf 16712114419) (lf 1071984268823871592) (lf 16712114419) (lf 16712114419))) (node (node (lf 100616656707719) (lf 918841538850160698) (lf 140748897353770) (lf 100616656707719)) (node (lf 140750441873584) (lf 7379535385880762466334) (lf 140750441873584) (lf 140750441873584)) (node (lf 1585320401457348688) (lf 8855446074954330406990) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 1044909887320457224) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 134151425392676) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 83572547764248) (lf 1098992666072973372) (lf 34637770743847)) (node (lf 13758980293) (lf 136350717116456) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803301) (lf 14966833214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 97316511015049) (lf 3162467) (lf 129755526299716) (lf 97316511015049)) (node (lf 93696104730989123407855654) (lf 1008918476381487180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745107) (lf 9150539923744552026166) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 950360688390766642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595979) (lf 10201096216) (lf 8707908128071660404772) (lf 2080595979)) (node (lf 855786745484361882) (lf 8265006119719660945432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 116561118134336) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 81372987424776) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128487) (lf 954870336271843392) (lf 9003074050948594499626) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 7822347315643144585246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 131956428636256) (lf 1876131) (lf 1876131)) (node (lf 141304224686305) (lf 9003074032256896827400) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7010510423617259749390) (lf 1138821)) (node (lf 97318121824393) (lf 13422362691) (lf 1153025970023153712) (lf 97318121824393)) (node (lf 57729259970569) (lf 7822239234749645635624) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 116007604027400) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3473729) (lf 130853293113386) (lf 110512261243017)) (node (lf 62126769446953) (lf 92368640786472) (lf 8781587035567761784900) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 1080973869248479278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 1044957720103157796) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3277173) (lf 7010510435711887654948) (lf 10268876947)) (node (lf 66524816023607) (lf 7084261376612771282968) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 7822320309438543102010) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 122608700391484) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014032031887) (lf 864783498371137576) (lf 1153035864956862502) (lf 105014032031887)) (node (lf 106115691405495) (lf 113259898847256) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 8855392028460266979400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956283609) (lf 8560027915313891016712) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 1071934784022216718) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 1117005970372755534) (lf 855781789896507442) (lf 8560118005452542083208)) (node (lf 128107668971721) (lf 8855301938875533361192) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 950356287928270862) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3391821) (lf 127555295051826) (lf 11476885643)) (node (lf 12550856883) (lf 138548129792046) (lf 1153051262549065832) (lf 12550856883)) (node (lf 12396716465226540220488) (lf 7084387493895012302902) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873101) (lf 1098994318696153126) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080563219) (lf 3441021) (lf 7674638258362913259556) (lf 2080563219)) (node (lf 106115288719513) (lf 837753097467314200) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 8855446063959214129210) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 950373883738456132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348921001831055364) (lf 918834384642531382) (lf 828755793951522858) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 8264898036627138740254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 116561923440716) (lf 1810637) (lf 1810637)) (node (lf 8389615675) (lf 792708305234821128) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 1153051256911921172) (lf 4764803079)) (node (lf 7315267621) (lf 15033172035) (lf 882809985133166652) (lf 7315267621)) (node (lf 8634004080183119200394) (lf 7822347321140702724136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 14161313828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 3490135) (lf 15972810812) (lf 113810124972175)) (node (lf 16443023509) (lf 1116998270368809024) (lf 16443023509) (lf 16443023509)) (node (lf 132505178579089) (lf 8855337975369133785142) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 122607358148656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 1597584) (lf 1098968476816998436) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 7084387477402337886232) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368537) (lf 8265060184905422045248) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028069) (lf 140753059438696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 819747502366670982) (lf 1008913531397734458) (lf 1153025969620500522) (lf 819747502366670982)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 136353267253326) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 139105067245805) (lf 7231979435594699227144) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740205152082650513412) (lf 3277107) (lf 101166210285606) (lf 9740205152082650513412)) (node (lf 61027123585067) (lf 927825095786348568) (lf 140753058463804) (lf 61027123585067)) (node (lf 15906513101) (lf 954863182198259758) (lf 15906513101) (lf 15906513101)) (node (lf 128108474212521) (lf 15570985064) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026940553) (lf 3342691) (lf 130855843250256) (lf 14026940553)) (node (lf 101717107957927) (lf 13691387980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1062965522482430002) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 878301993499017246) (lf 9003074047650059616292) (lf 1269899)) (node (lf 1126002723126591642) (lf 105563317338136) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 9298239982621621616704) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 101164197019656) (lf 16712130791) (lf 16712130791))) (node (node (lf 31339370061861) (lf 1080971125838446656) (lf 8560118009296671146032) (lf 31339370061861)) (node (lf 5302198343) (lf 8265096195010743402526) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 136355548954736) (lf 1892515) (lf 1892515)) (node (lf 141303956250817) (lf 6493920524759159963662) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7674611224670521081870) (lf 1138823)) (node (lf 97318121808009) (lf 954875282128011340) (lf 1153029268558086192) (lf 97318121808009)) (node (lf 99135754527523827993837576) (lf 100066832859176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 1044957718224109576) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 101166881374256) (lf 7379454317793297612932)) (node (lf 132503030800529) (lf 927833891879370792) (lf 9003074065242245660740) (lf 132503030800529)) (node (lf 8781650092016033906830) (lf 1008918473160097838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 140751649669156) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253525) (lf 3375481) (lf 6789167521225479897124) (lf 1253525)) (node (lf 35737953443865) (lf 9297870665461944008728) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 7822338323837052616762) (lf 1827033) (lf 1827033)) (node (lf 141303419314353) (lf 127558314950716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 999903581552459918) (lf 1116985077504344104) (lf 6789194546121779052586) (lf 999903581552459918)) (node (lf 864796144299327646) (lf 9298113859841822457880) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389402717) (lf 8855446071655795523656) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 8560036922513145774088) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 93468420816916) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1080980471888609364) (lf 1153035865762168882) (lf 90068884532267569981440010)) (node (lf 8560226109437932765320) (lf 7527172394363048755240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 950363984509779982) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187973) (lf 3457359) (lf 104465953177656) (lf 1187973)) (node (lf 16308986035) (lf 1008906381753581622) (lf 1153055660998295662) (lf 16308986035)) (node (lf 114912858316945) (lf 9297996782744185028662) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104396091597) (lf 1004403883382341674) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671562903) (lf 107212585435160) (lf 1153018272636338212) (lf 10671562903)) (node (lf 12953526441) (lf 1008889885857529880) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 131953878499386) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 140751649931332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1368103) (lf 1135014320695902262) (lf 1153022671085568042) (lf 1368103)) (node (lf 106115691389105) (lf 1116979577059917854) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 9150666036628746534988) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 8707655911099364409352) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 101166076067876) (lf 10134560903)) (node (lf 26941189349415) (lf 1135039060579942512) (lf 140750239547452) (lf 26941189349415)) (node (lf 59928820162629) (lf 116559507521576) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 14161412144) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 114361960628286) (lf 7600770206283894702214)) (node (lf 134152365310100) (lf 927851484065415240) (lf 134152365310100) (lf 134152365310100)) (node (lf 132506252353681) (lf 8265060179407863906358) (lf 132506252353681) (lf 132506252353681)) (node (lf 131957436235982) (lf 1004417077924724784) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 828746454143238280) (lf 878307490654584856) (lf 8781505953182282924068) (lf 828746454143238280)) (node (lf 94905178124558541550665754) (lf 8264979098121896673304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 112163071557696) (lf 16711885001) (lf 16711885001)) (node (lf 16712114389) (lf 140753327775852) (lf 16712114389) (lf 16712114389))) (node (node (lf 1035927981061849222) (lf 1135009369000796218) (lf 1153029268155433002) (lf 1035927981061849222)) (node (lf 46734143692805) (lf 9150449838557864919070) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214564909264) (lf 123159530176596) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1153060609606975724) (lf 7674728314962298044424) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 84122371432583) (lf 3408183) (lf 127554489745446) (lf 84122371432583)) (node (lf 61027123585039) (lf 1134990678645768216) (lf 1099009158747635772) (lf 61027123585039)) (node (lf 8707854109071898132676) (lf 900822184887795758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835670185) (lf 2097363) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3260777) (lf 130857453863016) (lf 10134659219)) (node (lf 135802102669479) (lf 1135020365459718222) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 136351656640566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 122607895019576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550660251) (lf 954870333990141982) (lf 6789194543922755797030) (lf 12550660251)) (node (lf 8389140541) (lf 8265042148516679974936) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 138551351017536) (lf 1810635) (lf 1810635)) (node (lf 1117028513516142774) (lf 114358336749576) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 57728185999397) (lf 13087801408) (lf 882802288551755824) (lf 57728185999397)) (node (lf 15503794375) (lf 9298239963929923944478) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 950340894362599432) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 96766553096206) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 792711603769704462) (lf 1204363)) (node (lf 128104447385737) (lf 1080976073842098252) (lf 1153035865627951152) (lf 128104447385737)) (node (lf 128106595147973) (lf 7822257249148155150376) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1098994316682887176) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3293509) (lf 114361021104176) (lf 2885804043)) (node (lf 131953274978448) (lf 1134999474738790440) (lf 8781695128555888640080) (lf 131953274978448)) (node (lf 62127843434573) (lf 1080980466318344238) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 116009617293350) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295441557) (lf 3473785) (lf 7674611236765148987428) (lf 14295441557)) (node (lf 11511056563710617518104) (lf 7084306412609045069848) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728711) (lf 112162668904506) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 130856849883196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 107214597963822) (lf 7674638261661448142890) (lf 319523)) (node (lf 105565935550622) (lf 123155503644696) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 131954818023496) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812360888) (lf 765686707470549000) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1351813) (lf 3408159) (lf 127553281785876) (lf 1351813)) (node (lf 1053944578863022218) (lf 1080987066810892384) (lf 1071957873766400056) (lf 1053944578863022218)) (node (lf 1663051) (lf 9150485872852442087464) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1071979316391034894) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3375445) (lf 129754720993336) (lf 1171471)) (node (lf 12416606357) (lf 954865385248292922) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353743) (lf 7822284278442500816950) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080994218402152652) (lf 1004417077522071594) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159251) (lf 107214867136570) (lf 8707691955289546227748) (lf 12282159251)) (node (lf 16711622825) (lf 6863008534118911098904) (lf 16711622825) (lf 16711622825)) (node (lf 8120967257) (lf 7527172407557188288576) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 140751650029648) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120685952419553314) (lf 864793393975787578) (lf 1044928579018129450) (lf 88859811120685952419553314)) (node (lf 106115624272048) (lf 7379517371482252951582) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 136353133035596) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 1153022668803866632) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 114360215797796) (lf 11208351879)) (node (lf 26941189316623) (lf 1135043458626453624) (lf 140750642249788) (lf 26941189316623)) (node (lf 12249124504285802504266) (lf 9150666016837537234984) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404873) (lf 14966784056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3473761) (lf 134153170223166) (lf 927828394254614662)) (node (lf 31339772796967) (lf 1117002668415320136) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 7822347328837284118582) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 1071972721602969648) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878684850667656) (lf 1134990677303123992) (lf 8707745998485074772004) (lf 972878684850667656)) (node (lf 105015911211163) (lf 7379562404179991855128) (lf 105015911211163) (lf 105015911211163)) (node (lf 761939) (lf 113262583201856) (lf 761939) (lf 761939)) (node (lf 9298276040563618513108) (lf 6272532570977943535624) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 22542605918217) (lf 918841539252813888) (lf 8707908131370195288106) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 9298059819944828796958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 9298276022413756923988) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 8707800026287440527368) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 110511187370119) (lf 3277113) (lf 97867943788586) (lf 110511187370119)) (node (lf 4362477615) (lf 864777999537930270) (lf 8560172060188781084734) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 1135009369000722478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 950356289404665892) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3342703) (lf 17181802604) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1080987065535823968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 7600923351756606799930) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 1044951124375568440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1810581) (lf 1116999920575774750) (lf 8560118003799113007142) (lf 1810581)) (node (lf 35738356244511) (lf 109961363914776) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 9150503904843137646664) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 134149546344456) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727649128457) (lf 954873085252239432) (lf 1071953475719888944) (lf 57727649128457)) (node (lf 15503777927) (lf 837761893560336424) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 950350789967396872) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 129751902421006) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 8560027918612425900046) (lf 155655)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 8707718983484380266544) (lf 92919941079177)) (node (lf 57729259986953) (lf 11274666024) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 950357387037261832) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 3375425) (lf 114360618450986) (lf 92919001391241)) (node (lf 4362477609) (lf 1116979578671136798) (lf 1153051259730493502) (lf 4362477609)) (node (lf 114912858300559) (lf 1008911876090232878) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 1004407181514620964) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243039678052057092) (lf 3506545) (lf 6494001601647080685604) (lf 1243039678052057092)) (node (lf 1515577) (lf 16644178040) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 105565599039546) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 140751649833016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613777399822) (lf 107213658374184) (lf 140748628918310) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 9298077831044803428376) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 9150512912042392404040) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 738665109706276872) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1089541) (lf 3178773) (lf 882783596854083598) (lf 1089541)) (node (lf 6789194545579406164104) (lf 1008919579315667022) (lf 9003074054247129382960) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 7379562412976084877352) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 1004392886386851854) (lf 7047274567) (lf 7047274567))) (node (node (lf 1663115) (lf 3424585) (lf 17181311024) (lf 1663115)) (node (lf 11289920815357227327522) (lf 123154966773806) (lf 1153055658985029712) (lf 11289920815357227327522)) (node (lf 62127843418185) (lf 16107044910) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 1062965521677123622) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 3375485) (lf 6789194542823244169252) (lf 1237015)) (node (lf 12416639129) (lf 8855193843688383250456) (lf 12416639129) (lf 12416639129)) (node (lf 1826967) (lf 8855392020763685584954) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 1062972120357503038) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 1597486) (lf 1153018273038991402) (lf 1400995)) (node (lf 35738356228145) (lf 138548666662936) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353237) (lf 8855365009061525962828) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 8707628889501600137224) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3178789) (lf 7674638249566820237332) (lf 1105927)) (node (lf 7315218469) (lf 1135030264486920288) (lf 8781713129760258621496) (lf 7315218469)) (node (lf 15772262603) (lf 9150503887250951602216) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 1044951121959649300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3539285) (lf 13959299132) (lf 113809185431691)) (node (lf 12416491669) (lf 918839886764146752) (lf 12416491669) (lf 12416491669)) (node (lf 114912724066449) (lf 7527172402059630149686) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856929871) (lf 950357389721616432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253401) (lf 136352529252472) (lf 1044925280483246116) (lf 1253401)) (node (lf 136901614182553) (lf 9150404799263056248856) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101272277) (lf 109964048269376) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 1071984269629177960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005875314855) (lf 927848738104918074) (lf 7231979454286396899370) (lf 127005875314855)) (node (lf 565315) (lf 8264979101420431556638) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 123159127523406) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088509751603462204) (lf 1062924286098374664) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1122313) (lf 3178801) (lf 17181212708) (lf 1122313)) (node (lf 25841409253391) (lf 837753103238774808) (lf 140751447654460) (lf 25841409253391)) (node (lf 15906480331) (lf 138549740404776) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388489) (lf 14161576004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059465) (lf 3195235) (lf 17181474884) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 1080976070419546188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 9298113876334496874550) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 116010422599730) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 13087473688) (lf 8781695104366632828964) (lf 3959676955)) (node (lf 1126004372998078634) (lf 8855301930079440338968) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 9150593972437638709312) (lf 679963) (lf 679963)) (node (lf 7986896951) (lf 90169080578056) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338833174537) (lf 1008911880586788928) (lf 1153051258388316202) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 8855364983772758523934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 136354475212896) (lf 1925351) (lf 1925351)) (node (lf 141304224686273) (lf 1153051256106614792) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 765690006005432334) (lf 1204357)) (node (lf 128104984289447) (lf 13423370312) (lf 7674728336952530599984) (lf 128104984289447)) (node (lf 57729796874249) (lf 8264961092519480180776) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 122604673794056) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 134151828045866) (lf 6198790635083801870468)) (node (lf 11216124835161333678120) (lf 864783497096069160) (lf 8707908145663846449220) (lf 11216124835161333678120)) (node (lf 8191291231262545068174) (lf 1117002666804314158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 1062965521542905892) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220755) (lf 3309941) (lf 8560036937906308562980) (lf 1220755)) (node (lf 31339772715033) (lf 7379409281792660979736) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 8265042167208377647162) (lf 974871) (lf 974871)) (node (lf 141303419347121) (lf 116012436029500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 105014031999119) (lf 900827139132686376) (lf 1153049059096592422) (lf 105014031999119)) (node (lf 106115691405471) (lf 8265096191712208519192) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 8707601867903835865096) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 1098956382189092878) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 13826023502) (lf 1062947375842558002) (lf 8560118009301034123400)) (node (lf 119311039013001) (lf 9150449844055423057960) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 1004403881503293454) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3457357) (lf 129754318340146) (lf 13624500363)) (node (lf 12282388627) (lf 1179694) (lf 1153055660595642472) (lf 12282388627)) (node (lf 114912858317001) (lf 7527109351664846848054) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127639757) (lf 140751649685542) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080563207) (lf 3506557) (lf 8560081973902582349860) (lf 2080563207)) (node (lf 101717107875993) (lf 864774695634190360) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 9150593969139103825978) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 1044951125180874820) (lf 2007157) (lf 2007157))) (node (node (lf 11342749829) (lf 954870335600754742) (lf 7010591503803715354666) (lf 11342749829)) (node (lf 1441187619047702576) (lf 92369580261406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2072797) (lf 8855446073854818779212) (lf 2072797) (lf 2072797)) (node (lf 16980599027) (lf 7231916385199915925512) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 91270471270436) (lf 2617368583)) (node (lf 7315365937) (lf 15033983072) (lf 1044939574134423612) (lf 7315365937)) (node (lf 1679437) (lf 9150512894450206359592) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 14966620196) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 113810124955787) (lf 3359067) (lf 16375513148) (lf 113810124955787)) (node (lf 101167016476820) (lf 1135012668878323776) (lf 101167016476820) (lf 101167016476820)) (node (lf 132506252353737) (lf 109963377180726) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 950367285326413872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84628054252196339615170568) (lf 107212584632344) (lf 140748494700580) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 7379535382582227583000) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272265) (lf 8855355995265201438784) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 1071986467847127148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1035927981128999074) (lf 1080971125435793466) (lf 7674728333653995716650) (lf 1035927981128999074)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 138552290541646) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304224719085) (lf 8560145008904202862600) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 79791760605869319544422404) (lf 3309875) (lf 11140562982) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 954846693550620696) (lf 1071986461069115452) (lf 61026049810447)) (node (lf 14832738501) (lf 1008906378532012078) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803273) (lf 15839420524) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3178857) (lf 134154378182736) (lf 14027202705)) (node (lf 105015777091751) (lf 1008919575893114958) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 9298239977124063477814) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 1098994319501459506) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1532059) (lf 837759151492251678) (lf 1153051257985663012) (lf 1532059)) (node (lf 4362575931) (lf 7527172385566955733016) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 131954281152576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130743) (lf 9127297032) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786647049) (lf 1116999922857476160) (lf 8707691961886615994416) (lf 26940786647049)) (node (lf 6912860231) (lf 8855392005370522796062) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 138554572243056) (lf 1990891) (lf 1990891)) (node (lf 141303956119745) (lf 666610814203101198) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8560054940210190172174) (lf 1204359)) (node (lf 128104984289445) (lf 954875284275494988) (lf 8560226095687728234544) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 7084387486198430908456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1062965519663857672) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 11811651632) (lf 7379454317793767399558)) (node (lf 132504104607889) (lf 954855489643642920) (lf 1153051260133146692) (lf 132504104607889)) (node (lf 1712209) (lf 1080976068271767598) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 140752454975524) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295441557) (lf 3408249) (lf 765702100633337892) (lf 14295441557)) (node (lf 66524816023593) (lf 86871619387416) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 8265060181606887161914) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 129756532932668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999903581552427150) (lf 1134999476013858856) (lf 792726996932493354) (lf 999903581552427150)) (node (lf 105565935583414) (lf 116558433779736) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749)) (node (lf 141303956054201) (lf 8707610875103090622472) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 96766955749396) (lf 11074084997)) (node (lf 102266058326154) (lf 1117009268907638868) (lf 855785088431390776) (lf 102266058326154)) (node (lf 8560262138234951729288) (lf 7600959370658021179432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 1044957718626762766) (lf 16577847527) (lf 16577847527))) (node (node (lf 1679505) (lf 3490127) (lf 107764488110136) (lf 1679505)) (node (lf 102816619585683) (lf 1135007171320184886) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 102266795671606) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590605) (lf 122606955495466) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 92369916657704) (lf 828752495416639524) (lf 10268893319)) (node (lf 12953526425) (lf 1080947480969199640) (lf 12953526425) (lf 12953526425)) (node (lf 8120901717) (lf 9298276008120105762874) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 1062965524495695952) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724216359) (lf 12214255651) (lf 855777391849996330) (lf 30239724216359)) (node (lf 141300197744825) (lf 10603577374) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843423) (lf 9298239989218691383372) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 828737102253850632) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11006345252) (lf 11208302727)) (node (lf 26941189349391) (lf 16107462768) (lf 936856480001851452) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 9150593959243499175976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 14966718512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 927820697673220230) (lf 3375457) (lf 127556100358206) (lf 927820697673220230)) (node (lf 134152767963284) (lf 954873081829687368) (lf 134152767963284) (lf 134152767963284)) (node (lf 8855446076609906966728) (lf 8855355989767643299894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 131407344877774) (lf 1044957720908464176) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972861642219094152) (lf 900809545872900120) (lf 1153025969217847332) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 8855274908481676066840) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 7822347334334842257472) (lf 14564270233) (lf 14564270233)) (node (lf 16980549861) (lf 140753327874156) (lf 16980549861) (lf 16980549861))) (node (node (lf 1384489) (lf 13087752250) (lf 8560226092389193351210) (lf 1384489)) (node (lf 55531042086981) (lf 9298023791147809767454) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 9150666041026793046100) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 8560172030501967134728) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 129753513033766) (lf 92918464454791)) (node (lf 91277957943850287122169870) (lf 10201727000) (lf 140753461166140) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 1008908577555300398) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 2097375) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3309929) (lf 17181769832) (lf 12013707411)) (node (lf 105015642841255) (lf 13825605710) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 138550679928886) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 950363987328352312) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627475) (lf 1008913529518686238) (lf 792724797909237798) (lf 12550627475)) (node (lf 1564735) (lf 8855337958876459368472) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 7600977402648716738632) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 936845484885508144) (lf 57727112224777)) (node (lf 13490512007) (lf 131951999451166) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 14161084424) (lf 1990819) (lf 1990819)) (node (lf 1157563659344150720) (lf 9529950222) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 7231916388498450808846) (lf 1335435)) (node (lf 101716705222793) (lf 1117004870861127756) (lf 8707908134668730171440) (lf 101716705222793)) (node (lf 110514274869385) (lf 8264979106917989695528) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 140751649439752) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3342661) (lf 127555160834096) (lf 5033287691)) (node (lf 131954281685136) (lf 11275468840) (lf 8781713142954398154832) (lf 131954281685136)) (node (lf 53331750412361) (lf 1135023662652096558) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 122606687060006) (lf 1941613) (lf 1941613))) (node (node (lf 1220741) (lf 3506553) (lf 8560054952304818077732) (lf 1220741)) (node (lf 11511308769138242404392) (lf 7379454317788934766616) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023635) (lf 8265069188806141919290) (lf 2023635) (lf 2023635)) (node (lf 9445818464107209818288) (lf 134154579509308) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 352291) (lf 112163272884270) (lf 8560081977201117233194) (lf 352291)) (node (lf 105015844192414) (lf 9298239960631389061144) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 9298276015816687157320) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812229816) (lf 7010528434717234380808) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1613957) (lf 3440927) (lf 129752305074196) (lf 1613957)) (node (lf 3288686629) (lf 1080987068958376032) (lf 140749836877880) (lf 3288686629)) (node (lf 5302231115) (lf 9298059825442386935848) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 950350790772703252) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3391829) (lf 134152767569976) (lf 25840603750407)) (node (lf 16443187379) (lf 1008908580776837178) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573265) (lf 8855301946572114755638) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135039063399416012) (lf 1044957720505810986) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10671546503) (lf 107215269789760) (lf 8781478931584518651940) (lf 10671546503)) (node (lf 16711622809) (lf 7084369463003828371480) (lf 16711622809) (lf 16711622809)) (node (lf 6510288921) (lf 7600959383852160712768) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798484) (lf 1062977062656868435) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811084653856798556166) (lf 864793387533336634) (lf 1062942977796046890) (lf 88859811084653856798556166)) (node (lf 1153027620231119024) (lf 9297978755151535980574) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 138552156323916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 855758700152324104) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 127554355527716) (lf 13355835527)) (node (lf 61026184060967) (lf 16644595832) (lf 1044949469739221052) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 9298239969427482083368) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789404841) (lf 1728572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956873) (lf 3490145) (lf 17181425726) (lf 9731956873)) (node (lf 34638441930791) (lf 1135017066924834888) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 113261912113206) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 1098994319367241776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972878684850651272) (lf 1135014318682636312) (lf 8560226089090658467876) (lf 972878684850651272)) (node (lf 138001528610987) (lf 7527136356769936703512) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 8855392024062220468288) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 639585917903945736) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241189) (lf 927847081589604387) (lf 8781695107665167712298) (lf 57727112241189)) (node (lf 117111747322053) (lf 109961766567966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 136353669906516) (lf 1925349) (lf 1925349)) (node (lf 141304224751857) (lf 8707908112678497615880) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 110512261111943) (lf 3359035) (lf 101166478721066) (lf 110512261111943)) (node (lf 7583703087) (lf 900806796556959774) (lf 8560226103384309628990) (lf 7583703087)) (node (lf 100948774286038799349235726) (lf 12482723886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 1004399484933111844) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46730922074131) (lf 3408241) (lf 134156391448686) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 1135030261064368224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 7822284280641524072506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074417) (lf 1044957721445335096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14765211796) (lf 1134996726899245086) (lf 8707691956389057855526) (lf 14765211796)) (node (lf 35738356211759) (lf 7600977376260437671960) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 9298077857433082495048) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 17180983304) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57728185999369) (lf 1008916280780783688) (lf 1098975073886765104) (lf 57728185999369)) (node (lf 1646665) (lf 900812289283047464) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1004393985495842824) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 130851414065166) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8781388847497343172622) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 13422362659) (lf 8781505959779352690736) (lf 128104447402149)) (node (lf 57729796874309) (lf 6863008542915004121128) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 950360685572194312) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3408193) (lf 127554758180906) (lf 110511187435657)) (node (lf 7583703081) (lf 1134993977180651550) (lf 1153052359242137662) (lf 7583703081)) (node (lf 114912858267791) (lf 1135012667535654958) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 950373881590972452) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678253408260) (lf 3178869) (lf 6789149506826970382372) (lf 1243039678253408260)) (node (lf 35737953558569) (lf 16912613500) (lf 35737953558569) (lf 35737953558569)) (node (lf 679959) (lf 7527172404258653405242) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 122608297689148) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777367054) (lf 819747502097350696) (lf 7674728331454972461094) (lf 10551960982613777367054)) (node (lf 34638576082975) (lf 112160387203096) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 113263120072776) (lf 1663131) (lf 1663131)) (node (lf 141303956299961) (lf 7010501413119470108680) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 936826793187835918) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 1080977171206242382) (lf 1153051258790969392) (lf 8560118009301034123428)) (node (lf 119310502109321) (lf 7527136365566029725736) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 1004393985898496014) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 3457353) (lf 11945869362) (lf 10403045515)) (node (lf 11289920813158002606098) (lf 131951059927086) (lf 8781713156148537688168) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 16643981358) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501005) (lf 1062972118746890278) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080579607) (lf 3391869) (lf 792723698397610020) (lf 2080579607)) (node (lf 16711622839) (lf 9150341748868272947224) (lf 16711622839) (lf 16711622839)) (node (lf 2023623) (lf 9298113878533520130106) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 1071972722542493758) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 864791194952532022) (lf 8707664936990316838954) (lf 1466531)) (node (lf 35738222010417) (lf 6862945487022662680606) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 113263388508236) (lf 1810645) (lf 1810645)) (node (lf 8389615731) (lf 8781415865796572561416) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 855765297222090772) (lf 1006706695)) (node (lf 7315365931) (lf 15033172003) (lf 9003074058645175894072) (lf 7315365931)) (node (lf 15772278987) (lf 9298077839840896450600) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 1062965520469164052) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365063) (lf 3359063) (lf 15570108476) (lf 87420906365063)) (node (lf 16443187365) (lf 1008911879311720512) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353741) (lf 7822320307239519846454) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 950360688256548912) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 138551552508028) (lf 1062939679261163556) (lf 31337759285257)) (node (lf 9150449853405433495704) (lf 9297978751853001097240) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564368585) (lf 7600977398250670227520) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 1099005866588143720) (lf 16980549875) (lf 16980549875))) (node (node (lf 127004935774343) (lf 954870335869190202) (lf 8560145027595900534826) (lf 127004935774343)) (node (lf 581699) (lf 9297996769550045495326) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 9150666037728258162766) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224768245) (lf 1071931485487333384) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 93469628776486) (lf 40134926082057)) (node (lf 61026049810471) (lf 900803498022076440) (lf 1062977062656868412) (lf 61026049810471)) (node (lf 130306155323589) (lf 837769590141796398) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 14161674320) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114910844559503) (lf 3260771) (lf 127557308317776) (lf 114910844559503)) (node (lf 93696104703966975552176150) (lf 1117004867438575692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 116560447045686) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 950367285460631602) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 756694358199435294) (lf 1153049058962374692) (lf 1302683)) (node (lf 1126004372998078618) (lf 9150449835259330035736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 9298167925027583557696) (lf 1007691) (lf 1007691)) (node (lf 7986798647) (lf 93467615510536) (lf 7986798647) (lf 7986798647))) (node (node (lf 57728185999399) (lf 1008913531800387648) (lf 1153055656434892842) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 9298086841542593069086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 138553498501216) (lf 1990887) (lf 1990887)) (node (lf 141304224555201) (lf 1153055654153191432) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7010528438015769264142) (lf 1335429)) (node (lf 101716168335497) (lf 927853686511222860) (lf 8560172052492199690288) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 8855256902879259574312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 950367282642059272) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 17181261866) (lf 7379382255801213173892)) (node (lf 106114751733905) (lf 900812294115098664) (lf 1153049061109858372) (lf 106114751733905)) (node (lf 8781650092566125297806) (lf 13422362670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 1062972118612672548) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 3342709) (lf 8707610890496253411364) (lf 14295408787)) (node (lf 66524279136297) (lf 7822131139562495524888) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 8855337977568157040698) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 122609505796156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 999886538786652302) (lf 918841537642201128) (lf 8781713119864653971494) (lf 999886538786652302)) (node (lf 106115691372703) (lf 8855392002071987912728) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 9298113886230101524552) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 6494001586253917896712) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 140747018305550) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 1008922877850550356) (lf 8707718984583891894322) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 9298023796645367906344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 116008006680590) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187979) (lf 3490125) (lf 17181327410) (lf 1187979)) (node (lf 16308953267) (lf 837769595913191478) (lf 1153052362329145452) (lf 16308953267)) (node (lf 123709085573325) (lf 7822257256844736544822) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091621) (lf 140752454991910) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691241495) (lf 3539325) (lf 8707655926492527198244) (lf 3691241495)) (node (lf 136901614297257) (lf 900803493190025240) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 9298167921729048674362) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 1062965523690389572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15369314469) (lf 1008906383028650038) (lf 8560118005998136262698) (lf 15369314469)) (node (lf 1441187619047669808) (lf 837756396002197534) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 9298167931624653324364) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 7674638242969750470664) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 93469494558756) (lf 4764852231)) (node (lf 7315365925) (lf 1117024662070427760) (lf 1062953972912341052) (lf 7315365925)) (node (lf 59928820162635) (lf 8855392010868080934952) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820840) (lf 14161362986) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955783) (lf 3391835) (lf 2097212) (lf 113810124955783)) (node (lf 134152768077988) (lf 12886081600) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085524113) (lf 7600977392753112088630) (lf 123709085524113) (lf 123709085524113)) (node (lf 131957436268774) (lf 1004410480854859824) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560988168) (lf 819744752580083736) (lf 8560145024297365651492) (lf 10330573028832560988168)) (node (lf 33539064487979) (lf 7527109335172172431384) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 9150503900445091135552) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 1071986468652433516) (lf 16980582645) (lf 16980582645))) (node (node (lf 1035920284480454790) (lf 1135009369000722467) (lf 8560172049193664806954) (lf 1035920284480454790)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 8855446078252865290324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224653533) (lf 8781505937789120135176) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205152083657170950) (lf 3326259) (lf 104464745218086) (lf 9740205152083657170950)) (node (lf 34637770711055) (lf 1008889889079164952) (lf 1099008059235991612) (lf 34637770711055)) (node (lf 15906480325) (lf 12214255662) (lf 15906480325) (lf 15906480325)) (node (lf 136905372803241) (lf 15839518828) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936845489248256136) (lf 3211625) (lf 17181573200) (lf 936845489248256136)) (node (lf 105015777091735) (lf 1080977169931173966) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 131953610063926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 140751649783858) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579283) (lf 900827138461597726) (lf 6494019617145101828134) (lf 10671579283)) (node (lf 68723839311931) (lf 7600959361861928157208) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 9298276011418640646208) (lf 1827037) (lf 1827037)) (node (lf 16577880247) (lf 104462731952136) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128485) (lf 1135012670153392192) (lf 1153022671488221232) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 116558836432926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 138555109113976) (lf 1925315) (lf 1925315)) (node (lf 141303419248833) (lf 91268994875406) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 8781415869095107444750) (lf 1335431)) (node (lf 101716168319113) (lf 1008918477656555596) (lf 8707800048277673082928) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 7379535391378320605224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 1062972116733624328) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 104465416306736) (lf 7379454317793767399556)) (node (lf 105564995911824) (lf 1080956279210246184) (lf 1153055658179723332) (lf 105564995911824)) (node (lf 44535523156041) (lf 13690830894) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250155) (lf 950356289538883622) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 3424633) (lf 7010528450110397169700) (lf 10268876933)) (node (lf 66524816023577) (lf 6715371531134182948888) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 8855355991966666555450) (lf 2023641) (lf 2023641)) (node (lf 141303419117745) (lf 129757338239036) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8191210140077751713934) (lf 11275624488) (lf 7010555475006696325162) (lf 8191210140077751713934)) (node (lf 864796144299327646) (lf 9150593950447406153752) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 9150666034429723279432) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 1153012773199069192) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 9932603412) (lf 13221568645)) (node (lf 128655344099490) (lf 1135023667417153620) (lf 1044936275599523896) (lf 128655344099490)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1062965520066510862) (lf 16040911047) (lf 16040911047))) (node (node (lf 1679493) (lf 3211601) (lf 114361557975096) (lf 1679493)) (node (lf 8929061901273685835922) (lf 12214992950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 7379562420672666271798) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 1004407181917274154) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282175639) (lf 13087408174) (lf 7010591500505180471332) (lf 12282175639)) (node (lf 16711688377) (lf 1134990677302951960) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 136351925076026) (lf 5973385241) (lf 5973385241)) (node (lf 66528306045013) (lf 1062972121565462608) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 56628540203047) (lf 13087719478) (lf 882798990016872490) (lf 56628540203047)) (node (lf 141300197744817) (lf 6863008537417445982238) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827023) (lf 131955086458956) (lf 1827023) (lf 1827023)) (node (lf 1135045111048913082) (lf 8560117987306438590472) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 104464611000356) (lf 13355786375)) (node (lf 61026184060971) (lf 16107044931) (lf 1044942872669356092) (lf 61026184060971)) (node (lf 12249052440094493458500) (lf 9298167911833444024360) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108807751488355205353373736) (lf 14966734898) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 927828394321764490) (lf 3408225) (lf 129755123646526) (lf 927828394321764490)) (node (lf 1499191) (lf 1008916277358231624) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 9298077847537477845046) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 1062965522348212272) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850667668) (lf 900827138058944536) (lf 7674728330355460833316) (lf 972878684850667668)) (node (lf 105015911276715) (lf 9297996766251510611992) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 9150512907644345892928) (lf 16711884953) (lf 16711884953)) (node (lf 16980549845) (lf 1099009165123027054) (lf 16980549845) (lf 16980549845))) (node (node (lf 26940786663461) (lf 900827140743299136) (lf 8707800044979138199594) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 105563719991326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 9298239993616737894484) (lf 942183) (lf 942183)) (node (lf 1153060609606910172) (lf 8707745983091911983112) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 110510650499207) (lf 3506487) (lf 130853024677926) (lf 110510650499207)) (node (lf 1450033) (lf 756691608480841758) (lf 140753863868476) (lf 1450033)) (node (lf 61028331806735) (lf 1080966172666970158) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063144) (lf 1004393987374891044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013756563) (lf 3342697) (lf 130857722298476) (lf 12013756563)) (node (lf 105015642841239) (lf 1135023663994601556) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 7379562422871689527354) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 1004407182856798264) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627467) (lf 1080953531370700830) (lf 8560081975002093977638) (lf 12550627467)) (node (lf 35738356244535) (lf 9150485864056349065240) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 8265060189303468556360) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 129751499767816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061833) (lf 927851487487967304) (lf 1044931877553012784) (lf 31339370061833)) (node (lf 15503843527) (lf 138549069316126) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 14966390792) (lf 1597603) (lf 1597603)) (node (lf 1157563658807279808) (lf 104463134605326) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1597579) (lf 3326217) (lf 9002803819577788989454) (lf 1597579)) (node (lf 128105521225897) (lf 1135019269370642508) (lf 8781695110963702595632) (lf 128105521225897)) (node (lf 128107132035271) (lf 8855274917277769089064) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 140752454746120) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3342663) (lf 129754184122416) (lf 1171595)) (node (lf 1080969475564830864) (lf 102264245534766) (lf 9003074071839315427408) (lf 1080969475564830864)) (node (lf 62127843434569) (lf 14227767342) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792478797) (lf 950367284655325222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408773) (lf 3539321) (lf 8707628904894762926116) (lf 14295408773)) (node (lf 11511308769138242289688) (lf 7527028270378879615000) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728663) (lf 8855364999165921312826) (lf 1728663) (lf 1728663)) (node (lf 9445818464106941382832) (lf 134155384815676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 417827) (lf 138549404860462) (lf 8707655929791062081578) (lf 417827)) (node (lf 1581121) (lf 131951596797976) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 136352864600136) (lf 16980386013) (lf 16980386013)) (node (lf 9187586568371679461560) (lf 7231889363602151653384) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 7674611227969055965204) (lf 11074183301)) (node (lf 4094042155) (lf 1117015865977405536) (lf 8707718987882426777656) (lf 4094042155)) (node (lf 5167996939) (lf 109962437656616) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 950356288330924052) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3424597) (lf 17181376568) (lf 43433863667727)) (node (lf 12013838485) (lf 1080966174814896186) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595473) (lf 9150449851752004452406) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135037413930598604) (lf 1062972119015325738) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12282224791) (lf 112163273441356) (lf 855774093315112996) (lf 12282224791)) (node (lf 106115288604825) (lf 7379517368183718068248) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901705) (lf 7822320312737077985344) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 1062977069569114216) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88859811120682653817520134) (lf 878307492936286266) (lf 1071950177185005610) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 100066161770526) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600517712) (lf 8855392031758801862734) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 882780298319200264) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 129753378816036) (lf 11208417415)) (node (lf 34637904994319) (lf 16913031292) (lf 1062963868517138492) (lf 34637904994319)) (node (lf 12249124504285802504260) (lf 131952670539816) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136904835915945) (lf 1826876) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 3514795) (lf 114362363281476) (lf 11879456911)) (node (lf 34638307680295) (lf 13422952520) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 8265096208204882935862) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 140751649767472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 10200834072) (lf 8707800041680603316260) (lf 1269787)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 9150539929242110165056) (lf 1007709) (lf 1007709)) (node (lf 8121147507) (lf 7010402333927667777544) (lf 8121147507) (lf 8121147507))) (node (node (lf 31339370061863) (lf 954868679756480547) (lf 1153049059365027882) (lf 31339370061863)) (node (lf 117111478853765) (lf 8855355976573503766558) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 138552693194836) (lf 1990885) (lf 1990885)) (node (lf 141304224751841) (lf 9003056017858387312648) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 84122371432581) (lf 3391803) (lf 11408998442) (lf 84122371432581)) (node (lf 35737416622121) (lf 954849992085504030) (lf 8707800055974254477374) (lf 35737416622121)) (node (lf 100949364644900102929465358) (lf 900825483422728238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 1004403882979688484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46730922074117) (lf 3441009) (lf 17181818990) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 15033565280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 8265006138411358617658) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363537) (lf 1062965522885083192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 8781478932684030279718) (lf 1302559)) (node (lf 35738356211743) (lf 7822338305145354944536) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 112163608428616) (lf 1728715) (lf 1728715)) (node (lf 13872496543862660726840) (lf 6125057697579801018376) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 89464347826477860678582280) (lf 1080973872671359048) (lf 140749300006960) (lf 89464347826477860678582280)) (node (lf 44535120453701) (lf 918826688060964904) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 1004396184519131144) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 6789140487533087719438) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p34954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19143bf540d87160eea9dcc167277116f629c84a90b79502e273858aa81318cc33c5407a56a008a9c9c5b52725501625f8490a80704740d854018226055a9ffc59d098e172a9fec3d121bd4b0e2dc838d25854fee2d284faa78f2214446893111be20e446e93c703054fe69cd812711c2060c421c89110854fde2ce84c90b9921d648c8874a7eb23649f9c91910614fc635092b0a7df1dac3b485f8a7db16849ee53eb821e008a9f4c5ad27c94dbe9b78182a7cf24a449387c2a7cb1ec43ea53bd910a223449888df107223740c185610b814e4e2a79392a77716bc0b285bf11aa24c4093838727754eb69de8838908321049d683aca7c709b48fd53e1819612329efc4e30b4613ea9eec4e309f54f6e850907904ce41a29ecc12f27194f5e30786b8a7ab42cc1d39096a7a701940a744f789c613da9e8c8df11b94f3e08a84faa79b4b2c0a553cb824e4e3204bc3f50a59025604a8009012d4f2618483aaa78f14142e047438e861d442fc53c585060eba9e1c7ab06de1f029e0c2ab06cd4efe2ab8156a77b24c446a53bb9072060a9dcc5b9071e04fc0c853b78aae4de297dc13d25f54ed60b880c3031d4ece2d0817ca70314dc26f9380a7634af41d593af91ba4eb646f888ca757154c33687a0a71716d42a7938aa75316a435987d6a74f1db409f82ab064e0bfa9d2c0fb02f94e8e06180b300454e86089817ca73f04540be539d872204fc961539b8a7a17029ccc931110a0eaa9cbc1110212008a9b9c5b526e54e562da93938b42173a9c8c3f1086d4e3e4948926a71b16cc1bd816503054e2e2d087ed0b9d4e2620b88bd917a4e1e49488a2917f246445f538589be14c42799383a5b64af29c0c4f302964dfe45e8929105d4dce2a79372a6fb04cc0ab537b8f82170496cd2d9124d4de609b8156a6ef0aac17f474b8e5a1f023a0c7410e9617e29bac8df10814dce2cf87df0b9d4dc646e88df12394dbe1d5936d907224c444246c18b6a1b029b5c5470b4e13e21eec5a307ba13e29b4c3170a86053a9b3c0a3261d213e035863d909e248440b463b8c7a18ec29653658d2a1b3a487c1a30c7a243a9b1c5f10bca01540e75361923a20d646f8834a6bf183c33b535d8c1e1aea9adc6390d9d4d66055858aa6af1a3c11b53558c66083499353538c5a1b3a14fc701076e0a7a424c82911f221229a8c76d269f154c339879ea69b16b43ea489b91a6226a9a5c46508e2162a9a4c3f3086d4d1e10481d0a68b189c3295343814608d29a0c3f500454cfe1e284ed07b14b962a3852c921f01840e8480f80824b923d1c80f121d1e6e3cd85170f4523c648888f0a67b1a2435c533b82ee05d401153399262244a99bc5ed0d9d1ff63fe8006a66b016c11c85e503a51ffe3ff8006a667186c35c48659212248c477428d90ca0a321f4c3c908de0fa21edc3c50c1613b41ed48679242219a41bc14f102b205441b53318e7a0414405890c8fa71f4c2ba87daa65f0f241f4532d878a0f6c995c73d26532264485c8f912154c9e02d81ce90a7248442748039006214a475c5d9101e23aa992c6b726471a2c346858aa6431a243674865909e2484432531f8bf2008c0e485f900461dc498ec14106054c6610081a1263a06c42ed85dd26314c76004800b039e179411c486b8d1e08e2403c80710d54c6e0b6836690d30f24021862107c920ae1e480430c420f9a405c80b105510e6428892310d100160cf81e705b610e400282a6a633073c0098238a62f151c98ac5a709f5225e4888896a6270684021862103614c4634c80ad04754c3e34a82388d83166c2a285cc8d7b1af42ee86c0a61b0674026826503794c2e498883881b318b433a40d781ae004c06c5307a6164c1c252849715dd4c2e9838ad909362b4a58bc31506160c5c58b52b3861e0c6459e52ada5664ab2984c4a50c8a4a62983cae115ca127c56853058092189c0de4c5b98ba316c39a8c4ea5674ac436c92b2a60708b411286150ce93f3e289851102d63eee056858a9f4f1c9c308875a9ec33eec3bb8fe69ebf0ccc1e14f5b9ebe3d6c7b082691f4d3d6e139826b1eb53d7e7ce8f5f04da3f3a453c6390d121b52409c3af1023245c48c8888829b246c48e88111026229c41a84150a160532980c91b25ff240c45352fd8b6a153426785cca5f7031c978467f8e2219f633f85db0cf94be638b829ea5ef078c0eb8f8aa5eb16d42a787e90b9d4bce2da84af08861232978c167031d4b462db92d0a5df1a5c11c52eda5da1bac3749242a5db47ac37291eca5d70dac974c7b50f6617e2973c171004510e631381be886710e428a8432a5cb0f2427a861d07d14b8e1e484690c4204841f446918d261a442c552e18aaa056296fc16902d6008a96ec55502b54b6e46b8657925222f232ac6570baa195296cc92911ad4b5e21e8456a5ab112424948b5902622d2969c5b707e2110c256848ca5a30fc424852cf8b6a13042ce85caa59b1ec43ec46d3888611ca368c6d30bca1b42965c839126220b245bc3310aae056a0aec235047205b434b86990b15054e0ae851902a50d9644a8923116d0d8e1b2858906c54b263088674a58f17942ed92c5816a1aea35ac6ad0d6a17e2961c17303214b062a183110ef94ae61bf92b8a57f0ce40ac52bd8b5e14c42c785c0a577059c0c852b9825e060a95bc53d0b794ad605080a50b15) (ReplayFast.packedGroup 6 0x23960d1934691bf0c54959489183c24bda2e2c1e9260906162d981848373066c0dc45c38b5e1712153c19f054d0a960cf82a48553067c15441bd833606f20e0c19b038106ee0cd81ba8467067411943d7878a0f5a1ecc3c507b111f62d8847c89e7137c27944ef89be13ba240c5af0b8506262d98188830316cc0c041878b66061a23fc5b1090111ee2d8847a835716c423f4199833206aa440c8911101203646f880c9003244440048279222209a465c92311951ffe49187fe91c7248c484489592462252423c923108d22b648188ac90b7240c42d450f9232143a464c919122d227e494889e915724a445548839262232243ec93110f9218e498886287df220c1f748d3910623ea468c88311ed2276441889c9047234c411481d91a6207243dc8f910f520a647c8828919f248446747fd92421ff22ecc8e70bb1233e47185d8919b23a42ec48cb91ca17622b6c8d10ad92326466856c913f233c2b6450f9192143a406c8cb0a1d0fbe44f83ee800f20340034805900a001a400c801000d536e31381bf833606fa2dec5af0b79536609781838b66060aa6bc53d0b7f16bc2df54d582ce04cc0c852c18ec64b0295cc5b325714fde2da93f6a9171f8ca4553b786624eda9b5c4e326d5504e2da941287b700b41ed5351865e4d42993c1a3264d4d9e0d29366a5f716e497d52f18b724bc2977c1a525dd4b562db92d487c30f241f043e787920f9a395c4e70e5503e627480f8836306840d841d1834607420e9c1a303a508d60d282348ba316d42e845cf8b6a173a2e6c5b50b99172e2da85ca839f068c0e741cd834607320e5c1a3039513fe27184fe89f3138c27c44fd89c613f2225c3cd08950f8e1e483e287cb0f241f2448d8b6e12322e9c5b50ba508de0d282368477069411d4239834a08e2247c5b7091d122e2db848a892316dc24844938b6e124a15bc1a7056d22de09b88b6832b16e40ca418f8b72063a0c8c5b90321064e2dc8192a95b1534a5641978722065a9abc1a526ad4d560d19354a623069498852cf8a9a4b3aa69c0b3015e5346011939702620552a0ac5a128294aee2dc92ba89f7152427d54cf82ca53361ba949a89f7169c271812109f5532e35e86a1217553262dc92fb015e0374011813925e1531e1f884b9086d13ee3a984faa98b04a495bc53d0b5e053c9fa92b6a98714f495e8837906e2382a60d3b5004552fe018808ca97b18443ad94bb8bce19daa5cc5a702fa047c08794b2a8a3169c271812128a11f6e35787550fb552dea0e94b5821a0474a59c0af004552c62db83f10a594ed62dc93b4a95f13b476e54ad8b6a167426085cca95724b4457c8df115d52a6461892ca7ff16d49ff539b87d64b5c2089387a70e22aa46ec8bd081d20c62d7939b11ba236446f8919123a20c4a4440c78186031c01154898a860c64033864b291117062d785c0a94f134404381550a5210da493c53b124d529618787630ef9528e17e87c0a943150c18c80670c96053c9b0877e924f249c3e0549f922a1de2a4ec32528ad526e2d981270305526607d93dca92f03ec0ab48398a0a20e2a4ac64b0efd524e3d787ad0bf152462bb948f8b121f62452c9191149521e3579486a91b20c448c8889075551ae2cf946aa917167ca0a5489a8fe053aa43c6a90bf152162da859f0fc6173aa0ac5b528294f862dc83f109724f82a41c30f29031d8c3bf53cf8a964f3a450c8b1114113c626f84f0a8d351a41d854438b66510a41cc5b3075e22144448931123220e448b818328ff14343bf547d87a24a3aa3dc3eb082923fe3788917123223fa9fdc54927f551e6183828b075d51de0d082cea8eb0f442075403859e500c1684809800e234c40453f98b664fe29e7c757279d4c3e0d2930ea8e7049c0a5547189be03ec279546f8a520552461c8df118522c649888b0a8db1ec43a787d490d70694435546b8fc6509aa34c14b27e622229fdc4e327f50f7627183dc9203240c48054678ed619643cc53fb8e9a4fea9e7c4e30b4a4f3aa32c1330b72063c0ad81570186042ca1d5463836a0ba2a30c4b725a1517e09482e703d2053a9b7c5b326dd249e3be82fd85fa249a9b6c37b024e0eac9b6938ca8bb4e3c44354598a8651629f5d43d0ef9048e09193ea832f16e409f8173032d516e21d858aa7831ec49e0542b89c6169ca15545982964d843be42fd9252245217dc2fb0a560bf2a2bc115026e152c0ab54558aea15dc1b3545389be1cd427954518eae13ea9cec5b92739513e1b783aaa89b0e64868544ba74a4e02a24c5512801511e07d944582da05f2a00c137064a5002a21c18326da0ebaa20c2ab064a0b42a1fc5b50fde5052a1ec657122950ee03f807300454dee3f2829507854c5e2d7853b0b264dea439c4e3262d0d4e172835310e621fe494887ea873137c1e884eea86f00c405c4871926221c2a1ac9150ef94e7e2d3939ea7cb16b40b693e528670b240be5339a67221c2a0bc113066a505c0748152a863044ca17c16d2839231e49888c70a1d4e661bf939927b14c562719314a85b138ca15c1150a9613eaa14c72d0ef9509e2da84cd0a9a172aa12c16d072d4e6641c836f2731508e0b693a0911f2244447542182ce507e089941d8b5a05f2459c9031165506e3ab85a50fa9506619a8152a82f0cd41e1541589a61742a09c7e70b3e173aa08c53f281f)) (q (ReplayFast.packedGroup 6 0x9c202840b118e158c27084550d3e23344058104ac6b03bca64c0b3299158ce04480eeac63059c2d5817ca5af0e341e0490587a2163c96b88ab120958be03a92deac5b05cc0c954d98a3214a421a53ada75a5362b15c3f901921232b04c0892c11540e2c79502a96702cca59484d909a0f5aa6fc16f29bd58a63be82fd0f89589e09c92baac4b059c0be56238ca201acb10c81d11e9587e21e81aaa9e704f4a7956178b3a585ab0ec4bd0ba1586e29a853f16e137066e086c7193d2036406877ea7d71cd49f555d98b3a5762b0cc54d099e174ab0bc4c90ba1585635087ab0f85584e2a684cd0ba558461e890e4a7d74fac277560f8bda1aeaadfd5bf031158363b195dcac171a9c3e156098ce2134421951f98ec633d2679c23d049609248de4c79848609148fc4bb399e6581c63c83851765581e1c483831791581629d9604a79b049c9e6949aac0b14d42a18b8c883f10ac20f852c8c6318c4317852cac071a949845601ac0257fc29d85430a7e2dcab00c5310a6e14cc5b955ff972214f46e855fd9156116aae1c6112b8557ee1218249234957e635980b8abef1d8c55b55f58252052aaf9c3d109e157c63b18ce6abdf4f442df55ed8efa57ae9b885beabd31d8c67555e78a8623249f9877f0a1a052aaf2c36725de0d8aaf1c7b10fae21ac1b555e189761742aefc0a32b51577629a95db8e6a165caa955d9898e1742aebc54d0b9d57561f884b7086d574e1bf812f122e0eaa96ec08b065a04dc96e55a3ab4617029b5c3df023e4daaae8c5150b95573e3aa87d2ab9b0e2c1559454ab971cd43be55c98aa619b421755c78a665402ae2c0a90045239e05488e6ab87183c3e955c18d1e4ccaadfd53908fd56f615985f8ab77028c11c55b980aa52faadbc3cd0b1556d630f875aab67529c9b892bca7571fac9d555b18ea21e6aad7c58f0b7d56b628a848aa75b4eb495e55ab8d3202b411c53778a32145c1c59376ab53177411c55a782da4f02335c6610cd617e21f7c16d07164f02003c3ef000d569634485f8ab474dc496055a185f60b3c98c8362ab3f23649f988d510e204a40a5814f01f60194168822d054606cc173484d913a2132acec66f0f35566e30c83e482e305c4066818e901b203448e491f8c3a0f82440c881125d210e421891eab332474acbd3d10b81565619c8152ab2700f427c55918d661abc1f2558f8a4e10daac6c3f109151f4635a94930fa1562e2b3845aab13021c0a95587807a0f8aac2c52b02ad560e01e861d07cd56061f59384a9f3163c29884a307a253e2abfc0c90045540ea8184f2aafb16b4a47557b80b6074aabcc7772175523ea47941caaef192ca4155758b564b7c0be46d389621b4aab9c0070ec21d7c4755571810a054a334c6690bf155be1e89288aadb19c42688293086608bc020956b8c424cbaab4c2cd1f4e0b52ab3c8b311b55596099815aaac712649c2555982265562ab0c38502ca5362a68c13529a1557e3208778aabb0fc426c555b8d121aeaaacc33d02a5555e1e8939aaaab0154113538987a216549c484f0aaa74fac27955518e5a13caaa7c03d07c95536a5487bcaa9722ac22f5549819e4bc2aa3c09f0171551646c88a5082d550e26695418b4254fe2a685ccaa7b2294208553b838a1dc431f553782da1ec4a9b5539916620fa04bc059012d54de3eb87d50b16185c34686baaa6b11ac05c54718e5a51c2a99c69d08bd54c6286877ca7531acc9d487db0b0a54be239803d07cd1dbe3b782af0e5554b695a80b8aa571514a2849278a8a249aa94d51726c25202a93c033011d549630892c92a47179c3ad54ef917a13ba09dc13b29dd5486054930eaa3f00c405c8013011d52663969498a9030c44a40551d87e21232a8dc54728a1519ea3394930fa954661e89506aa2f04a4188814eaa2b0fac23e48cb919623baa89c6170d711116222858aaa23153c3f485d2aa1f168497e49238282248aa86c54f0fd2172aa85c54f0fbe172aa84c03d265e186430e87d8aa0f163c39a92bd25b74b6c27755058112154c33994c6aa07195c46b85c0aa030f4427894ff88aa53f645688c0a9f74bec07094f5815e02cca7a54f989e2195c482c8d70b7d23762ca83d111ba13c245ac8b5120953de090875aa70f103c9c38454a9eb4bc4a79c139004553c628c92f0a68f154c3399347086953be15680f8a9db18741f254eb829a1dfaa1ed43d09dd50d6221848aa70314dc39a859709e64e0432b850d286953a62a794e78b421732200c7630a6e137c39a85972582244c48a88c70cae100427754e582ce5072a71c58f0e6a53862df92db09e5537e09c80f8a5c74b8c27f533587a24cd2a6ec405118d501630983e4a63b070c98e53c7a80a1de29ddc8c927764f1c1e7872d09fd53163fe8824a94f1cd4960545fa6e2170aa02c509081d4f1e3228780a77b1ec41b353bb914a2324322840f0a121dfa9c2c43d08f54dfe15f820706014d1e293879ea66b4dfc278532d8ce610ca982c61307c14bde0d781ad265d4b8e43482d48fff009c07e806b0ffe2062959c30d298924c6019803709f124a602b852c924f166c2e549238276008a490c30d28bd24662c98926922f16bc9de49118b5e4f1a484c60b265905362a0814c82bb06940ae49038aaa529a47dc53d277523e62c7938491ef00ec97148e98b6e5012473c1a52669) (q (ReplayFast.packedGroup 6 0x1dd413d8e311d3b0dcc6324e319d3a3c4c78f819b0c4e17fc32788ed10a606f42e2804d1c1a5adc7184c039cc615bca368c0298735c9c61c8ecf18073b84791827b06e6300a767d7271872398c2be857b0ade1f5415e836b0146578a61cc39f0b6a1fe43fa97231d9e30e4b8f8f0b849a09247474c398b6e14842da85130e0a1c2c35786b31daa3c4c787945107d230e47854ed584923932767c5b70a4216d42898ecb2dc61c1438586af2dbe1acc76a945107d23b3c61cc42f080e30e2b93c39f0b6a0a147a587f90fea3b2cb9196e30e0a5b82b91c2b9058a0b1cb914f4b9d5e3b840eb81e103c63a5470f96e91e95398e1cf85b90732398ab92c1a5047617bc01157238af615bc3ec82d30d5e06c2b6ac23d1d055b06b6a96c0ae3f3c5c765824b1d055c0e29185b50a261c343e697029e4b3c8c76182471ea93a6630f81b09cc73a647314e85ae3e3c949ab8eb704863a14b90c03b2cd55c7e123824f1d6e3a14b8ec0a3047600ecb8dc5dd03615b8e2bd856f1db21f6412796e29cb7396c73157198fb21fd2b8bc0a304695c5630a9713807606c2b88c37b16b15c3e2dc93192dde0e6ab86c2ed07355c2e39182a8ae130e6c1b34a158b824af42c88a14ae0f18cc30796ceae0b0594a4d56e98c2a5ba2b81c79f0ff15ba610d8efd806a06c273fc2ab07353826b748e7f1c1207d477e57018bca1aeab7fc57b0ade1f64b7d56fd8e1a0a62b7dc5230b6a144c3fa87f70e261e7ab7cc6332def1c149af56f595125bce1bd8ac2ade301540e856ef8a46149418183012db25aa2b62c5b91d325b14b64d6c919115b8e1638e7c9c5b09b47284df183aa38b471281f303e238d4b718df0addb0edc73a56ab8a461494b5556eb80b6072ab62cd051d335b14b754e03adda3a6470181db1cf95bb6b7681d703c237e2b76cdfd03da39dab75cc7d0b720dec5da4c6f8b722ed4b5a8c6eadd35ba40fe81f11d155ba670981f31bf15b9e02a81ceadcb01540e556e380aa18cc0e756e1adc25b8c73b81ef1d455b8e0f181d71d155b8673e8ed503ba3a62b6fced30e163b82b6ec04700d55b6e5d68389182538ee6028e3b070e308a71dc5b9175938a671d8e2904e63b0271dc26b04d238eab6cc5b906ae0e6272dc3a11cb55b5e3918738adab16d43e687f6ada7397c72a83a71cb55b462be857b0a4614942dc836706020e6ab67c1cf003217e2b66c0492d595b2e1c28d04ad930e1c5eb56c78c72073a071c5b70b72038c06b42d986a20b6415256c58b720e041bc8bc8ad8701240df56c18af616d42b787f70ff21d3c3ec56b78b6e16e4b5b41bb90a606eab5fc10d02f95af637096bb8c461942b5cc04d04e25ab2b54c5b92d520e6ab5bc0dd01ad5ad61c28c7cad6716dc37c86d0ad63037c06b56af864a056ab56c62903795aa6b548398987330e461a849918655aae1908302ad5315f42bd96a8ab5f14c4ad756a985560daab53c651229f234442c4f878afa15bc0be450d8aa2173a171c2e303e607c47e642e3a29e07f47c342e185c6143417056a5859e13d416656a380c2016c24656a180d6227440f569f8aa24fdab4ec3eb093a11f20d5c6c7094206aa509ca151426008a6c1cd831af212746d24d75894e35d2b4dc49b093e35da6bac4a1095235d26c1c4990946360ab4cc48b0926039426e56978a9216943a684f6ad2b1b2c1fb848a885310a4309803707cd1996043890302aa1994294932f08615a4e29c849d0b7d5a4629c85c28233152c03f811902a95a3e08a85a70a9613e49ee861d016602d405783e5010e53440aa568d8d1e5a2e30d86baad13191c3228c38ad0f43dc85086e721e55a1608a84f89f6f3edc89c910d03ca3e2a7dbcfb703b207c47c94fb79f6e076c8bd55fd8a7657f42e156839202236aafed5fd11b5596e14a83c09f1f186430e87d2920b128c4824f7f9f1e07bc0f181fb1efd3e3eb2d81f503ba3e3ab2dd65b1f055a06b4091bb228a08f48fb5681ad0208fc124911cad0344b4121919cacff00cc049567d85aa03d415b567b8c361f4ab3cc0df01da1232b3bc53b094e57b28b3d26b23be090c8b3567588d61362b39c645131959c68cb9129048647c2b36d66d2cdf59bc8a8824d227d59be124824b249d59b68949205049e47c2b35c61b036159a60ee81e32251599e1a791caaccb27f4b328a01094e27d2b32c4a90946286a4feca3d13fa127c51254e18a625382ae1d5c30ced598e118908eacc309f483c565f8d2a08dab2ec08300f2008ab2dc1e9220955ee31c957aacb3166c2a285ceacaf06ac2ae85beacab19c4aea56538b2216fab28c591094e16fab27c1a3034208a2a62c03f008613e2a4cc6a721f50416013949b030e15940b18161008e143c08283c72989517e46493f32931503e29d84a928be503a173c19b033e0b9aafec9010dd9190eafe88d689c3190c270564d8b4e5112b25c829020959262a1814aa933150c96094990295591e2ba857706d159162688671086d590e294813d091a5906224802287bb151c1ee563f8d1a112ab1ec547086d58ee11c86950d1e1c72b13c25b20ed52e62f28674a5cf00e4ac940c7ac4e031a0cad2df2971031e0639627032a064c09e92e6ac7305ac0b49637810201d401153a38f561f02466c09f01a9202e0b392fb2c4e4e8c0c945638a7a1702270c4a30b2614f42d792b70296) (ReplayFast.packedGroup 6 0x4edc3f59665056e4a6c92f915f06ae090c8eb5327852a1fac1e1529b9e96287c3528a529f27191c9544f878bd2178433d8e850ced3d56af7892c9e9f1664ac587bc9e971a9c3518a1a9e8b0cd41dd4f3782264eda74ec5a71d393ca62a2859b09ed3c961e685ef079617a425e8ef29e3f0f241e6859d099211ca78dc3c9079617a42f0854d099e10bc21880890ced3c5e1e48e9c9e271edc2c54f0b8e6a1f12515c5ad02421d5ca474a29949a0f242d68e9d00220f342f785f300420f2c2f485e102260cd4a22958902a655c405a867500ca03ac06e80e90362123416686cd13ea0adca00852f145228d450e8a031456163caab4a2993ea3c2c5198a1b140224164828a289e173c1c32396729e0f4a6490a86dd25353bce367848a9dc31b3c2494ed9842606c276ac5ef0bc24b12765c7d50b1205f2761c5890fad3b0652c8ebf8d8e2692747c5912ced3a162688e8e91233dfc7428891221a07b47c94ebd87920f2c2aa8434939b27349bd893a9d6f16242ba817c9d6b16249a64eb386663ac614883c29d5f0d6c2c54ea98f621f5a753c5ad079a1394751c16d13ef1ec42c549f593ea126425189f693eb283c24e89f49d3b152cb424e9182ce162a321c591093210f432195ae9d1f0f241e580870aaa10c2332c5550cc93a167bf8fb1225a076c8bb4e8387920f2cae44e7d842a500a73cc2152e2939be2ab84e507961db409b852c9cc70d0c9df4e5b9bfa0daa726c27d233d38ee5118a0d07a228e271cc3172c9138b617d81c3038a4cec974836688930314224848c8f8b165caa684f28cd3166c27c44f589ea0f9a32fc65f0cd11efe3df855f0f8938a635186ec8a1b16842864e218a76538a70fc55f0ad64fe2706ce0d1c3e3ad41248e789c3f08fcb6a4e0d9d9639f41218eb09bef038c6fb4dff8012004c05c4df9ae3e37e4124824f1db137e673e824d1d1d0fa601e861907d137c60718e551cbe08fc1268e511bfa39ba637ce5f049a39ba4d0cebb04863c3a3c9cec304863c8a319cac3070a2ada2b7c5b70b6a59d2071c57d0af61e4c4d0837506d25b1463783212d56038c2b78291051e16dc3688e29155915be4d0857d0af61e4c1ba83692d8a31bc19096ab01c6068c291852505fe0abc71d856f1be218cc7598e7903e237e40f98dff1d7a4d8cb8346338afa15ec1ba83691c7609a47068055039e18cc70f834d01d22a7a70fcef31e2607cc7414e0d9c3e090c70681f11de5387e741834d18f915be4d0857d0af61e4c1ba83692d8a31bc19085230a4a0bfc2b78e09857e05f2071c5b70b72038c06b828f1c76388499393550bb606c47044c6f8b7231bc70f9607070e32d2710c5b70b72002400580da9343268471c8e2093431e4c4d08e4d1c5a396a726c9a11c9a1e4cb598f249cb73b0478d82650486091c7548e911e9e0804b904e4d8f26396c75b8e4d0b6e1c043684e5b8f260edcb5449a19cea1e4c304857d0af63224556828f076e0da47428f06933f267c4d085f89c9b09b479447939bfa1e4c2b7857d02fa15ec051823506ce0afc7134e1f8b7231bcb038bbe9c270afc1b347939bfa1e4c98c8e268f2739d470985b9076e0e64b6c82992da2387c3868793058e389a71cc5b70b725ac270fc5b907360c9cb684e139c260844b76970e9c2716e470996ed07360c8cb774e138a46144c104820d1c260edc3d081a50af615bc051934310d608e41ab87d70bba17b416694f7059d384e10496d9059e387c051886b1c25387eb60870d1c4d18262dc839f1cc6182470f8e391c9a396c1cd96a905565bbc0e180a304720b342f78e8b807239de08680229cb7396c72f4e4d9c72182473a96d3073e085472696ff2e065bea726ce390c125b4c1008e63073e0b04b684e398c1239d4b69839f2dfa1824b698e75073e5bfc7138e3580763a62713ce5f1cde093c7264e2584720daa70fc57d0af6385e0d381a506d537f6051886a9bf337e475a82451e2d37e6121824f1d7d37de72a8ed51cbd17160cd85c4980703c40138ba98e464cc2304ce630c120c8c1cf857d0af616e42b7839b06ce0aec0be47938af616d42b7870d2e3118263c9839f0c12211607482968c133a743c9839f0a42144c14c829701da037c6018dfd1c3e10dc73a870d0e02385c3048e771d1637e47448e251d5e3a42304c5210a2610dc3048e691bee00a40cc88451096214c40e8ba9081a3a8c71a96b91e892ea62db85b917522ff461a806b017e01247134e178a42144c21b8ea71e823d3c79b8e171c723abe206827117f9387e38987091c273a547aa824f1e4537f66fe87131d5e3a540ed8e1e9bfb37f473b8e8b03d237e26fecee11bfa07747094ee183b607d47514e9d9cc60e7c2be857b0b7239d474e839b039a072c2f2801304720da274ece63073e15f42da82ed064e4f043fa4e3181d256e23c9c7931cc60e7c61c82bb1f0d380e2f28238987315f42bd85b92e1a0d9a601ce630afa15ec01d82b90362577c1b547939cc60e7c29085230b6a1e4c0078011006200ec01c8e03180630e43fc87f51c621aa437a87050f9a1abc31f95bd05a538c6b8f8f0b2dc530e67708e9504923c8a3c9cc3918063d2c61c8c03064e398c1cf857d0af616e43c996e105725c22601cc030f261e3474e87dd1c613a7672a828918bd38c61cf85b50fee1b5c7188e9d1d953b3e48b83ae9c63)))) (q (q (ReplayFast.packedGroup 6 0x54c0b4816b0aaa59d4ac396fd147628f46e78d9328765b7c9fe56fdac0e137251dcd9b1bb2128c9fe4977947625e44bb8113283e0cd40a9816902d650ec5414a3badfa28ec51e8113283e0cd40a9816902d650ec57d56fd8b2214ec2e088d5261616b4a1196fcae1f02cc0d8570da5be52dab7fcbf52dfe2e7ab84c4950c8210caa4fc0fb0e5a0b2c279822f0cae1904a4f56ffae12049c2d696ff1bc633bcb76831111b24fcca239648ae130fbc5cf8de32dda23549858d332e0a0e1c652570784620d52b81c077086d5bfe6f196ed11aa4c2cb7ecd332ac233bab7dc0fb285d5bbe2d681210eae4b8ab76c5910ac50ca6194828f28195b8ea3996e1a7ea158ab6fc4a315f558ce03280fb2c650ea614183790d8e0ea437789011115552e25286452a96142446e56d996f22dbc59786a1017e1bb2b0ec7352c395b56666837f2da70a241d74a8f8c8a191c54756d186fe0dec65a5517aa2e2f22b67d68d059d5b161b7936c8ddb1b1cb0f88b50dd9587e363961ead8351741d656b38012002c06853918a9a12d49c8483982ca0dec41c96b291ff23fc3bf56b786da4db2b59c16506f6510ab01c37b024e5c149659368938b16842a289c4a45f0bf43de519fa25e31e48cf522d8ec6330a8dec1132c05469e8d391c9245e0d3c92751a7a45a46f41a591a6a45b0d441a6922cad6346c43bb91e2ad5f0f2c272852cad571a9437656a9a5ee08baa1ec53528795a769af860f2e01534628c94d0ad370ac4b4cc13101f15a16288851f02ad561628b9584acef04d40314ebd9d7a155404380b329a6178c2f5932f0cee53628aac3d10c964a3a7e8cfd1250207d48aa5675834e068c180546f8a2a51ba7c3c3f500c53af60438f871d79545e1bd9516ace710dc21896018c264cbaac9c1131d3a169c2a596010c3a564c1f2543782d6044c19c943702a548ce8ec9233069e4992b32c169034e0adc2f992deac83129c24d8aec913f137c2ca889ea9df587c45a86ee881f53bc20745d982365852038c8070bb101be037800100e11dee09b96ae8a071dec2818780ac6712943229388ac3b165429a864507a250f6a1e878082333a74b00811929d9586e09b8085065a056a785c5351e1525ae1bd836f12d5585619c957092ff0b541668727056d25aea71892f111e577a4b4c96912d6008a4bec97d12fe008a03dc13500f60552b03c11301d6054ab01c08b2b29580608a9314aa6754ccabe4e8b9d165072affc5990a7616fc46b938f11561cd47a755ef8b4e05b4af1c12102f9547625c951cabbf0db414483a8ab934e94aee55c38a9a12d42e655bd8b320f449f5554b8b2a50441e8954b1229555e2d09556a95352a427755b98a2a1732980d3dd0cd21cb41e787812602103aac5c5a10e5a1cd457c95578a8a04849ee5519aa322b0aaa6c4d12c6554a625e85cd0a2a14642468587031d04f62ca95f281e704f40798022aa330ddc55b551786ee2efaa85c67101120c8c116550783465b3aa71c5992c29538629c9518a91f150ca9453898a664e2246ec53311b9520634786ba9b0735d46c1541789425a6a9f0c58f29c131e611e8c78a7ab5814aff53c18a62541a9dac54329014dde2a19516a6c71684b0e44f58c3a13d2718c20b1c614d562a1961aa68702a411a533186424dda972d30b29354a8609992c28cd3151433450398aa2504a779c59f2a1538b6248848f07f25902512c5bd0952236e46d89010de1286e15581af035a38b250ac4e325c9141e98585b30f564e340b285071105283e16a82cd0e4e1d6a4e6c13302b64ed4a1d49c78792169c4e2c12109f1270e21e969c933b0dbcb0a497ba7aa0e841d190928f8f16b43e387e70ba203b41e147c7a6f63b544828a2b016a4d0c51483c90bd217843e3817f133a12544e2966512f6059450a83bb051e03a433b843292f7271c4e6897b138527161e685ef079617a4779499d82fe0f341e5899d2cf20eec50a816513a926760bf85ef003e08ec4b780ed077628545118165138e27344bdc9cb138a1a94321496fa10a431412390e8920b1f843a787d28f8f4dec76a8a2b016a28a41e483cd079617a43e383c3051e03a407696792b8610ccb0096651446241435292a0920b28cc500890514791f1e4bd858926f63b5451580b5268628a41e685ef0be600842fb83cb0bd217843e3896f13064ee415b86cf2806283c04480eb2d322672507c0190bd2074c4c183cd045a4c0c32093e1133a12545118a4d0b22283c29e853112b1283e2df88d91192259452e9481136d26762f7801f047628944e18a0f133a286450d8231094209f48cd4a258bde007c11d8a59144a1a944b84a25894e126c5124971a3ae485c11f925e92df0f242f485e1051e0edc07480df01da19dc0c9843312e225bc4bc497ba6f63b5451580b50b5a28a41e483cd079617a42f087d90fae1d3c3f3933102be059c0bc8a1507760a3c07480ed2cf219dc219966520723dca4b7c97b2c0625ba81cc9652072051c85b4a1586ea260c4b28a150a7a14dc5174a1592ca526c98588d5142a2932998c5ad079a1394a0e93310b154d0e9bd85ad1d4e50bc3d88ed50fb24cc61658df694534cc49bd85ef0bc2505c3f387e1258a28a2998c3c91d3a00441e685ef0be600841e585e10226054cac49571016a03a406e80eb03621afc1e183bb091a0b3416a875b2716) (ReplayFast.packedGroup 6 0x1e00393d312c229943968ba52e631f94765c5ad1d952996b9882950ec60b5c29d8a6512261df4182839d077529960038a652e632584003942f1749258600389610e5a1cd44398b9492c3001c4b087b916b20e140b29730ae5b235c9c7973b16b125a6b9d8b5092c302bc059800702da5114b2685730aea258439a8b9492c314ec2c889692ca61264268896512c22e2cacfd51d2b1a03249b380232aab0ac41b5496991ae236432b88c9294a2e544b48b28a7a7001c53a4a65a61655845ac43c78a7616442e088d5261655845324007825e0ff43b1853b0b2216bcb76831111aa235c46c8871115623249f982e7276a4b049bb94730c821cb4032802710e6555414a84d127a610cc2b2856902c2058c1e78457118e12641e386250096001aaaac72d11aa4c2cab08aa30e6a2b0c4ff8b06a92b0a44a4a4aa38a760c4446c93f328e64ddc3b1812f11aa21c4173930b0b5e04141c48aa2a92b0cccacf4b09a92a2c225ded555045d2eee1c3970492d313bc1e79608929f230c27748cb929e25dc46585a70a7616444b49733052a51140be815f0b12506cb96859117762edc7aa8bbcae67253c54449699196169c271859126d6151c439951b0e5a2a2414a944509a205f4057815f0afa05a44b4972d86420eec1ba972caa17070ca85572d97922fdc5da87ab18d75cec1b882312e8525a629d8591177a2edc4b4972d2e75253e4bb88cb0b4e14ec2268c6b052a51140be815f0b12253cb9c941b16760c8497183bb0e5a5cca59dc591167e2cec5a38f5589463d54b9d541b8fca506ab9dc7ab2e755ce62c896ed11aa4c2ca4d837507760c841998c13106233324a7c5a702fa15f40af9445052a14ec439951b09a21cb49e9894f06420eecb99c3752e632d6459c8ba50d4e0dc43d582312e861efa4a7c547138e02cc271853b0b222cec4a78b470f560654b9d972d80ee0fd449580ef086e2324b968096a7a7049cb7688d511b24c2c9f9949b03020dd405d83bb01de0c149e9572d8c821d743bc5555aaaa023a635cab714ea164429d85c111aa4c2c226972d2e662b0a47dc1690275232e4658bef11962efc1908a89052a5cf49bd974a9197232cb989739015e5cfc47d832126f608d4ba348fb8b22331c6578b43094623ec635573f852a5cf46735739889a2ac4b96973909463642b9ec32128195cc646585912e620c841998ccd169220c4609573191965cf4ba0829507764dec1ba853b0b221704b98973f11aa049c69c930b02ca060aba0c8cb2e7a5cdab9fd4e111063442b9ec53b0b225cf4190942f2e7d5cf629d85912e7a0a549bd940d2e7f333467a873525b55cf6226972d156d232e46583212e7a0a54268940d07764dec1ba80af046a5cfcba08bef2e972f245fb87352e931eac1b89316ae8302bc11a97412e8f327c6ef8d292e8b08c41b8907eae831264ba056b1ad62476aba1c88106a95d0629d85910b825cc446a81272616060c0c3970502be02ec691817d0ae65472b9fd0c5210a08fc84d57398b225ce2b9ec44d2e5a5cdc544573b86e2582ab9ccb951a5223ec64f573794ea2b0c2c8853b0b8223549859733ae0a0e1c556572d86420e2cb96573196b2220c5d2572d85560d8c1668ced81462942465cab719da339c5df88cb169133763f2942f07830e741e048cb8b2214ec2e088d7271e23549858499024e26d446591f919ba1cd444186a7196a1ef4a22856b0ae6060405d951c9197049c2c8853b0b82236426f83fd0b5e143c4658cf4936b0a543f2941d0782057ca6648cb878e26d44654ced956e13446768ce6a8531f9475b937b269a0c14a144ceda1de1f9467a8ccb8d4e57fa465c5910a76170446c88c911ae4e3c39a93c10efa1de41ea8453063218943de86510f4e1ea446549ff8fca4fa24bbc97713fe35b4226813325e2506406e80312a8d294601d80b893ff25dc6b697311bc629444ff973694a327fc0b3817d0b4e37624ffd3b902ce294407d94f916ea332c4ff8a0106221d8caee8ad92e663662528c4eb09be14ec2c885af27721134a728ced0ec65cb425192db07a216fc39a88d511b22e745298a5111920c44094877f118e2c04ac3840529f653247e9572da77253946768d992b662dd2676c4eb0a761644b96873519d95cc6b988de2ae6b04842d39624ae635cd4b98973782423762b98d7352e621cb44398dd8ae6b5cc439a81671bda2c0c97d8a5514b252da079c1672576064c04f80f2ae674beca5b57318a7616442e088d911924ee467792c1173d557621a955d08655cbea8d83e9086525de4bb8d6ca833044ca0c420b8aaa082ab96cce125b6332a105c03107760c0c074820b00aa024244fc1132e5911469c786570b3214d439a84ef08a2227a4b8c6a712e14b6e25183d125b616fab96c54b2b264e7c03d92deae57123c24983f109b95ca691c9271076a493ab93c3cf09fd5c8e35387beae3f0dc486457198d4e3d3a441c5990a76170426f93c10e6a220ab7fc3192175534ea6993dc9107235c9c788d50b6616640b287ab1106114622887bc92ef25dc22687b90d7a1dd435396df8fe243eaa69c54725c525de4bb8dec882f192c20b545790d213fa4bbc9772dfd4ff603d94d29d7b1554043807b1d7a05526e7c16b02d2044c039943b2cca28f60d082cc9477128c56c497792ee0caca2b8137089a044ca0f94012b0a)) (q (ReplayFast.packedGroup 6 0xe7409b88fb089f59d4a1d400792ee001c1e08bf1089e1f6c5898b0911962982584ca6116261f94b2d8b0905ae0e723edc44f01f62d243b1831102522c3c5ed87db150d2f6e4658bf6961f2a2416b8b0f17ed2efe1fa843696932a24584cbf726f60c845df444f889e2d240908b0914c12d263b180fb062257740908bee93ff49249ab91b2889f27fc2274b338a8e59524ffca89052a5cf45df444f824203ec5e48bef0f560f1e3538f0a829b192c0a643c1800e03ec4bb83c1089e27fc59983c714ea03ec4ff88cb17490f1e4bb80070782113c5998b4901f627fc1e34b4981f627fc16b8b4896a71264b294b49961e2e92599c0fb13fe29d409080fb13fe2c263b180fb089a2e54a7c95dd16f60c141878b29011255b24ffc12f2dda0c449fa9648889f0f040038977089e27fc5cc8b09119629ba584ca6f0fca0b5c58449ff92ee001c1e0844f025e1d8c07d831113fe1f6c6f349ff8782001c07d8311025e34c4ab092cb2c91113e2278b9a935f0c440979458889f1d8c07d83112bba04846e943c1800e25dc1e089af169225dc00383c1135e27fc2274aed819203ba53fd22f0ef927fe4ff89769437028c05c49ff86420e2c4c08a74889f26bc2278321174a4dec53a444f935e03ec090844e8adb0314abf444f8a7616442d98b59172a05943d584df1c42514c785844f117e15b24d7c53b0b2203ecb7688d70cae26bc53f8a1b024233d4673955113fd286e29d80fb2dda23649f9947306320c1446b86570b220e2c09083ef05560d8c0d28c651bbe297c50d84f30e5a0b3a53fc9af0a7603ecb7688d70cae1644a298a7f0242339a53fd6ed11ae195c29d859101f6514c0b6812711b24fcc0a4806528e60c64182838b02420aac1b3838b05560d8c0d282fb1472314c50d8291038a0b3c117861125d126beb7688d5261614ec07d88d927e651cc18c8121060a235c32b8591135e53e427883cf14fe0eec1ba970518463444b048ac294ff0a54b9b49af9a525c141c38c9e91971f949f2937a878325dc1e08aff052a5cf467547dba8b21cb44ff43c187822bfc6758de706424dea1e0c8cb1a6101c61e08d30800f001c5f887db000e25dc4d78b9b00e250bc6f347a9817e2bb23d3c5a70c5721cca2b4071ac9a01c21eac6170eb501c62cc83110a860d2409785b30ec6292c5238dd30d4e137c39a93eb2aa64b041ea80fd1226245443888c7271e1ef43d387a900e20e24651407185ca0ba4154862b00e126be4d78a7e961f1f94584c39d2cb52ace8e191a50492448a53fc2d71bce1f941ce965b15fd26be53f8b53070a05943d5859906e25cec492887d135d2a8e1fc849294ff34c41c2812f0622150c2cc8763089a1a9c1b8973b2c522494396873510e2374c1728a7d8b4e21cc27f82a310d20b4a3edc0070fb62fc2532d455288926c62d3858a8fb7001c3ed8b9a935f0d541188b3293030a541dd48cb82ca328c1c388ca9243053c20690b68fb7001c4bb87db130224846748cc915664dec75b9731060a0ccca0d872d181a337c325859507a250f24c0cceb06422bfc14a940d07760dd4698816511971eac2cc8c6b19451f6e003897711961f6c490c32115fe4dec6f347db936226bc67487e50b5a1f6c55984d11d6e5cc4a0e87d70e8e02cc96f86a900ee17e432d972e9197001c4bb88cb052a02cc057892119d60c8447d940d046a260465189b586e208c48d54981936a31d413c9092924302bc0598295089a0c1418c892111f631645268a49130127260e18022936b272c4e48c1d1303542c0114921936226bc60686712c120224aa6822f045a4bdc02d81949197001c57f43c1870e328a003c8cb0ec614ec2c88977089a001c1e08921161a128c2df88d711b222ac9c788c9130229949bd8b13136a5c62532c92114c126d63968735161e169c9714981860a0ccc584492185ae14ec4908295130226d4b2984a319ba2f6a4daca7f130314ec22689812ca6128c5ee498185ae236446492c1294e1cb45f785a72c9a13fc0be88692a9e05a416985df056d248629d89212ca6128c53e492191b22324960872d276a190418887630a76525453e864b14ed0f0616b853b1242260414a89b514ca2a8cb2984a307822de2551c76311b22324a148ba494cb1644b96965309462dea4dad42f2c9a2e945bd94e1172926064908a7492c3169c27f4921825e1d8c29d85af2dda0c4446a88d9261623249f99561276a4b040a786410e5a525449089b512c22604b268d112942308a4c0cd912942314a490d6ed11b2232496093b511aa4c2cab08ac30e5a0c44097853b11b24fcc0a787630b5e27fc490896189be1cd428784051b41248629d876306221904a4a812f11b24fcc0a7947311aa21c4173930b0b5e11340828aa30712169c27f886905a60a8c4908c04800f232c4bb8007162a258414a898114ca0b5c5fb83c18fca0f0253fc8d911924b04396973117ed2996a178bf693032604532872d0e6a21cc5f74a658b224b0448a938f2e762f224c0c0af016605b4a22964d0ae615d44c0873517dd260629d92c1123a4f44b29849909a2260c4c0959f17d1258609483110a7616444b08a65276a4b04320872d10e62a1c3f287d30d3a0fa42e088d711b222ac9f993772c9201942198495096e117c22d84ed087a2f8a532c5912b31258629d85912b461cb439a887314fd) (q (ReplayFast.packedGroup 6 0xdaa1e3c3c7000e1a8474c47a598a60c645ca43c78f4a168400386a10dae03ec3dc844d0eea203c5ed94bd14a2047416182cb05920f1c785838b1096490c3228647157e26ba785c3bb06c6028ca8580b8878f1a8407d90e320be43c43228647078e491478547a5800e1a843d28e99915a43e2425c599109522b622680070dae3f42425d4290a6a514c78588c10cae159c456891508ba116c1e884952a7e212a587c53528a51e9600386d701f61ee4226877517b6294408e82c305962c3c3ba87b9089a1b5c5ed86a10f4a0a3c50d8e9906c51e963ba87b914a2113436b8bdb066650340b686a1089a490450d836b0f4a3c2c57c524182da1a84057924104720dac3d28f0b28532e541888ce6961f1a8458741b990a606e2965d71f1a51490691c91ed049244ea587c237161d303601280070d421b5c2268c0d24821dd43dc86d70fe149063dc86bd256130362fd8025000e1a8436b87b9089a3032587d0c920be090c84449afa48244ecaee83c6909733349608b7a8bf7048401243c7805e18341ec889b10960662003c5fb0242001c18280fb064250a2003c1210bf60ccc18283c7073e05fc00385a101f61fbcaa1943f0ba24d5424a91010e6a0c8453695f115aa2a54325806729d517ee07d8121135e2e7c1e392cb161217eca144b098716503415595a0935f0f1c1cf817f000e16843f785d107861c3c38a8b09135e1ddc93587bb255526be35392b090f32c841878b42878f1dd43dc812105920b0c08e8a510e5a03ec43c83c68bf70c4467743c7889a4b2c0b694a714360d8c1b5838b0f4a17ec58789af078d529e1cf817f000e1684965816d015e542ca0694a704720dac3d28b0f06220f1aa85c0ed0ba208e41db8362a94f5034a14c5fb2bba3762965c6a725963c2c6ec43c7878e3382587c3c7171d272628c8517060259d44e448798eea1ee409082c9023a2944226880f073e05fc00385a10fde550c2e885cf07861444148870f0e2a21e49988b09161e2d265ca8b2922aa2dea587c3110632304a584c6a7249121e622687b910f229fe39287b6938b0fd403e843490f316842da8179256a162c05c84bd089500964e28b0f004a21e42268b09294e166435087b90d7a0c8419983050b4205f40b58169288a1dd4a1480b9001200ec01882d3056e177c2f3867703a243ec53f83b911222d22a14c32106660c142d0817d02d651143ba950f016619f487d83b9076a29fc39a950b057206c42ee823b234e50a460d550b8e6a3e4e6738d29070a59b253fcf9314fd52ae028808ca94f11343dc8b090d7a0b5435094a70e6a42ec3bb8b9517d32fa4b7490f0a94f1a8487c5495972a0f445bd4879804a27143538878a8b32fa485d4879889a1ee458486bd21f21cd46ec4025961e1684a2289c5161216643dc844d0eea1cb45ed817d02be00941828333064252f443c86a10b42511453f92c98c8e43c253fcabf248a29fc29a854316412afe3b18c1294a317742f6875a90f30c1443c85b3259617ec3be891508a2376243cc5350a862e3a2fdc76319dd009658785a10eea27143dc817d02d605a42268b0917b651145288025297a38d450785fb0bba1a8443c8abe9d330edc87d4abf8b42511411b86a102fa05ac2268e99157d49163d58c229d3302e40188be91652191c8b181f11fb92afe91c91b1048644ea43cc2770b4205f42c3950f01da03a42e693090a2a42ecb3c8be916de126cb6c4847863242fa2fdc7750f7211345848bdb292a1a9c85d40258f720e7c226877503aa0a3c05c8025007600c450782cd0bbe17ec15b82d7157e1a8485d8be9063621e4423819920bd2fa681e81471eed2afe353971f157d29462d087750f7205f42268b0917b651140bf83bb1d321a8452894bd1c6a1ee43ba8a0f0bb6177411b86cf248a2fa4323916303d648725f4d19f04fa2fa45fd4a5182d605a4a2c8a510076543c9644e9996123a645814a5194a251665079569059a089c2ef82f5056d3a663ba87b9077616840be816b089a2c245ed944502fe543c05992c9292a3a643dc8775141e51642ee823aa92b2e7c18c8c5ea8b31a9c8f68cf322754b26a2c81a10c3e1d6c2f385f325924b7c03a822d03860e72a2cca0f2ad208bc2f085e32c5d49168f692430dc24912a2bd647288930363ba8bdb181a43eaa14c647050e4872a0dc03114354f962528ad6a7a7187401e932e97b72f6c1ea49c5938a2c3c2a285a7089a05f4973937b82d602e2421c543024e1df44218188a5c7166422f94ab0f794b2e3d58d32a45f0be417b852c9fa31ee435e4e218b4e0b1c3154d89aa9e13fa66ec6bd21f53326289858a981b1ee43ba87f097d30dc4679914697c7185c30c84fe97b7177c2f686b696270c4418c8c0c938b11340598b0f2aae2714a87875907c92c3e584844d0f721af41cf817f07821a8487d87750f721fc4584c39f02fe1b5c00385a10fde550ca1f85d12cb24d545848333012a2c3c22685a102fa05aca1f80b9007600243f7965906660c8418281690ba21254a2295430eea2c4c39682d3056e177c2f3867b03a22d2444883b31fa20e24b5a4b498e6a314a589c7630efa2454455938f2e312c3e1cf817f0dae001c3f785a1288a1744584839f02fe1b5c00385a1287e1fbc19090cf06e22aba584c3c30e1e5262530c5350a7e36223edc335283256144c08a29015e) (ReplayFast.packedGroup 6 0x2d56a0c8031066a28a46e74b4982265854a1b4847889a044c19a8b250fca507c0b48589283256142d68775026e5004b3a85550aba5bf49f288472d1219f48734b25878616b40a9817d2d0a00c4074857d1d31211e2be815300625a1422695712a5901ee003807b28320cd41e180e915fd114600480b88503027c140407b800e0cd43ba807b0fe10fbe1098e3480f7001c089941900f60fbc0b6969b08a20b440d38aff0abb28a4057943a88a31dd45288113284615d40b6969b28322bfc0b68031145201cc05780230472069c1b543ef800e044c0bf87db15fd0ca62d981650f561142140c05101a101ee00381152c9a169c78b854b1d3a113403d844d2b26001a03dd36b00f64e7c19a949d113e59940d096a4800f001c19483ef108e0a042ae8a75089a1f9ca09854d19d61b5c3ba8a9b0cfa2d2254dc333051e22b22aec00706520fbc5d28281908e0a042ae94130a9a16843f385110b6a113467586d72a6e5c5c56f8aad15f23bd4561455d85022c1a1f0c0432ad50a0642386d70eea543c140828f0cfa0f843f390f50c8a191c61f43e18dae113435e855d089a543c14795870dae1af43ba867d0772377c54d8c3d0c8e0c6435292428503543c42386d7089a1dd41f087e7115a561c199867d05022c9461f8647050e4882140c7750dae19f46c886452442314c1408c9e964b1914a3e43e1889a543cac387750dae0f8433e8ddf1b422a6e32283d121c10f86a878da12a1e113419983e11bbe0f4436b844d0d7a1a9487143e187c60f8443480370c2608ba423c5a10b6a11344238a9b164a29cca0987e70a2215346758c9b171e2dd41e89537166a5c5c5cc8b54993711343f394130a9a33ac2d085d105221c545a44b25889a1dd414a950f051e2e3c5ce8b75164a19f43f38ceb22a92a6e42385a10b6a2a6ca0987e70a22153464d8ef7012a11346758fe09def16843f380ed0ba1326e2268ceb052254dcb8b8c9b1a1e598c6454c9ba1ca423c1e88d250462326a77ac3d1173308c48e94a9b908e3bd45cc8b010b421fbcaa185d1012a1c5454d8ef715b93bd64238291051e2c02423c8471dea29d2923c3d116a13bd62d0844d0eea50fca878b8f173a2dd43f388ad19d60ccc592867d22a9211e226884706663bd492394130fce153404a8ceb06663f8654e8af91fc22b7a923cef5160d3f861e880671fb13bde32580671fc13bd642383330b421134a1f950f17321f9c67587750cfa317c6cd91551bb133ae7c783e097331684a1f8dec908f22b45cc8ded18ca1fbc4234b99915a37b43f78f5e915b1f9c1e143ef87de2e641d983b906660e7c0bf83c10dae001c2268de7115a01c46988c5919461a941188647250a472c9408bdb8c1e52025ccc00707de2e646f388ad82da16b4a1782bb11592c4e009816b296d27fe2ee85e50ced0fbe5cd83ef15fd18ce0b68ef51dee4b921f7cb13051e049c1f7831918b10fbe589828f0c660ca41cf817f078258144ff8c591946191c1f795e919d61dfc1c481b517b527fe589839f02fe0f046518d3100e21a941189247076e27fa923d71723592c4e5898b9aa47f03ec6fbc72d2a652c4e57f86330b5a0ca41cf817f078258143e38b9902da1ec4a22940d2bd202bc91f87d905860b2c1b58df7034a05749b394b7248e0c445898cdf00ea1654a4f52479dfe3b1c36e8f00a47f50342d694450f6205b46fe836b057e48fc1888ceaa47f328c13e919323d2090c8924b99873e05fc5cc83c09ef705a415b4b999ef65c5c5cc8d309ef734c49ab8ca3046259825cccb99194539360a38f7a973308c43528e4c8c67001c1cf817f07822e64923872d0c662bf262bd67d059d18ce36b844d0c660a3c35e8c5719421a9418c9249076e48fc1c383891a5e2c246745247800e2bf4194800717320e7c0bf83c10dae11343ba8633051e1af462b86a50c8e0c6492394bd2485529e04f80d08c671b5c3ba8abe865318cc39695570651514e2ee85df0f6d50a62d384ff10e62f8caa754058bc617c435d4bbd977a01f411752e582ba0da28fcc5a70242534a319c007065257bc3194d898396073402f863a8c6704842d385451b12504c606830502fa057c1908a7323f2150c3be89130c664b9299cd50f01664b2e09092458a8a4fb4a7686689b130484606844d0a8a504cb2c87ef1bda1b042d393ed0cd2187435e92411b1229ca920c42512620f927e8c1790b153a662c4952c9b131a94a2c4c0d8242543c2a2844d27da19a450ac61d2a9d0ca60908328915b1ec41b583671bfa0ed43eb487987ea28523d2c5df2c1d17ee124916c844b01d40e182248abb1a9487d445988b2157422f4329800e0ca45158de6878f34c41c28cea8653001c2d3844d17c6379c3ab951b1b1100960748abe800f00941e385fb000e30320a6c87906320c446054007ab1622b439a800701f6543c19487a506420c145ca8c5319ce364432393b5094a019c0a647a58eea543c36b83290cfa11343dc85a10d7a02bc2da87350d421e940769309186e5bfc5b847a58e6a1b5c22687b90d7a1a843d28e9886531b5c22687b90b421af405785b50e6a1a84199828f065250a474cceff247247b40ae823f236122b64568e99000d3c2e3238c369d331cd435092ca981b17ec1e387351ba52f6e99c82e8957f1fc41e149af884650121e3c0250bf60f1c606484b8576))))) (q (q (q (ReplayFast.packedGroup 6 0x290453a4815887a129449688af08b51a7e15e8b6a88bb3c7476e824d1ea10af622e8815057a1a7c65287b10b42337439687d9139205b40bf839b1bfa0da266ed50f19ba2ab225ac54d07e212d42184cdd862e049c1c08283075e221444488b111924fcc74c850326d24a0457a4ca5857a4b9434fc2bd0d3e1172417c3cb26811a7ea878b072a1e0c5c093869e857b329440a882f08ba11340b68567062e0d2409386a505124ecc07d8e3927e6222465e83af057a0dd4ad396d52a96339a652c815105e11740b68cdd155a522c6524cdd862e049c2d08cbd11124fcc9d28e38997b0e0413d83ae905f117440a882f0eea1b5c3f9816d024e11342b38d5d0dae11343508cdc905f117440a816d024e11342b3882f197a35762a185a11bbe36842ca817d01f64cd471c4cbd8e6a11342b3958b1b223764a0a84d32b0e0dcc35390c3218a43242038705218d20be226816d0ace0c5c09385a1105e377c2ca944a905f05b42d0817d01f638e4417938f06e65c8a34fc69f07022ab2615c3cf08b1117622e87c5aa1e2b3a22ecacf08ba1b5c226881502da159c2d085b50eea561c0be80fb0d4a1f143d88ea71c2e30ac1828319062232f46ae8c2522aa32da6aec5950a8612941e895011cca516a65ecea71852455465d4c2b902a05b42d0817d089a117435280fb0ace358caa58d4493931ec40b682ab1cb51f163f98cdc88bb205422e8ace8acf048477a445d82da16842da95ef02fa02bc05980fb021a159c1828319062211743d88ea72916385c6159155197911763e285431a8a272439a845c8f8b278c6ae8c290f8a32ea4e4c9f11ad630bc66087c589a60aac4e485cc88bb1a9c22e87c48acf159ca458d6c8acf05b42d0817d01f657bc09385431a8a159cb24882f0cae4e6c09e8d60a7371cd46b1536d86464c729b0c16d0b4216d4982c8871cfd159e9828d7308bb159c2af86a71ac60f4458794fd08b94c162a18d730d4e1f163e28d629f77221c1b54ef58b4215149739244902b20547dd8ef5260a543c5615305a60a0c5c226952b2b0e1b5c0bf87751a2234a432283d121c242d433e8323072e5b4486853059586522c69952e5a8d6543c5814ef59dea3eea940c64100ca4e427ddc8151f762b3ca958543089a543ca4595871ada358c6a2859507a2191425290df097a356c1f588dd028e4e6a7ddc815159e54ac09385430b6611343ba950f2916561c6b68d631a8a137c1e88645094a328485a90e1097a19f46ad832307d648b440642bd862e049c15e494f87a2349a40ac815129e3c4e69c8ef5862e5ada40ac815129d24861b990c8857b1d8c1bf82bd118b22241d748159dea0c5cb628d29102a34ccb0e8920902b231418b96c51a2220542698ce892433444462d50f19d11e063c0936126d1205639a83172d8a1664093854307a256f4277943d0ec623143258cb5102a308c19189209deb1dd45208ce9862e5b14561494f929e35ca650d0df260a439a4a7c94f159d291e5239704981b1cd4641494f981a543c68285990a860d9c6b18d45125a1cd41e8894e981b30345674a7d870e3222525c4bd0d81291e1c38c82948708f48a64a41acb21b0426987f2910f3eec0ae404f809e05840b18805900a20a408048398ec60c2c3be46338c8a23fa2b5c60f0ce90a2e1458647107110163968a7c8097012c5cd43678b325cea15ec31711924fcc43a93b5258238e49b482e505d21c8c07884048097012c2d68fe10c120c5c226856502da1ec415e942f023a54b450d884b1cb10af60258fe10ad615946368317000e05fc1cd87b102da0d9c1b485ad015e37f431982bd259915ae0258fe10ad6569c1ba8317024e221c1d7888927e65bec71c488784f6328a2b5cfe10acb0c5cb5b8d30880b0aa421c85c480974a047f0804b0ad502f616a8617141d012e0ea8fe1017a31b418b81270a8616cc4438a43148233a4650876304f63c4ca2183af1c724da42b28163110a222498588c71192041402593b5080a1ffa443cfe118da0c5c093869e8f7b1cd43e0469f8b320dcc97240bd9fc20c5c0038775250257bc3fa90bf064602f22b5d5ef017b379c2cc8ef5062e049c2a18ca31496291c6f38c591ba609fc39a938101fa03fca2183af0ad6058c442888711124c2c32b938f1192061c27787bd0efa140c05e86010d3e55ca972c6a707564dbc942c8870ad64f9a940cfe1250234c41b78de6a5030c5c9b68d30a2ab1ec40b682ab06d616b458994b7207205740e1851d0601373e6e78022a07302bc05989229cff0dac73f83688eb31d6498a4fe1800e35a2635c7ab0b3231aa789c37f105a4fcc98588711112061c174825b075d31b61c0837f18d93bde1fd863e9deb0e046514ee18c8a129437741b98372205a74cc49b017e587a6e7c923038601d406483f900c533fe24d80bf031254e4b0f4c85811210da63ac8b3118101ee03d838106f631d203dccff070e3212003c44d0eea001c03d90390b4215442e6944902260cd4a0c942302ae4ecc0758031026a2d240489665084a0b441668e9d0342187c96f85f30eb533ae3508f4e993f1a9c6eb463b8c76074264dc5e90be61dccb574b998be617bc1e68f12964b17842f486748c6318c433a48478bd20f2c2f783cd1dc101ee003839f089a01ec2d68113066a5064a0f9423164a5a14018857d0b121f944bb88472a5a) (ReplayFast.packedGroup 6 0x15442cd811b0cd24f7430e924102aa054c09287c487bf141c2dd88490b76141c04e859b02363c5c334959307be001c4e0889e82571094656400d8aa2539cb4f85bb099e00345c5812b10931094689412bad3e564a006c4cf2d3e1dd4424836f001a04ac2cc8cd09093564c65748158f560d541d6880584821f0a095c775099e12f40068caf19a23384663881519b500362a881450b36046c2ec924527ba19f40068931298a1d2415b812a8a0f240404e42e78b3a131c2e6404f8e6a165c29a84df0b661d8c185837f025e20e49f595dd12260f14016930b10e2231c95c818705ce013a23cc28505122a5a1e9c3cf0c8250f2096c32526f104ae8538f6d206e415486380f1004e180c0fa81031092066204ec479295a22f426386c11482027405a8ce8813b4d544b1895f172a2dec5ac85970e6a05941bd93c3124a24b4985850711864e340c2809d161e13bc095812d07a62012520c4790b3a22f426386c119ce29d418b8a4115f1339e05a84788f030c5c033864b0f0122f623c859d073e1dd445e87f32c2e339c6748a7499cf29d418b90bf15f21cd467391009483511c9c0447988f22e1c18b96c51a3629046d5938101f635062d0944494830e7c3ba8a4115d5339e0b6943299cb016c06848419082060a66ec4972b01327e29d88c09237165c58748bd8d82596426387f2882b1cd42cb83eb0a7e246c281830502ae056c07d8065161e22f420a491b8b2e14fc48a891b0cae4bfc587947b01f601940aa4c6d8a36162a627c597278530ce6198d790c96310a619c6470c8a30ca5c5c30b27312d462ce84af2b7250d25a4c125292d2b1e9d788c09493133c36049e9aa7a236247fc763025e0b9443b93d126ea23fa4b5c8391226247498593d111ff4ae42b085c09183164c2e0480d8b261bbe29d95ec8cff1bbc45a847e8c671414a9844798b7610920c4c4a508f1012e1ba83ae800f012c0c493cf009601ec0c4844d084a001cac98551022a113474e85a10b9a4fb430e924102aa04d40a9872d079e0f2424a954326d6508ca1992df137627a44f787ab0d424b8a0c4c4250312001c6b14425809601ec2a885a10b9a113408986331d3a4fb4ac9936b084a4bf40a9937b286518ce025807b0b42508ca248113031215442e684950a1a001c3ba817f1692133c25e84d32c2a19fc5638633283a581c1cb80eb016603b40aa81352cca230416387cd1f2518ce2d98b510ec604bc4068a49051223fc4b586a50c6523fe6858d270a7e1a8447f480d889a1af46c58c4f1b7e327c29f864b07d63cf44064b5199ca33844b58cae9693062457c4ac7862a0c2c60548158d422052319cd8f19ca1d8c29f8632951f03b484e4815902a2672524c6451e151f16182936e8313001c0c4807b009651242d094230f8a14342a885cd1492113427587750fe6561c089941d169219fc0bf8397198635146b68d05070a0f44322927a9493134c56747c5800e06243e2807a91832924abe4189831201ec0259449000e05fc2d09423072e044c275844d2da223045478305062a0c2c0a98ccd1826020c1e883e321a123062d09423022615442e6850d0eea134cb0a87f30cfe50740b580b301d603b40aa8ac70512480c8f8864506da2302563ca5514b25342547c07b009651242d094232da20624003817f072e044c27585510b9a14342268775158e1fcca0e9587286e19fc5818adf151e0f4493d4ac78a6a1f8c55b8763158e2c1a0c4c04b00f646f4a248189062a0c2c609418980f6012ca2485a128465b44ae1954325fa14d426f8b03156e1d8c0978af503122b0a563d5bd15bd11e62ca83d10c8a11e2480c5a12845230660b86471a1d222e0899440887710ec24944798a7e23020c4c165093616ccaef8289110a222c98588c71202062423c96aa94973a741e4968e949359ac16947bf822655c203dc7bf1fc22bfc025844d00f6044c0438555279e1dd4a3796150166279e75e89e589a259ca03dc04b000e4f3c2d6817f089a29345248dd31b2a044ca0f8b1328460f44ac38169287601ec698815306da0c941cb924a8f7f2bfc02587bf13ca365408989e70eea11348de8ebc93cf012c3df89e51b2a2bfc0898555089a021c268946f0cca00f421849e5800e012c3ba87f50f7e27940bf949d2bde31b41cb90dc93cb27944f38ac71a82021c2aa88a982264ff23dfc775000e1fd402583fd1ad21efc4548de6915f16641b9960a91530ff42268dd307a2561c1b9925a8f7f1134ac944558eaa1d1c2fc404b800e012c66e82bd115e29d4a8782bd16f60af43df84552a1e19142528a4b115205fc2268b59292a0decac3944c915350bc07d8b9517160fac46e4455a916543c5ba8b89087a125c1f58455116211f405f8b3488ab522ca878b75092e10f429f88a9117654ac5c7859507a257cc22a84ef01f61a74396957c949754ac3df49c9894a51d2457c9c91c720af43df8ce7097a292ca87817f115e0dec6ae839921a522be2268b4d16a2191425288ae9c731efc3d884bd0b421734288817f26c135762528b7a99cf522c5cf4cdd800e1a7c02548c189de230432b92ff122a4f1a3dfc7bf057a2e92409c8130ef932861b7837b278651741d546998d32112a4e4c2bd14e91efe3df82bd2a1e29d2457c3d119411efe34f88af057a1a9c9aa8599292a2e541b9873529521efa457c2bd0eea)) (q (ReplayFast.packedGroup 6 0x32b2418c0b51b611cce399800d16b626f2399c543001a164c2b18b3b11ae03ec9c78b5b0e664c544dc477d948e33f2399c72d09c302d467c87ab06e21f0212fc543024e0f7c006817f089a166403d96ed1676235446b88d9261622ac9c788c927e6053c03280270efa246427083c10dae129c35086bd19d657fc22f845b21d242ec3998569087e10f407683332936060484f804704be0304410889707b220c4a07876318152466b7688d7271e22ac2a18b3b01f62364093817f0b4e4c54a2f872d06ce0f042538cea86cf0d9c655477d8a8601ec09396ed11b24fcc0a78065167603ec46488d7271e11341ef800d02fe1df4270832107821b5c35086bd28b113862cc84e1155e5ceca708cfc8efb150c03d81272dda23649f9814f00ca2cec07d88c911ae4e3c4558599262a2aec57b872d0a061a9cb9d86411e9e531c220c49919f50f7e22080b5170e00341ef89b5088214bc0bf859900f61b145b583c1094e1a84aff46c580f600343ba817f16c22d0c1e087630dae129c2df88d911921dfc3238b2106660a3c55f447b8ec60dc448c4441936a1dd41ef85590a5e02d46158db1016a049c1fe85930ac62cec46a88d9116223249f9814f00ca009c6d587352b664f043be8503135226ac1e7860107ae14243b0875f0c8210cc449849509a212e44678cd5199e1b14220847a985702d44da877507be156429785190a2e144c288800d02fe166403d96ed11ae22ac20283c10dae129c35086bd08b657fc85d90e9087a0ccc20f84b92592312a202c1272dda23649f9814f00ca232446a930b1676003420289df824e16cc4ef8cbb0ec604141c48c82974b02d46698d151b521eac2cb873506e2528c96047bd8b26158c46a88d726164e3c05a8ba50f56558466883710f792e9665695b31a2526d600689b5174a4cc45b54ba5936a2e945a44c0d816a2e025d2c9b507be14bc006817f0b3201ec5b583c1094e1a842df95ff11ae4e3c4b449b58a5e00343ba89b5016a4cc43fa8d53171705b4155807b167603eca228575015e1a9c1b5886b21f526d61ef800d136a26e45adc321015e02d411a90bf216241f4123823f2176424c38686bc9677164cb7149b9937226f605a8d4a9373164c2b188d5261626e43d5970506e20e1c6069316936b049c3ba83df0ab214bc006817f089a01ecb7688d711b24e3c46493f3029e0194270832107821b5ca6544e186ce33f4202c7352782332c28183cf2e110f7e29795ef0242169c2a389b509c20f7c0be80b502be2e045a78b410f560dc43b1812f070a2464202835287bf14bc2a38121136a13842d395ef137a05f405a815f07be36c2587c6bd1b5a1a8cb9443df8a8e169c29785930ac6235446c930b29360dd4587883107be2cecab08cd89677345c60c833313012c3e66283851a0d26f62978547136a1384af7800d1ad2164c2b188d5261626e4ab080b5197126e605a8cf889c3169c09095ef001a05fc2cc807b09c22cec3b1872f0782129c3508e8f0b7e1cb446b84ff115630aa397c59916b63d545a544e18b4e0484af784eb02fe049cb7688d511ae2364455938f11924fcc27083c1094e1a84675872d2e4e1162270caaf0d4e0d9c2518cab137a26e47a78763276a1cbc39984e0936b151c297800d161e26d45a4c0b5170d26d609085a72bde00343ba8b4917160c840be80af016a057c11a8ba51a2a26d46494ba58b26158c85f88d50fe24c2ca668980971700343ba87f51ad2164c41890bf064630c2587d5ef0b3201ec57b8b0f16f52d2605a8d3b1a0e0c841b890b0961f128c2df88d7271e2aec1b38b4a95ef16642d381212bde5bb446b88d9271e2aec55786a706ce20c41ef84a3182a25dc19190bf21761c2c85b4abba71e22ac226817f06420f048fc84a715631cb46754aaf86ce33da520c0510045270629a95ca83131cd40c449638a7e55da4a7c94f1a31257e57b8add07a22ba20bac1752d35020e0418117822e054a498c37f025e510a025c4c90d81003602585bb001a001c492cdbd016a2c1a025c00d1bce00341cf877502fe012c3fa8cf506fe0e6c86e48bd8076028cb8d8238902b1cf44328650809714ec006839f0eea05fc02583250fea42fc18a8c65102a0d241bd839921b9205696e8da11a7252746ef858f1116205439692db1b79227e464947f2719012e29d800d073e1dd444f82ab0fea2e9418b95ef217e377c19192bd18ca236447093f3111e51cc07d944528aa0a14025489f801a3c4c5d2484982fe0e623e2c5970e6a4f0a212c4250a762304470888f11b2232446a887126161d8c18587c4902b16aca1147c586fe04bc47f896b25720ba43bf83af030e1cbc0b0804d0c4e078c12d8439855210e40de45078e6a4332027c5a72bc500360068775009e0e7c3fa44258a762304470888f11ae4e3c46a887d0b2605941bd836f10290f7e25493ba825702d453a409d86de433a027c373219d003604e8551028a141c006804f084a512465a400d801a02742a894e7098e0f7a006c507013a15440a285bb001a013ca24842502565a7c55744258e6a165c9e18ca1124a24b4182930b11864e345a48b0e801b141c04e9449001a0f7c3e28b8b084a2ac23e2c09d0a0e51240068abb07be109604e85510b3a173408d84690cd10f7e04e855129ce0274a2485bb07be05941bd836f171610940038cd0884b) (q (ReplayFast.packedGroup 6 0x1ec08d869f16ba35242a884df0e6a14d4a878d3b0dde35343228415197204bc3b187791226231c1f58d47097a539a20acd4d0c8a154409b94e70aa2125425e84151a8d1bbe2a884d329cd10461f584970821176622496950a4e073c180830305560e6208dc07b004a003434f8b5d0d82133c69d84bd1a8e0fac29f84d31a9a191424a859b0a8a1764a4e811b184e32e418793008d3f01ec33fc5bb000d13de097838928c5138630c861709ed113e3fa90be86a70fac05f86c70cfd0096012835284bf127c1f580bf04bd009605a807b089e00940a2800d0aba1bbc27087350d3e1dd4a878d3b0d7a191435190f12a4a43e2377d33900f51b161b886658d4643222aec0071a9913860038d48889f02d403d86d7001a32946a94025804a0d4e0068d72804b16ec01241058ec6503a03dc0b509c2009403d81050cca286450b81132c2a50642278c4100fe01cc2ae80e91a2a0dc496f813b2d320eec0b287ab19a60a8c1ba8763025e0c3c1a9466589c20cd408244e1801a009403d89bc88f7179435c4405880a12a424e8d1e880b34242508d0e87a7101448e4025820a044c1e98025020a05b4a2285751c2e113e19a941902ea1572012c3d3020a113c3ba8335004a5062227c17f0fb50ffe47d83de87a702d41e943df864a04dc0a99585089d0f4e08283d32bde05b42c9853b001a1dd42d981132c2a51140ba85730aea385c05980af08f60f7c2708cb913b635246138763025e0c3ca52943b29a2137c37793eb12260554463855507fe34ea270c0af0166164c29d877509c24b6c665849509321b143328ebc8d8b34f44eb8023287603241fc96a32ced13864f18c29197650eca688763061e05543778555094634fa1efc113064a0f7a23dc113015e02cc0b694450aea385c0ba96150b2614ec3968735111635244f18c29197650eca6881550aaa34fc25195eb12c50f4e082800d08f6164c29d81132c2a138439a83d313b2276c67c8c270f560dc43e0892d12564f4446485bf294a125465c8325280223ecac481530a2a34eca1d849d0892351a1e9c7350226164c29d86a725b6220caff8cf7092a1554043958928de10c421b830507a5138608996150b2614ec67e8d4918525cec496892b27a223242df84a7094625dc69f89030aaa19040969483197511eea15872d022a292cac9949d137656244d387ab060a11ea202d3d1193d0ca62f886b884bf0e1c36395be829b0dc43e1410584be02d45c383292bde0414182800d0eea05fc03d814d04be0d9a1e0c0890ce2582414996a886cf00345b5432984be0ca46068593020a097c1948305078202d45a78b3116fe05943d5838704620dc439a8366878304842d3817d016a057c5a78b3123f21eac1c382310e5a0dc41b3c35511021f02194c25f020a0c14006817f0b3201ec29d83670782129c35085bf2bfe235c455938f065225a21b3c07b169605944418b6106ce2cf41c28c6b16590d9e5a5895312a214ec2cc84e3024223ec397973b10e64dac2a3892d12561cb49e888c90b7e1254253849912ee2d7c1f884491246008ca5880770eba557caea425f820a0c143ba831104be02d41b384050eb23362202c0b5001a352c65c85930ac6235c32b840486cf097caf78105060a00343ba817f00f60d9c0a6c3c10eb21b5c25386a1157e57fc147814c86cf01ecb7688d70cae57bc18c8311060a00343ba840519763024a70891b278232dc0a383cf06cd1016af7800d0eea0f7c07d891b1ac50f7e15595ef02da51141688575015e2944712425f820a097c1ef8405015e02d411a8d152e8a324a202c319060a164c2b188d5016a4c2c20297051a3511062c993f8880b0dd41dd828f17fe0e1c60c43df801a26f42c9856311ae4e3c46a930b07be00343be873509c10f7e00689bd001a0c142c9856311ae4e3c09085a7016a33e4a6987ab06e21d2a12fc10506320c44182800d0eea05fc03d96ed11aa235c98588ab271e097c1e086d7094e1a84aff832907be10141dd94cf195d0f7e2cc828f2e76306a194c44d156247e212fc07b2dda235c9c788ab11aa4c2c18c8311060a003412f877d2dda235c32b8319001a1dd419493c129c2246c60a83cf19ee051c1b3d60901121fec7be425f8b32113409085a706ce1a9cb9d88fb137626fc60a80b329a61cb40578f4f1b9e1102082c105016a2e1c12f95ef2c0a0414006877502fe166403d8b6b07821d6425386a12bfe1b1212fc105169204141ef800d02fe166403d853b16d60f0425386a10b7e57fc46b88ab271e097c4b4440586422afa12fc12115624c52082c00d04be02d42028d53020a36c23acc38b06421cce4c087f1077d041605a8543024e164c2b18b3b11aa236407d930b27e651140a795cd020a56cc66c410581f65114ae695ef016a150c09385b319a228443b1810507123242202c25f016a00343ba817f080a0f0436b86a10d7a5b7a202c54300f62cec09396ed11b24fcc0a795ef001a1ccc3ac94e12b66101465b4759adda236446a930b0a86277a399c5430eea1fd45c5425f87be097c39987bd0eb22e92421c82f2e051d66399800d0242169c4e393150eb213e439689bd016605f405a954f02be334c68a8a170ec60e1496f8371108601dc58780bb09a20a5407747bd87be097c3998543024e164c2b18b3b11b203ec3de85a7262a517c39680b52e92) (ReplayFast.packedGroup 6 0x42cc86e830f0102434c385872f849a435a187d48b0a7e1cbcb5b830e8747041401283df0745104e9e694730ac25b821efc60906460aac72c87b10b5a05b47dd43a3820a0a4c1d140818526425c1fe8407081a43447b78081042e5644b3743a382fe0c8c0ffd093113e0e8c858411991a62162082c1ff004a50c401281ff082604143d18780820b046420981ff023600941ef810502360ff43ba867d082607fc0bf80070ec20dec62f83970c8a43523b0cc1d2d3e3062082c3df020a0dec3b0969111aa4c2cab08833181d041660f8105180d0f7e418944907bd20c63b088309067238444796d290630c94b0390b68ec312a425180b51885046601281ff286200940ff841310621e0408c87608f030c141858989130e1b0c089807302a51d86a458c588233009408d81ff082604643b0969111c2223c3c083aa8ec3046c2098760906307fc01284130f4726644cb8b1302260ffa3c0c36d18450f7e00383de8ec302d42518c488ebf0facb4888d51162558a3aec007188104661bd837f07022fec5fc948b07fa04dc62c942f023203ec05a8c5329f23122209c11b07fa1dd4209867d0c9607fc01290f50ff2167c2a885cd050a2a3a209c02503fe50c4209811b02fe0e5cb68864b21ba43543898285212d104e08d841303fd105e003883088270c5419288a487bf044ca0f88fb02d602d450c83de854b565c446428b800e2d220ffc1ff16521dd408d83fd004a1d74a45867d0c9639ac0ff817f05161ec49b0428b862a0ff43ba948b0cfa54ac05980b5051507fe0ff875d057a02d462441ff862e049c08d83fd0eea00943ae948b0cfa14fc325806729421e0485c9603029e523c28487610ebe0d1c41993f310b64bfc44484130c163dd41fe87b9082e0aac85582a510de201c3d188550e7a13b41428cbd207607fcb3f80450381105ea4584171a651d763ae8315062e2ca23aec11b004a1d7444548a5a17e192c85c8713050a424a44fc3992165222e594853f0c961cbc3a58887816a0d9ca1780fb172a53e45c3472f86ce2e6c5ca8b59257a1cbc44f88d88ebb046c012853f0eba221c21d8c58910f5adc611475d80ce580c187875d0a7e10ea187c30f1a61220e3b788818d6a1f62145c64b07fa0f8c870888105162e3c1e88b829103491c5a74175821605d23acc3390eb11dee097837f030d046e012877b2862046a3bdc775004a046c3be877a8fb709fc1d747bd872e5b4486e477d8aaa021c9e78113016646f4a3780b513cd1dee3bd817f07321df468841198a9602d408c477d86da43022b2c00716d9046e012856502351dee1c08c8e8acb167c97e85bb000e02d46bf411b823615943a547798ce21fe22b2c0250aca046c3aec3170a86001ca1780fb016a51cc64993f3111232f22b2c11b0e96046c2b2474b800e303220ac1e12d99046e20a874b02351d664bd90b0874b0e841d290948e97009430487b10eea05fc2d695ef285e05b405a8ea7016604340578e17296e20bc03b8e7f1bfa221c3eb851113ca1fe220ac41502fe0e64b8890c106da2d62397d30b11aa4af45ca46ef85265532361c0b32e1917660e18f868b7b25ec86044f7834e06941b14415882a0c5c29d843b004911267c7932e887757bca1780b501f651cc9f988d92dda4af46d54417896631f220ac025062e5adc187c3671a524af4470888f197a31f208dc44902360c3c012841516ea10ec20b44b387024f1221dc95512ae57bc0b680b516e252dc5b6858f257a0a2425386a511ae57f432188ab0d862dbc22d80c907f210ea20bcb4d02ca0dec1b38b710b1e2444597828306da0eb220ac025062e105420b92bd11b24fccb7d9472882f009420a95ef1b21105618b8127082e4af446a88e12616223c9c68414882f0c5c1b396b71a15046e187811b082e112600380b51aed105e0128b7b257a23649f988d52616049c18b9473271a03eca178d10882b32f46394367816a01ea187c53b0a862dca08dcd91004a046c3598a2a8237009403dc1210eae50a45154025801a009403d89f113de2da408d8d61082a35ac2ec8d430c8a0d9cb4f85511aa212941878c2f010a0ce4b0a808302b603ec0858529026a237401183eb1ab212f42244367801a01ec20a8d6b0bb2350c322836719821d8c097811b1ac214d426f802516d21dd42d98d670ff6163c2de84a911aa236446388c9114a0fac3bf8d59060a105c6a884b321dd0c3e20a800d00f635ac1b38cc10ec6046c6b08535061e191c27b45d980f600340128b690aaa021c4f789f111511056006807b06ce33040128b690bb2350c20a8c2f0d3f044cb0a44158ec6258c18784148bb30094006807b16d20d9c66087630236358429a8113237a56244818c2f060a190427bd483082b244c43884f7190d0d9e03d800d023635840128b6902fe1054b4f85511aa217646b583671a861decb19812c8bb31544b0d8c2f1ac25a7c6a8813713de27c426985cd0ae61a7c6a1864b064a1dec096806500fe01cc07d810b00464e242ec84971ab11a7e043877a882b0094006807b16d2046c20a44178a6a53e425183d101f658540a98c2f00ca105a20acd611ace0d9c6a1858f0a6a044c1929615016a054c6178d5100ca192c25183d12a8a16fa1b3c0870aaa1dea08dc025001a01ec5b489ef149501ee08d807b004a0d9a03dd69f00f5046e012800d0b66)))) (q (q (ReplayFast.packedGroup 6 0x551c0c746638ed61da42fc87410cc52a3e245848f07f2034253ed30f0026073a530c5570f390136026825b0379291e892913903c6441a51ed05120a607e482e4a2582ce064a50bca1703de07ac85c4a17a13a07cc8494a118d2e08da4f4c5ad1d51279e1cf802493cb0df49e249e1819654a42b98577091a14a40c749df88160f5a1a0c3411d6127761bb944e93b31684a1f49cd89a654422adc33d28ca05bc4e64505a83e50c45aa45018ab60b4223fc16d0162579222dc187030a141422d4417907e105c459850108fd275e00b801d01a105362c9814c937f05b4b3249bdada2545a424c531109126e629d8a60827b14cc09e49b58622517a4d5c5ad2a6d10060948400935316b49d44195816606524d3c1392c85267610c937e932f16644ce4989822a4fea4c3c4fb1bad25ae05f8aa892d319bc3d049638c9228924abd3f5029125563d987b50cbe4ba43b5879e8e970dcc3a548e9864e23a243ac0bf10e9254e9e888c092a314f418495d291ff14e45b8482d905a4fcc98588d911fd2466ab3847c9227110c5514903a7a24dd447fc5630ac2526a47dc54927bd23a63b682cf0f361e7430a85190aa60c049bf940891a719b421948a980ce4aca331c6630f3522960938186913f14f4460488b8fd60cdc1de408b8672022a43ac381030d20f61c38caa8fb70c543ed462586da189240ac4e52b6d143e2878af28c4b09ec1d643fb87f654ea2add5b50599143e05f8aaa88733c341218eb8884b49bc8e0824123f9100e0d38a3c850b110c247416182c20c2c29d812f06fe245cb6941618a7625ac185837f11fe1c8c0978917075e10943b185b302c2170495e85c30ac2156c95c883d119221d4287877f05d2100c2ff862503c620520b0c30b06fe0ebc3b1812f11aa236498588711192558495c818705d21dfc0b0804d04b60a143138438910f4af4601486f8f56164c46092d90f85216e41488989093163c277483389d2139c15b4831888631b424947ff853a48a20a6c7ab0d4605323dfc3730d4649c2045c08b25c11ef62a3842e8f471d5c3e947818ce210ba3bed23d2492091c8d9445f8b6e110c25896950da61ac4355845e8ec311ac232848a8ddf0c4465a465b8ca20f5c2aec89511dd14fe08688fa89eb110c256958c896716dcb4a845f8bf24ba4a05445b8ac216fa21fc8d529ad105e41f930b11662354b2b43ff87ee23a21e0c757024250a43e943678cb610ca1a9c32b1452044c05783fe830312744f496928237127c1a94025816a0092041c3390105009604080251aa5041628f8135280d0096003811b020a0094040836700e60604082802506ce020429f8591094616fc46b88ab00e64f3c08983c107a237dc96d43c193c6278436143678102354c29f81050102128c2c885bf11b223241b389630d3e30c21b3c53f0b22128c2df88d91192041401293cf01020d9ca7c80fb02a60c14192922d0efe192cb0a8c0886cf32ec0c1c3250226054a0c0c9db13b21b0a08dc0810eea0094082877d1a8904160c183c1016a02045b58081020a0af46a94105810204146a984a70eea1b5c3fc854303aa00941b3811b0302358c0448f7d028e4f843968777269a1f4c87a87af26b90f0605a8183082e02041e08b6a882f02042ae80248783009405983670102105c149811b0112582437786710782134497b843b064608a4abd871a82370204012836708b604142a18d530b22046c25188d71156358ca7c843f25b5116e0408d4486a709f41a9443f87a248fa21dc619265d0606253965311ae22ac46a930b0b220ff401283670102049c25992b701f650740af85870d4a060422f845b0176011c1e2843d087e54746aa89dd0ffd105e4bb8d4c861f05b470b4183882e02040c185bb000e02d46a941838dae02043ba8183068e0c3c3fc90be830702d401283672c0a02040c144178102105c1878775068e020421d8081004a0d9ca1780b501f613d42aec5bb2916157227ad605020a2dac259d47327e6236408d92bd1a9110ee0bf839721665b2c6614417810235b401283670102522c05a960503072dac0408417010204140128183285e569c07d83750825060e0938081020a00942d68d532dda235446c930b27e651cc07d817d02be060c53e80811a09105e18c8c308747091483f430f91be2c6c1888c08820b001c6a54081820a1a7c0404041808213d2145c1c300c5046eb7680068103009420b810502361824040830506160c5c3d88367285e05b475380b501f6385c8aa8b4308762d02040c4170102046c012830f07460a2a21dd4f9000d0c3ea1780fb016a14fca39830f27e6001c4448db70966325a20bc0810876105a3acc36d0e970a241d6443b862e5c441828105023605fc5cf8645073216f486090d5042a5c5c82b82432101105e04081050eea105c3fc85bb000e2d242dd80b5000e5adc68d441782fe42fc19187bc83ff0a2413d8b348103041404083050f7e07fa1efc515091907fe012948b020a0a4c040830b062e0c141d2874b004a0d9c3048105023607fc3d8942f02da3a9c05a80fb1c2e455421d41ff820a0a4c42485bc81030094082808103fe0f7c149817f07361d620ffc10501020a4c0bf833903fd0206012948b082e020408d83a3004910ee5a194f916810e8e29f830f8876221a040c3a302fe0e5c082811b004a5b448608293212e) (ReplayFast.packedGroup 6 0x433a04cc19d007602e404f816b013218ccb9081d50c36507435e86bf0dae1a043448803058205f42d393d314a21dd43378811078a209c81b8ff52196429c863802d01e21804311864f11da214c3fe96b9008e41b41028f6c904f08fc7f990a121224274136834f0c02188c119864f11e22172401c6330c3600ec05c816b283a1afc344868b0d021e9cab588031023426411f90c2900705aca0e809f01325c8446188111fe640d485090a3212200b413684ed05724254849880310ba08cc1b88c9c9007075440188272d72041c8348147040a3da2461c16b0546204481a90a30c16140c276836b212a0b4441ac37306e20ccc67e4811847e40dc40590cc8c6714d43199089047e4322405c4ed15f118ce126824120fd156e81987a7211a140cab590828a6b41e484f82472129140e276802d01e22ea2073c0e70a6a36c2073c6d70a0604fc9788c9701960a0c6d386d109421b1c87580e7214114d62778dbb144628846674345810a0d12281ccd90a0636ac27784fb1b75140e2778dbb144628842818ccf1b61140e29a8b871446288462c85031b7914d62778dbb144628842ad450386e64af4470888f14462884184895107562f841ba880b15d513be57583d313ce2f821e9caeb1442288c1e98c591b790f4e57983d31b5500363dc800c87a70f4c5c387b90a6a1cd42778db1257a235c46c938f1192313c41c8d1b19b230540068be089df0f4c5c387b9001a2f842a88113120220449be43d38f721dd41cf83170a862bcc6d587350b2e00345f083d31a362044627892f125a24ac6d888351186232468584ef0c66140c6bf840b26d12bce3dc800d17c2288c5108aeb123b4bec0ca43d39aa60f4c5c38543062e57bc9ce8dab19b21cd43b192c12bb6247407d93d11a82327c6d843d382e63054480939f19b236c46d5876306160f4c4e049dda5f652ca497c5bb1b76354c18b844f1446288462c8aea9023346c6de8305125e36c44088be12d8a4e645c3832519b124be182836f0b2e1eac95e93b111ae0ddc9c78cd90f820c9c39a8dba90230c144088b8713ba33641938dbb0e6a24bc62749dd8a6e277444493f315e62dd2408c305067a0c946dd8cd90a6a1cd44ee8811107124be497888f1882325a685c54d2a861fcc9ca4d0986da5c1a66dccdb0279341ea79852c958f05941b78840868b155c1a2815a822b169c08a9624875b0dbc56383ac99f70c2c4ee4cf7a5e2006400f80d499d73b1c76282db1d2d2d5621e8b5499d302d43d24ce78f5a1dba670c07729650f062d68757024213fc1e0846f0fa5337639a950299b722ec4588cdc99ab1f9c2e8455b8aae156a669c121262933462a787f28d271a4c22548c5a7e62312667c5a10a9e53ec2e64ccb8fe61432662c1650881330e2a994b09983155c05780b3198201cca1d939702624efa660d4d102b52eb66118387175932f60d381a305f5277e30089de997747342058fa0996f102c8ab4c1fa0f242541219050906316dc2d58830821704c40858c1e98cb07e4632462586f2189265ad3110d1e4d6411d4ca58e9e0cecace4ca1802e007406a4ac982260552546c13325e125e64bc800d149d11e623c8a8d050e2b22562c0e1119929ee53d800715893246089959498e302ccb924c69826a24a223dc5db08f52ec6528951286a331c45d8838518d10b7e1a8826305be319a082c1310209320e38b829c87230e449d34c798b424bd263acc7519e631e48ca4c75a24e451c12091148c5f15242d2862e841704dc19a94012832145c1054aa38a4a2a8a636c1f103ca4422635c6af2b9d319637083a70c9e0c7c43d88f298bf009c2ff840b09da0f642ae865298b34bec361495392a624b2629c7ef2c25312e3f795d881e704740794c43a5b2594a152c2a5075931061b7837907551f7e3ef859f28d92dfe2c9853d054a2dfa615c55129cd30a60998c278226307e19e93be982b0e44a6a4c0f8fba51b2606c39529a9302e09f92ba980f1ec40b68c068c5f1f543cd879d0c5e524a603d34b13d1052e094831102952ffe938914d048a470a5f1c51f0a224afa4bdc6b10bf1060629c83eb030116f62de897b074a42c256acbe309fe4f7423785472a9d2a563058bfe94db29b454a806715a9300e229840907ad2ffe276933f26521cfa39dc4ed267e4ca439d4bf98db611dc2554ba5973643041a5835120fd2e6e1a5834f21012e56384935e971f2e3c85096271ff92e3e5c7826104e241a25c7cff304ba3fba5c5c49309ad217e009800b01211e5e009800b0119040e078810288571e5c215867c854f1c8c15348238182208c42f41998c060662598c2db16612dfe18489dc96eb0c24afa4b6f825e061a5adc7ef2bc12d5609e8c7508f92d3e02888cc88af22ac22b416f82de063a5a4c7e32bc1278625e89e0820303c40804b35966a557426e4b439f92102c92d4b4187e610d259ec01f002202e2007c01d001e02e259ac5530a9e1372223c44709252bb600a801b01a928f625c8aec942f285c51e4b3190a6219cb6185d7054d2cb691087772451115e1e88456965317f4313840d0dca1942428c6010b8a0f5c44a8850961f415411e907e95ef04cca0c811325e2037401896312a8d2bce07d8abb8b42589234bc69704752ac67338e690b152abe0b68e5a955716e40b38814955314ec2e14aa38b1205a4082476982ce)) (q (ReplayFast.packedGroup 6 0x1a1673e82ce8cab00ac4ef4143803200840a196ae8ca745ec0f791728c9b074c116463b98da3e42308c1130805181682681ef20e5175eb4b874d0b4a3e3ca3345c5a85e53941ce45a38c221d6c2f3867a8abb059c3b4803902f90e8e9fa8b7485e7180420386df07ae1574326418b8d121be435d40a78316029c16cca8f01ad0a9e23489ae80070e8c001869d125908ce309954e8137026c1368477104608ca002c1471ee1000e15380050006090412390c3212a42c4310931310b6075410a82011eda431c836862700920b64862840d165223b447a8853103a06fc16d90a7057e40dc0a3802700d90b6601d80ed08d255ac05c88f70b4e02840be42a7800a000c120824707461a7449690c3212a0844989429f8a5a0bcc31d419d8c4e19448a7930c82070794598404183d20102002c6070006090412383a30d3a24b484a803b000a07541088213042a08048588f6d218e41b4015840b0092189c02082651fea027c06f80b9089a277c449889b113a214c47a881f2d86194c188806c8083189c205802b0c0e21442e286a52d4d001634e83a3125a00ec001824704824254b8a8e35218e43340029037008242c415c90a701e242c401684ed0c0e433c1dc810309d6592c44c41038816101c7b690c501d24be2020d0cd09da1ddc08183fd08163db40748040820700b430384eb152a1cec44d86a30bae23d43264041a19a1ddc048809500a60154613942b20da079c6284005848e090484a8e35219a00ec0d885db2e2a431c16282bf2162429c00283fd08163db40748113012900163918777048e090484a8607000a3db4074804102061b5c35182a10e72433c1db89072182219c16c41038caa079cb73906c80831c8c30383c50d0a06744768867119e0b6431190c121960a7c86740058eee181c01581fd000a0f5c35386a50e72219432a40059132226c48588f50e721a8c32a40038746413c02083fd0206420c001907d20fe093483c82110c0a0b1481940038746413c02083fd0206420c30385a31c6a423483f803b2e2a1eec0d890870bb61ddc3029033057e41ec3918739120e2434429886711360014833873d07ae000c01582a71ece0b5cb78473d8746413c02083fd0206420c30385a31c6a4234b8a90870eee41fc3dd803b049a41e43029033057e41ec3918739121623cc22684530d4a421432a80ed03fa02e47b381130f2d1816b8a9087005a1cf22d1c103210601041fe83a3209e075483f824d20f2084c1008f6720ce00ac0248c1f0746413c83f824d20f20854843820120ce189c081908304263d9c0ea88e3211913ae016933e82070e8c827862102063d9c42d885e820713ac83e83a3209e4c4c0ea804107fa040c84682cb058240cc83f907b004e051c12680f120f208048338049175113ae1d1904f2626084442f41038746413c989810320ce080442f41038c0a0e8c827931303aa01041fe8049020640cc013814700da207c468907f049a41e410a90870eee4d121edc0f11661040e30283a3209e4c4c0ea804107fa0afc83f907b049a0b6c83c8215210e1ddc313882729b501061d1904f07b63d9c42f8af303aa08541008211210e419c83e85fd0c4e3104841862100860f9c2758041211a1ddc08182bf20fe41ec3dd82db0e7e5b0c42989068207010c3108041211a1ddc1f388690b4650b481988fb028e2ddc206846921090106021862107ce13ac02082c1206641ec013814701e2040c59888249883217c1d1904f15e60854843820120ce189c1ed8f670092084483e81d50056102c83f88e3211a307e16582c1206641ec0a380f1175301b4598881691c7102c2fe87770f76317c329903311de0afc47196d720f52bce1d1904f15e65c548434af387b63d9c1d1904f2626420c015860710be1a742058ba905964234162907f20fa1eec0fe877715e630f461d87d3120a1f741504ba987b63d9c1d1904f2626420c205802b0e7a40ca587c0490c4e07a40df473da626420c3038e35211a13b499f8899121641fc3dd873f0e7a1ddc391907d057241ea1edc3db10bf41e4126907e87b70e8c827803510b6084c30f8621211a420c074885f012a02e40a28113089a40cc083c3db005a13b4083415180a605440464af381be03b47f89085008e5a84601495181da0a72497c0f12e1524b6827905f048e4152478c5b50ff121ce01e83e510e64cba461c8c30747093c1d148c3a112090c864485d8e124d7242dc0351db120d631396c2904f453c329481182421e9a405d0f10816438a401d0f92af243c23fed10121ea1ddc85f464f8aba1952151c5ed0d7d026604c82a3183e08fc587410790b6041a151c09920f2413c124907e813318cc01d861b017205ac04c82a32106013c99742a3813218cc01d861b01723944727907f0ab61b5c04f8ff120f205acb9081d505460b2c1639033283a05f483e86bf0b4e1a24528908b0eea19bc84386010c46193c63288ed028e214c7b396b9040a419a2adc6bd0d7616b43d792b485470264846803b017218cc59e800f054641ec15f90330f4e202a151d08d0c16393c72880a502d6186cb90803b05461ff435f85e50d164bac2c585a702f640cc2ad82d109da20d23fece4f1ca216b495a87c9211d026601d80b90c66186c04c817b0ffa08fc72a8e53256a1a2c35f87c921491ff630d8e5d1cbe4ad434586bf0f92) (q (ReplayFast.packedGroup 6 0x6464d85f70cee07443de818d0b5a53945559433058a0d541da87c90772289426d808d01ba31c444891a713221a944c7408d8022006404688911331136e1e48011079a006405a8473011a536426d4355830217842f48677069228b41e4801100321f4c76a9357011a536426d835524650636040834902ce16e42728b990b5606342f085ef0d6e0d2401085f327720adc00f823b2536469a0c6c5ef0b7202049dc85f703021ef42f4801903a21e0464d86cd018606341d98b8e8f7b17a42fb81810bc219dc3c085f30f7a1fc44e3875b0ff91ef63de80808bef5cd404083330f0217dc3dec7c7129517de0408333277206042dc85ef069200842f982b702ce0f2427285f70796007c2f087f117321d6c1e185ab051e1a1411d84d9085e4c1c9194781810206041a4801f0032146497892bb01aa1e0414783330f8e2afa3c0d73502ce17cc2f087810eb61f1c2d694328f0302d401085f327720adc2f785e10f021ef43e386bb076a1f4a3dec1670b7213940bd8b988f03178400881b105a51336040883b08af0cd45144081899a115c040818112963c6c52644cd8b76115c0c08a59145a17bc2f486cd0ff23afc87f4457945a27cc04084570f0213344a583c91d0a582405a853b12ca13bc4cc8b5311aa2384985888f2796260c09f92bb06ea1f6c4d244cd810213343de80808f0302043c084cd0f7b550c7428940899b2934a8784cc8f03115c04089f3145a1e044db894b06161d8c29d83c9002200841e5801f003202d426888071112223446493d10efe4af45a986410f7a284a403c4d1016a14ec0088021003e006467d8807257a2d4c509951b143d201e18587630792236446493f30efe1904219806526ee25923c0c0811d0a252a266c3c900220f2c00c854d0f02133467b47c186ee317a2d8c975000e2862092c8071131039eb0b96591c75020604089f3024a039c22bc18114b9039e52c8181164a252c2f785e1016a1aec14480e7141a1a94322930901da4872092c18114ba260c012894a810327cc0c08125129616d41a484e50b42522c5cc816701022972092ca0d149a287451689f30302252c52e853916a6235445889c3017623649f988c911ae4e3c2c8843d093a16c42f985e101024bc45468519024a04fc22b89c70eb6217c3d5836f0f821cd44d68b7f12b1217e29c895d1366217c26f8a3688af16442d68457147226dc4da8964810302044c149ad879225844d64a1d830227cc5268a1d145a127429c89f30b8623844478625126d343e38b870d1881342e8e191ff048249c250ec0b509de28724b0c12112c134261bc8d0899ef02342184ccf8e6a278a632c66905963ca212fc16504bd30362a289c68f030f241e5854d099a1e025cdc53125b52b1e8608b9b215106060c0894a948b23549858bbb126d06060c08337145f1f1c52f85ef0bc202d435f837114461a9c8644181830227ca4fec5990b2a28ba43fd0cf211e0d3c857483b826633da1aac9fd093a128456c4181830231941aa4181830225941aa85b51cde29144c1839f069214341cb88050f7214343f4836f06f617bc2f086a30d72493a402c7e914b10d565268a4513062914606835502ca0dec2dd83c914be5a5c3048cce86ab260c1aa812f0c1226da1aac59306de1eac1bd8165271a2b1c41d887f271e20141aa4c0d83022592522c18112ca16e41cf83491cde30324cbc4cd1d0506065228181132d2ca62a787e927fd265e1b787ab13060dec9e581652d8a110441d8309062629349c784fb136e266451c881d0b2e29643e189970d3a288c2c6cf1f129506062f983490bde29143dc87b706de28b4555858d0b42169c2d58a4d1472288c5bf89b71652154c6858a0d1c764ec4a7c81470301339e2688e82948b339c1e483cb1306297c52296970a6e4dcc52692bd11b223849f9888f1a1e29643ee8d130cda154c21a8b2900ca26dc0948309029d344e1e4894b016a38ec8724d0f8eb2342e1bc89a499cf4f2c98588d509f6319452692bd1471333e5268a39275a26da632d37314bd29161e48a392d2e297a517c3c9145d24b652689b7027e24b2517ca452d2e28ba62fc165275931061e483cd0b5611ca40ac5b50b4205b440a492d8eda24b260fc7b116612ea61e88fd88c1318247374b398a9613e2598c5b902e62052562cac525e124b62da854f2d5d230e461892c96531db42dc813f2d5d2c262c0857b0a592bce2bb8ec293cb356c3638c8893bf0dec69945cb8b3a172a4d7c5ff081613aa4d1c5a116b525a628c9394914316842e84451813e1144466447d87d60f4421e8411114211f2061c0c31559175e2eb83c92d2d175e2a485d6921b0b1cb3d81b0921751dca014907866a1842475c19b0c5223aa061c9a513462bdc0618c591951030e059838d01860dc463e40c3a5f623dc0618023021a532459c90cf076a23ee8589037028e3db247bd2fb29e923ce099834491c70c244f248c58fc651ac9ff84c70a8a26a245ac8c5029d0ea632283a8913b07648f544618b161184a9648678e8e339a40ec76d065e2072432c13f25e1217e0948763276a53749bb48278aa21fbc9ca482387d6125c14186c71dc222d49c2481f81964bc240ec54f0fd225a23b4d54319951cfe1908b08844f068c0d08226881f14cc1e8849707d6103a39ec76d0a591cee83981f320991ce63b586590f41) (ReplayFast.packedGroup 6 0x441c88281f922190f4e0eb81dd113906462dc858b0a3e06421aac49915dd0b7eb4382df0dba1b8487842dfa13e1b6484e41b58eda1fc20c7c18f20ee095c833418f84ba094c845418da0da425412e90ca830b435c856908905be41d20b9d0ff21de1b6c87d414b97aa2f3439a8bd28287177ca5d40e7817e0e040c24081831e05cc499808101ce050c0c681b5016a25042d580b50a76511407d894719ba052caf789588297327c46c93f30b56511407d853b19ba1dd42f985e129ee2cec0a58305135a50341c583bf1a1e1fc20dac9332bde039c0c68143126605cc3ba8a2d0be617843ad873f0f01065e39a8af8828724cc48081730be6039c3ba85e1181a1d6c49985b5010205fc2f4873f0ee6050c2a6819713b202d476a8b25253643c43de8802832f020407385bb000e0204073893302e624fc0bf87750be617a42f08c0d0eb6168439f87730b6a050c1e483cd0bde312c35c84730b92217c880418f831e02040738173001a00944a3418f81ce0204012893c82e7060449940e58a9a4e52040c08113aa063c4c1939d130605cc2df80e501ce065c28c85a1138e511407d8a5f136e25943b183112bba28e20cbc983032e4b0c4f9419781ce1dd44c185b9193615140b985bf14be26dc0b98763061628e42d095c881cb260c2dc80e70eea04cc072818f0aa213320c7c197149903964c181970102272c2d085e901ce1dd409985b90aa25abc2f987730b9a059c09985b90aa25abc00f80190322063c17880d501ca55920cbc983032e06d422b883b036b02044ea838d003e0064b1680d5036a0d549ce80b501ce16ec3c08a2c86ab16e475341b5a58614644e341978102260c4ea95ef036a17cc07387750bc2307c3ad85bb0fea27cc4ae80e7032e25d41e9419781ce14ec516849916a64a9446c88c9107226dc1aa8196836b16ac4f98a23145a039c29d8b5311b223242dc8ea712ba20e49ce89b68357201c4fd40e781ce260c0da89f314ba4e2c0d541b58102275452e81ab036a28b42e3894b0dae17bc2f084811446132478f8ef30d71120622694e9099e159c22686d70b6a0f2471d8ed521c63d2c24045c78b6a39bc1e48011003220144b28a591652265c40e8a23141a2664049849700ce252c26989271c763f4a2dfc5b5079a13942cf89f6836b06d44db44819d4e297a0dac9a5003217a40e9801f01ce036c1bf839f145a17bc05f81b5072608ec805900f04ce1b5481841b5945a02fc1bf839f003217a40e9801f01ce036c0d585ef0daa0e6c818900b04ce2054977900e835706ac52640e7929606ac52e81b5149a153c9fb8a2313e64dcc2f085ef0a9e4fdc4e686b7145a0f242f487ed0d9a296452f961901ce3afc3509290836b06ac52e81b5149a288c2a793f6836b11340d58a5d010228b42f785e90bc2006452689d5125a273416b8a590d9a4dcc0e9849b14be1adc4d28ebf0d420a0c1be92af253a1bb48c792830b8e0994598835d23c106ae52e8a2d12ea252c2408a23126606ac9ce85e90032074c2c8849919ce283429c89a50bde007c3af85bf11aa22c44e1826d04e208e483341ab944606ac4998a2d0bde17a452c86cd1d7e26942f485b900324e744db81d30c1225942ab813311e65abc4cc8307036a45fc3c391908c1314f447193af2ca106ae4998173145a10f43048a5913e64a841c6819312ca269405d853d0356559cb28460993e60e3414a888a890325d4511860914b228b424c85911306120446a88b11d322692304c983145a020452e89751296339c4fa88a90c1227cc4ba8a5d1296339c4fa8a2d144628344db85910a7204bc4a685be8c13182429e812713e6288c5a9894d91aa4c2c43a89a48c1327cc30489649153339c50689d50a721fac14a8a230b222d4c46a88b1138602fc45483c306862532454c7eb2cb60d041c589851152266a4c7cce7141926362a9843492eb02d44a549338102275243fc64928f5136e38690ee899b4e7464d41819be23a9a040c18101022972046cfef1fe2099c7fe40818102136c04687ef1896505459e408d949a136c040808d0fca0d242f785f30042007c11d887f056e0c84517894a811b0234266893311aa327c52f4933a61625945dd89a489b729640468a2d09b612844998aa911aa4c2cab089b6926724cc51684db094202342668aa911aa235c985938f12ca02045dd89750bde17cc2f485e1029a267a4bac3210f8d24ce51684db011a133449984a1148a2aa226dc4db14991ef619987bd0c8a192c4c847bd9402191c4c644db830230342f985e10f7a1d6c26d895d94721cd452f489994661cd4529485f981a17cc2f0875b0b420f24008801921ca575c59287fd21ea0ccc0498c331efa585c536840b100f1cd450247bd81021f9c0c085a12bae2c9487a8a590c8a283226dca2d0bde17a43668ec121f91336040818d88ae252a046c983011a020451684cd031a136c9dc81670b720d242728b990b4e16ac3c0ca5f136e29344b28a2314721d8c18884990e6a203233bd1bf2342092489045f7a372466c124911a89b702043f2801f277217bc1a4823b004217cc15b887e86ab007c00c80e101a9063604080190b421fbc0c69394811b02041a484e5003202342da85a11306059c5cc87e7282606362e88519158902364c184cd0f020d2401085f301024ee415b81670b72060400f85e90bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc159462f8dea266a153c03d054d14963a6862e820b14940824aaf8f622aba1edc1e507b5029e2c380a68d9320bc21b447788ee09c436448b391663292668c2b129bd3326243852c994b10f46524b1d87960f3458e4cbd8282070c1804ca9810212fc5984ca5892e545264dc7dd194931d61bc8aac888b1dac9f792e9088931c66998c7d0d8e348a635c76d064e1e7a270c4e309c24c92630c48d0101317e99186b888fb14cc24b847c987730ec16742a5870209ec152490b8fba1d3c1558c6b121514d613d853496ab0fac24b8b5498bb09ec55647d18b521f42621c44709ad26de2ce89b6987751c41664c33895e50d2141c28315591f0e29b87c291bb0fac24b88dc985b18642194c1fa06e430c27690cc9827406c9f1919496eb147c95a42f38c460bca24fc2db212110162028d2b080a3434202849f1a3921fe24f887e8f870c24a468b7482e30a0c35087c2819f05c406780229823129c2518d8a981300c421a4c039b8237625fcd72b09b12f562b985850fa925ee355897a90734dc441c4bd38c2a187c3cf4bcd9bfa290a58ec49301010ea624f83a89493167c66a4a37946e2c72523ca4718c1166e3528c468097166c2a292e71492012c965487f8a82019c43f4bbd9b9a1b1c65449358342068cb27889112690ffe36583fe9777128cb484bb9958e0a4cb1b80ee975b15dc1b54b53847a47025a4d08d20c608f485145f78bee2d4c1218b4896a72d4c8a1433f867e55c2465c2950fca232c01d8c6b1ebe06c25d2c3332e4101360f1825b051a01325cdc0490c4e588a5cccfab04863e625c7c5150a2e18fa130d1bf04c240325bfc7b106d52b1e1e68ac696a717dc11f912a969346e411e91f491970a5446587e514852cee59d8b45968a090c1249078968b414411f904e96774154559d07f047a4252521cab31676290c8ff4b3babf608fc8994b3187960f342458080964f31d45938b31047e093488f4b31a25e091c8884b2798ea33cc127919e964b0864b8a4b2187960f3404084bf16352c7e9ab86970fad0f1e1e38bf091971f942d688cb162d2c6e24595212b56123245cc59511712c5e9ab8a110fad2c4e5899135235608f48f44b139626464c12491129627090c11f91248e8b1c7431687208b4b16943d687450fa92bbe8819105047e4422343c68722e208f48ba46878492090c8b7409b8d0e026a563c3cb0e820202038c07117e129867278f2704da38ca3a0c4bf0919198e2ab87390e82198c5304ac5800642ea22cc4a507a21162555c00321112aa62cf84ab282513fe2d284fe952b1a2437993528bb310f42ec4a6da1e2438c20390e894b3176ca914a5382da0da239dca530e7641aa529ca532172076482e4a5383ba079c829413182ae04c44bf4a4798ba191461e4a45859a25fc0be8015137d29062f3933693972b1c5d289cb069a41ea51ecbad18090e0e6028c230706304a51cd6db180928de58f83d116411cae19a833301290ace159872a9467173466885d0937b0cfcb2e8152907b1b6c371909e82ef08e4ad5823702ee162a1a8c9bd06a220f41c18389178120f641e8bb8860f287c58b8313060e2d121d5c16506f624441d54a2f8b5a4b32516c16729e655247454a298152035250fca1f16362c5c5934a1f943e30241888c2c943f0c2458b8c10943b1bf438184369433186c42d846710564c4c10a84369427176cb804a058b3e570a500c5490a5927f630a82150cf127ee2a9843093ef16142ba89f5ab5a17324ead3d52c0a14c429b8b9693972e9485349c7894e310ca7141c5838a0c0a4e1c06729851f0eb6087c284bf049c12f49b7895e110ca9749b5936a1b743748f38936b3d343718f3493670b543e680bc93633cfc7a887771dfd26b616d8cee93531eec7a344e5834a139c272868f0c3617e24cfc87b10a9266e34486170f9a1ae24ccc7bb1c15265e271851b0a2210d421b846907c126463dd8502809b189c02649858b0615c40be441584ba10524aec62d12b925d617696e48a0b102c282495d89ce139430795a492b300c427284e9013e29024a6ce41028e382a49fcdfb028e38f249bce3f028e3802255c51119910d961eb83650955181e22986068d9318a4b5c811982321b2231ec63d00d124ce44e8d5289bb1c5c26e44898916029c244492d8bb61774367492789c626c2479c019003e034245cc53328710bbe17782f1161122a6a7c8c3a891316dc28d84890b1522762778dba912f02a4068488b91924fcca44401b802a006c06848838eda0e6a42fc35d1d5d181e3038409112e22e45fc485189765442423c40b1fb520ee49e8943050624da1ecc40b07b1207638486bc902b00b454a4351937a0d42282c02b10a10d4e1a985048baf1f742eb45038c16140a207c595081d181e3038c02900f01dc51e43418fd60d0200ec01f00392016a8d96ee8f7b16445cd47878b2227f2140c0dd050113ae30584ea8f03167c5a445678282159a3afc84701011a667928080815b02b434c473f8b52220a376ccbd263d1b360048bbc8937126ca774653878226a2209c53d082518262728b98803b007458945d98b2a571a2e3c53d28e516fe04496448acf01f42ec44cd82423882264c5ab0b4e4cba240c39501860e7222bc03d07d211bcb1e959a87a71b6c67741eb83d60f4c52381df03ce44b20f5c4570ca607ac0f9917688af) (ReplayFast.packedGroup 6 0x3d1251dca3b15ae315457d4ee18b3e2924aeb84d6870f2ab41c38ac29db319246ce4def9bde001c6de4bef92ee36da5d4c00717dd200604a8ba881ff03fc07e8800977f01f45df4389956e2a241c48aac9a5b0b5407a82ce8b2316442c78daa978b1fbcb2c4a6b9a5a2f140038d14881f299c535840f14d129eeb33923083db29ec0f68f6503f641725f8c48d091e0fdc9b2462b858a18aa46fc8df17452eae2a6967289e714dc2794b9d973a2fc23aec75d17553b5667d894a8b8f5b842e341ed94f607bc0f68f7499bb14f409388370ac5255e29e812712ae158a27ec2bf19ba13f275ecdfd08e522062d488809c4b069c0d08c3a9c2f17a42f786cf166136a60d394769b0713b46014d75831e4f6a5c4c6d924312e0e58b8a4296fb2df42538b8896fb2e0c2508b7c9a27344c84a4d438a263af20a8c20f02a134ae01d8da8939314cc4e44d2998c258d24d3cc61134d0c36189830c84b309646c14b9b81c23892577c4e91ae917f61478e16853f07ec14f428b8bfa350a0a0c1410515242e193890a948b037469448f788de34aa2ccc0eb01ba318447b44458a3a11120b8c59902e104c6a228a44825b04b409844898912123a0f4c1e91735198e3ee86628ab702c42ad490b9936242a343c68715dd286650c83e09d870acc32f879e971312645c44ec18006435a751c23d20ad221eb24888726ed38a643d881a9a134bc47518a2492a713b484c45618b26158243ed5af2d0638a22b0c9532745157e2b0855f10fa342275fc00321f53af6288815d14223f3a6a4c007150d1006200948e9383009c6a44597853a488217ec7350b2e270417e93a280af015c9794e7d8b2e39f275cc4bd251132fe05c952d013e147c978432d826e0cb40ab4b6596ca1fa45b34b15a1461ddc84e48df962a001c5c3430d828a237c1868cbe96172c2c0128b669d5f051c7b44e699cd235c2565c5dd297129ee7b4909d03ea4142420ca7b15951d2e35182890e9621042b092849d4f0de45da480b90163dda751c13f07293a662f285e70f6d3a3e3c4822c992b09ec64a4db597e6001c6da4e85898e163437a8b309d073da484c840b213939f62cc8daa9cef237c50f4e6997ae001c6a94e5b8b424aec28c85cc9c831684a7885cc892339042484e5180063dda720c48f0a2a15cc2e64a7195b6019c5384e3d808e026a18dc99f0635328e6e98ca29c731a249ad4dad8bb636b26e1c61b0d7d0d561aa8afa9b5b179435f43d980560f626c9c0b50d792d3e06e8b4e9b07360c6c98dad092e370a6bac5ad02d2162a651d25d1f82102c92a42599aea328a0b7c25304b246d209cc13902dd38ce0b3942498c30f2c1e68c609c5b16b47514e25813e54d2604c673007a30220acc51f02b10986130863e982702c49cb957484ab09546094d619ac2449c7d581f523ed29f631c8a7c92530974341849d02310a3612e828d0829193e205864f0ca9014e02989289c4315242a9882a9c2f1854b874e0385b63b924a6c94d1de137deb7593b919c931b68d59239048a44d231dcc6d0c7645e2636cdf703b631b489a4df79f0a07647da4de188865a8a550d149048a46fa531caa114c5374e6f09257081a3efa6e4cdd31b91378620384091f8528a651492669ba7374c80482632019374e137826922e137367c28fc5048a3e6a6e4d023230209948da4dc59bfe027ca5380b9007253926d7cdaf24bd072e8da913f048a493a004c1cd0396176c00481b09b83072c0e680131c0536fe2ee84c89453451412291ba812f025c4664a0189c62802068d5ab268602a4068805900ba122c96180d681a328a4068848b0a524b0a6d7d1b9048a450a36aca5114b21b5223ec47d1b9136a6b8a81b1066e56c21f3c62107cd368e2ed85dd0da61b52683c5b91a0d363ea7992f09b1732f41ce4ad392460c021f3c04309f60f9a266c4cd07c12a4e5498a6b00ce2b4a6c0c515092535f628680e501291e66341847684c314543cc42579e3a3c242768e4084ab098412b8255205535de125926682a3015401880eb02a135866b08f8503f645126b0c1ef03da3f0a6aed0551ab3092c864462984ba5ab21f2c3fd07c90a7e205829e823318a408c96cc9aab069497486969a93051c0804d478caa00acb504ae58b56057237bc00107ad10b6211886888431bdcaad429f80561804b6e96212d7905460a88091084210b414f435586aa2b926a1c6d92d7534ee30d885a947734ec2538a3a9a7b1a8c6be4d3b95ca12a45684d2b8c32553a586c2dd29b515962b28b0c9a5300c4a554b43968649aa691c0b31ced328ea0b8d81094a368a62ac4a515c52dde6e286c7194515962b28b7695432a840338a8a8ebb1d7462a4b9d9b62001c6f249df97ea277c6b64b97973a37843528dae96232e045888007172d061600181848bbf177c2f686b89a0334040128bc09a0733f468087351a05347e96687d90d2e2c9a68ec00321912e7635186a71b590a8e2ef82a2970b2e145ce86a717052e1635186a51709345e68b86a30d4a354268bcd6b0d4e3532689c3b9219d07163b881c49a1f0b045bf4cfb8102032c563875e99ef18945564cf38eee47da66ed3df10d1107e20f867499ab41ac0ed9052936f24b44db48eb8ec60c2c40948b391d6216241fc8b3107d266e3f18bf48e9b2cc47164307873e0c1a303c02b0c0d0f6630083d88567)) (q (ReplayFast.packedGroup 6 0x137e9ca8d811dc112c63b68394895b037c0768e40887f12ac2e643cd8be2178c96243cb8be206940d085e3164e1ae462586be87931ec4187427ba75a23540b1930b0357011c3bd419780220694ae24181802233020a7c12f06fe14c448b40818a7a049c1bf8309105a053a010c1290622221a00fc7e51d6100460c0801080330dbc2b040118022065c6068ed50b6202d44a0401194be09ec29d81970792258439681ab002257bc49d40118bde178405a86bf032e020400883cd00420f2c00f80192bde5c94b3c863283570dc42b04197887e02040d584ad26c606040cb8946887f12b42f0843f0be606043ad9100832f10fc0cb8944895b12b40d585e1030202041e685ef0796137c35f84b109762c6c59887010a6a2692258c181095a0e7c21f87f2895b06ac0c084ad13e212c43f78699128d137e0d581810bde17842c684df0d7112c60d5808126c606ac25884df167912c60c081ab0bde178435c858d167912b625884ad03561fbc2cb44ad895a10fc66789ec8b2f06ac04084bb1141137e74295d8895b06ac2f9843f0bc206043ad808107920f3425684b109762cc426f859d1d0a163475e927723ce1be411f922889bf06ac2f9843f0bc206043ad85ef003e276c3f782390d7e49dc8f38247256112c625881ab010217bc1e585e90d9e30ca256c44d095a12c60d58011003e1a6405c44ad835612b43f789f2895b02040d584bb089a17cc21f85e103021d6c1e485ef252e165c95241ab830210fc26f81ab095a27c44f689e313b61cd425887f50b9512c60c084df095a27c421f89ed13c61cd40d589db0be617843ad85ef0d6e1fec9f889ea895b060426f827b095a18244a384b1158d18260d58a23095a09ec26f8181087e1fd400685cb0e6a25cc67d8af88b9706ac21f81810be617843ad808107924a5c2e592a5096e38ea2e5c3c9087e06042f985e10eb64a5c0d585ef0b2f114c35f92b0895b17bc2f486cf030212b452f44b181020044010801f0032032c012897c895b2c74598843f09be06043fd85e1035617bc35b827b0be61d6c04085e9095a032c25c867512f20094956873512e512b621f8181101109ee21f8a5c835710fc0d580b5128906ae4d284df016a06ac13d893c8357020425684b11662310437986f907920f342d58ebd09be060421f87f50be617843ad80110b96486c9109213165a101c8f781ab148610cc10b81b0895b17bc2f081810d7210fc26f81810ff602042f485e10c12208405a8c41095a19d42cb883914b61efc4f645979076165a304c43f09be06043fd85f30bc21d6c05a883b0ffd172e21f818109be17cc2f0875b0b96182491445cb887e1fd226fc4df0b9602d467d85b08b97250426fc5cb0bde060421f84df0bc21ae43f88081079a17bc1e5801f2cf208e417445cb8302137c2e5843f1013004400f87f1017217bc2f081810d7217cc21f875b01020f242f48019188212b433a880925624a549558821107228d450184ed0816412c7f281132a4d20e60c08645035520860c0843f1132293a404c6a312851f1e3bb922489bf1f1c008801f0172060426f47c78b9602d40408cfb158e2c8414a84bf030217bc2f086bf05021f1c511880914191f1e5908081097e32a42f083c90022582421981b10df6290a3c3c4a32add172e0c08a5e89bf02042db84b10b5631845988c4111e6172c37a84de830306044a5475f86420ada0c0c181010200441e685ef00420f2c00f85e1003202d43af88cb0f8e5c9435d8333036259e4593475f887e1d7c0128a5c8ebf3b544c145b1887e16c451f443f887e252c3af80e11c2d10fe04088510f0e10fc040894b097e17bc2f08a4d13e60a544658b2114be02d451186bf1013128c4b84787931e252a21fc94b19ce28341cf80811296269467d8ce70b6e0f2421f8965130639bc05a8e9d07020e6c71d90d0887f252c4d28ac7017633ec5268983016a0e044528a2326161e1c251843e8ecf101c7e640058ece13b400290b48ecf393485e4765849e44ca304c70f0df22cc22e5c08107920f2c36986f90ec1137e0b392d70c110fb691a9137048646b2174cbff1a164694123922685c30e5c1a89096855311ac2e5425b98fa2f241c08d0483c30dec753419f8aaa021c9fe40ff8a7620e464f40fd8ea22f4c16a40c18336067c1704047808e03f4013887109be04a407f8809104221b4060825b1a520ba2060c857008e21c406082a9118e0ba41f681e0855321b442b87650ece0aa417081e183c206f2694c2e10eca0aa2551c3e127a60b522a5c1210b4e152c74e8335120e4b9c1e481571546013a4e1c31313850cae0658d28860702cc97d813f0a7e53020dac137065606d4181452587921f847c78524922f245ca3c43ab8b260dbc1d54ec386763b0a485c5ad02da1ec448582ab064e1d3c73f96cf25991b8613b86e11e0d3c4e1268241237647043bb91aa97ff342c11f824d23c92e265ff8b8922da091c8914b898486093c8f246e58dca485490e86db243d1b965c486e50dbe488a5c4cb89242d3c1e78386e30dd24a9a370c6e10dd64a72785d07d2066051c7b34c558772315477acef50492093c84f4ef5a0a2093482f4d5d84f244a4888826322092d4e8fe914b2e2e2d4a0fdd09303f63daa054c0a92b564bbc2c54c559aba344a27ec2c109f92beeb8b8b2681b3185406c4ad7873a) (q (ReplayFast.packedGroup 6 0x60607994e4826716b458b89e927d2284c3d2868f0c2e046a096c55318d5044619e818081fb162c991844a819f0d0c3f0833f019e044c731958502a604d448380fd02da5114088857500621af450d836b11865ba416085e881fb0d0c0a993b72b0a155c0bf812d01fa216c56b40cf819e30a40678af713c5044605b8914819f033c5e8833f1505033e1cf8bf514aa04cc54694210fee332c55d81110212033c5a788b713d50da60b6942f0f620da49de8dfd058628ba4f5d4d5072a2404a1887f693c750843f948a391461e7a4eecbcb06da2f0a4edca4105b108f672789db047e08f474049db9d92090c73d49c99a3e028c59349bd8b3e1f624d2cabb06a1263e8c08fbd24964934020924e930759b49ab967092fb24ec84a905126ae25f22efc6bd0f9a05e42ef83332e420b4a2efc75f0f4a177c3afc16d02d21d7a2efc46b016a0ee42ef87e106665c840a185f72d02260c3758a9704f22a9a4c1c3b9076a59c40b3816902f21f241da8a530f9a1f9419082d3056e33a41c4497d848641e24bdc03902f24d2ca9649478fc25be2482c9050596251a482c9050c3606c401f894692f329c454c490592e21f4c48297132e2a176c2ee8979076e28bc105c237158a2aac68e80031d8243c4401834d184207f40f38e5120ea5bc41058e3092f35c4c2ee8a2f046e18ca4bbd2390eee499a4b9c247232d25564b98955243925ce11f824d23b525c616289468ef71dec4b88247084a33cc8f44971a346464c3bb919c92cb0efc1dd87e505352556123919c8f2f03ac3cb80b8929725dc6ea49478b5a05f4b9097130c3e52424a2c2fb0309250e0518ae51bfd25060bd8fd0927b497c8a1824b23e924ee77a90c920aa092c84a419f8d2a046a008c011033d0c0e0088302924700444ee491d80222472440c0111101245e0088ec2922b0044609490d8022355247ec01115a523ce0088d06918f00446c7444580221112067c011019d22e6008897a8cc7004433148ab802228b2451c01127dd226600889bc910f0044a4347d180221f4243fc0112c6d15b6008856c88ab004422a486d80223382082c0110209215e0088c58909b0044a59445f8022117a41dc01112a912ce00884b28e7f004439f46c380221b0a41cc0112c7120b60088dce9013004481c40f3802203ca3a1c01129a11bb60088e8a8d6b0044491465f8022197a335c0112675065600881948bf300443354533802253ea284c0112ae911660089492882300443a141238022048a1e5c0110dd90c6600892de8623004497442fd80224baa0c4c0110d69046e00885f88047004401140c780220cfc08d8b87144236dc6de818917c24ee466c8763062202ccb9a80c71b560e3468d837105f906260258db10b260cfc5c3856311aa4c2c14a83191a363314ab083750312336218cd73d2bde3364ad98daa83130c844c0411b8dae1af43ba804b0fe236f435190fa80970cfc02589d9016a4e2ca8795870cfe20240c48dab170e36ec322882d0d7a36f435187350236369c25e936306320a3c19983cb2a4a4a7c9379293244a10241248fe32dd245aa1e5d2992552183497682cb17d10c666dd867d18920c6414392430772487208dc189271602d46dd867f07962f8440486450236325a0c4c8090cfe0f2c025950f016a561c4ec85bb0d4a129441c83d108b2245445188fd0822062432289c90a120fac00394110de20c1413b88ad0d7a3ae45f344118cfe2024352883908b2228c1e884a50096543c05a95872716276419f8ba30822372c41d84bd0d7a4a22208c3d10a66129435285d9082221fc0a38c63066642d241dc04b2a1e02d4ac3938b13b229243f38a9b097a19f46268649251d1166455845890734e2c0258ddd0796012c2dd8ba89013543c05a8d7f0796543c5ee85bb000e543c9c58d9e8cff0f2ca87938b016a27642dd867f17b2365c0038d788cff4e2c4ec8deb0cfe02d44ec88391012125c6db48398b76276405a83cb105a36d2404c5bb0096276405a83cb101219fc73e87351b6e10f445c83d10d4e53fa404c8091b5520b64ec80b50b6a1f9ca09851113562a6c52485a1016603b4456890d17050f2e1e594131492208628c80e125e10f2e00880af095a2aec97d83cb1a4519fe00889d91042289c33f8be525f652d455d467f93b202d49c588211b4a19fc6e3482193b202d49c585bb13c237ac6db8809800e2fd23e3cbfd0c8e3232379c4a50d4a4a621a9c3531bd2192c6cc43538c8e3b6219fc353067d152e15f8362867f0cd4089815301d2004419f854b120e33043e386f30fff5c8431947c785aa02f452895bb164d1efe11f96b08ef748743e391ec8de7028cad4869f2e250ca62f183288d6f3e0488181e52225076e12781db1f7207647ca41db83e2076c8be415b8a22147c0ad45e18486178233ad2370cea451234cc69922c6090c8ed4699849e091c88e467583e23f0a306c60d228a35dc8fb460d8c1a0924127921c8c1b458c126912c8c1308fc7c045f3848e46622f7cbeb000e37422f4c5570f3d17860f88fa283e702c405b85ca83333b34a578e3e805f183401781f3080e21340cc45cb802253cc95d427384d2444c1378273220e29f489e45b184025c4a2cbd0cf0b1b4194121908e863f38a418f456199de1a943518cd68a6b3a1c744858a86ab0d54b20853509422b8a29ad64115c1) (ReplayFast.packedGroup 6 0x6c48f82c70eea296452885a3066250cc19082c91a8205ac11d8dff164e034c47283b307121ce46e4898e870b3444666838517b90cc615183d4815752143c0859f0fde006c056833110d61f2c05584aa90eb1a3c6e1459b8d46166a11ad5ab14224d6411a456b88f615aa438c04b05351dfe88b915304da099c80096eb22151ce639c82470486454239cd117049e472208bc031022d198e461897d0e1a165a2ffcf6704863d92198cea9162d0cb6198832c88bf0c640be42e58faa117c3e9402182520ebc47588851112223443888c927e64f44172877f118217fc01043a38a7a0e8c44f4557a19e43ec1279064865b155c2d687dd0cc61ce42ee85ed06592166056963f164d20fe0be8039143520ee6ff94be836736a441d408d8366023232dc6df0cb51daea95892084c31dac13047b39b52228a292c5252d2d0d4e1a98a468f5b344c858474b83ce2c322ecc4970bb11cce0d18a02833f06940cf472f80762e6a084c07f00e60c640be810910991b4e0d3872702351b2e0d0803b08de23dc05c83e90a8e5c84a2886bd0b7e0fd429085a70c361afc34684e30d160c642c546b180961cca342c3730e951116291844489eb36a434244c7817e20fc45244b38d96283222fc7ad110d0ec657c8a6907a2299a196c88708b21f5a178caf112d62a12170c2c72cd9055e1cf839706a20b8439790c0826f15d45d640918b0638cc09b832d02aa055c018809105e231a20a2c5e3034217c435f8b26825704ac0a2809f0146390438587170c65051600d8abb007202e2095d65915f2550c56f812b0036015c56784ef0b42173c28c92f101762aec07d813d117622c465285a12bc22bd2095c01b0b42550caf092f52cb216842e7851925e202ec57c8abb01f62b6c5738b5515e1015e2d0801b0fde25a42ae401b8036312c05a8ace803702d459488c50256131c5828b07062e006c55d86c101f62be439a891b2bba22fcafb892b273a2a0a00dc8c5160e0dcc0958b29160a0c5c4a48145073e16742638a89024e5adc561816d18ba0ec4442930b155a297443a8e7f15ea1ed400d80568257131c615812a860f2e647c141c99cee0c1c0e48a1e861b393c186823f048e3b5a186cec904823c520e4c30d16cd015e22184b31446117c3108b888037131c27a805708865a542ce801b25e6123c1fc87010dea1bec369803d039202c43d9964f0d6227aa00dc09f098e13d402b84430b3a0b64b5989d700361c0437a86fb14061b4c3d9c1c9045a08a441582c72aad13d6263854d25a60fc427a8281086d06ee0dd88ec8d6314fc01142e780c6008a0e4c2e70a9a02d404a85151896167459484c70dae228414b80b1016e29744668b2708ca1bd43b088d10e0a21640b684ab02fa2a743d988910d62068c0e4811c91a30d1c52a8b128d631aac3588c4b016a0a5c59484c7118a22e4a838ca1112239044c5899512ce00344c948cda6265c4cb908da31355216605a88c518960a5c263859d05ce153452e80b71142025428a85110dae16d459396810bee1aac47b86f50ec22a6455d8e411cb625ec57688cd1942280c1ca8a7f008a1a1c44882d70c4e06fc42c88d115362a9c55cc407081a3e7c1218f88954f305c61e836f18492a6e6e98b530bfe194254cc297012a035c53882551ac2374c5fe4a9798da2a5c889824f23612a5e121824722752a0e57c8c4f158529c65388acd06da2b02538c37306e22ae252fca5f1cf63a341268e8094bf297c124824f1dad297e78a824b1d91295650f83071cee29524d4cea51d561eec74d44838b0215fc24189a91e2129762da80a315ca14441734a5b9f923f9c3dd8fe494ab0c345b243df8ae60f7a527d5ab261e2a3a27ac4f50df64b3a51aca35194d293651f848a949356ac0ae851b163528fe28a94e6946b2ed444ec007113928c644e8a89057a2c12516d09b213e114c84c4a27944e485a08ec11d021a008a510ca2d146228847c14a31849609347c24a2d9f663e341248fc4944f093c8954a2388861ac42594a21849e3eaa506c3f70cba54ea501c09f00b6008a4f9c02b0cb5236e29f81d28a7719ac1b544839e823cfc2c541598a2205620cfc62d033d099629d877711b65942047c4830d25015e02b8031011d015e0288056811b02341328271211527c683d82db20f927b639487b681270ff404949eb9bc2074a2afc16506f61894442855f122117be2f78daa8a574c8c30c86be82473a8c84040f981f2008a08fc11f09c6048c463805d11e512c629584b1257525ce3d88a528de31a5411d46e78dce1bc4902823f23911bc612689728dcf493c8da824123e11b9630d933c8b871bc4b4185c28277334409d83948dc31b9437086e71e0d278e38d871d0cde1fd24d5d66b0362185438d479b8e121c343cd465b8c02101c311865a90934e0c424499b8b5a1d3c9664921878213ec3fc49158b762fbc6f549078b7612b62f48de3095a35b45819373016a37b46db8d930d4e2482410c56d0e9919fe0d381a102260cf416644ad9606241c6f185e91bd619fc41084ad10ae0f360d081a5079a2c9a410c025133519fe01280b50b3e4bf4b2c88210cfe561c5ec961117bd241e2f48de30fe62c0c483802510422fd2483d6172a1e5964ac38db31b2e58446ea4821a72a2084450467facb22fb45188533114117a66f1844b8cfe2c0a1a1cc071355)))) (q (q (ReplayFast.packedGroup 6 0xc6c6fe822108d611bc2b58545176200bc0c282f1090a141460187351145141645291dd04864592242c6d1090a48ec939877724d112162838c02805f1b442428505048640948149021005e409a282d007200a1b7c8014485a02e405436f90128763035c65081f286370edc0ad87ef0fce1fb413582dd016216842da8a2511860ec40ae82f11c6e388c1278e2e85bb1af450d88c284d7168405b86bd0c95088635e859d08d61732105cbf706e22f220e0c431044210ba0c9c587090a064a0c2c50f150d056e1db83b902b60a4438687130fd60614b898e3504d6176c2ee820a830b0a4445e415b8c7609a4109815b1ca20ee41db863b04d2056c16e8201042608540ea831b0a0a091c56290751d8201241cf81c1030914160ad863b1a390c6e31d815b15550b7610a8aab1a3a091c878426f9fba3f0c1238fa2830b0b7418d874a82b7061413482010426085414781d50c760edc0ad93330d161a34372861b089a0684235803b08e211bc137843301c6294c1c48c5f12f6156c18c82d9151e011446885cd0a9614148638f7521aa421c8798ff90d32439a282c5051ec63dcc7bc802d0cb5152e84190c321a2437c1a684048a0b102c6a343899cce37d47358e651ce20ab636f89f282b7186c0c2844d04d208041098215051e18ec0d083b707721f842d487c90f9a1ab401d80e308d611bc232826f055a25cc0ad42ad8b520bec15682af0e7e0f2c5ba81c484df06840f9415b84de0b440ad8e5912f509be419858b0ab603dc15b8a4113b60e2483790d51ede4344046850482b70b444e5897b02b639845d986ef16b10616134828f030a1af43f387cf0f9200ec30d86bb0d1a556c0718263aa8e54b40f88bf91ccd06161348201042608540ea863b076e0ee40c281c1836a0b2c1cf800321763b047289075155643c440182dd0092189c131831d133e07020dac00328b1061613481ad04260ee40c28153036a0a3c0d08dff063205f42d08a6e830b09a410083b707721adc31d83b70a960edc31d826904020afc0c241b584d20804147863b03420edc1dc81b5007625cc2d68dff063205f415f8944836b18ec1db81b504d7591c4af41b584d20a3c01d95470b76080431d83b70772000c85d8d1d1d823fec83a8aab069a0b741378b2b036a319a134c63b076e0ee414d9313120a0cfc02585fd2e425c4c30f8961016a4c4c14d827701d203b4219826b0de6167c134859b28b20afc1b191a7182e30643c38c1a84d30a6c600800304d1167e2cf887d00ce394243ecd791b32322c35382688b3f21f42cf9459057e0d8c8d3826918e521f625480671ee51bce9898433172e378ca2c82bf06c6469c60e8d0d0de63452135cb9f170a09ac5c08b7316461bce32486f284d7164413584a912c628dc944426b96f22cbc5b68b71094e21f493f826b23ad09a67608aab04d2037c7fd463b8c760a3c45e463b8c7633b235bc2bf05f518ee1db971708fe05b42d58e0883e312541aa92d11475079631d85ff19aa07c435b41d9a17641d449081e503b25ba482f4969a10a4314121905a92cf1f9c3f6847b26bd257e2a594449243248485d41e5a17641d40f28f76924341d40f390f0923f258462d48eba2ba093c94c48e5a0b643a412790c485cf147c28d84e905cd234628a851900c5233671687f08d6f41340f28f6483971ce40e541db952e18ec0ed88c50d6e0794123910e919336bc4648247049e446a464d1d70486457a462cf81048e3e3245dd4532a592296452824320c21b7c82d48a5a1161b7c84248a3a11a090c831487182f61f343e48973059e20cc4bd485f9c9e090c72547818c3600fc0d84699869a38f22cad1af246e090cb909138876337f4055936716a20ee405894ad00ae16ec2f487e70b3a1dd42da83b12e2e56ec0ae94450bba17b456594f713621a8c5de8f430eee3d5a1d8c0ab077202c4a5680570b7617a42ce87750b6a4d9cadd815d15963bfc78086d91df502ae02b80ab0d320ec41dc87e70d7a012c54b85a10b290ec60558781009616841d88595152d1e06199869900ae21c234cc04b0b42165404c464b8b2a230a2d1d1e124da090c8b44595ae2e05b441f40ab8b2a02ac02b804b0fce1af42d0816d107e230a2cfc6a51a791656b8b80ab00ae1f9c21ec6bd1185103e0798aba8157012c1d880aa87d71af43468bd50c2e1aea1d8c0570d7a167c9ca8ee10a2214541d883d51b8a124a1eac92d2ab50ec62da858506b7161c4bd817c81570c1405588c2847756ac42f8234815716849ca823b077d015e00d87ef00ae0efc1e182950b424e54450870f015608ec46142c98d3228a211dc83f06b6350a055c7ef00ae0f0c14888a10e2a38d43fe405780362f146298333015627644d188270fde35f4450849500ae08ec164869d0e1e1c1c56f8af926aa192c1d88fdf0e6a0f521d8caf900ce2a4c53483b1087a0fac2ca938687ab561c7ea8fc31f62257c12489711f150b2600d87ef18a62f1419980ab13b2015c4d1882715f208ec6be95870fa60b241ea840f14e6257c0338fd6881f192c39a8a5b00ce103a1eacc5313b22b7a164c7d305922b743538ad085931f4c2dd82c914d22ba40338a5a85931a9c6a4423b8b762a44069c00714ed02ae3f7801b13b2168445080d3015608ec387809884772bcca1940d38fde27645e283331afa16844d1805718a6) (ReplayFast.packedGroup 6 0x50c8fd418181364c8c62f86bb0f924d2a0a1c2432261048e199830501ea03440178071013211ac2fb81230896259cb4086eb20a241e412187ac824700bc03880d1013211ac2fb80b108ca11bc5a4833706660ed407a809b047a3834466897d024605e415d897b2646272c3e493d712725a0408e86eb02de247a091c02f12fa01c40688099016e0cdc190833301ea026c0be82d30ebe26fc0a1816f153903d63f280d1005e08f4706807101ea0eec16a82cf02f605e44bd932306b227b207ac3b500e21c14068802f013211c405b8333064203d4a2282d302fa25f40d3831902de28e4091416fad0207b40f180550d0d03d615d8363139625f454e8279153d0346017823d1c1a01c419f804b016a02bc06886f50e161f943f587051b5a0a8c0a28059076a03d419983210576048408e877306c6272c0a4897d039a07b40c78bfa80b302d41518dad015e0cfc1dd82d502f605e4295805881a300bc5a480af016a012c19f823d1c1a01c46c992c7013650143d287e10f9201ec36180d116260eec16a82cf01f605e407e93230b16052435d88590c1e201cb408a17045e1ddc3ae8c4511523142068c071005e02d4a028d930d8601ec3e487e10f4a4b1c025833f047a383418283b501a20ccc19082bb0bbe212c07d935f0ee6272c0a48a6b03da16445d385c7163101666d4804f023a0b3c07e814901de10cc2ac8058829301dc2ac805281fb0be43b9405980b20174296922f0ee503d601780b500e2012c1da80d10dea1c2c3f287051b5a0a8c169875f02fa15ccb2387eb2d0217dc1998321056e00540e8868701e62244b3481dd01ba2ecc1e38d5d091e031c24c8c9881e728e4602967102de09243bf40d18136177c0be409b8f9e11c435e4071964e00be0ad809b118600bc03887e1052a364a04dc0710fc200bc14a8d9300e200bc025828f052a056c1db80e901da037cadd85dd0bca026c33c879101465c5c05980b502da57940b692ef2b56069471389272ce60ac4417409b81464bbcad58bf12e2e02cc05a816d0136389c493409ba65e10cc12c88e480e300bc1db83b90d6209ac01783b9076e1ac44b9802f07720edc358815b052a0a3c07480ed01be03d446187cf0f9236a403883ed01360f54b4e82e3180a038c69682d514c200e495a874d02f203f204dc071076e056c0178295051e03b406f88c303021b4404d81c51809026e01783b9076e056c03883ed051e03a446186b101a20b8a038c3b9076e056c0178295051e012c07480ed01be03cc46186b100e228f405a809a81a3251c0f2409b873e284c1ea969d0136034448a409b81361652068c0d10c925cbc3e340f5805e0ee41db86b102b61f3446140f3805e037c1db8a2481a33d6c0fa81fd226e09cc7ff40cd803a21aa04dc2e30cea3edc2f081cf223a45948ae9005008a0d3404d402f81ea03440a4815b0772033407982910322027ca53828119ca00bc1fc822b286a2a5446141918b6e230c0c086bd07aa1f242d682dd091d060622182850d1209b2079c0d102b6098c14d40cd81e603440a4815b076e0ee451294d5277203340c0829b148a37dc38681cb03b60e0a0c0c3b7257614a451280f502920a4401781f3286a17ac2f886ce805f0a4407a80d1005e056c6e295470fe21af4018803d265a28ec46440f5829200bc1db8717053603d40c08a2502ce064c95d8191090e14642d685ab0fe213746049546830303d406881490b6e00bc0ad81810e2e37fca53843d0b5a230c17fc3d517f20b762bf835a830311ac46140f581a2056c07a87c9118503d6068815b01ea1a2c46140f581e603440ad871728a61ae446140f381a20524017815b076e0ee427b964712e60d8c52994450e5216143da803901e603d40c0826d0e2e0b74b9589130162008a16ec717125a4cf4461426d891a123c1fb87010d9d060604f828119ca06043808717151d060614d87f10cbe08aa068c1490b6e00bc0ad83b707720694ad580a326ce5c5cadd92ef02da1774493826d030228940f980f301a2506c55182d5141e1c5c3c48b3484db028c97781490b6e56acb8b816d1bfa4d9c017815b149e1c5c13694a70442250a136c8312e55098e38688c2838b420486c826d1fed0526017815b076e05243f2826b038a02dc26c835512d107161dc83b7029209ac2d687e50da22594017815b038a161c2c480a102f205a416a81310f9a1d543a3869b0795071607185ad0da205f446187c90f9a21c44bd8da90ede147c2bf81c50312098a135c3692e2d05260ad83b70772052413587130fd60a4416e8a25118656ec2ee971702da028caf292ef2b56389c49382ab141e37040bd873b02ba28e473042dd87621142135c149005e056c13584d906aa2392135c5ab0162230c713815d044339b4725824f1cb90526017815b076e0ee43868dfd0d7a0ca4235846f05361fc423883b10442378c06780b1016e2e7c4b4853d1602230446b88d90cae4fcc0a4876d0d6a4c7416e82fe8293164c5cf853d19de04a427d813115f203ec27984f102921cb40328409268e2b62110ca250da209ac5bb90cb04422a043d48aa485bb142407a802284d725a42508af48443401c1219016805f056c3f787e7005e08842d095c30c9612bc5a886c1136d088635e847b26422d42017c7ef08961fb43f3815b076e0ee4368826b05ba1134a5683b1144a)) (q (ReplayFast.packedGroup 6 0x3c841268ede82df14440a181a1016204740b78148831f39e40b7c9c51179052609984c3098a1444727830d1cf2271415082691e42091c736414388d604ce28d851108625ba4217413187b620944e040fd86e221ba05ec5f10d7d026e7498e950b15016619981b0808b0ccc4824005800a2e9402283b900b2026c14a828f01da037c35e940514260fac099804b0b5a0f54247896904b203cc05e8b9481e710cc1f4845707ea065205ec85d0f1e1a2c3ea409b8136001402283b9219e00e450d8ba50b19026e05e809a81a33e2c1218fa2817b001402283b9285e4d5c5d285968137001402283b31bfa515c00280450d7a37f413b8ba50cc50166002804501d2087419a883a803f0c1c124801e808b37f400283332e422cea00fc6091f0500161cf801f1b52016435e87a5142616b405b8dfd017a22b4068861b007620441f097212ab611640ea934d0fc203cca72942f283a0b442c1857d02d605a418c80fd056e0bdc17a952d113201140a49303045a20b41fe841f0136048c0a18005026240da0a1cdab0bde129c4a54131a06608fc81a412396fa2c4204dcf730136048c013806b102e20644298895026213ac8764131a516483431491868247411411f903e81e702dc068801f00b21af46d48a130c3611649a687a502365c8405e88ad1bfa16b40bc82bf021a2abc07981230b7216dc6c5884d0ade0d540468f0e824702dc068801f00b21af46d48a130c36116415f8aaf021a05e43d2811b0d1a556c01d80bd115a37f42d6858b0262048c491839c82471a34aa38bf9024504c602c87a5003e36a450980d10c36046c34686bd0b5a11640bc858b0a3e4d34079810d057e556cb90803b017a22b46fe8cbd0602213439982ff024707c40468f0c81e71474291818081a302f46fe80590d7a16b400f8da91c1a08f452187c901a24ad4a72816712f6162c299832b2c7d02f605b8dfd003e016435e85ad142636a41db83eb0faa116430d860f0c3203cc07480ed01be012c1ea8433091e02f2079c0b700b21af42d6801f076e3ad40be80392a8e36a450987d508b2186c1f58dfd07aa04c205bc3bb005e0efa04dd04924c649846c1925480b337f404d87e51b5a1fbc38587eb0e0a00bc00f8da901e6260405b85b9071e248c2cc92fb03a613a4116972100b102de07980b3130202bc04d87e5054636b438587eb0e0a00bc00f8da901a22044b9080b701ba08b402d88db0e6502de5dc853f021a02dc28040f3813600bc04c40c7841609545da409b9bfa031a00fc09b0f9a007c1e1408d811a4c8c769823f1d750236727823f1da1007e30b818b01361f2c3e685ad077e37f407180f329ca05f42c1812310ba1aec465801f0e1e37fca968905294e171408b8031007a433c21985ff14c60b3404682f520ce090c8264123813616b4079817d0b0e160ca7280e30f9a37f430b818b0f961aa40918dff2a5a529c01d813189be2fe40f889688247026c35485ad01e605f40b4816b0b0e100c6fe861703160a3c07480ed01be02cc0258905091e02f435485e50246151c2a983e913fe10ca091c82f0d9259cc2928b9481e7038c04d87cd1bfa185c0c587cb0b5a00e40bc82cb101e03cc34686a926462aa4255851b1e42393c121812301d203b4b3c843104b23a1a091d54703e22fe474340f3859600e4071809b0f9a37f43e585ad0c2e1aec465952d019f217c79040bd84b225a204dc61705461af435f868f0d1a1a2c05e803902f205eca7b932709561fac04d952d0786148c40e87a0817b185c35f868b0d1e17c435e80bd14a2138cb9a85a7019e00bc03887050e1600ecb90817d0afa05ac0b4952d10fe2ee4399822c819f185c35f868f0d7a031e2cb8eb32e4102f634786bd0fd60d04b9085968137144428e8f211c9e1e8411f82430e1219bcb908e7a80e301c406887cd017a031c6d680b5013502de158839c813702f4063809b00e200bc06887cd0e0a18bcaf78dad08de11c42f585e70bca08f470687b712f613e405b85090a2a145c331863f02de071c54e40bd80e2026c38287eb01a2185c3e6802f047a38343ad83310bea1c943938471016a25ec05e83b5066602dc2848363153a05bc33140c7805e01c404d870501a21f3411e8e0d018e033c05a802f00e2383406887cd018e185c35f868d0d16249a067c617019e1afc2d39322819f048406740c7805e01c404d870501a208f470685770b12031c4bd8099019f185c35586d307ba1d2416688b90e5624d2063c5870aee00bc038809b0e1617dc38287eb0fde03443e68e0d016a051415180cf018e048c251849902f205b40b481952c5603cc1908809044a260416680fd05ea21e40f58c3481e700bc059807101361c14b4080d10c5e04c41da8333039a1a1c0798f7f2cd221b41c2412381361fac3f78b9c819f36ec6f284a3093202842c380b302d20654b158d850a8e21b4364409b80e203443e68d93005e01c406887cd0d7a11bca89868b013608f4706897b019e2ec433487f0819f01c4068802f0f9a544c345823d1c1a026c4bd80cf0d7a185c0c083290c5e0cdc3c482cd016e05b41dd8131142e14244be82f50d9a063c54540cf805e1f3435e846b0bee11bc04d862f16722ec4067878901eb5a0437586df02850346017812300e203d404d80d1047a38341dd82d512f616243e4818128a60d6416741438cee) (q (ReplayFast.packedGroup 6 0x182c99583d8832700fc271851d0a2204cc1658781042a1e7c28f8201057e0c0469d869d04ee009c4158dd51abe36346e88ce3022614e42548b910612170c77c840b1c0d063e01f813309c6147428f8193031e3c143c082cb042a080415f8f591e923ab41808eef0eee0b6c67141938266009c28e85110f421e744fe874f08f5063e0998d3b02b209dc34e803f09c6009c41589d51c923874799818f17222e345b88b9f0c8a10242e1418f9e0a051c70e41438c36009c2bf851b08d603b4397870f03162e2a01fc9850286160c2c0803f0f020b2c15f808b831e0dac347808a831f34ec28e82150402075430d80270342139c28d851f031e064c0c5819b0c7e221c0e286c301be018a0e2c51b0172551c96a84d7260e399a0cdc6bd0e1a0a4c5388f20832711ac05a81930df20a720c9c44d1a76138c013882b0711063e0a48e4f0a2204cc1008d3b004e06842c0857f0a3615c4002828f02b60a4423580b105520efc3ea82e70dca0b643b080c30462101479d414382860afc4c241438b0615c40a1817d02df39e401d81330342160c2c084e90a36147c2b882cb0fb20dac045931901464d9c2ee8023117a216c03181d501be551c226816f1cda1474288879f09c6009c415819b0326063a0b7c51d0a3e0c042c085710fb2160c2418ee902de2ad20c9c193036e102c32a889b11ea0a2c7ab87771e0106de70387771c35064e28e851f060206dc7038e051bf6064c0e641b78816193c3518d9c83373bc47848f111e3a3c6470587770db2193a0a1c1491c9e050c1658191048e39720c8c51d0a2204cc73c879f0b0215c43ec81491c9e138c77589b11e2a3d441a78d3506e6340c0ad8f52828705247278e790266138c013882b032205640cd8f2f1dfe391c7758f3f1c2a102c0a38143069e2d320cdc247028506461f782d0829300ec0d09319014608dc9a185dd10b60b9a0a1ce790266138c013882b0a3a147c77882571e123b94788861f1c6a0fbc2d88be31c1625341808e9b08160b6c59f41338ae2160c162817c8117160c2c095bb06d5009e099819b004e4c4c09940278266138c1f0851b0a22022c0138215042607c421b84c30539009e0e2813300860684274806d03d604cc0f2808b004e1ee427183e10ce619c4a5681908117071401387b909c604cc1f081a109ce146c28e81d103b601b404581432b8222e49d5863f0a02597c37a83570779022e09981d103b601b40fa851f0116009c02184e307c218840d084e709d2144423480a300462efc03e81b70ce2067c22e81490f763b5c7238e15136a051c5cf41db8266188442d8215132d0746099862105960afc0e88133038a010c0d084e900da076c0f5c22d00fa028c01141db826607d428e851f038a0afc18082cb004e19c40a1845d1352076c35187bb1c0633ba0edc1db1dad07161038205132d009e01381eb036f04cc2718429058e188427382cb2626050c1608671042a01b40cf8149036e071476b41b7849a076a013c133004e066e0f582192625009e0f584e302660fa401341438a36138c288813314324c4c036866109c9009e0a1802705565c5c73c830c804f050c15f851f0266138c0f5842925c2108c27484e7056e0f8431083fd0342160428e931303aa4d3c10386710bf2198410a8681110207d4013806d09ca0d5c0cf8149136a066c1d38d6a83370ef422587f080db138c1f4830c804f138c71f8edd1d2e380449b819b0092009c0368ba1168e256c5c988170e6e1cc446781b7166d07d60fa8ec683d704cc02184e307c206840f5931283eb3bc4271824d07d23bfa0f8c51b0a22131464241eb89d214440588469177e008a0a1c14304ee04cc02184e307c20684274851d0a224c4c0f2830d03b609347788ee508d2028c78680230dd232f45df8671040e33bc16d8e9a83cb04cc27183e883b704cc98982770086138c1f086210342139c274851d0a223bfc775830d08d2028c0118cbd177e19c4103819f1d4a26d44d6414382661604271851b0a3a147c2b8851103b64c4c9a781e51432050c10087d91dfe3bac4d88301039a3a920f2c13303b6138c1f48ed683b704cc31081c503a3050c42d8996839b0b6c67841c582664c4c34e804309c60f8431081a109ce13a428e8511061a11a40518ed1004632f45df8671040e067c67583d31db5064e4cc8e1a831f147428f83010a221e7c7988ef91dce3a7c79687bb05b61ddc67841438c2a13d2099c985007e050c0d0851b0a22063c0c9830d19da028c09980e101d60b9c21a82072e29064e4c2803f0286146c2888e79086a10bc10981130f2d063e4c2851b0a221e040c782151a7610d20c7c9850f020afc16581a109ce063c7848f1d1d923b941e2860b0e46064cb74895d0bf2081c7058f190d023a6c459841483272614162818f1de20b2c78e851d0f024d3c30d803f028606842c0857f0af2146c2b88511086a10bc788895901d610843bb8cbf1c5e124c178418f8286146c288818f086a10bc0758ced0131063e4c28781057e0b140a181a10b06160428d851d0a3e1444b74899d12ba19c410384312d1a1cbc727836b047e3b1476d8e9719d638ac1a7827118cd05be77d82db1d4105260ac8f151d92253478c86dd173d050e4c282c5059604cc26084c3034216042b8851102861f64058811d0292063c0b797150ce62afc0c8c7fb1ea6) (ReplayFast.packedGroup 6 0x9740618051009a3fea035c0a3077608e42ee9713040a5ba46fe869505be0e7c863906d031a030c028804d1fe9014606e8051112d00060178633000a01c4237846b089a000484a8ab320aa41fc86290a721865c845d281d5216201ac7b6821b040a431c8368601080e1bac313825305b606ec328406b83aa4314015840901fa41b4024825305b606e403540fd881200ac0ea8207218e180437582ad06ca05348654001805e18cc002844d08d611bc0388b452e422e940ea8001047e421484180fd1ece00ac204811720ce081c84386010dd60ab41b2908b029b11d44534117805601244f8806b102e20644298895037e17541eb40fd83aa086c102908720ce180420386eb0c4e27c432888ed11de214c44a86f7037d000601786332e420754002844d08d611bc84c909b01fa1b5c38286f5213a428430084070c46196c156865100023da4476820510a641a46ba81bc81fb00bc7298633174a424c72a972103aa186c01d81a1030203f410d820520d2053408b8ff2829b00bc319807121220b6c84e8627000a11ac84d846f2132101c3009079073e067498686df10aa428443d862f162a0c7207ec02f0c660014235909b174a11bc84c972103aa11347b4802b081203f4103906900922a548508d75109e5ab207ecf6903aa427411682ad1c72428207bc7711979035e058811c818f0f84a56882a80e301c40d3802f000a0afcb90846b04ae03dc14280a1016a05b40b3889901fa1fbc22587e72a821b945a880d714ea2b7c0638af5155a097c56140fd80e22e94017825707760dd415f80f7034e0284b90889902ce05b400280b50076008c14285890afa160c0af82c108e22b54235846f08ca186c34e8281055e1ad40e182f9052a0aa436880d70516159c14f80fd0a7a14c447f40fd805e35d40c2814d01fa31da0c2c0d7030a07c464e414d9182235446b930b271e0534595949b175d0aa61fc8489091a1a24367862d00a208b2145c1c3005e0a2a14fc7e10e7e156431883fa852b1c1437a8ef711710a2e3688d7515490a060388ba5005e095c1dd816702da0e7212bc071000a11c470441999c9e095c11f819883e30a04145823f03e10a2e80f901d09da3faa140d011203213b47f44071805e01c40f9cdfd127501c60f9802f164e01c400282c32c6107ce0d3802f0502001414a8e0d00e208f40b3934b03e61ca41da828a852b37f4140428b871a0e3c62b42858b1215f42c1857706be32d2140cc55005e2c9c140835707750a060178afa84f316dc66442739b561a9c5c940978aa6330c04b426b8056102c024884f161d04e697d8139109909a6339877884cb012431e4105a186432c7b690c7212a0a7c7fa409184b65b241bc8a3480bf018402f873d1b1100fe2a8803f01220074a428c2b01d602cc07683cd0e862b2201fc091283e059c0b6944906a238cc082803f0aa20244a42833908f225c44c14263a38a3e7420591c6838b411c91592510a06492a082c50d1856041497c411780a20c62082c339007f184401f4091820a14346158ccb038a1c2c0ab8091007f044c2a885a10b6a05f4b42958502a6045c01f415783420694593409182ae30ac0828ccb09a61da42a885a10b6a044c04893a082af055c0898901289226920abc1051996006c3b495931856143438581c509a604ac2dd890128920b8486d81571aa6052c0038d7082af1434615870b038a134c095815684ab11ac35e41058b420cf408993a1184e100c2c48117020908ae10296f0844b24f4513824d0492457a10ec11d19a107360e68ade84175c4c01d88ba83eb38d43e941f1a05a40942768fec83d700ecaa341e5adea2b3a0edc7b10d2d06de095801b0b7606da0e8cdcd118a093c1218fa4839b2a740338a74838b30ac38b850c836f29d4518884083373c84749824f1ea5064e2d68a2f0fb20d441cb87af046e072a020d27124d6496c8c280411f9106461b6837313a1063e55085a282df16b44f48b1e82b700bc64141599bfe168422f41498a1a03944bc4059807601620a1c59d0ba104ce52d835304dd041e192809f022e054c045c051004500fe0298318805b160c2c08571007605f416582bf005a022cb90402d805a0b2c0ad8f2102de06440a482471c9d00b6016898505960afc0b781910292000a016c02d007e138cb90829315f100b62b88511005a050c2e6402d805a04cc72c402d832634ec01f84e3004e20ac083802d03fa05640a38e4308160f6461b8d3f112608041848853106a24fa0acc1331a76056401f84e3004e20ac5c68b71173e12a420581431e5500b60c9818f1a76186c27180271056383c6f9802d036e1af499e87fb089a38643ba82f3033506de69d8df309c6009c4158e0f0c8200fc099851d0a221ee43e6879f1c3606dc40a8dd51ba212a40cdc1431ee5041e69d81071c22085414c4107826634ec0c98159031e1a7401f827709c6009c4158e791c8a3c440a38b6106e63cb408387cd1725041e271851d0a221e7c7228f47028e041c5c88b8d039a2e7a0c9c18f1a761a7401f813304ee138c013882b0a3a147c28887810596085410082bf0f3e0c043fd87b90326066c0e28f2d1d4238447a38ee900560b6c391890919be33bc0e6cc1104c9071628e851f02660c0401f84e3004e20ac0db87771dda3cc4755840b05b6331a0cdcef91c0e3b8c7818efb0e46))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4a0872529ed005e3c680b512821c9408d8017126a19fc11394be80c71ab403080050d520a7434786ad01320186347800b01da2cec2f8808d02d2213400580e101d603b4059817902da05ac0b3857d0b061ab400286890d1e1aa42f697210d9601ec03181c500c2080c0e1844703fe0d441c984d50b9216f42dd84ad13ca4a1a0e2c6ad00f61a24002868f0d5217942ee85ad0f7223440ff85290a4e0fe426a85bb26e6173c256841f26061f341cc8091057207120ffc6890d5a001434786a90bda16b43dc84470282135415b8351072616ec9b985cf095a2b2c3e681c5838a07fc11f828904fa098c63f41ffa086481c9008d832411018e267882f0ace0adc1a8839303fe018ca6c82692416433c11f91ca83ff080c10382d10b7a26343e68d0114f6433a046c5ad011a37c4991408d801617c4046853301c203ac07685ad02fa1ab400286890d1e1aa428e851b09d208f4223884d2e42009c15f82c509aa05045bf8d8b0b7a16ec1a884ad13ca3c9a046c5ad02fa1a2c00586ad000a1a3c354856f12f602344a8823c811b146c344872f004e310a005c6ad000a1a3434486a90d1616b400585b513ea2bbc07a87cd02460234b90803b0bba21cc55d8ef3185616d42dd85ed0be216b43dc85cd02fa50bc28885170a9a057c18c952d159601d41cc8091095a4db40c282b70aca07144ee8025024e32346c28cff1af5048e0bc843e811b002c07a87cd011a0b4a07ac5ad0ba1023604685ad0d121a3400589f50d5a1aa407a9541260d03d6005952b011a1a2c34685b515de3bcc2dd86890d1e1aa42f685f129ce1b0ca8788a1285e2b2c25689b3056e0bac07a80df01d22342046c68b0d1a002c2da8aef1de61ab4002868f0d5217b42d685f7011a05b436088a102460adc4d983230531048e00588a10f9a0b4a046c68d0d1e1a2c29a843913424c8a005c6ad1be21a2c2f885ad011a048c42b81671bfe32fc00586ec811b0234a8d83e90d161a3435680051be22bbc344958d0d1e1aa42f885dd2e2607fc05980af109a20bc03b89fb13fe5cba0ffc355054217da091c68d0d120234ac686ad0d1e1aa434585f10b5a048c6ff8355156225a401d8318824702348de951b07d21a2c34686ad000a37c457786892b1a1a3c35485f10d3a02cc0578089105e5cbc996843113aa14444a0821d03fe19040918b3b164a087c11f8f0a843f40d4757909283ff1a243458e7904ca087c4d9412382462e7c5888b0b03fe170a10ec6ad000a0234044972f04d2433a046c6ad0d1a1a24354868b0be237c45778259218a1ab42f886a90d121a2c346868f1be22bbc12c90850be21a2c35486890d5a0a04b9085ad0bba37c43468aef04b202340b6803b0b0654b40b5887f1ee60a140ea88f70bda179411f821d0f9a426c4fe85b104220b4415b82d721ce437c1359070843b087490d408d8d1e023499142858d1a1a3c345817912820236016808c85031ab42f886a90d121a2c346868f1be22bbc4b4825984b202cc51d425984b2208451d4265816a1af407480ed01be1a342479405000a02bc0598299043a09640798215043e083417380df1be21b0c1a18aef1282159c4bf421d81da43ba0e6d16124ca090c8ec4149815e4bec10e892281a74d9c5c440ab81560194a0c80d3259e0732069c5bb0b424e549c5851902922a442ae80d281570994002938b029202ac6768ebe84cb4e542dd801b0bd20a1c967854f029219f4323829b2441097e86690f9049a428a087c0e92dd224ea009c195021e004c42141118cfe044212bc7eb0fba35cc3f487dd1bce1f745fb8d3919ea1f0427d8dde84a714440ae41f1814605720dfcdef17ed06f62bb858302da08d20cbc1a509161d341fc8196811700c404f808a8377145cac7414380020014235814283731a3c35c419d996e3dca0c6c9bb06e227ba0c2c1811ee649e4205927c830306047e5840d24f506062048766828b06940a2414d842e3bf208bd075049a41a202cc7ef0895013602c804c818708fc7d240718ef6016478987bf12ed0136212804d24490166212824d047e478a026c247234500060178059009a394c72a8001014601ae0bd815c80b30004017806b00e201641dd407180e2000405183b5047217b406187eb2e2e0d5cb268500818701ac00080a304721774b89802f009a0ed484980711bfa427c7298e5501860814834971715ca0d5c1c5849f0ac1030e00080a3005e01341da909300e237f484f90351ca63954757941915ca2e12038c02f000201347298e55014616b40ae406b805e07cc000404d809a0004051802f00d601c449d811719da01641dd82390bba17b4b8980c301de4d0c1ab838b2c9a50bc16888e71d1e1402061c0012e2e00bc000804d00d601c408b893b00b2030c67680e10076028c1dd82390bba1a542f6833f288a0d5cb26942f09920b4428087eb0f122e7c082824d28b101661da80590bba08dca2282b928a9030e143827d1276028c11c85dd0d2a5c4c16f842d040e030c87b90e31eee516483a96cd0056099208bc00100d616ac07ed4452e2d030e12686dd219501c60028471288a4d5a035c17b0002028c435805118de0572028ce6d049a3972026c001005e07cc000802f009a0ed402c82b9058a17745328236809b37f4b7480a3073e0eec11c85dd0d2a5c4c16f820500d6093487890f720ea) (ReplayFast.packedGroup 6 0x1af20b8c14902e2368456f86d7016a0dcc351818882e305c46888adf273a2f740a489e7035a367a0b8c1711b420a0456f8149050a36541bd81711b4216b450489e71b3e07645bd8903111a1d62142c1711b4205241428adf050f279c9b98d9e850b05c46d0828194122f7442b8ade82e31eac0a4836f191e0de40b88d7f04eb02d456f426b8d42432203cc0790631099e95e89f910ae2be212ac6a306e603dc8644047808e367a128c46b0cc908ee000839484630c5c409414980023512065d62b0cd5011e0658d9509f6011c1c88da11b222f742c9853106e60a946474047819636540238a0902922b7a023c231199a2f7427d834906fe16bc5bd8a07141636846c8853d113e020418483a3025e110446a81632616011c5b7423182222b7a065c0190b5a303c6cf40198eea0062012c2cb1275006656f80011b3e006401280cb097e207c29480b30e82269c2c2830e8033367c118817f0032282442b8da084630004012c02517b9041e29f8a8d0226041a105c0010539076608488b680332f740e28d951b0e071400c81d92e6a36420ecca0916f656cc666830315bd006608a89b903b230546ca8d910e6a006468841d99b2a04546668d910ec60c2c39a960d101a03ec24c963109dd07160e281d917ba0c5c55d80fb041658346c8420b9b222aec07d891b199a22fc9ce892b0f8a34420ecc001007e2dea0e2d73517b906f61b98664835b00043d8816d02fe242c4cd80b110d639fa0cdc001004904be097853d06123b3a0c4c6bd2191056685189532069050e3828707017904ce8fa8fab081247ca07cc2d30f1a0b3207bc70b04a9007e2fb9681081a007c65140e382da3dea067d18d0816462205ed25b1f92102493240b7863203e204dc5ad05c9012e00085a11465011600288c2805f02bcac385a702b9004e0008d728013151c00940058bc602f2001c393000300240018045051e000405a80051a56155a004c045016a001400083c301360ba419988bc80070114025802f00060ecc00080b5000a05b405795e50572155a001c0e3008a012c01780b5000a000405b80031712066cad5835d06ae25041664003808a012c01780b707160a3c05a80050bfa002471a88bd0005012e025804481572f3404d4045800201142ab80451bfa165a04dc09b015635648a640ab81ee17ea04dd1ff01ee489a04ac0cf0136162a022c0452e261774add8001012a143400080452e425c54b89861f012a0cd405b8d2b015502560a180452e26187cb8a80011a565c840c480b7012a02ae017838b0012000e00080030ffa318a04ac0010286062405b804501c600b4b89861f2e2a00ec6959721262624140d080ab18ca02540ac883b02f603941378a5b041604cc7b08db9071a2d6c6ed82f108fa36720c4c0452e26187cb8a803b1a565c8448281a107660b1415c8363005e02ac0ac8095a59e006c04a813282871ffc022c0011ebe01140c48143005a16d42d0823b00023afa0c4c02f000206249f4802d008a06b40bd81bd01c608ea0dec1ad02f60a44000802f02da00b473a8ebf0c36317a0d6c001005e05b401d817d0b56001450d8ebe831305b401d82c1059605f42d58a1b026d011619980b6805f06240d6861b037a00bc059828f036100be0228b07035a06240de8d3b283229d401790cf008a071401680e30c360dc4b8980050b560a4462f815f02ce29e41c38440838b2af41b88afc808b06f40178189008a00120dec1bd066607120dec1892e4206b6b8b81ad0002290a0d6c18926ae00bc2cb4003800607620c4c1892e2e00bc75f4189831207120d4d1ab048247a2061c1a901863eca0d4c247049a3e620c4c00105d20ccc000971d0aad05062be81bc81ef09343b240458b522c5c02240a7a7d205b4687404584b2241410a8201051e084c148802f04ee06b402281d5034206a422680b706ea029c1ce84810b8a0b2c05887d31156231c34e846b08de02ec21980f704a22184431827523be3ea48e982ad23b103de3688231080a462c13392a2814f06b40d085a910ce03dc0588ecb02fa050435a82c115e61cbc05383010c6a062207bc867035e068416582bf01ae03dc3e84141834202c476585090582050429388fc84b30964000859684cb49748ea824322b9096605a825884c72aec235846502450966115829d167508ae35988c2844f089c8e8824322b5089e1278247223108762dc8e90813715f43c9809a840b069c16941ff86ea0d8c1a841cd8c2e0b4a0dbd21b047e476202cc86b179a07343849167081a101c7ec40578dae006c0db80592716015c0728827178a3accac38ae715b62be44bc8800836f00fc0db803f14ea04ac2d0801b0b76509c5678adf15d62a240ff885115ea2ab41c084c683ff07fc567420388b21fd20dbc7e9036d07fe582889d1511071e00087f2838b00041e141c3a6ce2c9a01ac035045608142ed81b082d70ba452186891b85026643a801b2b81023630c846702361aec35f932f0e16169202fce0d047a25ea00bc0170f9a017a00bc017059637f435e95131c1a08f4232868b1281005e00b805f85962f3200bc2cb0c2e1f346fe8e0d047a023435f80170bd602643c1878b00be035a04cc7cd059637f4706823d011a005c2f3861729ed017e2f585e7052a071c02f408d8d161a344a0401785961f346fe823d1c1a1c1430b86bf08ca)) (q (ReplayFast.packedGroup 6 0x2eaa062c091038a2c9c25d84b50032080c38981b28123168404881a1018a032401d856d06325afa062c091003607aa048c057019603140e284bb02ee1c6c048803b03424d9c07789e100ea19ac2e68515091a16140ec40cb818a071425d81770e3602442da805713c200ec9b3830d0196161451f848c8003000442241ff800207fa134c00104d1064e0008192807f000401f41e58002079219fc001159d072600081c88277000409d433d80021daa19cc00109610cde0008478866b00044a8433380025b2212dc00104b50cae000844e865300046844325800239a214cc00105310c860008d02863b00044ef414b8002052a18dc0011a2d0c460008a32861f00041a8430b800224ca183c00111050c1600088f0857b000415e4303800230e214bc001052d0c060008d5285ff00046a742f9800232e217bc0011a990bd60008d4a85e700046ab42f18002356a172c00116bd0b8e0008d6285c3000467e42df80022d8216ec0011abd0b6e00087fa85b300046b342bb800235ba15bc0011aa10abe0008c2e855b000461842a980022d72150c00116d10a7e0008b62853b0004655429b800233e214ac00116950a4600087f4851f00043fb428b80021fe2143c00107310a160008c8685030004640427580022f3a136c0011781099e0008bd684c700041a3423180020e6a115c0011ae1088e0008d6484430004644421d800235b210dc0011ad106260008d0482ef000425d8091031200b42da8e4102da4c12065c001034206c42ee81771cfe161c06541898b0a1ed4246826d2ba1024604884bb03121c042e8418989761242048c1c50976543400d9717000216ec720809107321b9a062c057018a570c30a84bb2a1a0ffc33d8293043603ba062c4bb018a1bec2e840c580ae12ec06480c50b9a1454245858703420622102c21b04460b54337822304363e9c16641c5838a1c14101d41500ad07660008e7e838b12ec45087e30dea1c340e293910976006c47b8dfd003e370c3468a4c838b076437a84bb040600c400d81c52a8e5182101c0dd0921076625d805701ba174c1ef85d0838b006c615951e814311bc05b8191014215f42c1857702ba18ca0c8c001032202dc2c485870afa160c2bb846f038a1884989821110b608740f8816d02f201e41cc81b51a3a3b045b583a11589071605b846f0afa160c2bb81c4832311bc00081a1034a08ac0d380b70b12161c2be858300362e243fa894101f106360008191031906ee3828bcc83670744464840d059102de05a80b6830f000414981570af6160401e818703661c8438d82030d2218dc31a8b090d6a1fd411c87b1025506ce0ab865d121a08c20c3c29302ae19bc19d871b0d221ecc3a984112b0618dc2df40b7830e11bc234803d08da006c0ec81a10c424c4c1028221036611641888263042239e442d826703760b2c16087532b062efc21b8529016202da0ddc79f03760f9a133c0010fea3afa131c0010af616044f1869114fe098c3fa82e884c719bc19d87b28367006c236846908de061c0ec8621262608841028463007a098c31b863504ce1d140008b09034215ec2c080b111e61ad4095839b1c5a11fc3fa82b9058206ca133c0010c6a18dc58484690c4206842c0803d10b61c0450e882b09fa02c432988f30d6a3a641cd847e84c70764989865d003611a423781870c4208140d0871b0e320844100885b269220ac6698757000211b474c87f5088a13ec0d9863f07e6560a110c57b0b0207c2102c1870af6160423681f10002076471093130c4206840c3846f08d2006c10282310e421c6c1108639040508c6000865d04060ba2110c001040a07647109313030e11bc234801b0e421fd43d8822106460e543739519159d0886989822d084e28ac415420583b2388498986210342061c2378469003639e410082050e023afa102c001171e080c38c41d988de11b40c385810af607160f888c2831304740be4187830e06240d6c4e3004e20aa0c4c46f0441061e231846d02e337c42c5414fa6a20062043c087003105262ec8cdb0db2237200fc01f027310cc00c4011ae3a5c840088632825700041a883970dcd004600081132e2a4c4c0d08297108a03b406f8011030604e400c835107260612084c5e3034217d43ad820481cf0e0405f84a10d8e105c0c380e708b6142c2b4891881072d0c3858ca2808f0df49e44019800204246cd80191b2a00fc00d8b7b1afe011c04182bd1b3d020e0848d9b003231e46ca4047803236540848d9b17ba053c09589cd1b3d00666478047029200642af8d10808f052400c8d1114122f7456f891d1b224af4470888f0c4a323a00cc083029205c400c804682e3020c63c8001003635fc01f8b7b1b3e0af40a7c14917ba04aca4581c51b41020e0848d9a80f34e84648808300f104260b88ccd1412052414481891b4216b40d68bdd06fe07646ca812f16f62b7c0b0801d149602cc0848d9f1b221d0c1a2814f187d076656f81ad17ba06246d08287029106b600081891b4205241448171199a06b46ca803f15764dcc5bd80fb1b3e0c2409487630a8651a4000803f16f64dcc6cf85431412103c1ba8abb007216e42d6814906da344442b87b1197e08c4131872d137906b600081891b4205c466686d7029250843b58b7b04ce238444788e3191d062636b81490f720dcc35190c904ea) (q (ReplayFast.packedGroup 6 0x2b606383e105a22c94060406f9eee0f84871802b2192031c16382c102a602c485d90ad02020e9c0fb882905be0aa440d83d100dd01ee05d80c707c209348618f6d005601ec16382c10c3e054c05890b1214e5c4c5c2810101e2582441280190206102c8368207218d01ee12680c707c2097c03d82b902a602b2063d03d049a40da060c07b21c63ddc87890ad135e0494497407b849a430c8538c1f00f6140a05dc3e12132425481a909f01760ae416390911322097a05dd09f1ed240d484a83e102a6087c8498b8504e60564160861f21225c4c4e080f12c12209400c81031d06081c08b40b7849a202a058d459049a23ea056d0b1206e3db460f814704e502968f985f32421011e06e8045015e02d406d805b008e02940bc80b11c265c5c05640b1a5de02b637382bf058a0bec0ff40a59d6e029498d942f14a657bc6a082b9261e22f40a985bd03aa02b4a2c821f0636093436b90cb20da0a347b640ad85420b9415482df053e1a9c32140a5ae2e18ca04bc43319460062023c0af008a036c02d80b3008e0a1c0b6809702fa15d42d38231050e068415581d9047222f42f6832311fa0c1c2804097808a0a1c0b68231015e036c05a817b012e0294143835d0c6502960b880ad03b1025e28e830d117a0d5c1918cbc80f71a9c6d5405180a2394a023c287145e0b2ca174045815e02cc97d80450b96011c4914045816a06840d2804502ce06940d081a716fe01ec59d409589a2006203dc0df065101b615083710529017e05a97211b2636b4382864c808f059c08e813a80430a5c98980ed01d210cc00c8021008e10248704047852e03b48734021852e03a47ba401780da082c010816d008e017c2d6817d002e0092036c02102da011c2d6805f00da1f3403d883f01420254ad58472812b011c02f806d0f9a00840b685ad02fa0b2c01c87b10e2e37e452f846080f7011c02f802102da16b40be82c316fd01b6010816d008e16b40be805f059600e43d889e92bf237f4052809480bf00840b680470b5a05f401c87b127d228bc03686b30e1a286c02f82bf16fd01b603d8047004228bc9f485ad02da05f43d8830512f6138c57c8097016221ac105806c812f011c01085ad00c605b40be80390f621aec50d861b0416017a036c06d16fd01ee023802127d21f742d68a2f00c605b40be87b1079237c44bd85110a3a245c19b82971ca501b611e806d057e066203cc40b00310176613810b026a008a02bc28721b90086010833f00ae2b0c57f84fb00f62be2010c07914ea011c58280bb15f2008454e951b0032222c44480968043008405d8af900ba2a240b38047067a04843ab832309fe02dc402402181762be403c8a75067e2c1418b805715fe14f402e8a8902ce011c2d69519156e57dc0108277067a04843ab84ff15aa272405b87a681770cfc02b8ac300f62bfa04bc33f155a025c3ed407ba57a23844478cf680f301745449421008d017602b8ac312920cfc02385ad02fe01ec53a805d160a4f3c03c8af906da071202ec057158601ec53a805d156e059419f96f315fe25240238989065a2be4581858f12221d6203dcaff067e4f2c98588d5008e4af403d8af880bb0cfc57f8949008e4f640b0930b160a235495e8af90bae0cf202bc33f0b76015c01f84ad14ea0174b798ac327964c2c442875880bb25245448ac3081e08ec01f8a75067e011c9b98b05062e2aec07d85bb00ae12b44a4840f06ea01741418a05075e006444486452bcd0176556803f14ea0cfc0239373160a0c5c2dd8057095a2bd402e94ad00320db41d4405d90ca011c04f80d500ba16ec02b84ad155a2bd43638b4f067e0a0c05d8abb26e62c14185849b1046190400c854d086a203c60585b50b5a01eca8480c70b020bbc91782ce80fb01f400c404b86120dfc29b85b3275a4af40978903074602040b188d510ee4c2c06081aa808f011c57f833f0096015c483939329d209545834047808e2a245838593009613ec57c8531067e0dcc1528aac80972c1419f8b07001a2a24023c33f00962c1c0238a75007e045457c80ff18522c1207fc73501fe2bfa023cb0706e6011c025894915fe103c55d810706ea03ec3e18af8808f012c583889f11c2223c0238aac820f169c0b385b9160e015c1888545160609440d9404b80962ada04ec28f219d025e63a8ac2809704fc583939d25e20cfc04e8b050672041c561836f1cba433c025805715fd012e09f85b9160e0a3c02584ad0a9e094404b827909ad041e9ce8ac3067e2c1c09f92f1013a2c149ce8339020e042457c853118160dd408f83ac838f1024862411f98ba0cfa084c1670b4e15240be809f023d027619f8167009e0272083c3272ce903961f88018813b2be404e8735160d027657c809d257a238444787750b760a4429f8c0b06ea04fc97888f901f6042404581071efa29d40a3832b075e2ab4191827f1539027604e803f14ea0c5c2d080570eea071c18884ad01ca173c85f80190646191421590f4813b1dd457e800d15024e7455e8291013901ee3ab8a2b12c211bc03d41c5867e079454e831527622bfa0d9c7b909c209ac57540918a9a006200dc4bb038a024400d8057019605dea7393670a2a56ac24540cb81d22c9a062c2b105a5006e00d9367003612ec2da85a129ce29244fb8fce803712ec36084bb00360314ac3803d07e2) (ReplayFast.packedGroup 6 0x37c40ec85750b0202bc05a8001000a14ac0798059003100e602280390f6205b40ec8039019a27a201cc5ad008a0a4c1438b1700f600e40fa81ca8073011403d828705261c24387800107825cbc1f48038813b061409c407b80f60ccc12d40979b5a001435f868f05f901ee0f0825a8083033c7cb4039830a0062014d20d08164852013c029004e00e473c809701da082c0138039005239e404b80ed00f60a5a01cc02700724d9c02086fd1a3a183c0584041804e00e4014809701da1c0c10540398082009c01480bd012e03b414b80bb0412082cadd971702b617940928a1b1bfe00e40e982ab059901060138029017a025c07680d5041600a404e8107008102f601380bd0202082a05ec02701be03b405d80c703aa08346fe90c9017a040c7e386db1f8102f605d802701da031cadd86811bfa432410681d501be00a486580bd24aa40948c186db08ed031e04690ce817b432406f80ed218a181c7fa40bb8176027401380bd041600a404b860f013a012205ec0bb013a0cd401340bba0aa009c864818f048a470c05d80ed02b502ee8648245004e00a40e891c3012e46e438980ff01be082a058d55b04b24cf204ec029004e1c3c384809680f70804084402f8322082a014c0170052009c0178293262600f4076808d1e423c8c0698b890e32028c30984c902b900be01e8029004e00bc03d809d016a0f84997861d008a064ca8790cf05164d4406d407b805e01ec04ec0b507c501eea87809c805f009c07686c10286433a015c30f218100a630c802708de00a4015870f0e12115a014c8f708de186401383f507e6106c20c802b0e1a00a40e78293002d009e013802f07d2138c30c88f708de00f4015807b028a02c405d84570e0a19c4b8a80aa8177009c01780f711ed02c630c84c90a420fd418c852a80f7009c01788f72a360fa2035c435003100be0138017005e012430d8dfd1675012605a80ad1b2500be00b802700f60064268836711a602ecb0480972dee02aa015c6bb00c61af2013c017004e00bc05a804910d2025c01590ce804f009c867808d2a1e01aca82828a80d700bc0a9893a804f00bc01380a100d602f405580bb003101ae01780270142025c04696090161009e017806b004e1c7438d86710119009e0e1806b005e055c01d802701760f8498986211666151c3388df10e362efca8780af0992247418c8693030e162a05dc0972c125c52035c02f0032012443481050179012600c8a21044a012420682330c1900be03584d1099602ec52f8df9164e02ac0178104817701ac26584d110d20414867406b80d6433c72e8e5f0c660a2c14785ad133608d2035c06b099e006405a811f127501ae86782a7011a01ac015893a80d7133c1344069959608e2024ca21219202ec099402b811a04140588f6d01c2055c592803b040e00ac057869f05ce2e7c85890c9212a09046f88147018e01ac83f402ba12a1854592810521921b7401581a92476028c06c819f0de21e243c282b28057432436e82410c2a04147b6802b028e432c063907f01b2067c34a82cb0f0a0acc11b402ba1921b741448241011a081c0828f6d03aa03c48db91bf22e200ac06c804900d21dd418f40f184fa432414486a50d4604140518239050a0a045658789027502c60828019219204cc0588fbf1f82114c37480b5192a0bda058d0c9003204cc12580f101620892078c019219204cc120815902324d9c078411980324324099824102b24d9c0468105040e006486481330482075408c8de3038e495492c8929230505668db840923710466077804702ee41fa082c019011a432436b810509a6006c04b81330df6092c08c81c72282054e02380ee823307548648f85040e011c0814105816a1b5c00c808d03aa432408287110df604cc1258f6d038e495492c91410d06081c8c1825d0232125c24e8c92820b025c07086ff0209050e27d828a827f546c1f0413b8b52076c3ec41359be238b206ac15b066a04946ff870f0e062d0c8c292751712006413880a3096e0354817412589862d0c00c4107820e005c38b84d10996023411488690249047e434811e824b006408fcf6d218e102c8614107820e005c04b80a1011a08b411484cd012d0456163862a820f041c00b4029805200649358fc9081a4992014c3fd012e1b5c00b8293262649ac8a68fc900524612084c01701da0a4c08086d7012e4c4c083926b1f924614932914d081a00a6301802903d1041e149808c82073e447e38fc10f323d72080c713219d03de2688016811b036c046808f020206940f980eb218a02bc05980b52e4206c498990c90c3e430c041896108a600646d58077023a307a047c7ff1675023606d808d16765c8468e408d81b6040404688bd127502360d280af016602d434793571cba397c081870b01c203dc9638e2d011a023c0824103812e03cc47b4101816a5c5459d893b0e0a2f6a078c0f10dd21b6c8fd40f181e247d207fd1b70c0e4032078c6dd24c1036e07680e9016602bc14c8e5f1cba1c343898d1d02ba025c6df95ba8183044c0a98011117a0ae409b94228177089412580b188124502056c0610d75002e30c846f1b26002c35d4083a18a430c20390c680f7050c041406f8076028c0a0817d0b5602e42d383e10b5a5c5c1a480bb018e01ec871806f04be13b40568357057216f40a980b105bd)))) (q (q (ReplayFast.packedGroup 6 0x5a076c0ed002d03fe269801681d303a400b40eb81d6005a03ac075002d037606e80168193032400b40b38166005a057c0af002d01ce039801680ff01fc00b4045808a005a000c001002d00b601690c6802b00548624097800a025a07ec37f025d03de0bd812280db001403640f3800a0cc2078c0050371038600286e481bf00149eb40db800a1afa06cc00503190356002814481a7001435e40d1800a0a8a067c0051b5903361fe83e2803310dc00c40cb885e0062063c4b70031030e25c8018817b107400c40bb8ce2006205cc66d00310226044801880ef01dc00c40b187ea0062056c553003101a644f853d02520c2441b406386e6009a025c9070095016652580168097087402c804b17ea00346f54059809600146f4806917e5012e5fa821d09f6378c0028063173e02b4677830914ae37b46ec8059009502b60318b9f09f6378c00280ad063a02c46eb8cc51a4902c66f18063173e02b410e92bd11aa4c2c9e58d32815b14fc193876d1bc6018c5cf853d002e13ec002828f016a0aac2c8856311ae195c0568c3b1c4a02c416887510166213465e81b081630b2c47440ad89f63762053c6730031029600c84cf002d02160428016813b130400c40698336005a031c111002d01661d587c1130d015e03d82870dcd01262da815c808337c411a401f9bfa007a002c005002d00a665d8407081a3e7a012d1d5239e10247d1400b88660064005802500523eba012c407081a3eb2005c433003248547d88409241d001600580050c6616b407e85ad000a028c0ed87d90016009201cc24920b100b682e8249213900762039098802b416c124909a800b001400580cd1675001600e886b03421b0c05a80632d1600540228005014e015a005c00b014600e405a802d08d6012201cc04101da00b62d6800b014600e404e802d11c9010600580a3007205bc0208027005a02e4676803d00b202f4389820a80b3002c05180390093056c0b7404181d2506a01ccdfd001700b40208017000203a405a803900c62174056800b0c3601a201cc017016a03a4020802d119200e402c804880d3009c1328433003232ec121819c80b3030c00c88690176009a020c0410e1e0cd2020c33501da1c5c38187150b5a1f5c3d787d3052e2e240d082130402084401d82c10596187c3d184550efa2e3c02080a1265d01060138b4100320104034824700b24aaa034d0411f5204c48d440599fca102c94a4049a3aa4a64123925c807339e4464402f8d1a123a016c017007203340168039005e0064024860f0c3203a4013805900d210248ac8243239d01a6068802680b32ae401340498002012401c402d807202d4000861b0d761a34509802f13fa34ec01688690032011409a807b050e060201cc0b5005e006403480a510d20164b8a80e90071029600c80cb004e0744204840d059208cc1134059842a084c01cc027007209bc02c8409048e473a034c5ad00d2007404ec02d1be20572034c0b5005e00642d680e901be028c9b3802703b61f6450a80b1000216b40ed87d70f1201a2030c36d004d00be03084950b5a029414b809d04b200bc06380cf01a610bc28981f081a7018424a80a5013a096414b802f018e16b429081f0819f0a5c338820a818f144428d81c0805f0184052802e813b00bc04e40a5816a018624a8017000203a406380610149031e00b950f092a03a406180b3008a0004a8d80c72c02230c0748df1015e16b40d286c307ea094c21840c7aa3610cc9e98449051604b40c940c39cf204fc21940a58d762174616409d852e084c10a8432813706dc9324079886601e2046c5bb11bd00160578045000a009c43f808c80af01ec02b400f8e9e1f743e986af0d660294007809d01362f3432c829703161e6c1048260814b1f743e980010156027664d972080bf37f4047405b8aaa0062023c21704c500861078974801343a487586dd213500160008009004237f402388bd26ce1c6c002810f00dd011e000893a80430004385893b0e221c2c26884cb000221a400c80eb1d0621a405b80188013000400484cb09a21c2c3888019164e255407588690186102c052823f049a4742004c0011676000404781a1016602d40578001035e0014004814d00ea20e443f81950d8605f429f8575008e0ac400185bd0042004a023c2d10a7604ac14383310b7a095c010c3710311002600280b5000203bc004821906460ae426681ff04620272004c1a101660004004884d06321b0c29f817d00be15d4aaa812a8013000402d80c9045a1c140234005834202bc00082c5021a047443f8bb900b60324116870502a5000600287170e261c04386829301be02340008021034a5c5cadd85dd00110086002870d05261c04389871701be023400093131185000600084330032031c05888bd00720082063c0010866006405e88bd004202ee65d8247017502f6219801911d602ec127819c8177211c94440b1816210342038f89049e3f5a058c059049e45648b28f8b0c0e401202ccfdd08124a3201cc40d080e3f5c1238f9e801302d4059816d2a9e4cbc264800902f900160228293000a0a1c03d9253000203b4b8b80390e724c4cb8a809c80730a4c0028045050e01ec07680010072494c0c6870901e6006447b8184800b001475f8005052622f42ab40059bfa0a4cb9080450e1e1c240b680390526) (q (ReplayFast.packedGroup 6 0x4d5a04fc36100050276388804a81231c2c02540838dea012a03fc66f009501f6382804a80f705b40014079856a000a037c6d7051d01a6158800280cb37f49878066804b009c005823f0049007600e909c80bf01d408e405b87f2032424640558e3e012a029c3e9164d010e3b68290805304dc0014021808606b429680210179009609c80290049014605c80c7003100ee3ef80028037006c02540398fc603fc07a403580124252000c0350072000405a80d280730004025817326ce3afa01ac009214900ae01a802b12d100d60158035000a25bc69d8e79007211bc26d86bc8073439c7b9807921bd00ae01580358012426a015d36721d637f487488e51cf2439c36c80158002012a004c00903e62cea004c015005600d40d080091bfa00ec238846f013a00e40028027027208fc05380bb05b6423a01cc07d01ad002601580350c66028c987800900ce00b605d804a802b00ac01a802d002a18cc0288df10112005c0a0806f02f602a200ac035005600b400a80530176022400b8081013e1b2a016cb3b12761a3c06980db01761864044801e805700d40158015005a2cec49d868f01a6036c3338038805b00ac00a8035005a015401d81af07c900b60158015000a21d430d803b07ca00b411f805a805b420c2038409210e5ba47b34015800a431400a824d047e43a443a9084805700ac862824d047e43a46fe9084805700ac016863301460154050804b261e002202ac055049a016e04196e9004d015653690e32dd210247bb402d805600b4029c61b009603c407086e3219608fc845402d805611bc0168083047e014c6fe908280a7101c6fe9086805b5ba43828f7d08124392015cb3b12761a3c237802b005900d603f8b3b12761a3c01a80b501b500d603f8015127600d430780398c3200b60168083080e00e201ac07f015e02d405980d5167624ec06993570d1e06ec06d86170c3204e403b8023023a0312018c5a101221732004c009107a428437490f68043014c049400d801a00840ea9714805706ec06f402183aa017c49d400d83aa01a401a80a503da02c43028065004200ac02d803100aa068c59380a3004613a400696c700f501966fe80a503da00d4058860500d2008405280350162181402d80648163078c0eb905c814b0754b9080a500d20754162808f14fa019c075806e814b00d405280b1049a045c0f190f081630754b9040a5a0da078c8634035a13a00d483481d503ba414403fc8bd011d00d67298e5500d2075402d803505da019445e81ed00aa5b1c6fe807b82a2019a035c103009500d603481d52dca00d40f6405b80d2075417582b92dca07b201ac90f006a4c4c741806b015a016c131406983aa285cb90807b213a424c0fe8f6903aa079c034906880f7075403d81f903c607ec034906a80f742e40fb81df1eea41cc034c055039e18e407580678dc21c6c025406593960d8c001402ba1aa415c0f79096801b0c0c72f8e570696000e032800d0056000c056806700fe06247be83130f2a3daa001c005016602bc0528065008a000c006802b00fe06240318df100f60c4c65989d1178e349c698876d0a7e1ad41938127004639644e1806880ff01940ea80e9011e4d5cb8e893a80cb001461180b5008a000c05780b300ca09b44b68bb701de14fc084806280cb02cc05780b11a6200ac03f8541001a13ec2c885c111ae4e3c19d8003018603ec201806519ba039c03a80e9004614fc14e8cb3195a0e9470f88ae81cf003427d807f016603340c48063129e3dc2032c00d09f601fc05980cd067600ac03281470312018c4a790b4818702c4698802b00fe150400684fb0b22170446b865712ae01940c480631a4e04f468c407f80fe0254698407f8b7600340538089008a13ec0c4800500fe018c0a78bc71a4e1cb442483cf02720204061804b1a42039c63d40d98172012a058c07b0019029627d800c80070624052800d18f2000a052c02b020e0622006c00d000a34e2006c1891a6e01140068bc8812b168404a409d812202742e64037806e033204ac091014900ae0158b5880f7011463c808700f60a1c3688c7121b1021e2d0854f02021732040c0950271017604a804a807f31e4025402b807e34c405780b3016a0014015805d00e6021c07480d500b2008c29f8081000632c46568cb329c232ba015c005016a02cc0578113007e34c40c19559004e036402c8743005601fc040c2e105360c843de407f800a000c0318cb280d302c4296405d8cfe01fc039810b015e008a001cd310006043403480af0166001406c80ef02c2017469a4069821a34c42d7810506fe043c27d806916ae274c4e78d27061214f404080fd082609ec95e4069820a043c698800f00d22d62087cd3102c234da086c373000500ae02d808702a9000e02282d7000600aa065c0c701ca032a084c0750045041e184804b020a0dfc08385a1021203ec0be815f051224c2084c5a1021251cc9f988892da504262978541014b02942e64107809601a4082800506fe04a43428d2e820b01145e44069809614f41848129000a0a2407e806901de0ddc1b688b500ca009a077c045178d006605680e5003101a6031806500d1012e022804a81af035c284401781de005a061c0c3002d025604a80168113022400b407780ee005a043c087002d040e25f8016820312f400b40b5816a) (ReplayFast.packedGroup 5 0x3ec0a5802105fd008e2d08048803302d404b85a10b9a144400a80b3015e2284360801b007e16d40028033019e034403e80f32c7e006401b811b005e05f42c580a9009634b41678023013e01d40e48b128097017c131402f82f200ba01bc5a10b6a1a2c99180f7005f038c1694019816a16842e68511016616d400280992e42370c00c8169264500a60758005002a00a40178043011100a60258005002a0dc4052800d0056002405782ad003b02d400a80330112032401b801c800702d403d800500460474034817d0052000c43a81cc8097005401a4043816a0b6407782b68023005401980af01660044021808500e6008c02580a680870054019805907d2010c05580d30122007a021cc912e41004605980af002a00cc021808500e6008c49d8011014d010e00a8c91018224ea017c00d055d009605a8005219e429411f824d211e21d487d4021857a0aec17982dd0d4e176200bc221016a005c1804019806602bc365802300ea009200bc045002a038400c80af000a005c00382911776128c46a88b1004201ac05f40218146026a00bc0b50032005c00280af002a039c074802100fe0194028802f02d60152017c0c5065e01fc05980af002a00cc021802e80a30054319404381061b2c29f802501161d32017c07f002a03e416a822f164e18bc30b86d301ba00ba010ceb7008a005402180210155010eb9088bd00ae01ec0584021816603e401080c32b564d9c03c819680430054047401981c20054019805d015e02cc00286b500b60a440218f3701b202b4074801900ca032c2db805101ca0084500805280b702d400a805d000a02bc05580a305d205acb90802d00a9005e07080150066016c00b4007800e09d202dc775002a02bc0bd8005052242948678e731cea08fc0ae908e806702d406a4017802a03a40738033002e02bc0634033802a08ac79b80e901ce00cc03a80af023900ce019809300b656ac04740e981d20bc2077c4a3005503a607380e10436126401540e781c2086c02e806b008a2eec46a88b1017f0bc465280bf04cd038605a80450b7600fc19240df812201f401240db80ca0092064c05f01b5031e064811c80a3022402840a181a624ea003c0b505ea001c111404b811e0284063893a807300e4025405180a2012a02bc34900ad01061a480408197032c02540818102012a04bc0ff009501b61a4806c8007025c00140118692004206dc2050095035e1a4812a81a706ec02540c786925c72062c4b30095030e1a49716817b266c00140bb8dae034a007c00f009502e66a080028163076400140a98692514a053c17500050296af78002814758ec02540a18692))) (q (ReplayFast.packedGroup 4 0xe05a8001017606f2000c0b5008a001c00a80010b76025c01f8039002206fa000c015000e000401080628003007c00d800f016602bc00a8033000e00040158009006a0db403d804f001a0fa403e800321324274005840700ed003605a8007002a00d41b6807b009e0024015800d12760f84516801900fe007400b8080803702d4003801500ba02cc075806100f6013c066801b013a024400b402181d6004200fc0050522006e00a80230155006605a8005188d00461b98034800f02d400a80050032006c0038875015e1b2c00f4007816a001c2d384e3003600640138011014a0454090806d008206d2003c0b50036006400a83e10042008c003805d013a005e01380b71d05001e05a80110032038400d83e1008a005c00a80af01b602d400286412e2a01fc0168007008616bc07782f9055236ac20082fe804700540124021816a0f84002801510ea007e06f8024803702d400c8027000a0054055801306e2029449d80a10122007c01e843a8033004400a8045002e00a404b803f0b4217340578511003224ec023801b00420afc05c802301ad006e00a8017002200a400c8097007e006c360893b2dd2019c00286d4804302d400a8017002200a400c8097008a00fc00d85a10d8202bc2e6851112765ba40468031000a008c168804d00e2) (q (ReplayFast.packedGroup 3 0x6487480ed213d001e04a80190006001c87d400180220002001c00f00050026004800280030014001800d0016004c000821b09f60b8c298837100290036006821b002e0006009800b09f60b8c005808700020bc200bc00d001600ec10d400d8032003400185bb000e5264009400d817a002a000c0030002025407d801a8017002c2dd8045002d002e001800d000a004a001c005124a000c00540018b4205f400c800100f500363dc8291001a006487d40018d8a000200dc1490001006605a80bb0001005e05a8324802b271c000401185120002007c6a5000100363508000801702d41804009894a0002003c06f0001) (ReplayFast.packedGroup 0 0xa001c00480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34954 : (runProg 6 (evenMask 217) (s34954,get4 s34954 0) p34954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,Z7074,(R u1 Z3 1)⟩,⟨Z1016,Z4608,Z7660,Z1016⟩,⟨Z1841,(R Z5336 u87 87),Z1841,Z1841⟩,⟨(R u49 Z2525 49),Z5982,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z3596,(R (R Z7324 u16 16) u80 80),Z179⟩,⟨Z1208,(R Z4779 u8 8),(R Z7811 u64 64),Z1208⟩,⟨Z2021,(R Z5543 u87 87),Z2021,Z2021⟩,⟨Z2681,(R Z6314 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3829,(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R Z480 u14 14) u26 26)⟩,⟨Z1410,(R Z4899 u8 8),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z5714,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2875,Z6558,Z2875,Z2875⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4250 u63 63) u127 127),(R Z7531 u94 94),(R Z746 u16 16)⟩,⟨Z1580,Z5031,Z1580,Z1580⟩,⟨(R u109 Z2323 109),Z5797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3078 u64 64),Z6780,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7128 u94 94),(R u65 Z32 65)⟩,⟨Z1034,(R (R Z4646 u63 63) u127 127),(R Z7681 u64 64),Z1034⟩,⟨Z1870,Z5370,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3652,(R (R Z7340 u16 16) u80 80),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1253 u86 86),(R (R Z4817 u8 8) u87 87),(R Z7839 u64 64),(R Z1253 u86 86)⟩,⟨Z2057,(R Z5579 u87 87),Z2057,Z2057⟩,⟨Z2748,Z6382,Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3866,Z7420,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1440 90),Z4946,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2235 107),Z5736,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2892,(R (R Z6598 u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4416 u87 87),Z7575,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,Z5054,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5816 u63 63) u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3103,Z6812,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7226 u64 64),(R u65 Z70 65)⟩,⟨(R u22 Z1099 22),Z4701,Z7750,(R u22 Z1099 22)⟩,⟨(R u45 Z1904 45),Z5392,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,(R Z6198 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),Z3712,(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),(R Z4857 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2086,Z5670,Z2086,Z2086⟩,⟨(R Z2786 u86 86),Z6440,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4032 u8 8),(R Z7454 u94 94),(R u107 Z558 107)⟩,⟨Z1457,Z4994,Z1457,Z1457⟩,⟨(R u43 Z2251 43),Z5756,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,Z6676,Z2973,Z2973⟩⟩,⟨⟨Z962,Z4522,(R Z7603 u94 94),Z962⟩,⟨(R (R Z1675 u80 80) u94 94),Z5258,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5842 u63 63) u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z6850 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3527,(R (R Z7304 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1158,(R Z4734 u8 8),(R Z7784 u94 94),Z1158⟩,⟨(R u70 Z1973 70),Z5415,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2664,(R (R Z6262 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z383 70),Z3764,(R (R Z7378 u16 16) u80 80),(R u70 Z383 70)⟩,⟨Z1381,(R Z4876 u8 8),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5694,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z6492 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4118 u63 63) u127 127),(R Z7478 u64 64),(R u45 Z631 45)⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z5777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3007 43),Z6745,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z995,Z4566,Z7627,Z995⟩,⟨Z1778,(R (R Z5291 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3303,(R Z6877 u64 64),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R Z7086 u94 94),(R u65 Z19 65)⟩,⟨Z1020,(R (R Z4618 u63 63) u127 127),Z7665,Z1020⟩,⟨Z1850,Z5353,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z5992,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3616,(R (R Z7328 u16 16) u80 80),Z186⟩,⟨(R u22 Z1216 22),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7819,(R u22 Z1216 22)⟩,⟨Z2035,(R (R (R Z5550 u63 63) u87 87) u127 127),Z2035,Z2035⟩,⟨(R u113 Z2708 113),Z6328,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3843,(R Z7402 u94 94),(R u78 Z486 78)⟩,⟨Z1419,Z4921,Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z5718,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z6574 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z750,Z4268,(R Z7551 u64 64),Z750⟩,⟨Z1589,Z5038,Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z5802,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3089,Z6786,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R Z7140 u94 94),(R u1 Z38 1)⟩,⟨Z1038,Z4660,(R Z7687 u64 64),Z1038⟩,⟨Z1879,Z5376,Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,(R (R Z7345 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1279 u26 26),(R (R Z4823 u8 8) u87 87),Z7844,(R Z1279 u26 26)⟩,⟨Z2066,(R (R (R Z5586 u63 63) u87 87) u127 127),Z2066,Z2066⟩,⟨Z2762,Z6392,Z2762,Z2762⟩⟩,⟨⟨(R u43 Z522 43),Z3875,Z7426,(R u43 Z522 43)⟩,⟨Z1444,(R (R Z4951 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u107 Z2239 107),(R (R Z5742 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z6620,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,Z4481,(R Z7587 u64 64),Z883⟩,⟨(R Z1647 u64 64),Z5199,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2363 109),Z5823,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3113 45),(R Z6817 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R Z7259 u94 94),(R u1 Z91 1)⟩,⟨(R u22 Z1106 22),(R (R Z4706 u63 63) u127 127),(R Z7765 u64 64),(R u22 Z1106 22)⟩,⟨(R u109 Z1931 109),(R (R Z5396 u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z6230 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z333,Z3719,(R (R (R Z7366 u16 16) u80 80) u94 94),Z333⟩,⟨(R u90 Z1349 90),(R Z4864 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2090,Z5675,Z2090,Z2090⟩,⟨Z2810,(R Z6458 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7458 u94 94),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z5001 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z5762,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2982 90),(R Z6686 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z982,Z4534,Z7608,Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5267 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2478,Z5850,Z2478,Z2478⟩,⟨Z3186,(R (R Z6855 u64 64) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3555,(R (R Z7308 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1162,(R Z4743 u8 8),(R Z7788 u94 94),Z1162⟩,⟨(R u70 Z1982 70),(R Z5522 u87 87),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2669,(R (R Z6272 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u70 Z391 70),Z3773,(R (R Z7384 u16 16) u80 80),(R u70 Z391 70)⟩,⟨Z1385,(R Z4881 u8 8),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5700,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z6514,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4206,Z7483,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),Z5019,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),(R (R Z6767 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z999,Z4574,(R Z7643 u94 94),Z999⟩,⟨Z1782,(R (R Z5297 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z5869,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3307,Z7040,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z7100,(R u65 Z23 65)⟩,⟨Z1026,Z4625,Z7669,Z1026⟩,⟨Z1859,Z5360,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6010,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3620,(R (R Z7332 u16 16) u80 80),Z190⟩,⟨Z1245,(R Z4791 u8 8),Z7827,Z1245⟩,⟨Z2047,(R Z5560 u87 87),Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z6340,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3854,Z7411,(R u78 Z496 78)⟩,⟨Z1423,Z4932,Z1423,Z1423⟩,⟨(R u107 Z2226 107),(R (R Z5724 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,(R Z6582 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R Z773 u80 80),Z4300,(R Z7565 u64 64),(R Z773 u80 80)⟩,⟨Z1610,Z5044,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3095,(R Z6797 u94 94),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,Z7149,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 Z1044 22),Z4678,(R Z7711 u64 64),(R u22 Z1044 22)⟩,⟨Z1885,(R (R Z5381 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z6136 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3680,(R (R (R Z7353 u16 16) u80 80) u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1286 90),(R Z4843 u8 8),(R Z7851 u64 64),(R u90 Z1286 90)⟩,⟨Z2078,Z5660,Z2078,Z2078⟩,⟨Z2772,Z6404,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z542 107),Z3881,Z7431,(R u107 Z542 107)⟩,⟨Z1449,(R Z4971 u87 87),Z1449,Z1449⟩,⟨(R u43 Z2243 43),(R (R Z5746 u63 63) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,Z6646,Z2949,Z2949⟩⟩,⟨⟨(R Z932 u86 86),Z4496,Z7593,(R Z932 u86 86)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5225 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5831 u63 63) u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3141 109),Z6824,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R (R Z7295 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u22 (R Z1118 u6 6) 22),Z4714,(R Z7774 u94 94),(R u22 (R Z1118 u6 6) 22)⟩,⟨Z1949,Z5405,Z1949,Z1949⟩,⟨Z2651,(R (R Z6244 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z347 u87 87),Z3737,(R (R Z7370 u16 16) u80 80),(R Z347 u87 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4868 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2094,Z5681,Z2094,Z2094⟩,⟨(R (R Z2837 u87 87) u127 127),Z6470,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z599,Z4082,Z7464,Z599⟩,⟨Z1477,Z5006,Z1477,Z1477⟩,⟨(R u107 Z2275 107),Z5766,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2987 90),Z6694,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z986,Z4546,Z7614,Z986⟩,⟨Z1742,Z5273,Z1742,Z1742⟩,⟨(R Z2485 u80 80),Z5854,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3205,(R Z6862 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3572,(R (R Z7314 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1167,(R Z4748 u8 8),(R (R Z7793 u64 64) u94 94),Z1167⟩,⟨(R u70 Z1989 70),(R Z5532 u87 87),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2673,(R (R Z6282 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R (R Z7388 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1393,(R Z4886 u8 8),Z1393,Z1393⟩,⟨Z2177,Z5705,Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z6534 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4224,(R Z7492 u94 94),(R u109 Z659 109)⟩,⟨(R u22 Z1528 22),Z5023,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2314 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R Z6772 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1003,Z4584,(R Z7652 u94 94),Z1003⟩,⟨(R u107 Z1815 107),(R (R Z5306 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z5960,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3311 u127 127),(R (R Z7055 u16 16) u80 80),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z7105,(R u65 Z27 65)⟩,⟨Z1030,Z4632,Z7675,Z1030⟩,⟨Z1864,Z5365,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z6018,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3637,(R (R Z7336 u16 16) u80 80),Z194⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z4796 u8 8),Z7833,(R (R Z1249 u86 86) u87 87)⟩,⟨Z2051,(R (R (R Z5571 u63 63) u87 87) u127 127),Z2051,Z2051⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z3861,Z7416,Z500⟩,⟨Z1433,Z4941,Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z5730,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2887,(R Z6590 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4312 u63 63) u127 127),Z7571,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5049,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2337 45),Z5812,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3099,Z6806,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3460,(R (R Z7182 u16 16) u80 80),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4692 u63 63) u127 127),(R Z7737 u94 94),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1889,Z5385,Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6156,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3691,(R (R Z7357 u16 16) u80 80),(R (R u70 Z296 70) u86 86)⟩,⟨(R u90 Z1335 90),(R Z4849 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2082,Z5664,Z2082,Z2082⟩,⟨(R Z2782 u86 86),Z6426,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4006 u8 8),Z7448,(R u107 Z551 107)⟩,⟨(R u90 Z1453 90),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2247 43),(R (R Z5752 u63 63) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),Z6662,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z957,Z4513,(R Z7599 u94 94),Z957⟩,⟨Z1669,Z5248,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5835,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3158,Z6844,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R (R Z7300 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1153,(R (R Z4720 u63 63) u127 127),(R Z7779 u94 94),Z1153⟩,⟨(R Z1966 u6 6),(R (R Z5411 u63 63) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2659,(R (R Z6254 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R Z351 u87 87),Z3760,(R (R Z7374 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1361,(R Z4872 u8 8),Z1361,Z1361⟩,⟨Z2099,(R (R Z5686 u63 63) u127 127),Z2099,Z2099⟩,⟨Z2841,Z6480,Z2841,Z2841⟩⟩,⟨⟨Z615,Z4100,Z7469,Z615⟩,⟨Z1505,(R (R Z5011 u63 63) u127 127),Z1505,Z1505⟩,⟨Z2294,Z5772,Z2294,Z2294⟩,⟨(R u90 Z2992 90),(R Z6710 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z991,Z4558,(R Z7622 u64 64),Z991⟩,⟨Z1755,Z5281,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R (R Z5859 u63 63) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3209 u94 94),(R Z6868 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z175,Z3582,(R (R Z7320 u16 16) u80 80),Z175⟩,⟨(R u22 Z1202 22),(R Z4773 u8 8),Z7797,(R u22 Z1202 22)⟩,⟨Z2015,(R Z5539 u87 87),Z2015,Z2015⟩,⟨Z2677,Z6300,Z2677,Z2677⟩⟩,⟨⟨Z455,Z3823,(R (R Z7393 u16 16) u80 80),Z455⟩,⟨Z1399,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1399,Z1399⟩,⟨Z2203,Z5709,Z2203,Z2203⟩,⟨Z2870,Z6542,Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4240,(R Z7522 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1574,Z5027,Z1574,Z1574⟩,⟨(R u109 Z2318 109),Z5792,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3073 u64 64),(R (R Z6776 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1007,Z4598,(R Z7656 u94 94),Z1007⟩,⟨(R u107 Z1828 107),(R Z5328 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z5972,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u127 127),(R (R Z7063 u16 16) u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7076,(R u1 Z5 1)⟩,⟨Z1017,Z4612,Z7662,Z1017⟩,⟨Z1843,(R Z5338 u87 87),Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z5984,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3613,(R (R Z7325 u16 16) u80 80),Z181⟩,⟨Z1210,(R Z4780 u8 8),Z7812,Z1210⟩,⟨Z2025,(R Z5545 u87 87),Z2025,Z2025⟩,⟨(R u49 Z2682 49),(R Z6316 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3830,Z7398,(R Z483 u26 26)⟩,⟨Z1411,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z5715,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,Z6562,Z2876,Z2876⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4252 u63 63) u127 127),(R Z7532 u94 94),(R Z747 u16 16)⟩,⟨Z1583,Z5032,Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z5798,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3079,Z6781,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R Z7137 u94 94),(R u65 Z34 65)⟩,⟨Z1035,(R (R Z4648 u63 63) u127 127),Z7682,Z1035⟩,⟨Z1875,(R (R Z5372 u63 63) u127 127),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z6110,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3653,(R (R Z7341 u16 16) u80 80),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1254,(R (R Z4820 u8 8) u87 87),(R Z7841 u64 64),Z1254⟩,⟨Z2060,(R (R (R Z5580 u63 63) u87 87) u127 127),Z2060,Z2060⟩,⟨(R u22 Z2749 22),Z6384,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u90 Z505 90),Z3868,(R Z7422 u64 64),(R u90 Z505 90)⟩,⟨(R u90 Z1441 90),Z4947,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2236 107),(R (R Z5737 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4418 u63 63) u87 87) u127 127),Z7576,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,(R (R Z5055 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u109 Z2360 109),Z5818,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3104,Z6813,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,Z7230,(R u65 Z71 65)⟩,⟨(R u22 Z1100 22),Z4703,Z7759,(R u22 Z1100 22)⟩,⟨(R u109 Z1918 109),Z5393,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,Z6206,Z2636,Z2636⟩⟩,⟨⟨Z328,Z3713,(R (R (R Z7363 u16 16) u80 80) u94 94),Z328⟩,⟨(R u90 Z1343 90),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2087,(R (R Z5671 u63 63) u127 127),Z2087,Z2087⟩,⟨Z2787,(R Z6448 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z559,(R Z4036 u8 8),(R Z7455 u94 94),Z559⟩,⟨Z1458,Z4996,Z1458,Z1458⟩,⟨(R u43 Z2252 43),Z5759,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2976 90),Z6678,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z970,Z4524,(R (R Z7604 u64 64) u94 94),Z970⟩,⟨(R (R Z1677 u80 80) u94 94),Z5259,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5843,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6851 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R (R Z7305 u16 16) u80 80),Z139⟩,⟨Z1159,(R (R Z4737 u8 8) u87 87),(R Z7785 u94 94),Z1159⟩,⟨(R u70 Z1976 70),(R (R Z5416 u63 63) u127 127),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2665,(R (R Z6264 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨Z385,Z3765,(R (R Z7379 u16 16) u80 80),Z385⟩,⟨Z1382,(R Z4878 u8 8),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5695,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6494,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4119 u63 63) u127 127),Z7479,(R u45 Z633 45)⟩,⟨(R Z1513 u94 94),Z5016,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),(R (R Z6748 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z996,Z4568,Z7628,Z996⟩,⟨Z1779,Z5292,Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3304,Z6879,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7087,(R u65 Z20 65)⟩,⟨Z1021,(R (R Z4619 u63 63) u127 127),(R Z7666 u64 64),Z1021⟩,⟨Z1853,Z5357,Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z5994 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3617,(R (R Z7329 u16 16) u80 80),Z187⟩,⟨Z1219,(R (R Z4785 u8 8) u87 87),Z7820,Z1219⟩,⟨Z2043,(R Z5555 u87 87),Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z6332,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,Z7403,(R u90 Z488 90)⟩,⟨Z1420,Z4927,Z1420,Z1420⟩,⟨(R u43 Z2223 43),Z5719,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R Z6576 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z764,Z4274,(R Z7556 u64 64),Z764⟩,⟨Z1599,(R (R Z5041 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u109 Z2328 109),Z5803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3090,Z6788,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R Z7142 u94 94),(R u1 Z39 1)⟩,⟨Z1039,Z4664,(R Z7697 u94 94),Z1039⟩,⟨Z1880,Z5378,Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z6122,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R (R Z7348 u16 16) u80 80),(R u65 Z237 65)⟩,⟨(R u90 Z1281 90),(R (R Z4824 u8 8) u87 87),(R Z7845 u64 64),(R u90 Z1281 90)⟩,⟨(R Z2072 u8 8),Z5653,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2763,Z6394,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z525 43),Z3876,Z7428,(R u43 Z525 43)⟩,⟨Z1445,(R Z4968 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2240 107),Z5743,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩,⟨⟨(R Z907 u26 26),Z4483,(R Z7588 u94 94),(R Z907 u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5203,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5827 u63 63) u127 127),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u45 Z3115 45),(R Z6820 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R Z7289 u64 64),(R u1 Z92 1)⟩,⟨(R u22 Z1108 22),(R (R Z4707 u63 63) u127 127),(R Z7769 u94 94),(R u22 Z1108 22)⟩,⟨Z1939,Z5397,Z1939,Z1939⟩,⟨Z2648,(R (R Z6234 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z335,Z3722,(R (R (R Z7367 u16 16) u80 80) u94 94),Z335⟩,⟨(R u90 Z1353 90),(R Z4865 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2091,Z5676,Z2091,Z2091⟩,⟨Z2819,(R Z6460 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7459 u94 94),(R Z588 u16 16)⟩,⟨Z1467,Z5002,Z1467,Z1467⟩,⟨(R u107 Z2272 107),Z5763,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2983,(R Z6688 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R Z983 u87 87),Z4536,(R Z7611 u64 64),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5268,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,(R (R Z5851 u63 63) u127 127),Z2482,Z2482⟩,⟨Z3189,Z6856,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3559,(R (R Z7310 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1163,(R Z4744 u8 8),(R (R Z7790 u64 64) u94 94),Z1163⟩,⟨(R u70 Z1985 70),(R Z5526 u87 87),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2670,(R (R Z6274 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u70 Z392 70),Z3774,(R (R Z7385 u16 16) u80 80),(R u70 Z392 70)⟩,⟨Z1388,(R (R (R Z4882 u8 8) u63 63) u127 127),Z1388,Z1388⟩,⟨Z2155,(R (R Z5701 u63 63) u127 127),Z2155,Z2155⟩,⟨Z2859,Z6518,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4208,Z7484,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R (R Z5020 u63 63) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z5784,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R (R Z6769 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1000,Z4576,Z7647,Z1000⟩,⟨(R u43 Z1789 43),Z5298,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),(R (R Z5870 u63 63) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3308,Z7041,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z7101,(R u65 Z24 65)⟩,⟨Z1027,Z4626,(R Z7672 u64 64),Z1027⟩,⟨Z1861,(R (R Z5362 u63 63) u127 127),Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z3632,(R (R Z7333 u16 16) u80 80),Z191⟩,⟨Z1246,(R Z4792 u8 8),Z7828,Z1246⟩,⟨Z2048,(R Z5561 u87 87),Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R Z6346 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3858,Z7413,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1430,Z4935,Z1430,Z1430⟩,⟨(R u107 Z2227 107),Z5726,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2884,(R Z6584 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z774 u80 80),Z4302,Z7568,(R Z774 u80 80)⟩,⟨(R Z1619 u87 87),Z5045,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2332 45),Z5807,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3096,Z6801,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R (R Z7175 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1068,Z4680,(R Z7722 u64 64),Z1068⟩,⟨Z1886,Z5382,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z6138,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3684,(R (R Z7354 u16 16) u80 80),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u90 Z1287 90),(R Z4844 u8 8),(R Z7852 u64 64),(R u90 Z1287 90)⟩,⟨Z2079,Z5661,Z2079,Z2079⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z545 107),(R Z3976 u8 8),(R Z7433 u64 64),(R u107 Z545 107)⟩,⟨(R u90 Z1450 90),(R Z4974 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2244 43),(R (R Z5749 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,(R Z6650 u64 64),Z2957,Z2957⟩⟩,⟨⟨Z936,Z4508,(R Z7596 u64 64),Z936⟩,⟨Z1656,(R Z5232 u87 87),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5832,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z6825,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R (R Z7297 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1149,Z4716,(R (R Z7775 u64 64) u94 94),Z1149⟩,⟨Z1955,(R (R Z5407 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2652,(R (R Z6246 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z348,Z3756,(R (R Z7371 u16 16) u80 80),Z348⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4869 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2095,Z5682,Z2095,Z2095⟩,⟨(R (R Z2838 u87 87) u127 127),Z6472,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4084,Z7465,(R Z612 u80 80)⟩,⟨Z1489,Z5007,Z1489,Z1489⟩,⟨(R u107 Z2276 107),(R (R Z5767 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2988 90),(R Z6698 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z988 u87 87),Z4547,(R Z7617 u64 64),(R Z988 u87 87)⟩,⟨Z1746,Z5274,Z1746,Z1746⟩,⟨(R Z2486 u80 80),(R (R Z5856 u63 63) u127 127),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3206 u94 94),Z6863,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z172,Z3574,(R (R Z7315 u16 16) u80 80),Z172⟩,⟨Z1168,(R Z4749 u8 8),(R Z7794 u94 94),Z1168⟩,⟨Z1990,(R Z5533 u87 87),Z1990,Z1990⟩,⟨Z2674,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R (R Z7389 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1395,(R Z4887 u8 8),Z1395,Z1395⟩,⟨Z2178,(R (R Z5706 u63 63) u127 127),Z2178,Z2178⟩,⟨Z2867,(R Z6536 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z660 109),Z4232,Z7502,(R u109 Z660 109)⟩,⟨(R u22 Z1534 22),Z5024,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2315 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u127 127),(R (R Z6773 u16 16) u80 80),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1004,(R (R Z4588 u63 63) u127 127),(R Z7653 u94 94),Z1004⟩,⟨(R u107 Z1818 107),Z5308,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z5962,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u127 127),(R (R Z7056 u16 16) u80 80),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,(R Z7109 u94 94),(R u65 Z28 65)⟩,⟨Z1031,Z4636,(R Z7677 u64 64),Z1031⟩,⟨Z1866,Z5367,Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6022,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R (R Z7337 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R (R Z1250 u86 86) u87 87),(R Z4797 u8 8),Z7834,(R (R Z1250 u86 86) u87 87)⟩,⟨Z2052,(R Z5573 u87 87),Z2052,Z2052⟩,⟨Z2731,(R Z6366 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u90 Z501 90),Z3862,Z7417,(R u90 Z501 90)⟩,⟨(R Z1434 u26 26),Z4942,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2232 107),(R (R Z5731 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,(R Z6592 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4376 u87 87),Z7572,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5050 u63 63) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3100,(R Z6809 u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3462,(R (R Z7183 u16 16) u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1093 u86 86),Z4694,(R Z7738 u94 94),(R Z1093 u86 86)⟩,⟨Z1890,Z5387,Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z6160,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3707,(R (R Z7358 u16 16) u80 80),Z300⟩,⟨(R u90 Z1336 90),(R Z4853 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2083,Z5666,Z2083,Z2083⟩,⟨(R Z2783 u86 86),Z6428,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4008 u8 8),Z7449,(R u107 Z554 107)⟩,⟨(R u90 Z1454 90),Z4991,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2248 43),Z5753,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R Z6670 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z958,Z4514,(R Z7600 u94 94),Z958⟩,⟨(R (R Z1672 u80 80) u94 94),Z5249,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2435,(R (R Z5836 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3176,(R Z6847 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R (R Z7301 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1154,Z4724,(R (R Z7781 u64 64) u94 94),Z1154⟩,⟨(R Z1967 u6 6),Z5412,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2660,(R (R Z6256 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),Z3761,(R (R Z7375 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1362,(R Z4873 u8 8),Z1362,Z1362⟩,⟨Z2100,Z5687,Z2100,Z2100⟩,⟨Z2843,Z6482,Z2843,Z2843⟩⟩,⟨⟨(R Z616 u80 80),Z4115,Z7470,(R Z616 u80 80)⟩,⟨Z1506,Z5012,Z1506,Z1506⟩,⟨(R u45 Z2298 45),(R (R Z5773 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2993,Z6735,Z2993,Z2993⟩⟩,⟨⟨Z992,Z4560,Z7623,Z992⟩,⟨Z1756,Z5283,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5860,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u94 94),Z6870,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z176,Z3585,(R (R Z7321 u16 16) u80 80),Z176⟩,⟨(R u22 Z1203 22),(R Z4774 u8 8),Z7798,(R u22 Z1203 22)⟩,⟨Z2017,(R Z5540 u87 87),Z2017,Z2017⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨Z459,Z3825,(R (R (R Z7394 u16 16) u64 64) u80 80),Z459⟩,⟨Z1407,(R Z4894 u8 8),Z1407,Z1407⟩,⟨Z2204,Z5710,Z2204,Z2204⟩,⟨Z2871,Z6550,Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4244,Z7526,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1575,(R (R Z5028 u63 63) u127 127),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z5793,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),(R (R Z6777 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1008,Z4600,(R Z7657 u94 94),Z1008⟩,⟨(R u107 Z1830 107),(R Z5329 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,Z5974,Z2522,Z2522⟩,⟨Z3316,(R (R Z7064 u16 16) u80 80),Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z7077,(R u1 Z9 1)⟩,⟨Z1018,Z4616,Z7663,Z1018⟩,⟨Z1847,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z5986,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z184,Z3614,(R (R Z7326 u16 16) u80 80),Z184⟩,⟨(R u22 Z1212 22),(R Z4781 u8 8),(R Z7814 u64 64),(R u22 Z1212 22)⟩,⟨Z2026,(R Z5546 u87 87),Z2026,Z2026⟩,⟨(R u49 Z2688 49),Z6320,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3831,Z7399,(R (R Z484 u14 14) u26 26)⟩,⟨Z1413,(R (R (R Z4902 u8 8) u63 63) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R (R Z5716 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z6566 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z748 u16 16),(R Z4260 u87 87),(R (R Z7538 u64 64) u94 94),(R Z748 u16 16)⟩,⟨Z1584,Z5034,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z5799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,(R Z6784 u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z35,Z3412,(R Z7138 u94 94),Z35⟩,⟨Z1036,Z4656,Z7683,Z1036⟩,⟨Z1876,Z5373,Z1876,Z1876⟩,⟨(R u49 Z2578 49),Z6112,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3654,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1276 u26 26),(R (R Z4821 u8 8) u87 87),(R Z7842 u64 64),(R Z1276 u26 26)⟩,⟨Z2061,(R (R (R Z5583 u63 63) u87 87) u127 127),Z2061,Z2061⟩,⟨(R u22 Z2750 22),Z6386,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z512,Z3873,Z7424,Z512⟩,⟨(R u90 Z1442 90),Z4948,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2237 107),Z5739,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),Z6616,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7577 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R (R Z5056 u63 63) u127 127),Z1630,Z1630⟩,⟨(R u109 Z2361 109),Z5819,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3105,Z6814,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z7232,Z88⟩,⟨(R u22 Z1102 22),Z4704,Z7763,(R u22 Z1102 22)⟩,⟨(R u109 Z1924 109),Z5394,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2645,Z6214,Z2645,Z2645⟩⟩,⟨⟨Z330,Z3715,(R (R (R Z7364 u16 16) u80 80) u94 94),Z330⟩,⟨(R u90 Z1347 90),(R Z4860 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2088,Z5672,Z2088,Z2088⟩,⟨Z2790,Z6450,Z2790,Z2790⟩⟩,⟨⟨Z565,(R Z4040 u8 8),(R Z7456 u94 94),Z565⟩,⟨Z1459,Z4999,Z1459,Z1459⟩,⟨(R u107 Z2269 107),(R (R Z5760 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,Z6680,Z2978,Z2978⟩⟩,⟨⟨Z971,Z4528,Z7605,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5263,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5846 u63 63) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3184 u64 64),(R Z6852 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R (R (R Z7306 u16 16) u64 64) u80 80),Z141⟩,⟨Z1160,(R Z4740 u8 8),(R (R Z7786 u64 64) u94 94),Z1160⟩,⟨(R u70 Z1979 70),(R (R Z5417 u63 63) u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2666,(R (R Z6266 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z386,Z3767,(R (R (R Z7382 u16 16) u64 64) u80 80),Z386⟩,⟨Z1383,(R Z4879 u8 8),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z6498 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4120 u63 63) u127 127),Z7480,(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),Z5017,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),Z5780,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3015 43),(R (R Z6764 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z997,Z4570,(R Z7629 u64 64),Z997⟩,⟨Z1780,Z5294,Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R (R Z5867 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3305,(R Z6880 u64 64),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R Z7098 u94 94),(R u65 Z21 65)⟩,⟨Z1022,(R (R Z4620 u63 63) u127 127),Z7667,Z1022⟩,⟨Z1856,Z5358,Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z5996 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,Z3618,(R (R Z7330 u16 16) u80 80),Z188⟩,⟨(R Z1226 u8 8),(R Z4789 u8 8),Z7823,(R Z1226 u8 8)⟩,⟨Z2044,(R Z5556 u87 87),Z2044,Z2044⟩,⟨(R u113 Z2713 113),Z6334,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3848,Z7406,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1421,Z4928,Z1421,Z1421⟩,⟨(R u43 Z2224 43),Z5720,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2881,(R Z6578 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z767,Z4280,(R Z7560 u64 64),Z767⟩,⟨Z1601,Z5042,Z1601,Z1601⟩,⟨Z2329,Z5804,Z2329,Z2329⟩,⟨Z3091,Z6789,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R Z7143 u94 94),(R u1 Z44 1)⟩,⟨Z1040,(R (R Z4672 u63 63) u127 127),(R Z7701 u94 94),Z1040⟩,⟨Z1881,Z5379,Z1881,Z1881⟩,⟨(R u113 Z2602 113),Z6132,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R (R Z7349 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u90 Z1283 90),(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R Z7848 u64 64),(R u90 Z1283 90)⟩,⟨Z2076,Z5655,Z2076,Z2076⟩,⟨Z2768,(R Z6398 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z530 43),Z3878,Z7429,(R u43 Z530 43)⟩,⟨Z1447,(R Z4969 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z5744,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z6634,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z923 90),Z4492,Z7589,(R u90 Z923 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5207 u63 63) u127 127),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5828,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3137 109),Z6822,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R Z7293 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u22 Z1110 22),(R (R Z4708 u63 63) u127 127),(R Z7771 u94 94),(R u22 Z1110 22)⟩,⟨Z1943,Z5400,Z1943,Z1943⟩,⟨Z2649,(R (R Z6236 u16 16) u80 80),Z2649,Z2649⟩⟩,⟨⟨Z341,Z3733,(R (R (R Z7368 u16 16) u80 80) u94 94),Z341⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4866 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2092,(R (R Z5679 u63 63) u127 127),Z2092,Z2092⟩,⟨(R Z2834 u127 127),Z6466,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z589,(R Z4068 u87 87),(R (R Z7460 u64 64) u94 94),Z589⟩,⟨Z1468,Z5003,Z1468,Z1468⟩,⟨(R u107 Z2273 107),Z5764,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,Z6690,Z2984,Z2984⟩⟩,⟨⟨(R Z984 u87 87),Z4540,Z7612,(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5271,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z5852 u63 63) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3195,Z6858,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z165,Z3560,(R (R (R Z7311 u16 16) u80 80) u94 94),Z165⟩,⟨Z1164,(R Z4745 u8 8),(R Z7791 u94 94),Z1164⟩,⟨(R u70 Z1987 70),(R Z5527 u87 87),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2671,(R (R Z6278 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u70 Z395 70),Z3793,(R (R Z7386 u16 16) u80 80),(R u70 Z395 70)⟩,⟨Z1391,(R Z4884 u8 8),Z1391,Z1391⟩,⟨Z2175,Z5703,Z2175,Z2175⟩,⟨(R Z2864 u64 64),Z6526,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4210,(R Z7485 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u22 Z1521 22),Z5021,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2312 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1001,Z4580,Z7648,Z1001⟩,⟨(R u43 Z1801 43),Z5299,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R Z5871 u63 63) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3309,(R Z7044 u94 94),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7102,(R u65 Z25 65)⟩,⟨Z1028,Z4628,Z7673,Z1028⟩,⟨Z1862,Z5363,Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6014,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z192,Z3633,(R (R (R Z7334 u16 16) u80 80) u94 94),Z192⟩,⟨Z1247,(R Z4793 u8 8),(R Z7829 u64 64),Z1247⟩,⟨Z2049,(R Z5562 u87 87),Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R Z6348 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3859,(R Z7414 u94 94),(R u78 Z498 78)⟩,⟨Z1431,(R (R Z4936 u63 63) u127 127),Z1431,Z1431⟩,⟨(R u107 Z2228 107),Z5727,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,(R Z6586 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z775 u80 80),Z4306,(R Z7569 u94 94),(R Z775 u80 80)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5046 u63 63) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3097,Z6802,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R (R Z7176 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4684,(R Z7733 u94 94),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1887,Z5383,Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z6152,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3686,(R (R Z7355 u16 16) u80 80),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1292,(R Z4847 u8 8),Z1292,Z1292⟩,⟨Z2080,(R (R Z5662 u63 63) u127 127),Z2080,Z2080⟩,⟨Z2777,(R Z6416 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z547 107),(R Z3986 u8 8),(R Z7444 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1451 90),(R Z4975 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2245 43),Z5750,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,Z6658,Z2958,Z2958⟩⟩,⟨⟨Z941,(R (R Z4509 u63 63) u127 127),(R Z7597 u94 94),Z941⟩,⟨Z1658,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5833,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),(R Z6839 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u65 Z117 65)⟩,⟨Z1151,(R (R Z4718 u63 63) u127 127),(R Z7776 u94 94),Z1151⟩,⟨Z1964,Z5409,Z1964,Z1964⟩,⟨Z2653,(R (R Z6248 u16 16) u80 80),Z2653,Z2653⟩⟩,⟨⟨(R Z349 u87 87),Z3758,(R (R Z7372 u16 16) u80 80),(R Z349 u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4870 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2096,Z5683,Z2096,Z2096⟩,⟨(R (R Z2839 u87 87) u127 127),Z6476,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4086,(R Z7467 u64 64),(R Z613 u80 80)⟩,⟨Z1490,Z5008,Z1490,Z1490⟩,⟨(R u107 Z2277 107),Z5768,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2990 90),(R Z6700 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z989,(R (R Z4552 u63 63) u127 127),Z7618,Z989⟩,⟨Z1748,Z5275,Z1748,Z1748⟩,⟨(R u49 Z2490 49),Z5857,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u94 94),Z6864,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z173,Z3575,(R (R Z7316 u16 16) u80 80),Z173⟩,⟨Z1172,(R (R (R Z4750 u8 8) u63 63) u127 127),(R (R Z7795 u64 64) u94 94),Z1172⟩,⟨Z1996,(R Z5537 u87 87),Z1996,Z1996⟩,⟨Z2675,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1397,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1397,Z1397⟩,⟨Z2201,(R (R Z5707 u63 63) u127 127),Z2201,Z2201⟩,⟨Z2868,Z6538,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z663 109),Z4236,(R Z7503 u94 94),(R u109 Z663 109)⟩,⟨Z1572,Z5025,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z5789,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R (R Z6774 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z1005,Z4592,(R Z7654 u94 94),Z1005⟩,⟨(R u107 Z1819 107),(R (R Z5309 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R (R Z5966 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3313 u127 127),(R (R (R Z7059 u16 16) u80 80) u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,Z7111,(R u65 Z29 65)⟩,⟨Z1032,Z4640,Z7678,Z1032⟩,⟨Z1867,Z5368,Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6026 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R (R Z7338 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R (R Z1251 u86 86) u87 87),(R (R (R Z4798 u8 8) u63 63) u127 127),Z7837,(R (R Z1251 u86 86) u87 87)⟩,⟨Z2054,(R Z5575 u87 87),Z2054,Z2054⟩,⟨Z2734,(R Z6368 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3863,Z7418,(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1435 u26 26),Z4943,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2233 107),Z5733,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2890,(R Z6594 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4392 u87 87),Z7573,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5052,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),Z5814,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3101,Z6810,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3463,(R (R Z7184 u16 16) u80 80),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1096 22),Z4696,(R (R Z7740 u64 64) u94 94),(R u22 Z1096 22)⟩,⟨(R u45 Z1892 45),Z5388,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6178,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3708,(R (R Z7360 u16 16) u80 80),Z317⟩,⟨(R u90 Z1337 90),(R Z4854 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2084,Z5668,Z2084,Z2084⟩,⟨(R Z2784 u86 86),Z6432,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4012 u8 8),Z7450,(R u107 Z556 107)⟩,⟨(R u90 Z1455 90),Z4992,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2249 43),Z5754,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u26 26),Z6673,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z959,Z4515,(R Z7601 u94 94),Z959⟩,⟨(R Z1673 u94 94),Z5256,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2456 u64 64),(R (R Z5837 u63 63) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R Z6848 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R (R Z7302 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z4728 u63 63) u127 127),(R Z7782 u94 94),Z1155⟩,⟨(R Z1968 u6 6),Z5413,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2661,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u70 Z380 70),Z3762,(R (R (R Z7376 u16 16) u64 64) u80 80),(R u70 Z380 70)⟩,⟨Z1365,(R Z4874 u8 8),Z1365,Z1365⟩,⟨Z2101,(R (R Z5692 u63 63) u127 127),Z2101,Z2101⟩,⟨Z2844,Z6486,Z2844,Z2844⟩⟩,⟨⟨(R Z617 u80 80),Z4116,Z7474,(R Z617 u80 80)⟩,⟨Z1507,Z5013,Z1507,Z1507⟩,⟨(R u45 Z2299 45),Z5775,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z6739 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z993,Z4561,Z7624,Z993⟩,⟨Z1768,(R (R Z5284 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R (R Z5861 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3301,Z6874,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z177,Z3589,(R (R Z7322 u16 16) u80 80),Z177⟩,⟨(R u22 Z1205 22),(R Z4775 u8 8),Z7803,(R u22 Z1205 22)⟩,⟨Z2018,(R (R (R Z5541 u63 63) u87 87) u127 127),Z2018,Z2018⟩,⟨Z2679,Z6304,Z2679,Z2679⟩⟩,⟨⟨Z463,Z3827,(R (R Z7395 u16 16) u80 80),Z463⟩,⟨Z1408,(R Z4896 u8 8),Z1408,Z1408⟩,⟨Z2205,Z5711,Z2205,Z2205⟩,⟨Z2873,Z6552,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4246,Z7527,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1577,Z5029,Z1577,Z1577⟩,⟨(R u109 Z2321 109),Z5794,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1009,Z4604,(R Z7658 u94 94),Z1009⟩,⟨Z1837,(R Z5331 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z5976,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R (R Z7065 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z7079,(R u1 Z18 1)⟩,⟨Z1019,(R (R Z4617 u63 63) u127 127),Z7664,Z1019⟩,⟨Z1849,Z5352,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z5990,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3615,(R (R Z7327 u16 16) u80 80),Z185⟩,⟨(R u22 Z1214 22),(R Z4782 u8 8),(R Z7816 u64 64),(R u22 Z1214 22)⟩,⟨Z2029,(R Z5549 u87 87),Z2029,Z2029⟩,⟨(R u49 Z2694 49),Z6326,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3842,Z7401,(R (R Z485 u14 14) u26 26)⟩,⟨Z1418,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1418,Z1418⟩,⟨(R u43 Z2218 43),Z5717,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R Z6572 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R Z749 u16 16),Z4266,Z7546,(R Z749 u16 16)⟩,⟨Z1586,(R (R Z5035 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u109 Z2326 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3085,Z6785,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R Z7139 u94 94),(R u1 Z37 1)⟩,⟨Z1037,Z4658,(R Z7684 u64 64),Z1037⟩,⟨Z1878,Z5374,Z1878,Z1878⟩,⟨(R u49 Z2579 49),Z6116,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3656,(R (R (R Z7344 u16 16) u80 80) u94 94),(R u65 Z231 65)⟩,⟨(R Z1278 u26 26),(R (R Z4822 u8 8) u87 87),Z7843,(R Z1278 u26 26)⟩,⟨Z2063,(R (R (R Z5585 u63 63) u87 87) u127 127),Z2063,Z2063⟩,⟨(R u22 Z2754 22),Z6388,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u43 Z519 43),Z3874,(R Z7425 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1443 90),Z4949,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2238 107),Z5741,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),Z6618,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,Z7584,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,Z5197,Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5822 u63 63) u127 127),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3111 45),Z6815,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z7257 u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1104 22),(R (R Z4705 u63 63) u127 127),Z7764,(R u22 Z1104 22)⟩,⟨(R u109 Z1930 109),Z5395,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,Z6218,Z2646,Z2646⟩⟩,⟨⟨Z331,Z3716,(R (R (R Z7365 u16 16) u80 80) u94 94),Z331⟩,⟨(R u90 Z1348 90),(R Z4863 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2089,Z5674,Z2089,Z2089⟩,⟨Z2797,Z6454,Z2797,Z2797⟩⟩,⟨⟨Z579,(R Z4044 u8 8),(R Z7457 u94 94),Z579⟩,⟨Z1464,Z5000,Z1464,Z1464⟩,⟨(R u107 Z2270 107),Z5761,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),Z6682,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z972,Z4532,Z7607,Z972⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5266,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2475,Z5847,Z2475,Z2475⟩,⟨Z3185,(R Z6853 u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z161,Z3553,(R (R Z7307 u16 16) u80 80),Z161⟩,⟨Z1161,(R Z4742 u8 8),(R Z7787 u94 94),Z1161⟩,⟨Z1981,(R Z5521 u87 87),Z1981,Z1981⟩,⟨Z2667,(R (R Z6270 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z389,Z3771,(R (R Z7383 u16 16) u80 80),Z389⟩,⟨Z1384,(R Z4880 u8 8),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5697 u63 63) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6506,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4190,(R Z7482 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),Z5018,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),Z5781,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3019 43),(R (R Z6766 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z998,Z4572,(R Z7632 u64 64),Z998⟩,⟨Z1781,Z5296,Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3306,(R Z6883 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7099,(R u65 Z22 65)⟩,⟨Z1023,Z4624,Z7668,Z1023⟩,⟨Z1858,Z5359,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6002,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z3619,(R (R (R Z7331 u16 16) u64 64) u80 80),Z189⟩,⟨Z1244,(R Z4790 u8 8),(R Z7826 u64 64),Z1244⟩,⟨Z2046,(R (R (R Z5558 u63 63) u87 87) u127 127),Z2046,Z2046⟩,⟨(R u113 Z2714 113),Z6336,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3849,Z7407,(R u78 Z492 78)⟩,⟨Z1422,Z4931,Z1422,Z1422⟩,⟨(R u43 Z2225 43),Z5721,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,(R Z6580 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R Z772 u80 80),Z4284,Z7561,(R Z772 u80 80)⟩,⟨Z1604,Z5043,Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z5805,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z6794,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R (R Z7144 u64 64) u94 94),(R u1 Z45 1)⟩,⟨Z1041,Z4676,Z7708,Z1041⟩,⟨Z1884,Z5380,Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z6134 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3677,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u90 Z1284 90),(R Z4838 u8 8),(R Z7850 u64 64),(R u90 Z1284 90)⟩,⟨Z2077,Z5657,Z2077,Z2077⟩,⟨Z2771,(R Z6400 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z531 43),Z3879,Z7430,(R u43 Z531 43)⟩,⟨Z1448,(R Z4970 u87 87),Z1448,Z1448⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨Z2947,Z6638,Z2947,Z2947⟩⟩,⟨⟨(R u90 Z924 90),Z4494,Z7592,(R u90 Z924 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5224 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5830,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),Z6823,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R (R Z7294 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u22 Z1113 22),Z4712,(R Z7772 u94 94),(R u22 Z1113 22)⟩,⟨Z1946,Z5404,Z1946,Z1946⟩,⟨Z2650,(R (R Z6242 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨Z344,Z3735,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z344⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4867 u8 8) u63 63) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2093,Z5680,Z2093,Z2093⟩,⟨(R (R Z2835 u87 87) u127 127),Z6468,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4074,Z7463,(R Z590 u16 16)⟩,⟨Z1471,Z5004,Z1471,Z1471⟩,⟨(R u107 Z2274 107),Z5765,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),Z6692,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z985 u87 87),Z4545,Z7613,(R Z985 u87 87)⟩,⟨Z1731,Z5272,Z1731,Z1731⟩,⟨(R Z2484 u80 80),Z5853,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3198,Z6860,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3561,(R (R Z7312 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1165,(R Z4746 u8 8),(R Z7792 u94 94),Z1165⟩,⟨(R u70 Z1988 70),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2672,(R (R Z6280 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R Z404 u80 80),Z3794,(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z404 u80 80)⟩,⟨Z1392,(R Z4885 u8 8),Z1392,Z1392⟩,⟨Z2176,(R (R Z5704 u63 63) u127 127),Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R Z6530 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4220,Z7489,(R u109 Z657 109)⟩,⟨Z1523,Z5022,Z1523,Z1523⟩,⟨(R u109 Z2313 109),Z5786,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3041 107),(R (R Z6771 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1002,Z4582,(R Z7651 u64 64),Z1002⟩,⟨Z1807,(R (R Z5302 u63 63) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R (R Z5872 u63 63) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3310,(R (R Z7054 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7104,(R u65 Z26 65)⟩,⟨Z1029,Z4630,Z7674,Z1029⟩,⟨Z1863,Z5364,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6016,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z193,Z3635,(R (R Z7335 u16 16) u80 80),Z193⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z4795 u8 8),(R Z7832 u64 64),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2050,(R (R (R Z5565 u63 63) u87 87) u127 127),Z2050,Z2050⟩,⟨(R u113 Z2725 113),Z6354,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3860,Z7415,(R u90 Z499 90)⟩,⟨Z1432,Z4940,Z1432,Z1432⟩,⟨(R u107 Z2229 107),Z5728,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2886,(R Z6588 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z776,(R (R Z4310 u63 63) u127 127),Z7570,Z776⟩,⟨(R Z1621 u127 127),Z5048,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2335 45),Z5811,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3098,(R Z6805 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u65 Z65 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4688,(R Z7736 u94 94),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1888,Z5384,Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z6154,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3690,(R (R Z7356 u16 16) u80 80),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1306,(R (R (R Z4848 u8 8) u63 63) u127 127),Z1306,Z1306⟩,⟨Z2081,Z5663,Z2081,Z2081⟩,⟨Z2781,Z6420,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z3996 u8 8) u87 87),Z7445,(R u107 Z548 107)⟩,⟨(R u90 Z1452 90),(R Z4977 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2246 43),(R (R Z5751 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2960,Z6660,Z2960,Z2960⟩⟩,⟨⟨Z954,(R (R Z4512 u63 63) u127 127),(R Z7598 u94 94),Z954⟩,⟨Z1660,Z5247,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5834 u63 63) u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3153 u127 127),Z6843,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R (R Z7299 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1152,(R (R Z4719 u63 63) u127 127),(R Z7777 u94 94),Z1152⟩,⟨(R Z1965 u6 6),Z5410,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2654,(R (R Z6252 u16 16) u80 80),Z2654,Z2654⟩⟩,⟨⟨(R Z350 u87 87),Z3759,(R (R Z7373 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1360,(R Z4871 u8 8),Z1360,Z1360⟩,⟨Z2098,Z5685,Z2098,Z2098⟩,⟨Z2840,Z6478,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u80 80),Z4088,Z7468,(R Z614 u80 80)⟩,⟨Z1503,Z5010,Z1503,Z1503⟩,⟨(R u107 Z2278 107),Z5771,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2991 90),Z6702,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z990,Z4556,Z7619,Z990⟩,⟨Z1754,(R (R Z5276 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z5858,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3208 u94 94),Z6865,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z174,Z3578,(R (R Z7317 u16 16) u80 80),Z174⟩,⟨Z1201,(R Z4768 u8 8),(R (R Z7796 u64 64) u94 94),Z1201⟩,⟨Z2006,(R Z5538 u87 87),Z2006,Z2006⟩,⟨Z2676,Z6296,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z449 65),Z3800,(R (R Z7392 u16 16) u80 80),(R u65 Z449 65)⟩,⟨Z1398,(R Z4892 u8 8),Z1398,Z1398⟩,⟨Z2202,Z5708,Z2202,Z2202⟩,⟨Z2869,Z6540,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z664 109),Z4238,Z7507,(R u109 Z664 109)⟩,⟨Z1573,Z5026,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z5791,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R (R Z6775 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨Z1006,Z4596,(R Z7655 u94 94),Z1006⟩,⟨(R u107 Z1827 107),(R (R Z5312 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),(R (R Z5968 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3314 u127 127),(R (R Z7060 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3359,Z7116,(R u65 Z30 65)⟩,⟨Z1033,Z4644,Z7679,Z1033⟩,⟨Z1869,Z5369,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z6028 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3651,(R (R Z7339 u16 16) u80 80),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1252 u87 87),(R (R Z4815 u8 8) u87 87),Z7838,(R Z1252 u87 87)⟩,⟨Z2055,(R (R (R Z5576 u63 63) u87 87) u127 127),Z2055,Z2055⟩,⟨Z2742,Z6374,Z2742,Z2742⟩⟩,⟨⟨(R u78 Z503 78),Z3864,Z7419,(R u78 Z503 78)⟩,⟨(R Z1439 u26 26),Z4944,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2234 107),Z5734,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2891,(R Z6596 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4414 u87 87),Z7574,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R (R Z5053 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u109 Z2358 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3102,Z6811,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z7221,(R u65 Z69 65)⟩,⟨(R u22 Z1097 22),Z4700,Z7744,(R u22 Z1097 22)⟩,⟨(R u45 Z1899 45),(R (R Z5389 u63 63) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,Z6186,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3710,(R (R (R Z7361 u16 16) u64 64) u80 80),Z320⟩,⟨(R u90 Z1341 90),(R Z4855 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2085,Z5669,Z2085,Z2085⟩,⟨(R Z2785 u86 86),Z6436,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4020 u8 8),(R Z7453 u94 94),(R u107 Z557 107)⟩,⟨Z1456,Z4993,Z1456,Z1456⟩,⟨(R u43 Z2250 43),Z5755,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),Z6674,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z960,Z4516,(R Z7602 u94 94),Z960⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5257 u63 63) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2457 u16 16),Z5839,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3180 u64 64),(R Z6849 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R (R Z7303 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1156,(R (R Z4732 u63 63) u127 127),(R Z7783 u94 94),Z1156⟩,⟨(R Z1969 u6 6),(R (R Z5414 u63 63) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2663,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z382 70),Z3763,(R (R Z7377 u16 16) u80 80),(R u70 Z382 70)⟩,⟨Z1371,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5693,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z6490 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z618,(R (R Z4117 u63 63) u127 127),Z7475,Z618⟩,⟨Z1509,Z5014,Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z5776,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3002 43),Z6740,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z994,Z4565,(R Z7626 u64 64),Z994⟩,⟨Z1772,Z5288,Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3302,Z6876,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z178,Z3591,(R (R (R Z7323 u16 16) u80 80) u94 94),Z178⟩,⟨Z1206,(R Z4778 u8 8),Z7804,Z1206⟩,⟨Z2020,(R Z5542 u87 87),Z2020,Z2020⟩,⟨Z2680,Z6312,Z2680,Z2680⟩⟩,⟨⟨Z474,Z3828,(R (R (R Z7396 u16 16) u64 64) u80 80),Z474⟩,⟨Z1409,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1409,Z1409⟩,⟨Z2206,Z5712,Z2206,Z2206⟩,⟨Z2874,Z6554,Z2874,Z2874⟩⟩,⟨⟨Z724,Z4248,Z7528,Z724⟩,⟨Z1578,Z5030,Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R (R Z5795 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3077 u64 64),Z6779,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1014,Z4606,(R (R Z7659 u64 64) u94 94),Z1014⟩,⟨Z1838,(R Z5332 u87 87),Z1838,Z1838⟩,⟨(R u49 Z2524 49),Z5980,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7072,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34954 ok34954)
