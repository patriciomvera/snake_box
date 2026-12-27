import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549869) (lf 8560226089090658467876) (lf 57349)) (node (lf 10671579283) (lf 13825761358) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 8560090965708674318344) (lf 1827023) (lf 1827023))) (node (node (lf 40134926082057) (lf 3473693) (lf 8781713129760258621496) (lf 40134926082057)) (node (lf 15503532199) (lf 8855355968876922372112) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 1144046255204073536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944167) (lf 1153019370537369612) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3490125) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1400999) (lf 918826688060915740) (lf 1400999) (lf 1400999)) (node (lf 114912858317001) (lf 950373879980359692) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057873069) (lf 6567779561946705330196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 8855274911780210950174) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 140752455090226) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 1071954578587369522) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597579) (lf 9445881518900173848766) (lf 1153022670817132582) (lf 1597579)) (node (lf 10551960982613777367054) (lf 16913031292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503777927) (lf 14227767348) (lf 15503777927) (lf 15503777927)) (node (lf 8302034753247350751392) (lf 9003074032256896827400) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261111941) (lf 3211559) (lf 9003074071839315427408) (lf 110512261111941)) (node (lf 12416524455) (lf 1008889885857382424) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040680) (lf 1153051256375050252) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892706443) (lf 3490139) (lf 13892706443) (lf 13892706443)) (node (lf 1974445) (lf 109955995140124) (lf 1974445) (lf 1974445)) (node (lf 123709085524113) (lf 140752454844436) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298240007368015970476) (lf 9002839851673342902292) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080579607) (lf 286748) (lf 2080579607) (lf 2080579607)) (node (lf 16980074669) (lf 8855364983772758523934) (lf 16980074669) (lf 16980074669)) (node (lf 14564368585) (lf 140753059438696) (lf 14564368585) (lf 14564368585)) (node (lf 64328208916533) (lf 1044942876427747396) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 1153022671085568042) (lf 10000343173)) (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 112162668904506) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 765699906978791436) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3309875) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380184383522) (lf 1134990677303001112) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912858300559) (lf 131955220676686) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080992018976014504) (lf 6125057700878335901710) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 88520417992845) (lf 3211625) (lf 88520417992845) (lf 88520417992845)) (node (lf 16308986035) (lf 927853678659469340) (lf 16308986035) (lf 16308986035)) (node (lf 64327135043605) (lf 17181597856) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 828752502127525924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573011789929414664) (lf 11544059948) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325179) (lf 927833887450071080) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 720654014831771656) (lf 1810587) (lf 1810587)) (node (lf 2023667) (lf 6272640672762163413028) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10134560903) (lf 3293455) (lf 9002947954557074407474) (lf 10134560903)) (node (lf 125905692598437) (lf 9664102416) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 927853678659469376) (lf 7181295691) (lf 7181295691)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3473729) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417387) (lf 9371900836136794882072) (lf 1417387) (lf 1417387)) (node (lf 62127843434569) (lf 950336496316022792) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722712141) (lf 8781695092272004923406) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416606375) (lf 1144030862041055260) (lf 12416606375) (lf 12416606375)) (node (lf 974937) (lf 950360687853895722) (lf 974937) (lf 974937)) (node (lf 1657386792662171728) (lf 1071947981517602854) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119309428072601) (lf 131948912074816) (lf 119309428072601) (lf 119309428072601)) (node (lf 1614019) (lf 11543150636) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 1062937482117349384) (lf 8389369941) (lf 8389369941)) (node (lf 17114816699) (lf 7231925407792333471780) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 90119) (lf 2089087) (lf 8707908128071660404772) (lf 90119)) (node (lf 12550627467) (lf 1080980466318344259) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 12482723892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 8707800055974254477374) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 7822338331533634011208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270731) (lf 3457359) (lf 43431850270731) (lf 43431850270731)) (node (lf 1564839) (lf 11274616860) (lf 1564839) (lf 1564839)) (node (lf 123709085573321) (lf 1098994316951322636) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091621) (lf 1153011674492731412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 954849988058808350) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 140751649833016) (lf 2023623) (lf 2023623)) (node (lf 16577896691) (lf 936849888300892216) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 141304358904033) (lf 1153035864956862502) (lf 1089541)) (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 16912449588) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 6789041407241773760524) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3326247) (lf 1153051262549065832) (lf 110512261243017)) (node (lf 12416524453) (lf 7822176175558769311768) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 113263388508236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960214593576) (lf 6124985643284297842702) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600770206283894702214) (lf 3408225) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11611218065) (lf 123151745286172) (lf 11611218065) (lf 11611218065)) (node (lf 8855378520966094717072) (lf 122606687879206) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826572574827) (lf 8707745989688981749780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893331) (lf 138546786885660) (lf 10268893331) (lf 10268893331)) (node (lf 16912957612) (lf 131951999451166) (lf 16912957612) (lf 16912957612)) (node (lf 14564270233) (lf 140753327874156) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 1062963872007028816) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 1153035865225297962) (lf 11074117765)) (node (lf 1351843) (lf 711647910256951312) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 116560715481146) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 882793497290637324) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3506485) (lf 10403045515) (lf 10403045515)) (node (lf 12550774955) (lf 954846689523925016) (lf 12550774955) (lf 12550774955)) (node (lf 131405532684431) (lf 131955623329876) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742763) (lf 1153011674090078222) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715087) (lf 3195245) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579221) (lf 13690830876) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 950357388916310052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194319) (lf 1044925284241702948) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520954929301) (lf 1335348) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564831) (lf 11274813480) (lf 1564831) (lf 1564831)) (node (lf 2056403) (lf 6124985639985762959368) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8707610890496253411364) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3440913) (lf 1153051258925187122) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 918813493921579024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1135019264605519936) (lf 13758980235) (lf 13758980235)) (node (lf 15906709733) (lf 6789149493632830849036) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 138548666662936) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 950373879711924232) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930637) (lf 765699907515662356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403094675) (lf 3277173) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 16107044892) (lf 16577454265) (lf 16577454265)) (node (lf 679959) (lf 1044951123436044330) (lf 679959) (lf 679959)) (node (lf 16175194349) (lf 828755800662409258) (lf 16175194349) (lf 16175194349))) (node (node (lf 7969822190145161576596) (lf 548928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 46734412161093) (lf 102266124582956) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 6567779555349635563528) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 8781451909986754379812) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 9003083054849314373668) (lf 1204357)) (node (lf 1279072873654468628) (lf 15033720928) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 918844280247222324) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457315920) (lf 7674701293364533772296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499207) (lf 3522847) (lf 1153051259730493502) (lf 110510650499207)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323595) (lf 9298077857433082495048) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 8707718963693170966540) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3375445) (lf 9731956875) (lf 9731956875)) (node (lf 1958079) (lf 112155286732828) (lf 1958079) (lf 1958079)) (node (lf 123709085573265) (lf 950352989393338382) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057627309) (lf 6789203541226405904404) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83572884127876) (lf 1597475) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325107) (lf 7600959365160463040542) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 950373883738456132) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 140749837697080) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 141304291786976) (lf 6789203553321033809962) (lf 4630585349)) (node (lf 123705863954585) (lf 7822104113566684741648) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 927843783054721082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183))) (node (node (lf 7379454317793297612932) (lf 3260715) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 765699907113009166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 131952939434128) (lf 918844280247222300) (lf 131952939434128) (lf 131952939434128)) (node (lf 696403) (lf 122607493185586) (lf 696403) (lf 696403)) (node (lf 69826438324303) (lf 1153049057888632852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546515) (lf 10603487262) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 94569274638376) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 720652915320127496) (lf 1007691) (lf 1007691)) (node (lf 138554908754132) (lf 1071984265401319528) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 13221798021) (lf 3293449) (lf 1153055656434892842) (lf 13221798021)) (node (lf 1351717) (lf 86871082516496) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 9372026955618059157562) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 1071944681640542220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 109961363914776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 139652204838996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 6789167509130851991566) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 3162479) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 1008919572671741980) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1098994318561935396) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911055) (lf 140748495519780) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 12482723875) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 113260972589096) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 1153002877594271752) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 6567806592340562624548) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40133315338247) (lf 3277077) (lf 8707746009480191049784) (lf 40133315338247)) (node (lf 1324080283297005574) (lf 9664200720) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8634004080183119200394) (lf 13825065024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443613413) (lf 7010528436916257636364) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3293509) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 900806791724777500) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192781) (lf 950340894631034892) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792233005) (lf 882793497827508244) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 6862945487022662680606) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 974871) (lf 140751649718314) (lf 974871) (lf 974871)) (node (lf 16175194321) (lf 1062942981286101034) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1153011673687425032) (lf 14832804045) (lf 14832804045)) (node (lf 1711436585663037532) (lf 7674674287159932289060) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204359) (lf 141304358953151) (lf 8560090982201348735014) (lf 1204359)) (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 13690830900) (lf 15503794375) (lf 15503794375)) (node (lf 123709622460577) (lf 8707800026287440527368) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432581) (lf 3260709) (lf 1153051260133146692) (lf 84122371432581)) (node (lf 57727112224777) (lf 756688302966538264) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 116561655005256) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3490133) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583311) (lf 139646432870428) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353741) (lf 950367283447365652) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 1153019371074240532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116558232961156) (lf 9664225296) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845856947) (lf 8265060166213724373022) (lf 16845856947) (lf 16845856947)) (node (lf 6510288969) (lf 140752455237700) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 1071961175657136190) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 7231952432688632627242) (lf 2483200005)) (node (lf 123156108132504) (lf 711647907975233552) (lf 123156108132504) (lf 123156108132504)) (node (lf 128106595147973) (lf 7600959380553625829434) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 9002677717688710758412) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3162419) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 954846689523826712) (lf 128105521160329) (lf 128105521160329)) (node (lf 100948774286038799349235726) (lf 8855392031758801862734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080992019110461608) (lf 936836692953399310) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1225023080250851340) (lf 3228003) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11289920812058490978322) (lf 1080973869248479260) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728707) (lf 129756533358700) (lf 1728707) (lf 1728707)) (node (lf 13503521126143666995278) (lf 1153055654958497812) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (node (lf 1432179870104240158) (lf 837761893963087912) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1827037) (lf 7010393326728413020168) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1099008062188847212) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 1153022671622438962) (lf 2617319431)) (node (lf 88255274414894044227608610) (lf 8855193839290336739344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560262142083443769480) (lf 927851479636181056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 6567779557548658819084) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932939) (lf 3350935) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 7822347312344609701912) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 138554572243056) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 8781532962685419290638) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715081) (lf 3342703) (lf 10805715081) (lf 10805715081)) (node (lf 64324987297813) (lf 1008922871206674460) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 950352991003951142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 882796797167697958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 112161125400640) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028280) (lf 138549740404776) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321741) (lf 828750301493657608) (lf 6510321741) (lf 6510321741)) (node (lf 16980599019) (lf 8560054952304818077732) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40133852209157) (lf 3424537) (lf 9002947957855609290808) (lf 40133852209157)) (node (lf 1324114368157466630) (lf 8855337954478412857360) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 42336231399437) (lf 1144030862041055296) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 1153014972490792972) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3424585) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611185293) (lf 1080950779503951900) (lf 11611185293) (lf 11611185293)) (node (lf 53331750363153) (lf 950357387305697292) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016824868412175078228012) (lf 1071944682177413140) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989973884518550) (lf 94568603549726) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2023641) (lf 1062965522482430002) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 828760198708920370) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959660571) (lf 13690830883) (lf 3959660571) (lf 3959660571)) (node (lf 112713432342661) (lf 113261241024556) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 6789167505832317108232) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 9002839860469435924516) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 90117) (lf 16980549853) (lf 8707800041680603316260) (lf 90117)) (node (lf 10671579275) (lf 13825065027) (lf 10671579275) (lf 10671579275)) (node (lf 125908377182341) (lf 131952938975276) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 8707664918298619166728) (lf 2089183) (lf 2089183))) (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 9003074058645175894072) (lf 79790579942186610048679940)) (node (lf 1368199) (lf 112159850332176) (lf 1368199) (lf 1368199)) (node (lf 100344827939109294114947140) (lf 16912449600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3359055) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564843) (lf 927833887449874460) (lf 1564843) (lf 1564843)) (node (lf 123709085573325) (lf 1044951121422778380) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127639757) (lf 6789140490831622602772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953443865) (lf 102265185058846) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827015) (lf 1062965522885083192) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 1098976176351641650) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 8560172046994641551398) (lf 1335443)) (node (lf 105014166282395) (lf 17046683683) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 1144030862041055284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191840) (lf 1153051256106614792) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 92919001391241) (lf 3227943) (lf 1153051260938453072) (lf 92919001391241)) (node (lf 11342766217) (lf 10200776728) (lf 11342766217) (lf 11342766217)) (node (lf 121509793800333) (lf 139651399532616) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 1153052355886694412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 3539291) (lf 10671480967) (lf 10671480967)) (node (lf 1384593) (lf 112155286831132) (lf 1384593) (lf 1384593)) (node (lf 132505178546321) (lf 116009483894820) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298226494919463764140) (lf 1153022669609173012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910023) (lf 1335324) (lf 1677910023) (lf 1677910023)) (node (lf 1523884) (lf 113260301500446) (lf 1523884) (lf 1523884)) (node (lf 14564368537) (lf 1099008065611399276) (lf 14564368537) (lf 14564368537)) (node (lf 13724936101522781798452) (lf 1062957274937262148) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 319523) (lf 1008885487810871312) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 8265069188806141919290) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892547) (lf 801728703997820940) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3326259) (lf 10403029131) (lf 10403029131)) (node (lf 10994736873683535806474) (lf 837753097870065688) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 138552290541646) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 6567779558648170446862) (lf 1925227) (lf 1925227))) (node (node (lf 9731956877) (lf 3309929) (lf 9731956877) (lf 9731956877)) (node (lf 16308920467) (lf 954875276826345500) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 17181696160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 855774099891798052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 13087637548) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819325087) (lf 954855485616947240) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 6567788577942053109796) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3326223) (lf 9003056040948131495986) (lf 11208302727)) (node (lf 125905692565637) (lf 837748699823554576) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214667) (lf 1008918473160097856) (lf 5302214667) (lf 5302214667)) (node (lf 7852564549) (lf 8707601870102859120652) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 8855446045267516456984) (lf 11611234445) (lf 11611234445)) (node (lf 44535523123217) (lf 1004379691844468744) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792478765) (lf 1153051256509267982) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 1080987063388209180) (lf 12416606359) (lf 12416606359)) (node (lf 729111) (lf 950363986388828202) (lf 729111) (lf 729111)) (node (lf 1657386792662138960) (lf 1098969579281874982) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119309428007049) (lf 131954482479168) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 7379535393577343860780) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 1098966279136378888) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 7674647265562168016932) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69827243663423) (lf 1153049058962374692) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 14227767331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670170696942895236) (lf 112155286831156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 8707691939896383438856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209030) (lf 3440927) (lf 8781587032269226901566) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 9371873810140984098832) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 8265060189303468556360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257863) (lf 8781478918390379118604) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 3490127) (lf 43432789811215) (lf 43432789811215)) (node (lf 1368207) (lf 1134999473395925020) (lf 1368207) (lf 1368207)) (node (lf 132505178595529) (lf 140746884276236) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823949) (lf 8560036929110215540756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840616371656237060) (lf 3473791) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638576115755) (lf 1008893184392560670) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 140752455139384) (lf 1630359) (lf 1630359)) (node (lf 16846332147) (lf 1044936279357980728) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 872488965) (lf 141304224686305) (lf 8781695105466144456742) (lf 872488965)) (node (lf 8191210140627843072142) (lf 1144052856904466556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 17046683700) (lf 57729259970569) (lf 57729259970569)) (node (lf 876645) (lf 8781289767206029213708) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 3162411) (lf 1153052362060709992) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 92369177608216) (lf 11342749833) (lf 11342749833)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 1153002877996924942) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (node (lf 16174653609) (lf 524316) (lf 16174653609) (lf 16174653609)) (node (lf 8855446076609906966672) (lf 116009886548010) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826572574823) (lf 1153029266679037972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671562903) (lf 138546787147804) (lf 10671562903) (lf 10671562903)) (node (lf 16912957612) (lf 9372026940224896368670) (lf 16912957612) (lf 16912957612)) (node (lf 761931) (lf 140753863868499) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 1098992669026058320) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 1153049059365027882) (lf 13221601413)) (node (lf 1368227) (lf 7526983229984559317008) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 8855446063959214129210) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925283) (lf 936836692819181580) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3522869) (lf 13624270987) (lf 13624270987)) (node (lf 129205167038635) (lf 1080947480969347096) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 9298239993616737894484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 7674593210272011567118) (lf 7449960491) (lf 7449960491))) (node (node (lf 14026940559) (lf 3244397) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864371) (lf 1135019264605519900) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 1004400584444756004) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718443) (lf 1062939682751217700) (lf 17114718443) (lf 17114718443))) (node (node (lf 84122774184073) (lf 548916) (lf 84122774184073) (lf 84122774184073)) (node (lf 2089151) (lf 1144006672785080360) (lf 2089151) (lf 2089151)) (node (lf 1728667) (lf 7674512142180183867400) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 8781397866791225835556) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 9003083062545895768114) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 927820693310537744) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772278987) (lf 954876376337989696) (lf 15772278987) (lf 15772278987)) (node (lf 16443580645) (lf 1153012773467504652) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098442) (lf 3195205) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234445) (lf 139648178307096) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 1004417075240370184) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 801728704534691860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 16912449564) (lf 12416508055) (lf 12416508055)) (node (lf 778263) (lf 1062965521945559082) (lf 778263) (lf 778263)) (node (lf 141303419363561) (lf 882798996190953514) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822186296669536392) (lf 1597504) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 55530505183301) (lf 11543248940) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 6789140484234552836104) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756268) (lf 9002812838871671652388) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1335429) (lf 14093884494345342271550) (lf 1153055656032239652) (lf 1335429)) (node (lf 1279072873654468620) (lf 15033172035) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 6912860231) (lf 954873077803057204) (lf 6912860231) (lf 6912860231)) (node (lf 141302345474257) (lf 1153025967338799112) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325703) (lf 3178789) (lf 1153052359242137662) (lf 92919001325703)) (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 8265069196502723313736) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 1153025967607234572) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3391829) (lf 9731956871) (lf 9731956871)) (node (lf 1958031) (lf 113254932578332) (lf 1958031) (lf 1958031)) (node (lf 123709085556937) (lf 116009215361044) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590605) (lf 7674647256766074994708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954846693886673028) (lf 89619861864464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325099) (lf 8265042151815214858270) (lf 12819325099) (lf 12819325099)) (node (lf 6510288981) (lf 1062965523690389572) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 882809991307231294) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 141304157569248) (lf 8707664936990316838954) (lf 1409392645)) (node (lf 123705863954577) (lf 8264825971336519286800) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877768) (lf 1008908577555349562) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106994141370981130044981282) (lf 6567707499954620760076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3309867) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524425) (lf 83567179104280) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898083468) (lf 138552156323916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108474212521) (lf 801728704132038670) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 942163) (lf 122607895838776) (lf 942163) (lf 942163)) (node (lf 69826438291535) (lf 9003074038853966594068) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237139) (lf 10940039198) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 918826688061014056) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 6051162634893771505672) (lf 614427) (lf 614427)) (node (lf 134706416615636) (lf 1099005863165591656) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 7231952437086679138354) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 7600815242275805528080) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 138550948364346) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 1098966279404814348) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3211583) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 131956428636256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 1153014972625010702) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715085) (lf 3211631) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1080977167783411740) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1099000915631702052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718415) (lf 765703206855852070) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954912905) (lf 12483584058) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028280) (lf 116559507521576) (lf 175926223028280) (lf 175926223028280)) (node (lf 9224371956932425629850) (lf 738678308946083848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833403) (lf 6789167521225479897124) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852209159) (lf 3293461) (lf 9002893914660080746552) (lf 40133852209159)) (node (lf 1324114368224616482) (lf 7527172381168909221904) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1679437) (lf 1008922871206674496) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 7674611223571009454092) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417357) (lf 918821190502694940) (lf 1417357) (lf 1417357)) (node (lf 53331750395921) (lf 87970326142988) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623630630988) (lf 936836693356052500) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 756691603112132638) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777875) (lf 140752455024682) (lf 1777875) (lf 1777875)) (node (lf 16175177961) (lf 1071950180540858410) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080612379) (lf 13423108168) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115943859833552900) (lf 7822338316140471222316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 6567788562548890320904) (lf 16980353237) (lf 16980353237)) (node (lf 17249050875) (lf 8560118002699601379364) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 1335431) (lf 9445881521099734106334) (lf 9002812839971183280166) (lf 1335431)) (node (lf 10551960965571011592206) (lf 16107044931) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 954876376337989684) (lf 13490512007) (lf 13490512007)) (node (lf 141302345441441) (lf 8781587002582412951560) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 110510650499205) (lf 3309861) (lf 1153052359644790852) (lf 110510650499205)) (node (lf 57728185999369) (lf 900803493189877784) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 8855446071655795523656) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454227529) (lf 1153035863212032012) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892722831) (lf 3539285) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176328683662) (lf 102258876825628) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556881) (lf 1062965520469164052) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167116) (lf 7231952420594004721684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116558434312324) (lf 13087408144) (lf 116558434312324) (lf 116558434312324)) (node (lf 12550758555) (lf 8855355976573503766558) (lf 12550758555) (lf 12550758555)) (node (lf 6510288921) (lf 1062965524495695952) (lf 6510288921) (lf 6510288921)) (node (lf 68727329300565) (lf 1098982773421408318) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 8560118005998136262698) (lf 4630683653)) (node (lf 123156108132496) (lf 756683904920027152) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 8265042167208377647162) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 1153002877862707212) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3195187) (lf 2885787659) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 1008889885857579032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 1062937482520002574) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1225023080250851336) (lf 3309923) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 92487031319405306755432466) (lf 13422362652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 129757338665068) (lf 1990867) (lf 1990867)) (node (lf 140203907735787) (lf 747687708834709540) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 954857684640038947) (lf 1253401) (lf 1253401)) (node (lf 1432213954964701214) (lf 102265856147496) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1810643) (lf 7674476113383164837896) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 140753327358060) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 1153025970157371442) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 92368640737296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 1008916274136809536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 6789140486433576091660) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559941) (lf 3375425) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 113259898847256) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 139654083887216) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 8560226076996030562318) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 3375473) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716797751741530132) (lf 1080980466318344220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002017000365523092) (lf 1062965521677123622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 936839992696242214) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007061) (lf 112155286855744) (lf 119309428007061) (lf 119309428007061)) (node (lf 21475369016) (lf 139649252048936) (lf 21475369016) (lf 21475369016)) (node (lf 8389402717) (lf 882793497022201864) (lf 8389402717) (lf 8389402717)) (node (lf 16980598971) (lf 9002776810074652622884) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 1153035866164822072) (lf 22541666230281)) (node (lf 1384615) (lf 109960827043856) (lf 1384615) (lf 1384615)) (node (lf 59928820162629) (lf 1080987063388209216) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 6789203536828359393292) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3375437) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906218149) (lf 10603446300) (lf 15906218149) (lf 15906218149)) (node (lf 62127843385361) (lf 882782498349154316) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623227781164) (lf 1098966279941685268) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 15944596496389) (lf 3416479) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 954849988058710046) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 1062972119552196658) (lf 1777815) (lf 1777815)) (node (lf 17248952553) (lf 936846589766008882) (lf 17248952553) (lf 17248952553))) (node (node (lf 2080595987) (lf 13690830915) (lf 2080595987) (lf 2080595987)) (node (lf 125908377215173) (lf 8855392013067104190508) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 7674611221371986198536) (lf 1040479) (lf 1040479)) (node (lf 17249050869) (lf 1153022670682914852) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 155653) (lf 16980484317) (lf 9002947946860493013028) (lf 155653)) (node (lf 12550660251) (lf 13826023502) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172896167502018) (lf 138550008840236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 9002812823478508863496) (lf 1826975) (lf 1826975))) (node (node (lf 79791760533807327459983364) (lf 3522845) (lf 1153051259327840312) (lf 79791760533807327459983364)) (node (lf 1892519) (lf 8265069165716397735952) (lf 1892519) (lf 1892519)) (node (lf 100344237589254090412032012) (lf 17046683712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 7674674273965792755724) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3408207) (lf 1171471) (lf 1171471)) (node (lf 1400975) (lf 1008898681950502940) (lf 1400975) (lf 1400975)) (node (lf 132505178595533) (lf 1062926485121818636) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639725) (lf 8707601874500905631764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 900806791725056030) (lf 12416524441) (lf 12416524441)) (node (lf 2023647) (lf 1062972119954849848) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 140749435043890) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 141304359002353) (lf 8781532975879558823974) (lf 1597587)) (node (lf 8191075032088930599054) (lf 17046986878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 15033172020) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005126304) (lf 1153052355618258952) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110511187435657) (lf 3260711) (lf 1153052360450097232) (lf 110511187435657)) (node (lf 15637749927) (lf 86871619387416) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 8265069198701746569292) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 1153055654421626892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 1974441) (lf 113254932676636) (lf 1974441) (lf 1974441)) (node (lf 132506252353681) (lf 122606553661476) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007367613317292) (lf 1153025968144105492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080563219) (lf 548892) (lf 2080563219) (lf 2080563219)) (node (lf 16912957612) (lf 116558836432926) (lf 16912957612) (lf 16912957612)) (node (lf 15101272265) (lf 1099008066416705644) (lf 15101272265) (lf 15101272265)) (node (lf 112434676543674628493180980) (lf 1098986071956291652) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 1153029268155433002) (lf 13221568645)) (node (lf 352291) (lf 1080943082922541072) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 8855364999165921312826) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892515) (lf 828750301762093068) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3391797) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 102264782405656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 139651802185806) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976939) (lf 6789140487533087719438) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 3342697) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376418857106) (lf 1008918473160097820) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 950350791846445092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194343) (lf 882795697656070180) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573028832560988168) (lf 10939269172) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325179) (lf 1008898681950699560) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 8781289765007005958152) (lf 2056415) (lf 2056415)) (node (lf 2089207) (lf 6789149506826970382372) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355786375) (lf 3375377) (lf 1153049059901898802) (lf 13355786375)) (node (lf 774711505958748292) (lf 102264245534736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893214411) (lf 1080976068271767616) (lf 13893214411) (lf 13893214411)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192783) (lf 950349690455752712) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930661) (lf 738678309751390228) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 16577405107) (lf 15033171996) (lf 16577405107) (lf 16577405107)) (node (lf 680007) (lf 950367284923760682) (lf 680007) (lf 680007)) (node (lf 1657386792527921232) (lf 140748629737510) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6789122479188201341064) (lf 524323) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663171) (lf 7527109346167288709164) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 140748226887688) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 8560090981101837107236) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1106053) (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 1106053)) (node (lf 1279038238836817932) (lf 14227767363) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 116553870213172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 9002839845076273135624) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605869320014209028) (lf 3473695) (lf 1153035866567475262) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 116557896908816) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 8855355999663247949896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257831) (lf 9002839847275296391180) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593089371192508422) (lf 3539279) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1958055) (lf 1144006672784883740) (lf 1958055) (lf 1958055)) (node (lf 114912858284177) (lf 140751649472524) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104396091597) (lf 6789167512429386874900) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 1080950779504230430) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023575) (lf 140750239719486) (lf 2023575) (lf 2023575)) (node (lf 16443662515) (lf 1062950677867495480) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 141304291885296) (lf 1153051258119880742) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 684626312492679184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 900822184887844922) (lf 57729796874249) (lf 57729796874249)) (node (lf 942181) (lf 1152999579327774732) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 15637749925) (lf 6862963498122637312024) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 738678309348737038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9346855575561) (lf 3473761) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174653585) (lf 138546787123228) (lf 16174653585) (lf 16174653585)) (node (lf 8855446076609906933904) (lf 122606956314666) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856897103) (lf 9002947938064399990804) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268893319) (lf 954849988058570782) (lf 10268893319) (lf 10268893319)) (node (lf 2064556) (lf 138549069316126) (lf 2064556) (lf 2064556)) (node (lf 1007709) (lf 140753864646772) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 140751448309840) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 9003074050948594499626) (lf 11074183301)) (node (lf 1400995) (lf 7600770206279531741200) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 123157785346106) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990851) (lf 1044923083876270092) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3359035) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 10201071640) (lf 12550758539) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 9372026969911710318676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 8560036925811680657422) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3309933) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 1144026463994478620) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 950360687451242532) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040943823) (lf 1071946882005975076) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954929289) (lf 1597492) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (node (lf 8389615723) (lf 9002758795676143108132) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1122313) (lf 3490065) (lf 1153055656971763762) (lf 1122313)) (node (lf 1026915284114751620) (lf 1008885487811166224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 1008919572671742016) (lf 13893197963) (lf 13893197963)) (node (lf 15638241477) (lf 6567806579146423091212) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 3227973) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417381) (lf 756691601501437980) (lf 1417381) (lf 1417381)) (node (lf 62127843418185) (lf 1062965519663857672) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 828750302298963988) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 16577405095) (lf 17046683676) (lf 16577405095) (lf 16577405095)) (node (lf 974919) (lf 1071972721200316458) (lf 974919) (lf 974919)) (node (lf 16175194345) (lf 936842191719497770) (lf 16175194345) (lf 16175194345))) (node (node (lf 7969822190145161576584) (lf 138549404860480) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115943860034904130) (lf 7527172396562072010796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305037) (lf 7674584199774221926408) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756252) (lf 1153019372147982372) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 6789167522324991524902) (lf 1597573)) (node (lf 10478164980977407000588) (lf 15033983072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302181895) (lf 13422362676) (lf 5302181895) (lf 5302181895)) (node (lf 123709890896033) (lf 7674728314962298044424) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110511187370119) (lf 3195173) (lf 1153035866970128452) (lf 110511187370119)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 8855365006862502707272) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 1153029266142167052) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3424597) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419495) (lf 426012) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579145) (lf 122606285127700) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590573) (lf 8707664924895688933396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116558434312338) (lf 9663963152) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550824107) (lf 8855337962174994251806) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 1098994320709419076) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 1044939577892864062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 9002812842170206535722) (lf 2483134469)) (node (lf 123705863905425) (lf 8855121781696298680336) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485861384) (lf 1080966172667019322) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 6789068428839538032652) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3326251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637881001) (lf 900803493190074392) (lf 15637881001) (lf 15637881001)) (node (lf 61028331806735) (lf 139651667968076) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789159081) (lf 828750301896310798) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11289668610479358230546) (lf 954873077803057180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 679955) (lf 122608298491966) (lf 679955) (lf 679955)) (node (lf 110621361578709332567834702) (lf 1153051256911921172) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671546503) (lf 10603749406) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 954855485616848936) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 6272523563778688778248) (lf 1007643) (lf 1007643)) (node (lf 1135041812513980628) (lf 140753058922600) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1105927) (lf 3178765) (lf 8707691962986127622194) (lf 1105927)) (node (lf 55528357437477) (lf 7822176171160722800656) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560226109437932765320) (lf 139650460008506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 140748226920460) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3244351) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 8855355973274968883224) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 138553498501216) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 9002812826777043746830) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817677) (lf 3244399) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864357) (lf 13825064988) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 140751649669156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 801732003874881574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715631349909) (lf 13087752250) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028280) (lf 123156577386536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810525) (lf 747685508200841224) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 7010528450110397169700) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13745036271621) (lf 3375385) (lf 1153029269094957112) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 7822320286348798918672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921925) (lf 1080980466318344256) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676901) (lf 8560054939110678544396) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3375433) (lf 112709673787525) (lf 112709673787525)) (node (lf 1941677) (lf 954849988058529820) (lf 1941677) (lf 1941677)) (node (lf 62127843418129) (lf 950350790235832332) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630956) (lf 1044923084413141012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 92369580261406) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827033) (lf 950360688390766642) (lf 1827033) (lf 1827033)) (node (lf 17248952557) (lf 1098971778305130538) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946378259) (lf 13423370312) (lf 1946378259) (lf 1946378259)) (node (lf 117111747322053) (lf 112161729380396) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 7674593206973476683784) (lf 16980353229) (lf 16980353229)) (node (lf 16980599029) (lf 8707691955289546227748) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 7674674288259443916838) (lf 1597575)) (node (lf 10551960982613777399830) (lf 16107724912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 13825065012) (lf 15503843527) (lf 15503843527)) (node (lf 141302345375905) (lf 9002947931467330224136) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 92919001325701) (lf 3326245) (lf 9003056057440805912656) (lf 92919001325701)) (node (lf 11342766245) (lf 918817891967795224) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 123158724870216) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129453998121) (lf 1153049057351761932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3359067) (lf 10671480971) (lf 10671480971)) (node (lf 1417385) (lf 1008908577555300380) (lf 1417385) (lf 1417385)) (node (lf 132505178579089) (lf 1098994317488193556) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167084) (lf 7674674278363839266836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 16845856939) (lf 112160789856286) (lf 16845856939) (lf 16845856939)) (node (lf 5973286937) (lf 140751650029648) (lf 5973286937) (lf 5973286937)) (node (lf 68727329300533) (lf 140750240350270) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 8707691958588081111082) (lf 4630814725)) (node (lf 1008894837821472912) (lf 900799095143366672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035271) (lf 8855337977568157040698) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 738678309214519308) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3227955) (lf 5033271307) (lf 5033271307)) (node (lf 32438613270539) (lf 1080947480969248792) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929432590) (lf 8855446074954330406990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1049465172316979368) (lf 1098966279539032078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023080250834952) (lf 3342691) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11289920815357025861650) (lf 1135017065582231580) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 134154579869812) (lf 1728659) (lf 1728659)) (node (lf 132507192090831) (lf 765702107344224292) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 954857684640227372) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 9371783751342576058408) (lf 1564859) (lf 1564859)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 140753461575790) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 8707746006181656166450) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 6862963493724590800912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1080973869248479296) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 7010501415318493364236) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3408193) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351139264859242508) (lf 8855392002071987912728) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 44535523155985) (lf 139654889193596) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224444023324234301610) (lf 8781587005880947834894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026940553) (lf 3408241) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 14227767324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 729171) (lf 140752454991910) (lf 729171) (lf 729171)) (node (lf 62129856913489) (lf 1044926383753330726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715631349897) (lf 113260637044800) (lf 101715631349897) (lf 101715631349897)) (node (lf 1597507) (lf 918828887084269612) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 936836692550746120) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 1153014974101405732) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 8707908139066776682552) (lf 40133852274697)) (node (lf 11342766215) (lf 7600977371862391160848) (lf 11342766215) (lf 11342766215)) (node (lf 44535388872717) (lf 15033172032) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041038983332) (lf 8707664920497642422284) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1134993975837704220) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 950367282910494732) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 140748226986004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 10603626526) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728711) (lf 1098994319501459506) (lf 1728711) (lf 1728711)) (node (lf 16175145169) (lf 1044932980823097394) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080595979) (lf 13691805772) (lf 2080595979) (lf 2080595979)) (node (lf 117111478853765) (lf 116559775957036) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 1153014972222357512) (lf 778271) (lf 778271)) (node (lf 17249050861) (lf 8707718976887310499876) (lf 17249050861) (lf 17249050861)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131228) (lf 1153035864822644772) (lf 548869)) (node (lf 12550627475) (lf 1080980466318344227) (lf 12550627475) (lf 12550627475)) (node (lf 7822338331541218279556) (lf 139649520484396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 1153019370268934152) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 1153055657374416952) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 8855364976076177129488) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 7600977402648716738632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 3440975) (lf 17043571204107) (lf 17043571204107)) (node (lf 1958059) (lf 1080956277062172700) (lf 1958059) (lf 1958059)) (node (lf 114912858316945) (lf 1062965519932293132) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307900154029) (lf 9002749779680795328532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416516248) (lf 918821190502973470) (lf 12416516248) (lf 12416516248)) (node (lf 1826967) (lf 1098994319904112696) (lf 1826967) (lf 1826967)) (node (lf 7986896947) (lf 882806692772347960) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 7158066364012550996100) (lf 141304359002337) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 16107044916) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397715736690848) (lf 1153055654153191432) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110512261177481) (lf 3309863) (lf 1153055658985029712) (lf 110512261177481)) (node (lf 128105521160359) (lf 756688303771942936) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 8855365009061525962828) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282160193960348811304) (lf 720657313769357326) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892837519) (lf 3375457) (lf 13892837519) (lf 13892837519)) (node (lf 1974417) (lf 116553870213148) (lf 1974417) (lf 1974417)) (node (lf 8855446076609906966728) (lf 116009618112550) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 2080563207) (lf 1597468) (lf 2080563207) (lf 2080563207)) (node (lf 2064570) (lf 123155906297886) (lf 2064570) (lf 2064570)) (node (lf 15101272217) (lf 140753327775852) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101521842143284) (lf 140750643003460) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 8707800044979138199594) (lf 10000375941)) (node (lf 417827) (lf 9663905808) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 113262180548666) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 855771899526365196) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3424565) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 918817891968090136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 123159530176596) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742795) (lf 9002749776382260445198) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697059465) (lf 3178861) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 1080976068271767580) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 950352990869733412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114734831) (lf 936838893184614436) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573028832560971784) (lf 426019) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200551866527) (lf 1080956277062369320) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728715) (lf 720657313366704136) (lf 1728715) (lf 1728715)) (node (lf 2023655) (lf 7674593222366639472676) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10134610055) (lf 3408145) (lf 9003074055346641010738) (lf 10134610055)) (node (lf 1026915284316102818) (lf 900799095143661584) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15772262603) (lf 13690830912) (lf 15772262603) (lf 15772262603)) (node (lf 6778560549) (lf 1153011673955860492) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 131951596797976) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 950352988990685192) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722662989) (lf 747685509006147604) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 1144037459110920220) (lf 12819308711) (lf 12819308711)) (node (lf 974931) (lf 950373881993625642) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 801734202898137130) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7969714099905612644488) (lf 1335360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 8264979109117012951084) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 6272631650169745866760) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 8707664933691781955620) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 14093884496544902398014) (lf 1153051257985663012) (lf 1138821)) (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 524340) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432583) (lf 3490079) (lf 1153049060707205182) (lf 84122371432583)) (node (lf 31338833174537) (lf 8855446040869469945872) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 1153022669072302092) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3244369) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564815) (lf 11543085084) (lf 1564815) (lf 1564815)) (node (lf 132506252353743) (lf 140752454778892) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091565) (lf 1153014973027663892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 10603724830) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002143725928598) (lf 140752455188542) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880243) (lf 1098979474886524984) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 141304291885280) (lf 9003083055948826001446) (lf 2483101701)) (node (lf 88521357598865) (lf 7526956208386795044880) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877828) (lf 918836583665762362) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876647) (lf 720657313635139596) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3244331) (lf 1153055660864077932) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 7379472332187444281368) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608430249) (lf 747685508603494414) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174620817) (lf 139646432968732) (lf 16174620817) (lf 16174620817)) (node (lf 8855446076609772716176) (lf 116010423418930) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 69826572574799) (lf 1153035863748902932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253527) (lf 954849988058832926) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 139648580960286) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 140753864745076) (lf 761883) (lf 761883)) (node (lf 138554908754148) (lf 1062977066146562152) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 1153051258388316202) (lf 13221666949)) (node (lf 1466531) (lf 8264852992934283558928) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 131953878499386) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990819) (lf 1062937482385784844) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3391803) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 7822320290746845429784) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 138552693194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 8781397854696597929998) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940489) (lf 3342701) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 954876376337989660) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 1062972118612672548) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114718439) (lf 1098968479770247204) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349911) (lf 102265520652346) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 112161460944936) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 9002677715489687502856) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 1153012775078117412) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13745036271623) (lf 3522833) (lf 1153025970560024632) (lf 13745036271623)) (node (lf 1368103) (lf 1080943082922835984) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 1080977167783411776) (lf 15772246155) (lf 15772246155)) (node (lf 15638241445) (lf 6789167508031340363788) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098436) (lf 3260741) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611185293) (lf 86865713807388) (lf 11611185293) (lf 11611185293)) (node (lf 44535388905489) (lf 140752454746120) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429645) (lf 855771900063236116) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 1144052852273938460) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 581655) (lf 1098994318964588586) (lf 581655) (lf 581655)) (node (lf 17248952559) (lf 1044928582776586282) (lf 17248952559) (lf 17248952559))) (node (node (lf 7969822190145161560200) (lf 918844288233209928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 8707601867903835865096) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690716) (lf 7231952429390097743908) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1138823) (lf 141304358985967) (lf 1153014974235623462) (lf 1138823)) (node (lf 1279072873654419468) (lf 16107044899) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893181639) (lf 1080976068271767604) (lf 13893181639) (lf 13893181639)) (node (lf 141302345441489) (lf 8560226073697495678984) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110512261111943) (lf 3227941) (lf 9003074065242245660740) (lf 110512261111943)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 113263120072776) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 8707800028486463782924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671497359) (lf 3473749) (lf 10671497359) (lf 10671497359)) (node (lf 16040386703) (lf 138546787024924) (lf 16040386703) (lf 16040386703)) (node (lf 114912724066449) (lf 950352989795991572) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307497500845) (lf 9002812830075578630164) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954846693886673028) (lf 10939924496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824091) (lf 109961766567966) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 140751649931332) (lf 5973385241) (lf 5973385241)) (node (lf 68727329415253) (lf 1062953976402378814) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1153019372550635562) (lf 4630618117)) (node (lf 88521290481808) (lf 83572547584016) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912455614661) (lf 12482773050) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3391789) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 918817891967991832) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465414) (lf 8265096221399022469198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461640) (lf 855771899660582926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389073414974177288) (lf 3195235) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289920815357093109794) (lf 1008916274136809500) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1745107) (lf 116012436684880) (lf 1745107) (lf 1745107)) (node (lf 13503584177088541573222) (lf 1153052356423565332) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302679) (lf 13087522846) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 11274715176) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 6789032397843495747592) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 138554908639444) (lf 1071986464424575084) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 9002839868166017318962) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 8264898028930557345808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262138234951729288) (lf 918844280247222336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349))) (node (node (lf 42332338626571) (lf 3277119) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 139653010145376) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 8707691943194918322190) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864341) (lf 1135020364117164060) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 140752454975524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 828753601639153702) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 112155286831139) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475369022) (lf 131952670539816) (lf 21475369022) (lf 21475369022)) (node (lf 6510321749) (lf 765699906710355976) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 7674611236765148987428) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 22541129293829) (lf 3408153) (lf 8560226100085774745656) (lf 22541129293829)) (node (lf 10847144904496058220550) (lf 8265042144118633463824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710789) (lf 14227767360) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 9002776796880513089548) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 1008893184392282140) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192777) (lf 950352989259120652) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016382146554406048989228) (lf 1062937482922655764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287171734) (lf 9371702681051725103134) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777863) (lf 950367285460631602) (lf 1777863) (lf 1777863)) (node (lf 16175177937) (lf 140748898172970) (lf 16175177937) (lf 16175177937))) (node (node (lf 1946378251) (lf 927853686511222860) (lf 1946378251) (lf 1946378251)) (node (lf 125907840344261) (lf 7822347323339725979692) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 1153012773199069192) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 8781478931584518651940) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 8707691956389057855526) (lf 1204363)) (node (lf 10551960982613777399822) (lf 16912449571) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 1080980466318344244) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005191888) (lf 1153035862943596552) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110511187370117) (lf 3162407) (lf 1153049061915164752) (lf 110511187370117)) (node (lf 101716168335525) (lf 954846689523630104) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510062301325) (lf 131954818023496) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040712) (lf 9003074034455920082956) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113810124955787) (lf 3391835) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417361) (lf 12482723868) (lf 1417361) (lf 1417361)) (node (lf 132506252353737) (lf 140751649538068) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 8707691946493453205524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910035) (lf 13087473688) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 8265069173412979130398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1062977069569114216) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 936856485370658884) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9002839863767970807850) (lf 9463472261)) (node (lf 123156108083344) (lf 918813493921284112) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912455614601) (lf 109963645616186) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 747685508469276684) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3277107) (lf 2885804043) (lf 2885804043)) (node (lf 10994520700901422022666) (lf 10200973336) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644899552838074382) (lf 123159127523406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992019110232232) (lf 140748226936846) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 3178857) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550824083) (lf 1144024264971190300) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 134155385176180) (lf 1744981) (lf 1744981)) (node (lf 16175194347) (lf 801730904363253796) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330428896601853558792) (lf 11543085091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 900812289283194920) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 1152998479547695112) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 140753864228980) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 9002893911361545863218) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 94567664025616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 13422362688) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3440961) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234469) (lf 116558433779736) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412361) (lf 630578720192692232) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613))) (node (node (lf 14027071633) (lf 3457393) (lf 14027071633) (lf 14027071633)) (node (lf 12819308723) (lf 1135023662652096540) (lf 12819308723) (lf 12819308723)) (node (lf 729159) (lf 950357389318963242) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 1062940782262845478) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307817394313) (lf 131952334995520) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 954857684640104492) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1044923083607834632) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 6789203550022498926628) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40134926016521) (lf 3440925) (lf 1153049060304551992) (lf 40134926016521)) (node (lf 11342766215) (lf 8265060158517142978576) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 16107044928) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892455) (lf 9002812825677532119052) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3457357) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906218125) (lf 92363272028188) (lf 15906218125) (lf 15906218125)) (node (lf 101553901283135817486237712) (lf 936825693877698572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057873101) (lf 6272631656766815633428) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 837756396404949022) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023635) (lf 1099000916571226162) (lf 2023635) (lf 2023635)) (node (lf 17248952529) (lf 1062947379332612146) (lf 17248952529) (lf 17248952529))) (node (node (lf 3959676955) (lf 13825064995) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 9371900847131911159852) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 7674647250169005228040) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 1153025969217847332) (lf 17249050845) (lf 17249050845)))))))
set_option maxRecDepth 524288 in
private def p35542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46063698ded006a0f7c333916107e2386429f88010f6d45fe4a388930da637b401a82410cb642c412f82971c120bd470c917f0eb20c3470d517f8d921bdc8b084731c2a45f41b08dfea2fb1b4c6f6834d069e372c70e896d809e43b2423c84712d945ee1048207004d45e61c483a2a2ef091444f88ab04ea0024161426d849209b28bac8af229e44228b9c6cb1c3520d641a800a907320e4005517192de252a8b7c8050fee42d24b3c96712ea2502206c3e1094a1032859c3df0cc615041f9496b849242ca250c4a1092a174a45cc973117106263d28189108625aa8b6c8bd12de22ba8b5c633128e25cc49a514ba2960e1a8b4c0690b1d459e1f0840ca2cb1a1c35d496992ae25a241bc1650f0a091c474883711720ce217cc0bb058622bc41f88bd06710996124804905f209928b0c6c9048a45828b1c8ab12e623a28b0c0bb09021bdc4a3915f906e22ac161515d908e253a8adc973113d456612480510cf609aa8abc65d07be00dc24083f30f3e1be28aac6870d71454e4a386f6a2a314fc3c187b2a29f20fc451514d8c66211c49e514b83aa3772264c3e300d213243478422a2930e546fd51338d920b02367c6cf223f1b442e9511383720dda888c78d0f5d305e3fd87ae8da70924176911f1c1244cc6e586d3069244441ab91131bfe37ec70e8287053a0ab412286791bea385c1368683002201248928dbb071209cc60b91479142448e4ba88ac8da71b4c14e911385da446c70a824904ce448c1324bdd853a2596176883b849219e413346d3a266372c17682491bea090c4b28e1d0cf22f74708826704da0a1c156800f002201240288e171b761a0c3698273114220ec45688bb182e37ec88791131bfd443e0b28334982f02ec16386c30d961b2470d8e190ed21b66400871c8da738546dd8389224a37fc1c58dfb05a21b4c36c83251c3212b470d84810eb2305a5eec9651c3a451c70c867905da0924136804900a236ec70a84ad09022f7416c910ea28f259470e86791bea090c8998dcb05da09244008267074a0a1c15683890722385c6ff868302ca0cd445d883b114209ca8a2d13b10a945061f080510cf6102a887c3031bf525966fa82432266372c8a08287055a385c32b868312ca14fc2a08e1507c2014433d840b084a1a94887893e92cb37d4176824912ca3854028867b04d925968a082ad1c2e1a0c1768657050e25943ab86a1128220ec4b387a722871f9c1d64965a266372c01d9141055a385c34182ed050e090c88783df0cae23a449f896507e61a843d384730dd21f9c8a25141a266372c176911f1c12446c70a83df0cc600ec2a0913f1c2e1a0c14891410f4e1f9c8a1889f106e23a449f83f30d4211cc3ab86e9228b1c8470c51439c120a443418873848609ca421c84310e5450614886830486443c4b2513f85da44f6124866f04cd44ee4b988aaa2670bb4124804d2266386433a826ca273228489ac975117544ce8998dbb009a0bb4124826d04ca19ec89a513782a6377289ac6df064603e4081801f018e06642f884a8a2671b7c02682ed0492034c8998dfb04da444433d8e15095a120460c513385b2034c36f804d05da0924136867b1c2a12042568bf4896715ec1bb44ad896616f4256513188d212ba897c6f901da44b64a6912b924a2162894c857224f25bc47651258f1a0d1288fc2a90492446c70a911f04ce448e0268dcb009236ec01483df0ca619bc33a86791c2e386470e84810a820fcc47488ed106e20fc44f88ab1296448c6fd82450d9202ec16c82c50df20e243f383aaa2470c1c18283011c36370c6fa868100ba44861218278a23f0aa488ec24904c9446e12480510cf609a288cc94b222f25bc44b51158cc200e412f51138f1a0e541a25111a222372c8898e090552099c13286370cf2003c70e82d106a20e546ff511386920d5c6ff8e1d072a19e43c68345002209b2888c04d04ca09b415486390cf2382470e834b1bfe0e540b58344a21f20dc44f8272a21b215447480ed030a0fca49cc83f127218ca885c5eb0b3e1882390c7210c6e1c92884c24500ba09d2883c865220b261c44351038ce6201a880c78d0f6543fe5308abf00fa305222dc05908b543f65d8869d17e143ee62f8ad106fe30523bcc779172d43e62ff85a50a4218823bccb750d3a2ea2360c7790d7f1b0431a86bea1ef17fc29b859f0b1d43d62ff850308ca1332223c60121a90b8e06282e301f110e622384390b1d43ce36a87548fcb1f943f18650a1e3430c11690ef8406009a22dc68304ed115622d857708a943b61f085510cee103236ac6d70daa174a875c5a903d543a62d481eca1cf24a4354c97b12251a9e35486290d4d43962f18545041e438e48a897110fd438643e90df92f624a286ec45f090911b623684d2a1b70aa47a2490b855238f2424c849121515ae2b8856b101d4366300841708ca140426650d78bfe142486ac41709a1434e20b85ff0a121332868c5ff0a2617b430f50cf88ca12a2866c887130e21d2865c80f111e24c44c650c983f20e320f7c6db0ba507960f7857b03c9431e36486f4a18b1a043658738a18706c4100822ca18319ac35b50bf8e061c4c328471589ea037c09c47058e0a1c5432850bd840a089a85dc9cd1392194285cc5f70b26175c30650b78bb213cc24250b58186031c2e950b3809a09b2858c24104b5) (ReplayFast.packedGroup 6 0x22b441f8dfb1c3e1fec17083ac907f09041c582d7226509ce70f88a10da637b441f8e170cd61dec44b8e0904e645846fa48978ef619ac15a86b90c82305a41fc953233e38643ac873710121fec416872586420eb2314c14301f10a9e4aa873684eb191c3d7400984f2002416340078da637b412083031bf60c2418783111bea370c70d805d017e1b2c3428007058e0956457896f114609e2003c6d31bda0c0c6fd82a705ae386400383091bea0a3470b87730622386c34286cb061e370c02e82d51b76095416981031bfe09041c482751c3a1e143148633127a236445482788c5319a46748ceb07be3854252804b0e4a45bc08042a78c5225bc45782a68c531b4c6f6824111460c2418783111bea370c70d805d0d0a09e212cc2ff2359001e00383091be9001e3698ded04820c0c6fd80071c32198436482d704b225bc45782c30006002412d91a304e1096612088971146096c0008270800f0c0c6fd86d31bda09040038389061e0c446e18e1b017e1b2c3429175058d001e0818dff0da637b40038259069e387413ac801074d09661818dfb0da637b412c82751126370c4b98319107d001e1818dfb020637fc3698ded04820b4c18783111b86386c36586852212227c450897312ea224c49b90ed0c523874332878504ba001c31950ed820637fc3698ded069e0e944008e1c8c5320041d242598da637b4120825704b200a401e8039006a19843328e151b9636ec70c8e1d094a43b2139c68504e50a9e18891730da637b4120830f22bd040e8bf9137054d03fe07f800f02050a9e3148be10c520a9c7048e1f0da637b41aa8e1d0ff60eb28bfc629074545de3b9866922c31a3415286b8a2bf447c6e15143849e450a8a4c6770f5d18ae365911e8c5318a46fa82e11bf60c248a4462985c237ec16982a71c121b4c6f6828922920c3c6e180bf00ba09d41a983551b9638743c6917e84eb0174120862b04ea18a43178259234e447a315c241113e22844b98975112622b412c862b223d452616986d31bda090417a82f31c32457c6dd514382d6449288fc0bf0585253e4388957113122ae2f5855684e70904144827290b318bc13c470187be12041f942a786c237d41af9199067e0d041b2836307121b4c6f6824119d233ac8bb839507320e5c6fd9149223e38643649133115e22d44b788d9112e253c1538dbb05e61c0442c8047075a04040cc85f3216921663698ded048233a46758dcb007244541ac825b1c3a0a3470b866b22c11c06179847322861be2153c6d31bda09046fa9133116a23644a788b3124a2164457896f11da225c45589730d9233a4675803501760a9c8cd825b0e020a3470e8e1706b2455c8c78dcb1c2a46841f0804f087219b4095840908e603a288fc6d31bda09046748ceb05ea46ac8d78dbb006a469415f88af116625bc492889710b2096c1468e170ee619a48d0812b01d211cc1d6871f100a447a8d7c4a7235946ae3698ded1b96467c01c8e1d06b2466a8a4d199226f0e546fd839707321b4c6f68ce919d60b4c8a482d71b76386425391ab226e03fa8d6c047020246ae8b783aca353174c85a84970201469e89d889291e3249447851498da637b416a9148a34b02ec05c8dfb060a370a8d1d15b112546863698ded04820cc414382b51c2e0afc32d88af222e096a253c499094e174a8cfc2f5233b20041d6519b8da637b4120825f112625cc45582c1057e1b2c05f8e1b0626370a8ccd18d0da637b4120835f07460bcc17082f51b7637ec70c915f8d9202ec8af82a6a2c30ad41c387af0f6617cc8b0519783aa0e1a8cac16b2327011c0c851618b4645842aa5191892e174a8c7c77b1c3d463616983a2a3171b2437c51898d12194237ac7590de9460e20d802681db02ec076518187be15041f8517f82d6093c3698ded04820d141c4839504e237ec4509123057d45de3698ded0cca38743c686d31bda194c3308e1910021eba41fce1b0d0a1b2c8bb46f58d8a1bd2153c0bb0da637b412082a705861b2441f42a791261b4c6f6803504820a9c12f8661107f0bd470c42a7915e20fc45e82a71bea251c47488930da637b401a8ce919d60bd470c86c90cc242c41438289051a382470b87011c3a0d3c1ac91571bfe372c70a866d070e0d8c1b281db22c310e42c7868b0d791c066fa86d31bda224c01a866121620a3470b82891c120a1c4a38ce919d619ac1c381af0e0237fc1bc834d0f8e1f046e591610f66154470a4701835e19ac3c683650f661ebc2d187e70b1e431c34587570d7118b62d0858e854f224c3698ded006a3844125917f1c2e1a341538dff0c5a1c0485891811c2a458470c91830cd20a1c3c691870e1e1eba8c3c6690d7145861ef86d31bda224c01a90b1050e251c47486c922c212048ab875707de3874212866b0d7546063698ded230238741b08e0906a6372c0b59185809e15440cc51818da646046f651839c3a46061aa83611c1145f63b386ba8e031b4c6f686530cc219943338e191c3a38543c683e10e0a1eba316c68d04961b4c6f6824104be095c32986610cca199c1438e191c3a38543c683e10ca21c0435c42a791261b4c6f6803504820e2c153825f0c5a0cda153d17f1c2e1a344a388e90da637b41a3834d069e38246e58e1d054e19ac35e86b9084a1d5c8c08e1522fa154438887b71c321f9c36486610de9)) (q (ReplayFast.packedGroup 6 0x2fac5d88aaf24cf0df45f04aaf8bde47648b08233070e297c557882b06612abe5d88331243602cc707807b00fe2aba0e3c03f01f106fe0e38563037d4996415921aa3b317fc11891d8a49b49345bc52578c06495a931c5b50b5a0842930c5150959497e0e1925d90f2237a926cbe117d62ec49268c00a39b14dc8e6525b81be137409c48598a6e2162926c37d077e48ec2fb85dd249949661fb84aca4af20943a3881e92bf25844af52558bea1c344034df58ba6201c6fa870d08e1494e2fa8806a4a30fec2a950bd877e06dc85e524f83e20842926d24b022e297a925c3db11c624c4497860f217247cc26a84fd09ce13cc5fe8bf118062fe45fa85f307ea1c3486750bd840a181485e91ef0459483e2cb920ea49324bc49888e307b5491e90c83d8a48b142c223524382fe084249ec5fd127942263ac875d211122fe1d881a107aa22fc8765241a216237291fc5e902fa47e48df81c2a47b0edc865c5fb219544e62fd9138a47718140db8205045948e60fc91f8a46f162c2c48372a46b1f14361c6030d8548ce23285d28d870f0436187e1245e208a918c18d004d48be3a3883286e30c041b7c36f0b1a0dc2916c88312622602865d0cb043948ae0d785a303d148a61e086c2a44f22f41eb52258e8e180c3e287d51045466e2e085b92335026605290e8811f02640478026a44716a40f448cf92f6233a910c53107d2150a90fc74b243b1efc3e186508aaf168c2ab521b8bfe147c2d2861ea433239c4725217931624264b08908a42b1c3428e84aea16f42dc909c5b30425484603e81c4a41f05fc0e1520d81be393a905c5250c49482630283c72179481e41392058bde188a901c357038118262cc84f70c11480629d85d2a3ff1a3435d51fda16a009a8fdc5ed0a32187a8fcc17d042147de03e81c0a3eb0fa47cf4df58dfa1f6440348a38422228c6fa51f38b3213e430551f1823643628a5c5dd229547be08b823ea367236c47189871262221c49791b3043922ae29b88aaa3db452c0d08933043a22464738890a3d717b428d8620a3d317742cd914b0386479e495887992e221e28f2c9871be9478e4bd89790fdd478646d88e3130e24c4443892f043a16bc306493d927a087245ec8bd130945fe1d9917ea3bb18148ee51df89f23eb28eec3c3217945fe2fd85dd22fd476e30291d98786227a8ebc7df0fba19428eac0470322007c08051d38a761f743c951d18a6e17c42ab51cf8a6e155a8e6c3f50aa5472e28384650955472629b8552a38f24c449751c58d9a1d9c003517f8b3645fc30651c383f208428e0c211237f254c43b51bd83e60684456821ca19b43340e151bb834243b205ac3af07ad02ce059800d016946e63f087d5075146de4438987236b236c1eb517d8d0e19a48be51b38ac618328d8c8e7126546be3a5874f0ca146b61e5881ca3571d1c40d51a582fe33ae2988ceaa3431f3c3f647418e761d0432851998bf646626fac5fb1be9466e0db8226a333183449389871beb221c4c28df49bf717a46fd410f8406043c112518fa17245fe1ea9173925e24c4471516f930e26128b0c3bf0c0a06dc85e4dfb876a37ea8afc28506f1452e2cd860ca273203c4c2898711b60f5289bc41708b1442e4bd8978a1db17f41d881ff0439437e4be89150a8d244e48c893113021fb247bc91312f623da70fc7ed19d242e248ac9711229386e2f18e198a62164c2a390e7217138562fd87cb1176203c4bc897b13113846489897b10ed37ee2fd87cb117625e44bd8889131237d610e8571101d370e1e0881c99d7151c48a897110fe0842674d0df12f125563ca87ec911f24c4447495392f621f249ec3d5117f221c45ec98711b522ee3e587ec915b0844452c8871147261c43d489f835642f244bc5ff2215096e01e825a90b317c41fa85548db3021c44f897310951a4e34a86930b1d1b0e3f0864b8f8a207219ec6470c9605bc1a24337808e0402172c8b9112509e633b85510f6d09ce33586b884ab1f9c1d340098cda10e435e40078cd21c7a002c0071c22040c6ff86d31bda090412a8e1d069e19943c2800907120e2c6fd830506020c1c6e18df51c3601743428279113e22844b98975112622ec19c8005231a097a004c1031bfe095470e87850da637b41a7824104e637ec0048df506160cf46e180bf058e22bc4b788bd066d00261398dfb020637fc12a8e1d0f0a1b4c6f6834f04820cdc45f8957114a22c41728dc30626386c365868500110b9605f805d10b20b1a139c1031bfe095470e87850da637b41a78241060a0c041838dc31bea386c02e8685066e44e413c425584e6001c70881031bfe1b4c6f682410d8618bc19e8df505ca386c183831304aa37ec6e18e190716017405f86710ed209e44508975115a0afc16986d885cb1b2c6fd86c51c320b948ce433d86020c348b98dfa84e709cc33f80071c22040c6ff86d31bda090419e8e1b060e0c341898dfb1bea370c1c5868300ba02fc70b82c70cd61db4457896f114609c414386b8867b18c40038e11020637fc3698ded04821a143408df51c2e0c0418582a51bf6370c1c580bf058e22bc4b788bd067a0cdc0b283471b96452c7044273a33e386412a82731c3509560038e11020637fc3698ded04820c1c18683131bf637d46e1883f00ba0952139d19f1c32001c70881031bfe1b4c6f6827312ea) (ReplayFast.packedGroup 6 0xb4612682d0899f180426744cb8c02132a268c60109a1134e30084d29047180c411481b8c06206a40fc603103d37b63698dec9bff040c6ff4345849e0d12115c605045508963028224844f181411342298c0a08a240ec603103920863018820a4171694905523b877e48ea8e9c7bf23a543462d290d0a187181486152bf8352079a95ec11b21e94aee0db83c9045b181411652b98832163a95bc21b0b6612e2957c019032d4a3e23284aea4cf0a1434b5265807e02aa0adc15b016549463fc84aca497190435c52298a6e1eac928410f8c0a043a90dc3bf036e0dca86fc79f21bd482e2ff85ed0a2618828b8c1af21d523b68b888eca3f717a48e149798f3e25e28d8c981120324c448050df8a6217a486f51ad8bfe47ea8d5c1f3042145fe3e585e90fd9437e3f6818521bd370e30187e11b85452e47b842ea1fb17dc8a54f95905249e24bcc5e9250524be0d592088c1b17dc30648878b1611623ecd1c1037d1b062f6850309510e3e4bd89790fd90be617c87d9071e209c600438f97d62ec41c792290d822fa40fc8ab1125e221c5bc492f83420ec449e48e58bfa068410e4887a5460be243ec5e302fe470a3ecc38f17d62ec491485f707b62ac447291b122950e3e17c838f17d61f642bc85910b4e16a460087d50c0617dc2ee8c030c1a24bc49888e312c60f5c1d7882317e243f439384f70ec51f665f586c1071e0be43ec87d51802209c8d647d99762499c2ee85f717d2300c92583db14be236c46e88e3130e25ec498888710fa24bc8e186090c1a05cc5f88563251e43b45bc42f997d61b045d882f90fb136e643c81c48fb32fa43ec8c06930b05cc8e747d9a4521f4c1d98ab1227215c42b0929f17c10be617c87d90b4e30023eccbeb1762499c5f587d903f20be41c78db9180e17ec3e983b31802300c2ff85ef07b644e446d8571130e24f44c28b79102208c439786210a122fe26dccc010bde301c2ff86bf0fa60ecc89c8571127a2de411886211f2a144419847d98d822fa23ebc7d90fae194217ccbeb0c0e1b0417c8bb091f325c447c45458a6205fc8e190e30a892f9e8f381be94bb1c2495c47878ac244e21c7cbeb0d822ec43c385750af20e3c3ea882523550f4694983d0871f164452e85a5071d2f9649991c3110b239c4424a5d94ba45fc5f48c010b3e48a45588bf117fa02042f1817f037e46fc8e14a5d8b22169c1c7c38f18011e1e5f586c117621e1c52e92b117c645fc6004be38bde499252ecbb117d61e1c3608a5d256245fc95b917f180217bc94b4a5da54e2972556c5ef241529763c38beb0d822ec48bf92b717621b045f5878722fe181452e8c010bde187c9058519016603fc52f8bf51562301c03d80df07660f246dc4a5d976245fc3028aad17c62f9c04085ef0c3e482c28c80b314ba03fc9578be4a2ff48a45f48ab122fe301a3c3cbeb0d821e1c958921aa5731bf4328528f835608bc05281e6a4372ec490d882b05f143563a490d4a4370be42f7921a85f330045f48c070fa60ecc17c856124ce44e23c3cbb10d822fac3c3928f256f20ac600528f8d822fac5f481f9180217fc2f7861f25021494287851916f217f41d8928ea56b17fc2f7882b0c454ace4c385fb130a203a902c5ff24091e1e3c392b18faa20943e2860323551e1e5f88599071f2fa460382f983f217742fb87d3076618344938929125e261c4bd8931119a261443e88e3071a0e3c40788112386084c93f824702ca1e1c36582f8a55f037c6df52ad8bba1f4c0fc83b723334664955c5632197158486552a9835618142e081170449482e2ff823324154a9e3ea88250c954a963ea91ad8c061f148d64aaf835608bc30283cd155d4a8630292a0a5471f54325c605079a192a950c3cf044d23d648188f4a1ab181486a529b81ea009a86ac12721a94a662988544a50318142f785a70462188a557c11704551b063608aaf17d64a040f98bb12532209c94d8c068aa7154c8e683fb0e3d4a7e0be929da4be0f6a94ccbeb0d822abc94085ef0bfe07cc10c87db253a4a642bc8dc3180d4a662ff9298a53b2ec494dd229076a24f40d08ab0a533188c30f815f046d4a5e2ff86230c3e4a562928236a4530e0c55846c1a50248a441386c1180d4a4e4a988dc8d834a04914882b155e2fac2f78331076a169c2ff8235250e188436085111f294a464ad87629f2b300c5fc90fd0e5e3e541888fb0a4534a042d385ef0bfe188c11a92912452301a948caaf17d64a0419883b50bde17fc30f81f30bfa143c28c928f94be2fe45fa810b043e441e883925aa51b178c921528b882210ca944c90310c94a1e11a90f899d7178c6755285830a0842941c18519d54a066008aaf17d62ec49408c0325062f82420c00b124a2102941c5dd03e617f43ed837d25060f6c60388e32366180c49883af0f8a24bc411860f0ea613945fc5281a502301c92bc7db24ad4a062ee8aaf17d607cc2fe8bb1076a4a02941c3b50bfa17740f99281a36649fc5f051ed8bba07cc2fe91eca4ff0df41ea527d8342070a2abc5370be6155a93dc3b507a9495e1e29256a4f3180c9145277925225ec43e8212a4eb06bc8745273835e163a938c0a50b5249be0d781e6a4db162c0f3524d92a6219a557d24d155e2de248cc931123121be473886ea4d706fc43c8868a4d321ac4b088e107b5240e4c38902955f))) (q (q (ReplayFast.packedGroup 6 0x1ace024826c8143025c05080268d5f1abc3598650a6bf042c9af84baa77f042c10d535983fe4d629dec8f311394eee8e791c9100e063c3398408a773240c25c53b78846163a9dac10b261943968728488a76721ec882890326cb4d9410d53b1a16a03e29d7c41f024a43d29d6ce8506aa397a9d5c57110194ea633590c1274f19043d753a58cee10129d1c6e91d414e8623484b0a73f471c306539d8f161eba9cdc05700154e6606080f8a72f1f84411539584f60aea9c9c1af03d94e4620b84caa71f42fc3eb8806a2e302a41c29170a5eb254c88592f4a71b16c4244538b93024e268e3860ea70f117c48e53858af216340f353838096101a9c0c835128d4dfe2c681e8a6fb19dc205537b8216087a9bcc41125954dde2eb859309d60fa497d5375881619cc2575153845a048e08e8123004d439e282846521cd433e28290ce8c6718cc8a946c78d8e24729b9c27d00d54dc61a08792a6df15dc2c581eaa6db19ec8b3536b8b1a07b29b4c90912594d9e0d581eca6cb15bc25c536389b24b2a9b0c72f097a12ec2b7935f8b66086a9aec3e725314d6e8b789030f961cbc406856d09794a8e41392a2a64b16842f9870d0a2a21641fa9324a6b30edc4725357809610229aac4b7242e20329a9c1a102160704445c87911154c462859310a69f06dc9a7535191f210c29a7c3c9044d4d362f081810f3e151a9a5c1b70f8a0f341b9534987ce05cc2aa53478ade07129a2c5cd09614d0e3e283cd10454d06244933f91fe220299ec0ad267700640c85339879e4cde3f0881ca66b12ec999c90911194cc63eb85d2a65f130c411532d8f962032995c105026d4ca6022803f09594c9e2d98484a64b12a425684692647011c07c4e119c2206fa990c4670ca14c7e2d8880ca63b16d4407531ba16a03f2952c827254944562cf91148e7b1944235873d09954c6649b8940a62f08141164e19808202b2483c01f0321222e44589071c314c562b78430a6271b7c3b049858f2a2612263c6d5098e11c2988c41709994c3e23484aaa61b104425c530b8d4224844a05309808a101a983c6710e394c1623385d2a21b06e488653038236133a928d1cd07ea4942873c749099d150e8738542a6031fdc2e952ff924e441410d491787d24a6424188ff122d4bf608284baa5f74a64354914b9252182a4b1c5df07d2452c94c48499092258a97cc7cb101d4bde2e784d2a5eb498c3f652f38dd21d82978c0d1004d4bbe1f48fa2a5db25f43f652eb8cee1022793c3e91e4d1ede23284ca8f631edc31c87b0a5d3117c25c52e78b6612e2972c1b102e123de47b8430a5c70ebc11652e18faa207a420c84112454b7e1728338a5bb1f1440e52db904e49e296cc66d08114b5e3ac84b6a5ab17a48d0511384f60dda13fc27f22254b4e4199278a5a30144967c67b04d94b363ea881aa597117c25b52c98bba4b0a963c903096d4b1624192b78b621fba94fc04f08114a0e08b923aa3e709ec1b751e9896e16cc10851e18e5e12da8dec41708a146ce02080450aa946960dc913380ca163a88fc1730ab144562f5861ea21f1b7c3f7510d8366009a878c4db0dd2120c25b90e5920623ea70fc3df221938662fc92b68aa714dc2a9498786fe4a7a4bdc5e3250525d62ed8e1e8bef17dc8f449738bee47824b8c5fd237925be2f191a492c317dc8d94837869620da4acc60521e1255e29890e492a3175c70c49498bd247e24a2c5f723e5096e333825a8deb195437a493b8486447a380c65f0e01091e123910e88b70a4c22d4931848a44ca473c2412229087e2fe821e84e3090c13846118bee184219cc24706710cee123833a866b091c19a42c3848a0b0a15fc245057d0b1612282c48583091416042c7848a0b1a1f7c3df07dd0fc61ef83f087db0f7c1f643f387be0fca12fc24104bd12e62fc84b88a8f14c42a345438a62150a2a4c5310a91183e2fb860e901f17ec407421b8bfa086a110c5fd044120462fd8810901b17ec40648158bf6205225fc5f9097d12f62fc84bc896f17e425b44bb8bf212ea12ec24104b9095e12082569197239c465491f9262247a436c93110d9220e4988882907b25bc41e484f92de213a490c975124120e64ba883891d725d4475489592ea225249bc975129123fe4b088fe90d7258443548c792e2231a422c97b108923f64bd88fc918b25ec46248b792f622da48ec987123923364c388cc91b323644ac492591b22512479c8d911e52186492886090a3249442848d792ae235a438c95710e118ce4b98632906b25cc41a493592e62542319c9350c65248e49d8632924324dc31945b7924616da48fc9210b6d247648e85b6908b247c2db400b908a002a41ec83d001548f63e981ff247909de12182768c1317dc3044c178cd6305a10ec5fd04394b0e2cd860b8bee182a8e6c5a10be24732960c1ab044d204e2fd8812a45317cc91451eb8bfe47aa556c82b1559435628590d4913f181444f52078c06481a859c03b216518ae122862aa20319e48805125849e4492236c60108d909ae124826a880b0f84202440b87c2102a3c9c53b0f2505c629e817084cf09241334269849209a2312c5ff0c49188e2ff86228c4317fc310461f8bfe187a2adc5370ab5155629b85548ab314dc2ac447187ca11c2203c3e1080d10261f08408899b180426646278bfe189a211c3e30845) (ReplayFast.packedGroup 6 0x190c31d85a50a42114422980a70d7153de28b94e6a9eb0f84326863b0b461ebc8e44f218b2a283a783cf011e420d1c78345238a46539aa79d42721d153c60ff94ef876e53b640794eb8ae208720cdc51d033553a62ca897aa6f7180c29c83e324e71f1493949f7876e4dea4f8c505033527be4f784d909d627c24f7c9f709be27ba0cdc3e107ca066aa73c3e107c602942d48452a9cb0f841f285f50e1a12c293bc5d724ee4f1a134c2ad04d1538e96490e12471258e0db8376922f10442f3859d07d205fc94c89631222240c48b52f389ea4bca8dec50b237953862f58554a9bf09eca6ec3bd06ed25be2a8840a8fe3165c4b747eb8fd616b43f854db8dd61d82a6cc5a7240d1036025867308191d163a2873f0ca1535e13d8374a9ab1cbc638445b8dba1942121c24308b549960a7926484d319bc0248268a9a7492485c54d19ae60b5468742c18d960b02a67c78506750b96172825ca99b0b6c6d442b18cde0ac40218268a9970be458752df8f0a4b7aa64c7730661531e0ea8238a98b160c2c38283022601aaa61c62b115e445c47354c18f0a059419c54bf8d920b0a9f3c6cb27cd52f636286f6a97712d486254b9808202ba69ac12d00ae020a5e5d1a317792ddea4f8d3481cb500c0724b718c0618145b886030c0a2ddc5b983b717952dde301860507620ecc5bb54b7863e08eaa54c059295152d62ff860502b208eaa59c0bf058552c602c8276a95f10b435154ad8c0617fc41854ab8d960b0a5dec05d29512ee602e827096e32ee45b883b5177952a634282768e0f1c1c32854a7818204a2a52c1eb0471528e30786110b56157c25c53c78b264f1aa50d2770c1d527e2ff86050475527613b949b8d46526649288a884af00d412b5497a34e0b0aa4ac5a70c4544a601b83ef2252039aa49c02f21614466330949122321bdaa48c0352161523e04388f310a552362d3823523d5522e20884df0971522627284baa90f049c91d54858b32327aa40d481191a137c6534c8789e2321aa41c4db09c2322a643c4e509ee321aa40c4d909d63252a3fcefd1ea20d4c7c854739e5e401c1a9907a839701840e594728e871d0c20e84ca8e1717c423285050e160ffc25453318bea4cc2a3ec4490cda0114205547b8b1611040f354798b32137c30540c982d2032401354458b325112a3bc5990c2151d6272872f28ea20342b0856d0c164da425b54759316263448491c7096e157c3054409808a19b42248408a2cf257c49650198be617d48b34e019bbe3d741458f489be7380414c828d1be5380680c828b1c0151ce02080b0a8e3075c0ca546f8286055c266546d83a602aaa35c86f126551a606f813ca8cf140c30f546580924472a31c0dd14a1518658f80dd14c9517e1a48a60a20717cc3d59103239151764a9820ca8b707e44bd514b92a6452aa2cc34f1e71515e1a38f50a8ab0b5c77b5057a7ae48e2819c2ab223939b6736903305ae0b5473e50339fce0b6472c4e6da0663f4416d8e6c9e2f007c0cc4f11a16a43bc07c4f019e223c5c7f583571e013c5e1aa83531e2d3c4682b8f1106b23f7a56ac67504cd28d60238198842f17ac2cf8622841b08342d78216945f28bc27984fd15a928be51a84f1145d1c262f987090f56201aa29c4bb0b56182aa28c5d90c15513e2ec84f10c1542de49488fd12a6177485b544d80160fc2a25c04d0ab5512602680510aa9511e31e80130c9e06443d791cea88b176c30554438b6212daa20c6710f5d50ee8e4943b239d50fe3d786770aa950f68e791c902d650ee0278190a87314b442c852aa86f1344267858b286b173c11648598b422162877c047009615520dad41f045608a40da90eea867487441054318222044c01342fd80920bf2a17d1d7243f207490f881ea85b166c306542b924a2272a14c2050451509e2bd858b08ad509625485cd24a9045620f81150999508e8d18276a843191c3d9541f840206c4113541d8f3e25429efd3bd07dd4b9610092e481b7036c9ef541b90a2250aa0cc2010ba5505e261852aa82b00fc07d541388be12ea96bd21309114786276845f0822478248bc4ed08be4b5c48b540d8bda5032a08c11704552a2e2fd85f915154fce2f693f2a81f07cc472540d8a361892a04c6e92811502e06f85e7042550263e787eea80f0fa47d3540588e2174a48fc91f13014d4e20893529227244c2a35403a22e215aa00c6f10fdd4ffe32087b2a55f003495753fd809a4fee33c826ca19b068486688e4a6a701f49a9444b8b5a183221ec44b087a163a9fcc68b0d12163a9fbcadf0b36331a17ec67505fa09b29fac3e925310afe05f82bea7e7146431253f18b4a188a7c9c3e91f254fbe0fc85e904254fb627e860ea35717748d553eb92e60f5293ac0a9070a49d22fbc17d0bed4fa60fc8212a7cf44ec16153e58e1a433a9f1c879241d066e2fa870d095106560cd80110329232e2a3891b11960d6a9e9c5e327a642e29f0c595122d4f7e06f80d507de002e479800aa7bb012407c53db88ca049c269514da29a01bc00553d9898614b2469c7cb21bd0ee646983b8a7af438487e53d582fe178c87e93d39252254c8d553d18eee187a9e7c879038149960319264a79b0f942e953cb8e8e20829e4c07f02754f1e2eb860aa78b1e7c8d053c38b1a08b213fc27b04fe0dbc19f8026a78307fc1db87d32331)) (q (ReplayFast.packedGroup 6 0x3e42916c0470325243648688910435311691687ee987b1e542ac4c39987213dc26f8c44987330e42728c3cac2b100425549138bc2244ab09c77b10651c863ba8720ac23037cb07c3d72526084ab06cb5f167a0fa45a55375a6ea12aab05c5ab0425582624e9382ac0f4a4cb0056058a36225ab00c5e72c01580e2de90d2ac03038c10955ff8ba248baa78c1ff29e157f6074912d0ded48be3e283cb245d57ee3f08746abf3119428384aeabef196c12f55f5a4320f5aaf9c5ed0a3218824fbc1ff13ed57c606e8212aa6b042ca9a55ef8e4e56c2a99c10b2a6557b637587eaa3c7478c46e55eba1de03ea3f4c4832b161fa2af4c3fd236643bca248052a36f46dc10e538d8dd217a406f84f50426220444288ff13064e329bcc4d726f1579e8d79590abcb09ec3e283cb06ed578e22f933fa67e1212af0c37b02e648aaaefc57d0ba557761fa8454abb7042c40f55d98a061882aebc521112d57561578264a88f008ca2355d387fe53f29a8d35112551bfe32886ff08ce0b3c36e55d18f6217342df939d07fe19c425447478e8e5642ae7c2b50d7d557e3e2955eab9b1d4cac855cb8f8a4e5a8a4c5552292473a962c5e5258957269168212ab8f257c4bf55c587ce565a9d9c10b08be4ecc10955c38bce037c10995c1a5260f6aadfc885121956f61da83bd1f3920a629288290c4d56ee06f934128154ba626c92e8ab7311ec7d5559d88be567220dc1ad08354ae63e392b8ab47042c22f95a2ab6f180420b853b0f82163aadac2d3263556ce8d981eaab631f14ad7c3c1272d56b63398404ab5706bc1c281eaa8031794a00505b8bca4682792d05b1e4a0d347ff55a99056143c88a55a7a29e215aad2c5a50a12187aad1c221266656729e5c7c507964f2a36dc6db08e1437626e90dcab431f942e955398216117c2f285fd03fe0ec43e7821f2a7222242b48844a8130ec4a04559f92ba1d92acec4dd0971122eac5848aa76b13bc22f93b49157167c455559b8b4a105c2848452a3070f8c8c1559990ca04eaacbc17329c156562cf90ef0c5954ee34c806d2a75564e15a8386ab231f141e5882288db105c23653cb90524f2aac7c4f501c21bb424455398bfa54e240dc7c5103554e622f810b09ba54e410d8565108a2222ac6cdbb1b7e18746d841158a220452ac5c3e70f2a53f2ac4c511112d244e0c08912ab0f1f141e58820ab0b04c410d46d98486016436c558390a2021a917c81d245e208aac0c7ab239d14362868446aaff23c41f8557d88be240c48e8565259555ee31e864f0f5d4e9e31a93a6aaf318ec32687aeaaef18ec32186b6aaeb18f432286b8aae706bc1bb557184f655be1bb836f0f820d12ab6cd571a420d346c04a31955201fc518536d80a24db2ab5c04d04d555a63768764aacf113435f5565809a09b2ab1c16b068918b62cf88ab25d65382246d10d0b1d106e20d862c890f121c2d5848caac315e42bd8374a5b3110c96c555f85060de213ac63704e9557608584b8aaa7554ca20555baab63e323d6c6370c8e1eb2aadcef7037a3782aacc36f06ee06cc1a255578f8a20822bac5750ba5551e3c69546aaab19c4339855aaaa718e4323871aaaa31364a28426d8cea09b2aa7c67904d5553620f84d2aa97180420b862c88db11b42688125004d33a667491a0896715e4259532b80da4caaaa4c6f101c212222a1c4d918dd13ae27583e90a86182aaa3c6790f5d55162e986d50ea611c2a10c637284129e62758a788aa716842a955438af215eca6f5541a366079aa9fc7632a7b257c47054098bca502492083d6aa7716942849136aa73117c085821b266612e2a9bc3b5127a16d489c538d8fde16b49c649218f8e107487b46e78dd21faa370c6e70dc22482a9ac1ff2a670ec440f553185a218dc136552f87c614e42c7552d8c0614dc2f987d521694afe2d1818d257d547618683091045044e08982832a3954ae83a908509023a3aa94c30306020dda0b8c1a902e1549e2b9858103d14dfe2bc937eaa4b06b4035537388364dcaa91cad504ce19e440355219c26423c14c8ffeaa3f15fc29d834506e935ee0d78d7b03d949b62bb926caa3b106c0354a8580be00fc057408d89ea13c426d8a84811721243b140018116000404643eb89da1b9c1f58482aa3706bc051838503d9444e1e587c5035e0e14889446d824211b2a14c3c3285154662d285090c41545e0db83c90455545608d875309a1544e39784db0ec1544628886210aee15ec26685cf04494fd62ef93f4aa1f0f9ca7e511985b64462a86c5e5281125d63cf8974a903321ca40548389ca520aa36c04128d951ee2bb947a9bf707cc6fd496f8cee25ba932c2a324c9519e2f69466a067010c81952a1836e4a829a6c5972699096e120825a8e0300dc38052fb8b26175c97d54e18b3e5382914c5a12451542e397944310214f4e0c293d2a3331f2c1da9198a9e30e3446888cf111e2624a78481fa36e087a3a0c7c30f7e475c3a0881e8c5b14dc3165509882212daa83d1050bfa1f3c87681ff0ad22472263c5d30196131aa82c0650876108a878c45f0bca43c2a81c9790b6a437aa80c2050c0a1f6c2fa85d2a9ff0814112547588be522a6d2c7d328e935ee2bc83749a9f35ec6a7834f1b49244e3cf89128d830f841f286c0a9fb167c2f591c8a9f70f841f285ed0a3612a2a7cc3e107c6) (q (ReplayFast.packedGroup 6 0x13cc07096c1ad7251aea35813892ab255445556b1a2b622e4a588631067158c64c091c7278d57f60f681e900be010406455418a7a14dc0cc5301900a4c029f7c5a3031e55028a5c5e501be452c9f755e980ae00ac0968086aa631954341842d0ebe1a8aa38c65904860fbc47588a0a87f0acc0ee80aaa05f139c9b9502b8ac615bc21950258b4257a2811c885130622ea64ac4e719293f2e4938933119a48641c683d506665a4a767c7cb076a07cc8db83d70ae225ca766c90322de2052754c5e912a6442c8fd8ea923413b0643d897723f64b54754c1732c61229e2d185f1287e474242bc2e7072a5ac41a2801f2a611bee32f8ecd05721bec021866f04d51bee15c865f090200dc37d86c50dee252c4a69117224e44ac38080e901de14fc05c8ec104be0614a388ea88df7197c24080371d9e215c42d8fcb224e457438083ef0df61e7c21287e7114e40ba7e5c85710b6445c8ae825f0dee1b147e54ecfa04a3b3c01b8481017203a2766d02b1d9a408c36280b9006e1204afe4f039e060d447fc56bf9e9e3b942a08f44ad7b1a4c9db56bb82fa25c2b31c903220a598a989d0d9020a4c4ab5cc5d909e6183a2afc55f096d5ade2fc85d9270d5a8e944925aaa233ce4843835320254c7e0b481908f6b14dc29d87b4921b1f144114815897a12ec2b6931e82330464a8882330b7a1704266858b044912fe2739679124e5a8c48642218442087c2b785710b6616d425f92171029441e08581f3220e086ab5ac86b24b55ace0d582310455229e33593a70d79035e1ef88a1114e23ac41c885107de035c04356b18022003c1ca82e705a2191c1a24e1f8cbe120470f56af8056195424096ad88560fbab55c12b2d0a316c27d8c7aad5307cc8db56a7a4924fb270ac5611c295a961da837f07a95a062ee860ca41b03fc906500182fe25c2092c1252001475e8eb95e6a55707fc3e992ab0c2159e648191052cf1514e44694531212157c25e490d8c1e18442d5890ca6e7176c30752b3876a139c97389272565025e04b9372917f0dfc45f5511846654429fac2072d014dc63e09370950b16549fa413f827e2a126fad3cd1be909fe1de827e9e2314dc78853bb8be64eea70fc0371c3d46662ed9198922f136c48b4c9589fa13e464a555d88ce1b72a77c1ff22de44143e994eea6670ed43978812a62704e40699312a567042c27392b30c2216bc2d5855f043e4cccaae490d8ac62432b51c5af0c1d2436085890d09754d7e08584e72566183c1d7892710464414481872726bd57d6afa8932a3cb0ed48f2547789f251daa75c37d07b54ace273860f25ce249a1c7c38f11b925ce95988da902744148b78811102616d4a75444b876a236c471897322de471c225856aabdb1e7caf656a1924e183a52aca5500fa2f32b4fc3e507c212c2b4ec7cb0fdd480e90181c4a4b3145c92c550b902615b4a85566d859a0342aa6d0d906264e42800c4652a99248e491900118b9248e27b966c8f371e5c3cd8922a5cf240c882810b0442087c2b792e6ad37068411056998f2e1e6c420569589fa5a52b4bc7c507965904af35695a2e61842b48c6b12d21509e2d4942703d55a4e1bd8372ad231aac32853cd8a724f32b47ca672d1b139c62c5685ad0a299c27e8c5cad1712c425684650a595a267ee900f05b2399ab43c4f909be29aaa6bc1af070a535ab42c4f909ee29bab41c5db1175537e1c294dea4c31c349305681867e05c2283c11b0a0e59fe23284ceabbf1194aef84d2acfb1f3ca92c6eb0fdd09f613e95248a0b119428284ae8e8701b40f546b58d6a1142385c5370c02119428287430e1548ce3009232acef139c0859365920644142da85b126c910062008554a6c3042c9b0535facee4d7ab3dc8eb12814d7e273935eacf3042cb3c531388ca14049c884af0e4e4c4ab3cd35f2cef15bc25e56758ea64e462328501272156861e2921e8e171c2cad052018ca21f94900567388be598e0859364a8a722348828909124e514aa3cc3f7095148562fa9214a6a3137c9a89478a04f094c805500189ee598a70bce1720020a2c8135671879654741bb566f85065492b36c4e518b147f62c081ad23f9107620e858e8a8713c42a1536b8af24daab35c3bd22bd59a60bf8546accf034c10656658026008c0c84741a16a0402384c7d5104a1c243a0881cacc7137c6375661805e198412e565fa27258f6b1e83d4acbb05acb2dc04d033159668ad8276acaf4304403496f809e25bab2ac4f70c21594e46c88a8aca3155497591cea6c71044a3b892712064d8ab27d39f11c557e62fa80f70e3257e2b26c04d2239592e4a7825eac9323741ed56479bca3d441458f64ac8b16a40c795e8ac8705a40b58314898b06bc3e283c12c824e5c30187db0a6e17cc2d1937b0b1e45ec3478423098a174ab20c24f04960de2b1fc5f30a6e1f6c3fd839723224722b1ec8dd12a6498ab1dc3132b21459e8b38762ac7325841ea56378ff63e6ab1ac5ef10561494312563383e624f2b18c795115558be35a8830ac5b07cc0be90ccac571ea49b856298bc6483c0bf91c0aabf06e4aaf5627a20a43b2089c0910372044ab12c7a92bcd495641287d524a958663ca961923a1588e33686b8862b1f141e0939706f20c541cf56218822135c218561f859a0c6ab0ec6730ce24722b0dd22b2c3305cc8d55617905e) (ReplayFast.packedGroup 6 0x93c125836e92771964b56462fa2b644ec884862f12753f1e15a86ba9c2f42ac7e382931c2d42ae12882991c2d3b8613b94990d413b6622f96a3097137167708ed90856371284dce25215610ac84d57038be20fd42545701879e049c41185cd0ba2134c2c5822c97cf2f9c30656fb8a564734296558f88ba563ab7cc34720cd525e36491750176525ab7ac24f049a0e7ab3fc53b0689120e2418759085d593e5be8bad0f3e2e92b13c8f310a60212894c42b225149ce3019272a26706b489947ad8f5a4c1aafecc8318ee1e7c60755d9887e0194211557f941e27343cf8a20aa8b3364613879f199147f60d491fc902f180c40b9544aa4b0ed40f987cb2272546e2b8893c8d13169c11a951a88731a2421c86bea9ff03fc2fa90b4a9870ab489e545183e625e494293c38ac6589c43d52858bc64a129cfc4e92cf14d46117892ea63b08c43135305805a195c215854107e24b7eb3d86a4a5af07840e7858ea55700bca5891a3216147be1549700a34f0bb48195187872a0d128bac66105b652428b6c1ab046253fa8a8c5e901be5a744c0888312024b5a2b6c90322de4b2c2b6880ca27f17b4aec4f9b8bd254927b0c5e92d753ade3e790c89a53593c1eb4d278ac24e7a49cc79522fd0a9e49c82a6959f4c143284a75824e2956281967e9463131c41148e78462169cb5995fd044d112e46d844b12c245bc2b0931c91874aaca77892691834f0c4114871876a204c8da48478b3210449a8483fa36659423d2c5eb236618b237dc1b708b513fe26c94512d6e249a22dc22723de08b2226d175127510f623786dd0ba203421c5c5390a76171c2e4845a81030e2c52a808100f629d21c5ca31159d0ce6336840a856311ec21483ee80130ad4158913f00120ce41c5844d0df613fc21e868d06b20e1c0d783611a623e0c33587a50d791bee1858301061a0d8479f8eb31ece3e0416b94c2889b0e2c19c8f550df61132313c5a70c4d1e962d4947b0b1d113689f8f3b1a4e34a435f84250f4a3d8c41f844d1eb20d8c21c483f85a60b5c7a9839507451e9635f866b06c61e3435c93f90b421eca226c661007255fcb7c438b87161132286c2d30e3d13fe1b08f3e887b0d84697438ba2ee0d847bf43399dd60d847734009856a0ac489f83391dca3b9c00491771ded0cee3ad84fe80130d9c77786610d1a0dac180830d1dd23be416b883f116a45746898d15087a00247798ef108f65bb219cc2b5056244fc19c838b06761a3433586b90ef60c2c1b383011eee3d441a68eb689ff12d427f433b87160cec1b3830110e110f63be843d0d7d0cee286838b0cba1e14185868d02ca0c24180833b1d6e34b4695836b00123dac2a096e71182230c45c88f1108e224c85987a50de2239a7adc15701fd3adeb7a86c905ae224c89d883f058602fc75b433b9d5a3d0c79e86c9067521c62868f4f1f363dd4b7a91a7107d14361a683511e9d0e2e286830b02ca19ac3348fb91e963aec1ac878506120c041868f971ee23edc365833b817e0e2c163916d0675143634691770d721dec7dd4339856a0ce4226cf5f05ea19a43b991870c7e1c743fe8f6486730ad4158913f1e760d34199844d1ec619ac1c381bb035e0de419c96f52df50ce61a6803902ca224c44c88b910e20ce48a896e8889b0ad489f8f3b069a059496f913f1e7600e42268f61069a5bd44738f5305a60b6c71f8f650ef61afc198830502ae14347578f5b0eb612d4660444d8d0e1132b80c2ed04cd5bfe05d96fd8d920b12b7dc3031ea55bde38884ac85630db4158557f91361504abf42b1856a3b9c15886fb2ded5be61ac88e6adef37540168689230e3d7c2c485790d7e1ae421286530cde19b43358f3b1eb2114c7b183590a820fc4478889b11ce0b4c16d8e3f2967055c198444da30e3d7c3b686bf0d721094329866f0cda19ac79d8f591ec60d642a083f111e2226cb7a83071ea50ac615a8689230e3d7c77396e11eb20ac4189876d060e3abc35f86b91ea61134337866b0d923d6c79d8f6308f60b5c859916329650ac615a86892dc23d6401d82b1230e3d7c32f8f610df61afc35c8331089a19ac1698f5b1ec611ec85988ed2dd91bee3bd8f6485631a24b708f59230e3d7c34c812b028a053c0ae8eaf1c7e3d6c05c847d2dee1d5c3b6832d0df60ac416d8f3aadef197c35f86b9084a19bc1f78f3b11e60b6c42d80e8a30f1dcc8c356e188925b825e5cbcb04b95bd616b88e6a9930bd4a6456f398b6138c63656f1802e003c05756ef802e003c05556ed8eb652f2b75c1e3089e02cab74c165030d5b9e3c28338916719941ac803904b9218608688611165422e144825c9f33422c7cc861d21255b960db890d0ba208b2b71c3b512e15b8633686bcadbf14842d2861eadbb08d4a4a52118b3a4842b6dc5a92306009c04a8452828f051c1008224adb308fca8b4e119c222a12b6bc1811c224d32b39c903220a07ccb3955e38bce22aca7e817307ce578c10641198a220462987c0a50b5217c41fa88590a2e5914229818d230603c4987518b85ae462ab6ac7730d7d5b4eb698353069a4162b69cf23068e3c62b68cefd069a3e129abc67726ad5b3e33587aead9b05a4105511989024462b65c9272d931cbc7664b438bae17642ee8b42ad8f07cc97f860ead8b254c494860e84d74564135866f08ad43e611990f8ad87))))) (q (q (q (ReplayFast.packedGroup 6 0x3db4b8196f1050e0adc15197591ea61d7c341833980ba3b82041c2d705b6390433086df04a20b4c036802f01065d9c1d29753052a0ce4774804715823db4158842911e2152c44d80ff01f2097400f846906aa0664254854f1ee92b06023815701f2007c55dc1990322168c9c94ab7854a47fa1d2c2d70dbe0944041976705b6390416983a5056a2adc1988abb02ae10a47b64abb805e1984198812b0286055c2a58eb11eda0a2c158847b1ea6449c186890f06763dca55bc77b1eed18a647686f2874b1b7c12880832ece00bc16b82db1c821984bac829908560e942a5862908e65d52314c42b053200bc330967b07dd152e095814302ae3ac47b68057291e0ac21d2c6df04a2020cbb3842b05ae00bc16d8e4105a61d5c376875f1eda055c19882a128e23d4a041c2d30dbe5d7c16b82db1c820e9404194550a9618a4bb047a7a9823d9a314c8b3112622e41ac82d705b639040258d2d0dbe5d7c16983ad07460e243ed86291ece0e5c7bb87ff235118a60b294ce8a97152c1d6408385a61b7cbaf82d705b639041d28083009600bc696866115820974449862915763dd2314c8b9037606440b1816b2dce3d9a1d2c04b07c234b4143829905162adc7b78f530cda092c34683ad07462aec3f29019100e1dec35c408385ae0b6c720804b005e198436f82d3074a3ba43d38ac104ba226c428862901052b060258d2d2ebe0b4c55d9761069e3d9c0b583ad074606642f987db0a9a201c85a963f02012aee025896d0aa2128c24b819902d2174c44cc7f507590e9616b82db1c8234b433086df2ebe0b4c44c834d06b23d9c7ba8677074a012c1d683a320320e5c8d443a58fea0e641d24899809600bc169889904b92ade14c829505163dbc0048f689133226c428862901061e9e095804b01fe4e6424e8eb102623db2314c0571d62102e060862886730944ba9829506a6598444d885111e205cc03681e5037a00e416b82db1c82198436f82d308165d84560975d00960ce4044800100ae04ac9cc8eb086730b5c16d8e410dbe0b4c330803906a606f414a96611132226c478976115825d740258aa710a225a40b984250f4e12747b6842d1ede0a9419c8f531156016455d84f901051e9e16b82db1c82198455b93830de214fc3d34ac1856242cc7b68abd88e63d6a205d753037a0d4c14a817300da0794553966111362144478803905ae0b6c72086610dbe5da47b7866b054a3d4c02c80890106102cbb382b11eda1df455e86eb1582152e3fd8f76881710949ab804b0816128c24e854b0c423db427c8abaaed305cc03681e5154e00e434c82bb2ed21094215842d2eba3db424e9356aed3022402b830b1d615d9ebae8f44aea73d0416b8f68a9631fec7a8484d85a620ec9fe867927f61acc143802900a2010c426975329860a7415497672e963ebcaad8f5f0d060164044884b22b652c2bb3c2d91dd23dac7b78f691ea610acb5781bd00b25d9647988530111213614382d31c5e393c7248db129860a74154865f1c9a38fc722842b0d0601640de8089109a214cbb1c8eb124a0fbc37686a2aec33dd416b8fb8aebf34ac16b8d38aebb3e8c16b8f6aa8ab5154774575b8a823e9abaccf6f05ae3eba003c773000d5d56ba482d32eaa0b5c16980ff1c9e1c8472a57578566075c1c3575581fe3902ba9cde105b2375a19ec39706795d3615a94c88e431ff4390541b8d4a506c044465385a625ac32986752e995d46a4c86a4ae9f456c121574d85a6530c015804d223a0a1c14e92df05b23ebc7d1974b1ebe1a0c02c86a51282250c475885107de038404352df9ee23dbc7b58f532d5e10ac34192deae935d2406e80e116915d2e7d7842b1f455d2654180e3148d59eeb3d86a68c8f191c391574785a603faba2c3990f220d120c4c541007605943c283510311582e08581f301ba04e443288672cc6254cb0556bd85065af2b9ac2332e6940ae46f88f910f240ac9085743824625622fbc37f0bed5d061179734ae7f08cc8b054df835e537ab56c3b103fe5ab2409c3b510255cf62ee81f929430374a50573b9122263c44689090216205639788148ad7262444487d30ad643b27e5c1f91f954ef69de825aae730ecc1e48f9ca29b01d48a6566782e6599a518ca311509512e028944aae6f4a842e89342ae6b045ca8b5733847e08ec0d59316ae63178c0bf83b112e104de03e84e3026d5cbe1da94ef23695cb620884e30979552622f9548ae571174a455729a2e65ae2b93c1f3236e0f5c2b888db11ba45bc4a99263101d5c962ee972381ba51aab90c17f25315c7e1da91ec946324444819378845348241e387e10b1a28c411451b1a3621fba245c881110a23fc4c187ef0fd616c4245571dac0216d4a0056698bc659a2976c9150b6a4bb2b8cc17d06fe5c64b8dd5c104195c66099971787b649740df483581aa20d447483f2ae2b005c07d571382e60832107c5e302fe083a926d24d04195c462f380df21b95c3e2f985d2a33307cc8cc570d90f6254c8b789292e17203c2b0860c90bf20f442f810cae1306ac1e19316828f06ac117810f028e023aa35d46b0c1d1d0e1ed813b06f61d0a05ac105016a08b2b83c75314a94ece0f980df09ba4ecab82c5410fd95ab61bf818121995a8e08b942890db21b447145178b9e170428b83f901ea12aa473c1ab11cd55ae33c956aa157) (ReplayFast.packedGroup 6 0x6f41ab8abe81fb0b4ca6140c1807604fc16c82d30182469c6d882691bbd03060328dd300ca00ec7a482d3027e0b6471e82b7029e0cc401d80651e9202de3bd8f50810724d439c40098182348c6928e3d1ba63d24159803f029e153cb7583310f4e002405980af00c6152c8994009aeae002201dc3e7027e0b64364806505a600ec212842b084e02dc07e808301830aa4132911d008636c2041ce3d1ba60304159803f010502de3d18d231a4a38f46e98f470182011c07f80f92732127c00b801f016e5bc475680ad050e259c02e81d90d0609dc4509123058e0e244268251075521368e481988f474ff402691a71b623774060878b81fe03e424f801f0e6f06640c886a78b46472207ec03b0856019407e8ee5234e371a07ec065027e0b6407e803b0856109cba983e705a61a9c01d842700ca3d1c1f394b10f623d44a7086f38efe20ca353ce3d01823d3cb5f86a681fb00ec213842b07ce04fc16c86df05a6213407e854101fa469c6d88dd901821a9e1ab8c210d3f156c2f880fe81fb469c6f140c1829e055c6ee403b818200ec13280fc87db053c0319265015e06bc91140fd827e030401d865f05b21b7c169884d223a469c729804d1b6238bc56088e911e2456c4a182431c7e0c3472887590d021a7a01dc13f05b201941698e3d01fa3cec01d83ed06163ab41868f4d0d4e11ec7ad8f468d4f197c35383ee87db00c46e9814f01fd00ee03282d3027e0b6471e80fd1e760c2c756865f08e60c347a686a707de0fb40148031007614fc6e98ee5029e3c5c07c46a78d021d6436488e911e224d44a68737218a1bcc7a88809096a1f9c416877f1e8d18c61c482c681fb019407e8dd305cb0a4c3c540fd81fa1a0c032813f05b238f432f82d3029e1e9c75680ff08e601741f788e922b6448207ec68300ca04fc16c8e3d0182197c1698029006200ec6e98ee5029e03e49cc96ef1d5a075cba9829101f9030632f813f05b201941698287018200a401889670d060b9471e8dd3029e4e6407e8eac85cb259c34182870cbe0b6415587a301fb5d4488440c181821a0c318813f05b2019416988ef12ce03f4154829d1eae38fc02493fb1ec61a9c1ab834b1dce3d540b58aba81fb019406086830d0225a2060c8b911320a1c32f813f05b20b4c55a829d1c7e3abc35280490182050c4a080fd11d60b9255ac065117222647568aa786163cea45cc2871172197c09f82d900ca0b4c8848aa71282250c475885107de11cc4b38057010e04ac55a829d01fe38f255ac0ff1c7d2a9e143865f0d4925a679d830d1e99259e4778dd5053a374a477c2a305563cea45cc65f11425d8c4544899850e1e2c09f82d900ca0b4c3d182ab1c7a3ab43d3c03f029e4e623d1c2d31ba636c46e0804908151e2e341842b0062197ca3882430dda526a375c77f06611a9e32f803105361bac1f786f10dda1e8c4b386a68dd723bc478896912861e8c37586a6827f1e2c7b488991ed604fc0328f3d0dbe0b4c42682a91eea197c212911d04ca099c02680431c8219bc7748dd709023dbc2a08ac111d2456c45c8ab51eea2a9c1498f5306c21e9a553cbb3239a2ed23c5c899027e019479e86df05a60dec3c5884d1eea4474133804d008619bc7748dd729e63dbc1ab829b037a2a9a3c5c28711323dac32f813f084a019479e86df05a62134a6191a7053a3dd47b78dd71ea61a0c96f86a5260a39044a08ee900921e2a560c03b2301226603286531e7920de33d896a827f019479e813f1ed6194e02882d3259d04fe0328f3d11320ab47b7829d1ea61a0c09f865505520a1c36f8dd708560f9c169884d1eea20dc02686530d4a39044a0878b91d61e2a44cc0651e7a0b4c44c94c31edd22660328f3d05a6593409f8dd700ca3cf4169911b1ed610ac77494651c821204b5788e922b6447441d8f750a8220dc44c8ab586a23d9c1b082431ea522666098c110be2512a41bcee91bae3da40f281bd06ae2ad23c5c03108560fc449d853f08e6066400f833687330b4c123c043223904fe0328f3d05a640ca041d6f101f1019636f82d32ebe198416b82db1a5a39040418dd7007e053c12382b30662153c1cc80af016604fc02a806500c6075c0f1858f1ea6515401c854b2eb20a3434182771142225412e834d06ca3d9a2a5c76d0a950e6601f814f05a60e6407c454f80c207440554399884a0acc0a782d306621d5c696975f0186031c06096ef26223ac40e881d703c60024bac83a51ea61a4c1b6858f2bb20e62004c76d088200242c7826f0a970da418d43998eae1a641cc8f53074b0a34341805d29390e66184830d06c21e041d683a30fe60e7a172c47307dd09463fa88032761091e12897530dbe198416b82db1c82020c6eb83a5048e053c01f8d2d2ebe0b4c07f80f905ca128c85a83ad0fe63dda172c2d705b6390416980831bae053c07f803f01f211a436f84a90bea0eb2123d455029e00fc696975f04a20b4c123976101fe03e4239849d093e007c85a9767216620dcba28f66848f053c01f945506a600e4696975f05a603fc07c849f216a1e2c3fa83ab0f5e0e241cc866b1ece5d6414b82e5048d0e9616b82db1c82020c6eb814f007e34b436f975f05a603fc07c801f033206442f885a3216a0e9424e889923910e9616b82db1c82020c6eb803f05a6053c36f80f901fe4e6475884690cc2)) (q (ReplayFast.packedGroup 6 0x262c48493789dd321e44b34ee1aa7a1d8276cc1851e45371e393810514a92a9e92e9210902b1cbc94840b7980a02dc40a490b82fa5c5a1fcc45908aa0fe48c14815a54a301a05bcc05016e2fac5538beb016e17bc485882b161e300c5f0817d1b8e2de4b9a8a5f2e320f6c46d88dd11be2384481916f12a621e4435895f041a06fc06f807d025a2fd45f89313102a2fe2485cbeb016e2c3c4858dc716f1242e5f0817d2e6a297c1ed88dd11be254c43c820d037e037c03e890a9d5f049c87340b7816e2ac2726c82b235919ee03e867a816f3abc58781f305f22fac72683b50b4e17bc5f080b718062ed45fc8871103e5c9c393810502e6061486b8a552b5620fc5fe40b78bde20ac8d6861f016e2fd2758c7d329e13abe58782f916f20e141e490ab1386239a726ca5f0d12532a485c90b17e139263e98ab69c830f340db95ff08b538fe29288969c5f1f041a0837290c7218cb5c4e1181be5ae4870820c9bbf013c96c4ddd92a6586a6edc7c52ce1375e0d5822f23b93756306856321d92ed62748bb49b8f06841da96329b63049ca8b4d2da2de240c39784e92a15304e082923a9823042c883856f1db12ed61da82209767136c37487cb2d3a1cbc2b68976923f247ca864abd87b60f5c1bd83af11cd0886397973b0216088255dc6e909ea454255cc7532e6d2ade9138810956b468c1214aa786fe2f8247bc5e30b3a23dcb90467b86fe19ea4b4c37f030249f24b3c59d23ed24fe1e695569117042c27184110342222c908493b8d3e4c240f2490ba1a22fd2477c511094522e6a2493fa915304ac90648a583e61fc2316c0132cca18b244cc025002a0644316421d83e646ac452821c90c74384a05486183de0e7a42ec5f527c9151e2f08546909b010499e4839876e5aea3d1c8cd21911e2e018893a8e771cec36e4767814608ea2a3c5950a8d1c7e10d89270ac6182a385c4c90459065e02081968d3f013c203467b83023842318c5f10e15189e010802504164f321b6c1f312f10dae1b5836d2d79153e08596792b31152e41d944b2239128e11a8626893f178c80040b78a1e02da21dc5e727650eae2cb96ac867307cc0d0923e866b07cc86642bd842e4a5488a427788223b6209fc4e12a1102de2f393b317f1019633487670e39002e36687690e3d00262218fc680030b4c1d68065027e0b6405b8e3d00163d14004975305a6012c6928d230d92102c06083a31d5a04ac0a7815707121f6c6e98f4700ae09a47a68277000209443ff8f5084a3012c8d440019d5a0e2402b82691e9a02fc10382c7115e453c42782711e7609440438001005a06ec0c88ee484ef0a3c13b4269817e12d443082c684a310942168f490cda1db455b410d8d060a4419c40b78012002c09f82d90ca6392405b8f9f1f0e0b4c02493fb1f4a055c0868ef106ae469c6ed81e5037a2afa086c04927f61e2a05bc2d91c92099416982d91c9209a47d0828705560a746ed8f59057a54c201dd659127d0026005813f05b20194169800900763924485911a80771acc132867b21b500260048e3d1e8a02dc01d8f47093a03fa01dc0b700963494691803b1ba60acc2a7810d1e76018c93280af03c610ec1b6858e821b0acc3d38ead06621d7c02e8683224222a446c94bb04a23d3201dc75f0caa10b401d8ead021a0c2c79d833506263d3219ac6810d460af6ba7893e821b0a4c553403b80da041405f8057026200ea05bc6550256053c0a181571ba63ab47a380bf00ae1d7c01dc03b1e9a12d486280b7021900ee6e98ead085a00ec13bc30d1e7509463b78f5080771a0c14986a329324422004c00904a238f47a4803b1e8907663ad8685096a043439c80b791b2218a01dc2b50d9200ec05b833082c7012c8c8931a8183012c07f83a3075a03e425187db216900ee15a82771e8e3494691812b02863ab405f805700761db47a684b5021a217489181628077564c15a866d00960f841d183ad0fb64064aba86b923fa10e2005c13f05b20194169803b0182002c0ec82518552530c1328e4c83b300c432f86c91c7a3d2415a82771e8e0ac4474913b016e0cc40a18ead017e058e8bc82c680170304036803b027e0b6403282d303b238f4ba98f4900163b940f281bd02c63cec152830b1d5a09447a382778efa52ca128c0570062197c21482b10262589a0b1cee5037a0b6471e80310cbe0f9c1ef8059051e058c7a384292eca0ac20b1cee5037a349469182d302ae058c79f82511e9e5afc34f83571571094633580ff0f1a124c24f87af0fea09442e98011072e44920b1c28f02ca0d24122805904e2228489a8839057a0cd2005c06503b204fc16c8e3d01820b4c023840b1d5a015c0058d250062197c1f386c904ee06ec0cc853f0b46058c47488f32276214c1d585f323921fd4788812b02ae02142148f4687573ab405f86310755058e018865f05620fcc55e8f46801700c432f83df048a007c0b180f90286055c7568f47017e015c00582b084ef011c01883df048a06548ea81910a7e11cc00f816307e603e447981431d5a02fc9cd41d9818200c4036803b0cbe04fc16c82d301fa39347c5804927f63ecc0ec896b0c720994143829d1eba09dc7be834b0a9606548ea81910a7e11cc0b183f32d6223a22a5c06d1af509de0b5956303220e449b5957283b30b4c02493fb1f663e2c0368ef503ca) (q (ReplayFast.packedGroup 6 0x120e2f983e1002a00940c8855485ff0f8400a83e3003a169435a851f235105de1f0801507ca00842f68513095612a417f80f8806700cc4f58a050906283c0bb8a150bae269c3138a1d09ca183c493892922de254c883887d145246444cf462783f2120c50783e10c4e266c273927701a6037c06e89fd13861454b7b46278a46267c9eb887c8a8b0dec1c195e5137105de50289eb0066120c5078545133e14c44d385e302ee189c50e4177934e07e400a80210a462f8c038899b144227f40bb87cf046233ca313c9a703f21d5ca7c899b0c4e08c4a9989b68c4f1d5ca7c899b134e07e400a8021241627f407d80df0a6a33cc72a8a210fa6209c51445458066169450289eb0906283c2a28be3143a269c43e973110f626dc8b78fc70f8a441c514454593d600cc5028483141e28844d385e10f9e14c42fc83e107ca07e443e887b110a24744c1845f13fa17b4289910f0951120e2418545142915762f491fb110a260c8d045458e460e247fc8f0717c628a450e85338fa60ecc3978ab68907168424189a703f214cc51091d50f9e27f487884d90aba4dcc8a589291336442c291950d143914ce1f089a70bba17cc2aa8173238621ec4a9916f12524704514860d0fa60ecc2b0880e8907267c00a8025032216841f085550ab2269c2ea85f30f2a43f46748a208067281401985330a8a120c2f98a1d142a27d42728627133e269c2ee94e31399189e2cc83e10b46269c2aa85dd02e62f94b2a44eba89e4da49bc448393d600cc2998545071228141f083e5142a28744fa8a0f09ca175c9e38927125245bc4a991071452180c3ea84eb134e07e443e8213133e034c3ff862703560f3c24189fd095614b4447c22f2821120e27293c7125623e449488fd0bae1664208845f07d2120c9b144eb940a287450a84e5141e4f1c493916f220e28a43ea85d713ea166444784eb13fa17d45028a1d142a139450793c7124e45bc88391231451223e5028a1d142a13949e3892b11f224a44a985d713ea166420889a7111e470c4dc85410d3a10ba447ca05143a285427293c7124e45bc8838a291252254c43e9113133d15162998033140a151450e8a151442283c2728f5b1399151650e8a0507c20f9450a89f514421394a2287cf0bb624a4885950d0fde59f44fe86df138617c4b4f84a901ee14b2299c03313d628142998a1d218a1512391c3e1002a009439145458bfe0e244fa84e10a8a17bc3ea882722411c8e0c894e08a8b269c4cf89f5002a009400e8a210f8a15140c98a0f2e6205fc4db8fc72e6a266c056807d1b96185c30c8de48a8b167c7548fc7111246ec4db45358f9e17e422f891e8a6700cc50e86490066190c3aa89eb140a27d44d38a2909c207e41d991070e5e262c48491e113fa14cc4db83c91f3114ce883898d111e0ecc9ac95db133e52344cd4109a01e3a8416a904e806727ac502803313ea04244d3417793fa266c5109539136d0426084817710560e2419683a882ef149488a84a302ee267c507973113fa26dc119940c82ef445425185e71e42267c50783e90a8904269e5807102ee04221eec07d0fb1042600a802101f607e420885f907c20f7400e899113fa266c514845f09ae179c06f940b27661f4c43d89b719e6240c48e957d046212e429985351a0a33ec3998731015a267c084865f229a337a0bbc07103f21b7c0bb84d513fa266c22f85e72b7505de36f807103f2192431d81770e461f9c05b89fd09ff117c26b85e72c02038c9a0417780e207e43878a2b002a008407d89fd1336179c22f85f909c6502c06f887b19fe2472038c3e1002a0f940108f02806727d44f58a05142a1664019845f0bb25544493890328ea4de40828727134e07e40bb8a2900e244cc4db4177aaa2249c8b787d30766203c2b384fe80e34f04a838a2925622882019c9fd140a28548ee84df0b321d5c2fc83dd134e07e42ee86111252254c88591c3042600cc06994e51336037406a89911442270c3e787ed0fde1c4432e969f0be2283c298854102ee2114423846100e24e0437b51f785ae35ca8eec38907c227f40cd83a90a3a03dcb7b51d58be253d28e0c53907c6168c939513589721c9c89a51a98156114a8d1c5150e225c0a8c8c53907c6460e2d49272a30308ccb0251798a4a08cc44b514fa9c24ff4a7e514586f6579289ac10522670f34b7251238712180c890c64b0c4d3c1e30185ef0faa209c94086269e0717b428c84a91e0612aa35ac3e107c6169428f86b49e071c4407c4f019e0e3c041a5834f1e0544268a294be99e704ac2fc847308be179ca0580df01f621ec679891c94571f4c3e78a2aa20f0ecc87650f189b25adc4939372a1db1f4c3978810a1c30e0c1ed50db83e6470493e50cd8fb64002489c597122543162d3937aa033168c2aa50018c0a08149e64ff98bd653d2783cf011e0e0d241a68ff89f8f18140db952e9f6716544bc49ef89aa539c4f74fa58b9217142c74fa184f60cc246ace5b1cde0b5c744483d907a23527cfca97175e32d421d8cc498a30ec46284f7d8be647227b9c5ed0c3d3dbe2f7861e91b3236445a4f6b8f8a20c20ecc6c503b13d9e32b842b1581221e87485a9110d3d7620883e921e13d6e2ed963127893d6627e973c9ea721eca0548f588220fa422f962111ea12e27a4c1f90b3a0fa406f817f12ad3bd68e393729de3) (ReplayFast.packedGroup 6 0x179c4bf85b30b623114a05497f8bce037c24495bb11fe16d44bf87ee99e707ccaf84ce9a36e0f5c2b1969498230a141bb4ae38fc64dc2569c1bd0111096e33393df04b52a1e854900f0532388a519ca2f280645d2517c03508fe04bc0744a21872e05bc892433d867a1b52507c2531bd63fcc1498fc4940b0d341a89012880317c420049fd9c1e0a2c7fd49f5a8b23c224f7c4d9150d27365178a3315c613d456942d184ce447431b800f05a1270e8308f2d069241e24dcce351c720d2c719499f8cc2524a314c65f0c520fca4cdc4e72e79264626e954892af3a6c85182db200d247e0db956e922f3ef47d6875b1f75239631c924a91331d4cb80488f896212bc296844521d520a63a981ab079e049cb80822d0b124bda3cbc2350b4e20a2324c75b101918ee43d928482ef192431d81768e3f138c9a9471d8bde18947b785a7046d1c6e2bc92cc8d6b037409c462780fa36fa012c3e1002a00940c895790ab118560d5888e8c1708fc8b045a58be643320bbd4fb123e05da110c4e904411516274973a8a4717945d944eba7c6237a17fcecd2d41087e05290ea841f23fc4bf940083370f0c019d7332851008632e86f70f2e45aa00ec01d004226dc019928313a905de1f083e50a3617b42554021934e066c0bb899f0342008400e83e1002a0f9401281f3043e285428d91eb0bda581490585910956283c0c989f501a605fc4ab820f1de621fc21493ce843f05dc4cf85dd05fe05dc01989d5043e05dc4cf8a292e3e27aa10fc60703e61f844f5922f0bba267c2cd860d126648641ed898d0a8a283c2bd8482833705dc10c8021003a00cc4ea89a703361f8410f823885ff254c494942c843f0f841f286490c76146ca7d85ed095603dc3a392a50e39066e5148177133e008400e83e107ca07cc0cd8a150a3617b425589eb01a60ed44728889093e254c50795970419066e0bb82190c0e08e20bbc021003a2814a4694f7142a27d42cc84df13d6269c2ee860b124e05dc5149333233228740cd8a2082ef192432686430c76470450793d32175008600e803313aa28144fe802102ee28544f785d91bae26dc10f89f50a4616a450e853907c6183c4f58927266633a210fc177140a00744fe803313aa087cafd803313aa281400e89fd02ee087c50a8599143a57bc275421f942a16645148327143a1cbc2754177804227f400e803313aa28141f086430c7608d40bb89f509ae087c34489b90d7a0bfc292889723ea283a17fca29140a19243218a1d0eaa1cbc34e8fb0843f08d40bb89f50b4e27f41f086490c763e549038a1d14423fe438d86e925de283a0bbc52329f10086502801d006627544cf8021142a05dc4fe84d9134e4b2449489532d4626dc4e681f30bb247e20bbca050066275400e802100f74a0c11c4021934e27ac4fe85e7133e0f841f18021143a14943918a0f0b2e05fc03d84d713ea169435a8453137201b41c181bf10ee254c354820d08fa5c8203dc99f0e46283c0bf8015004a064c29285e707c20f8c03d8ef313ea08cc2d286b508a626dc4dc806d03e60e0c3ec407b933e0f8400a8025141e064c0bf8f268043267c4fe875729f227d448b8899141d007601989d5140a266c10f807b134e0bfc50e84e902ee00744fe8c1122c226da00ec177140a00cc4ea821f00f6266c4cf80150042007490589f5015a01f48b089b7025226420bbca050066275410f807b05fe28741f0801507ca192429c8643003a08dc30a95010bda40043f0817714521d5441689f5015a55dc397909a8c2b087c11b899b140a00cc4ea807b05fe28744d380150c92008431d89fd01f6037c31385a50e3e185430e90cd14421c6c9d1471f87c200541f1801d08a6114415b80aa8c4f269c4cd89fd01be005401080fb140a087c03d82ff143a13a44cf801d13ea02b4294862685ff266c4cf89a7002a008400e807105fe27f407d89f5015a037c26e807d2b1901ee01989d50e3e26dc609871f136e266c10f899f142a2814273803313aa0f9429c807b1442540486689a713fa17cc96480df141e24a40bf945c80f7266c4cf8a1509ce176c4e192c3124e24cc43795b114524d6c50e8325137201ec09d49c387ca14e439389a72592249c494890312a6504c25d89fd0b665404510894913991c7e4cd821f133e285450284e7021606844d381f325fe4b2210fc03313aa28144e1821f136e28544d385dd1336139c08596c71336139c08589a70e3e1c9c2ee81f30ac6182c49395b126ca28a48f289ea8e3f17740f984e70216514cb3c871e843f266c4e189b7140a269c10f8cf3143a01c421d89fc99e7169c29c83e30e5e33a69398a28843f270c4db89eb0b4e281400e8021025200cc4ea86490a720f8c3218ce9043e49cc3aa421f934e07cc4cd810b1f2a01c451489fd076a117c26e9335043d33a64d3899b021600540108ce900e227f407d80df1c5533a608583e1143a13a4608939f1dba27f44328513027627d4abb806d1b89270e01989d51386476450a49c3806627540d582051336281430384e719d228a41e3822d134e04146799725138533ce3f083a1245d33a601989d5140a266c27383e12476269c08285dd2e4a183c4e189290742442c510957922fe55fc2d191d50ab227f4515c1731c2126460858dc0931b1774921455d82e61e542ae491f81ee1c72313c07d1b75)))) (q (q (ReplayFast.packedGroup 6 0x187a04dc1971ae2090404d426f80c60b4c153409b99ce00bc03182d3013609bc153d0b10cca196c6b791eb1ad109be6b385c70afa224c44d915b10a2097468884cd00ae04c45298a5909c2021a12ec313061635b4a548d58848318746954197863e018a04dcce70afa15cc14c828b1ad2356435f868d0481018e2be85731ae2018c04d8287032e339c14c828b1ad235643bd86bf0d1a0cc42908241ac46114a0cbd1dd01360a1c0318d712176199412b8d61048216ec2b9819706621dd43bd882b0efe35a43108a13051a07741ef8d59008a109a0cbc5bb0ae605640a8c15d0c41026e12b8d61013600bc01c8ce7032e345a04dc3ad00c635c412b8d610fce20ac05b809b19ee097419882b319ce0ad40a88d6884bb16ec2b9815702a618820a8c0631ae220ac85d866504ae358419882a1184609746ac40918a6e09ba031c2571ac205441508d59056a35a40318ce72176199401780911846097655a825c82a335c415380911762026c67b806319ce00bc85d86651ac60974449889b113a456c42889250e6a35643cd8d690616284c688805702a20cc43ab887282a304ac0ab8151010d1e6e2e4857f0ef65474418473580b2090c6b4877b0d7e0cc4212812b010d018e04882a71ae242ec33282571ac20acc5d8809b19ee053c01f83310f4e1dbc6888d6d00c6358c8ea8bcb1ab1026e16d87fd1ad5024639a82871ae2172c2e485c70a7214f42bf877b0d7e55d441883312a3a35641458ce7012205140a7809b25e11cd61538d710ffa35ac85d82571ac2171c29b85bb1ad20a3414c8d5919ce065c68b8063007e011467b8d6509620b6c2a0848117e5018e12b8d6100c61e12213c5390a7a092c03180270b96171c93280ab028a03420cbc5370a7a075c0cb42a79ae2584c6b482a71abe1b8c6b384270e6a20ba3c2cf5b1a551cd66b58d710ede35b4362875f142642ec33288090f0a22cc449889d126a249439a84df0d451b8e6b8877f084f20cc6b843df9aca0f7c6b58d690b8e14dc2be85bb0ae6359c22884a9084e11ec6488bed07de322437188f10f35357e6af8d70854f35c41538d5f8eea20ca509c6830d0235641868d6c916722cc8ba8d170f6a33da3c2c5c90afe0a34a8e8d58854f35ac85d82571ac235c4b098d690cca09042e4857f106620bc3ab876f101235b441186c50d020d7c6af878514260a9a4c8c42b132147d62dd85730eea4f4285dcd6f21760eb28f5c53b0a6e43aa8f2c153047d358e1ac87b51a2d308e12b8d610a6e0d6468b8385032930360af8d2a90e71a8c3bf8151885a359a058c03f0afa15cc05880ab02a21142137c425085610b46b296091acd095e137853710e6345c12b8c2102fe2c5212bc87306f647aca9391e519ce21cc68b826f04ae35641bd82a302b230346b48297176d3036151830d0496172c2e485370b021a34a3e830b2992376c6b2838b061219ac6b1822d1ade15046068b7b076a308a8f5c26f157d47964398d1704de0dec2c0857300da06f40f58abea1771fec6b8487384de14dc29e87b519ee00d40cc81950082013c0dd8ce71aca0a54333825d113621441738d1104ae10361858d5884df0d4c1aa8d171ade09bc6b482970f6a33dc29e918523ca35942068ce68f6b011caa0440d863235ac1378d6908560b6c85d431990021ed2137c53b182e35c212bc37b04de103412b83471bd60e446af425784ae224c8ad840d051221cc138868500ba35b418c8d10a3cb14dc29e804103311eb62e385370b761eb2845c12d061e34423d6d375080d095e84582890a6e095a206c26f06f615fc2c0837684af199c33086650cb635946b58d6f1ad2103467b825705a61dcc40087aca117422c8eec02923ab00bc01c8ce71a2e064e69585370a7a074c0c945758ae615d2158c131056146a609781d8856311ec15851a18d0a2ef439cd6530e7146461aa96f8a3171dfc2974d91890236423dac6710f6946261c18bb6a2d711fc6c94c8d89f213f4646514d87223c028a5c595244144ce2d480a9226d322e64584f509e229da645ca7309fa322a891c3e916b942660f9881e917b22f474a909508fe426245ec8bd214611f475048bd88f6120474d43d987b222f440851218f3e2d72887c71d047543c662e84ef14dd43ae33587b2a19b5a2c29750c58a0608ea85dc48104b53fe613891471261243e36594a9228e0b0a19dc02b0266021a0ecc05d03b10ac61588429224e243c19d41d9817207627f9c7c123110fc621583f09f8f195434086f526321a8a70cc1d32e2a38627d8c771282d112e1da844a9a6b1f84ad04991806251c2461c3b11185096e01e825a85cf00ac69a42d185ce0b4239dc5e51321198e2f4969c8313198c0c4471f8b3a1c7a13ec7df0e75024e049827c9f33165cb9047a58b3e1e92158c65f05613d6e0ac943e9e4f19848c54deb8a7a37aa1f9c66707e5019636680648e430bd43904dbb8b2e59a2560c66315811f8e3c496ce83731f8c6dd40978372025a790c3cb2abd1b6e06786da8d831b0400e49f193e20072783c1672c85036e1ef80da9e0713a49b043158fc20c5276ec5f92af938e62d193ba9c671804aef4e2b89ea55a26f5c5812a3d37162ef93e08bc317849e24dc18b3259526ddc7c12c5534163e3966a99ff17acaca43f3807a0fca67dc80d242e5cb2622c1730e8525fe27996c08b63) (ReplayFast.packedGroup 6 0x17c49d047dd89ea1ba43ee4bf38bba57c41eb972503e22fca363c7cd0d8e1fba5f9c10525c52fbe0f581e5035608ea480c0df11062404993940a91db197c1f788ed0df12fb62ee8bcb97ca42e2570c3470696404a519c2db14652b760b4819895b316342bc815f02ba07b2569cad315b23f5416c8e5c95b30b6c16b8e7095a73a447fe82d520852b0646a82d905b63f4a55ad0b5066d2aa62f9958094a707fc1d89638942706dc1e49152930b17a497a496ba9fa4a7c4554945830a4a148718a84926b167447c8879268e10c2492c75929790fbe32f803707dd243e32d8299216122ce14988b2920f02ec14582d5121d23c62fa84ae916700ac36c489b8002393c7b882d51e9521ce2f79518909717c49474843a08e3a5c16a90028eab0074a178754906f19d417d896a8fbf1774b62820c8fbb16cc2da91b109111f260fc938c8f3714449814785a7ee164c2cb8ae48e6b06dc11647058fba1f7c8d794328dc707e42f495c925a91a8e2cf943a8ccf003499d45399ff60d247f6452b85020dda269c00f120d114e0d78451ad7a0de2214c69306f1109e95c8650881b01f4a3443df97064f4c624438f8cda19ac8e4438b8bba415a19dc011015d0bde2ee894485cf08c4a4a42b9998e08c45d242ad811e079a153c37d06fe2aaa150c59f229109be2d1914884bf0e3c1ed425d8bd21f242df8953221608444c287ec84af5b7c11b424b8fc21f541d3424191ba0f5a0dec8cd11b5065e0db81170459064e29e967e83170f0c8a940b18fa60ecc1ea91391a4e238a02ec05d1b22366a04dcbfb17ee1cbc5ff40898eae20b2040c801260d018e68d8da30a82364a02ec47d22d500f62bf858106e900ee29b853d0b0215cc0cc81ea807314dc29e965a801300246a382ed0012351c01d883b0072339c0048d4700764ff468b802d050e0a7415482ad1ab235846b480590d0600f46b2842b15a65964425403d80124b446a3403b807200246a38d6f007a0174143829d055a35646b48657106e35a43418ce700b23594215803b0d490176004964d1a8d00f60048d47007a358402e8d690cde47ba02ecd170012351c01e8d610552446c6b285410072339c2be85810ae61a64215845700ba079c031946519ed018e29b8bef0b8e16ec0698063191212ac258815f0eee0cc2031c0e3166901762be857300721a6422b8ce71aca10ac2e385370b760204695815302be33dc6b384ab08fa322201ec03919ce345c01680091a8e14dc2c0857306f606f40f5803d050e0a741568d591ad201643418657260a35948a08425283500f601c8ce7037a00246a382490b92171c29b857d0afe446c6b2854115520a3c14d8d591ad219bc185868d061a547412e8d6d09a62b8456e872f15b100e60048d47206600241768d46801300240448d16801334ac0318d11007200f46b480091ab20a34341805d284609ba004c00902b2095c6b081dd056602cc01e857d0ae6109c02284510b961604184822d048208f2031c09b1a56095c6b0800903ba3594031814500be00f46b482d30b9214ec29c857d0afe0acc7ad830f016602c4009842519ee0c4c18583210d2e208c6ac828d04b612046b58d710e0a20b204dc2571ac2002402f80450f09024632d828d0d061a8a01ec00900c60b4c12b8d610a6e0ae4a3e8d65007a199c0cb80891a2e47ac6b78541151a0d6412f889b11e2210c8598ac108e6109405996f10376062c06f941519ed02260048041032500262e3857d0b7615cc67380910012359c0448d110262065c04d86690cda35ac2548d6508a611ec2148a7281370244673809b05163564346824b054209763b9876d0715026e0cb80091ace339c0448d110262015c2be85c7099a095c6b08091056a026c017826f14a6295c44d84df2b050226673830b1ab20a2c017825c8013339c017800906163564145825c8013339c688805701221df412b8d61013600bc03182d30b96171c2be8581181a0a84695826f113621440048d6501121094297852d09a60c4411690c4811300bc2e585c70afa1604044825b037611cc11e852b045a0c4426940098efa171c2be84430cda0024296868709a50a86673828b1ab2026c2e4857f2a3a20c46b840918136339c0178d69053209bc44d8851054204ac1538425085a024403e8d6719ee0b9c8458d110b9215fc6b8877f10624cbc29642a79ad20a84673802f053209bc44e89250cb6026c03185c90afe0a9c6b686810d461d5c3ac8d711ad60bdc4188cf72116208a153cd69054204ac673802f053209bc44d88510136172c2c082a71a22015c0448d2b037608f4188822c854f35a4673802f05320976137889322b60972150cce7005e0a64137889b10a244ac04d806305a60a9c6b3833b1ada0a843b88ce7084a024467b83df08e603a405c8d1102964f621efc425181a14ba19dcce7005e0a64137889b10a222741538d6722ba224c8ad809b00c60b4c19d83df1ad61bd43f386e28677021c02b825d1a210a9e21682a1810e015c02c840d1a21090630e8d708137339c017806304ae3584153809b050e0ad4150826f1ad2356444d889d00b2214449282411ace10b4a98833b1ad60bdc67b4241848235c21efc537084a10ac6b2849b2b590a9e017875723ea35ac33082a71ad20a64137889d124a35c43b7877f1ada359c34094ae854f16ec2b9877b0efa)) (q (ReplayFast.packedGroup 6 0x36e2385c8270e4e1c6a331c12721e917361e285110ea654542c4939689771d844ad895d1206442c95b84ba82f7333c0bd86070f0a18542398ac11252442c4198cc9181a1ba4624866324f233420bdc5cd101220b463b8ccf19922b7c6638a0d14161c2c6248c6b174a5cfc5468abb1956434464c84fb02f6332e1bf8c2098d717a45058a0d1bf61cec610470b999e1f2c66483b31d9e2e94b9a8a8d157632ac55b87270e5e29d465d45cd8b9a1c2c6688a8d0fc2333c6648adf18d62e94b1d923a98d756c439381f30ea632ec274967918d532e627d817a97bf56c4189923a8e1731dc2e68cd124f220ccb9f8ba5199e2b7c0f98c211292254c46e94eb0c330c8c5e945cd9892173463b8ccf19922b7c663950d12ee1f248828a8d23762f7a2e6cc49199e07e465587cf197231dc56f8cc719a22e942f68617036e17341ed837b070657945e945cd879a06dc2f488dd12a6442c10987ef01a61b7c25785cd0b9e4d0c189822c8c2f0f340db87c50c06144c30c92a12e6e08ac2e585d10992192c30b858e8c330f340db87c50a26187430c864b127e17443858fa4997331dc56f83b103425aa2635c87b18d531e6a778f5292ff037c4bf45b18dd213d42d84c6b9292308260fd10b12a65c7240ec24b10392f7eb9a8ba4935f3e6cae394da93371cbc67d4633998e18565ae809b813618cc5ef8615133506f60de838c933731dc4cd9113105226ba4cdcc770bba5d045468cd1076607a466446158c662f7c04d8389195631ac1d4899b03564a9c75783c90c2a307c5464c6b98d61d1e125874698d7026c63b8cab0c662f7c1968a8d03563abc1e48c1f8bba334465d89bd09ce183a5ffd41f024608aa5fbc5dd27d92f9e06e960e93372fac1938eaf151a266c635421f82e6087a5efc09b18ee2e944b0c1f90bba0ec44b083d6941321ec4a9910512523752503c24b245d26f6493916f0fa60ecc40787b91f9518ce319809a937733449568ba48c672b7c17cc38b1841026e04d8b5c83d357d49f6409b813631220d1c7330c65026e0d181e9174a26eca438dd7151a387c91d81050bba181c65582f9246a26f4b92860f125a257c499886f24320ef450383db02760dec03689af04f6550c8f995ab067e066402682bb063a1a6404d8762940f281c65c49bd98f231aa17cd487003a48ec0828205077a181c3ed82f92dea0e1488994df04f647cc418857f0f8e1e3c19f9501217e284c2339253013a1944880866b05750be62ee83a12e460be24ddd5fb0eae2e946eb8a8d24760414a438c1f064228246028bdf137626f45fb8be717fd307ea438dd7151a48ec0828ffd14135c942738cba822303c42348209022259b2503ca071412307c6668be71995387e27e84e7197131e663a8c792d96183a5f3c4e726e6249c76687330e6224a488587cb0bba5a0c3f787992e4618ca5bdd13b1c3d07a60d18c770c0e07a491a8cd12332333a0f4cc7703d256c495891130ea626be2ee8c2119762f4c66494eb09ca4e2447141e998ee07a41d08b7b135e0c8c54641e998ee0ef40d782190c0e0c9c11d8b7b070a47ccaa181e903da0cfc04e819896f717746108bd306fa334422583da935f07cc2ee8cc917fa13f4a5049ad9dea26020d1cb5d18922b7c30381a3217a181c91a89ac8347181c85e860704722b7c0ca89af18ee2dec40483c1034630825bdcc770c0e20c45bd8cd0935f495c4d6cc77107b3344b8f8ba4834743f449588791252254c2cd85dd02fa0dfc777820d03862f9c93e8211077600ac0cf81a3135e26b40fb883c96f75c7c5bd8efca0871394766503392525a02815c3572c6d400e078929a9ffb0e845fe4fd58e5e52225bdc17d16f53dc606e820c906b48242c6933882f70f6c470886b11be21e403e8f71242206fc09e89350d36067c0d1817b10691cee0d083b50f965a943cc879d06fe236c46e88df227224f48828813221621e42b087bd03f607f4b4d969d240649f43628057005a2102107c20f0e753dc603e902b07b53d3e1ca836e91f717ac2cf93a9071e25aa3f4c72f0f961794374845f0ada23ec4bb87e89e870edc8764f1787361b6c2e94eb98c7a55ec4b54e918b3e554cb0e896a9ce3169c11881ab03cd397603e837f24d604f2705c5ed24650fce9de83f2854f0a9c6cd4b4385b2382a560cb430c192356560903d11aa0b547fa4d9b957e46246074101820228d23a0c53721de1d02570cae120b23fb41aa906c9b233efc1ac8efc95c32b847fd834f210d35c674f83511cf935be21588b287c70f8c1f284cb0039177e2ef914a84d31b2c1344d6d84a62dd26b5c749003a1d12080c01f002204026b4c3571e9d359e29b970e8687193c3e0802706861e4a6b2c8b91e8506d609181b4808f011c0248f009ac7168c45c4d61aade0ddc0b5937e9abf13b41f484869ab300047b84d49824e007245cc5f325a222e47be455b8be6156a29cd6d30a723c2235ed3f90d79351e00f801101f134aea77887a9a4f003c78b4d17818a0cda688c34b1a9133de0e98ce780820642648c19319211acea8886798cf20d541ab8f088cf33c8c1ac8ffa8b8b19e435945b98b7217144034c919442174a3e1c4d3263e50123a7c74f0f8656ba38dc71b24092ee6725812d1d710afe15f91471771322638c85f52d15308e41686248c6719743194c0d8bb65434278938a97f7) (q (ReplayFast.packedGroup 6 0x30721efc1850bc614fc85c8be507bd087e10f888f00b64f4c85c895192664864496d4eb06462dd210fc05b16fa223c2f1821f18120ec42c98d28843f016c5be888f140e092c12b9257184e42e44948933125a254c90c895f035e444cac88bb70e4e1d4c60e84e50ec61a7460a91ab043e0f6a447c05b04ae30945d381f3250a254c46e83cfa22653ac5ea405b879e061412b81ab140e178c56f888f155e164c85c89511c22249c49489330f2a1e8448189530d52486443792852386083494c81f10b6607d406980dd07ce02d44df8c4113a22fa492a87191912313c256842509fa140406d813b188e016c25c49bf835602d406e92a710520e846018bf9137e13f409d948b0972016c06d4aaf911e2b7c1e78185140e095c2f18aae97e7037c9268714955f06ac953882919a632fc2748aaf189a470c4a988dd07b653ac1bd95e517a92abe28b83a1020a300406e924d0d69223e56f83cf04ae06ac54890b912664864a7583db228a296a1e7c5e304ae281c61281ab04962abc9538829079e298461393ed09fa24a4499895324322fcc5f083a118125a9c0fc93e923860deca0580d302e6258c60c9343062e17d438c9435111d1e1685c8929221623f42f187851c225c442da9704999b1e7c4c24adf955e095a396cc47087631020d2cbad173a1f245d440bd8bda169c8e193e902e6034c66681ea80ef21ec2fe8531110a260c363888110d64414085939f277e13a4b31813b26ca1cb40d381a5027202f403b8ade999b12bc28195d8837b06f41eb471790da4f22383c7170e0d24be118892e988713ec2748b972cea2e8a5e9d1ab28c608323c2c4f301be49da2f0c4e717e5095e6668abf030a092c70f8ac503f21e146dc888513061784552945118862ba43ca85ef104e095c1d18ad117a6251456b45e1a54617845744e1f999a1e1429f92db15d22f7c0ca8abf0f6206143cf8efb075a0c7c11b4ccd9d5e14fc3c28eef1c3e21fc48a8dbb0b2e4a94666964f2a065cc46044eefa5460e9a757c7851f2a56c496d872717be3bbc3a98eae9ddf165c6148bad03e63b864b491bf25093abe0bf85972a06309c5be8c1d03e636e443d887f273e21e4530927d1c830c8c1534e1f82fe178c43e821103e62e0a6e3c503251d33365d6973118a51e1629f87850bc633346e38dd527aa06844c38c249bab2e9c5be860d06fe49226e3cae5154a4f4c55f4ccd836e371c1258ccc9b8f092cb1d83232db136e62f19285042233ee0bf8abe999b0e1c6ed4ab9856a0a944b1c7c5079a258a0dac3cf1572507c00e81b4981b1ff4419482190423034411458da6720f1c2c6931699930f1c102839e993300640d493b698971d4c00e91ae989306143cf835a844b17041124c4383e6178c10893c319d530ee0b995aa98730614a0e4c13a5264a12456c8ad277d2ff661c8c4b187230ec61c84e118852f4e38c925295bf5a643f649bb8a363dca40ac7e70c2b0e8405b42f982f60be49e58c7705f205ec30a8adf174a33441da8ecf199e17bc41592970b2230841bf962c8c2b334456f8c7705f205ec30a973f151a20545f18c9900fa308441ec37f12152056392817a8c2b2b7c63b82f902f631241d983c92e6a2a341d3882b17c6326403e8e13064a02ca17ccc770f0a331c2ee860d0c2a334417c81b707921bec4de82051891185617c817b254e390217cc2f918ee2b7c41e8cc685f331dc0bd8adf198e2e948f683af0762489491a8c4882f733240bd86150b4e181c63b8815174a0ae48ec8c4903f226ec66887d307665d045468ab707ae1cbc46e8cbb12a644fc17c49bb82f6185440a8ba523b2312430382b90b4e2abc9038a8d199e1f2430b8caa902b31dc4dd8cd1076a20545468bb5199a32ea40ac5a7046a1a245e98ecf199e17bc943862119321354288869d19764ccc40a49bb98ee4a9466789bb151a304c62487c907622ff46554c13a2262f4cad88c210e4e1d4ca758a0d19752ff60f990992bb60414b838cba9377444c5e992a5199e523465586e928123124ad885cd18421c9c65d94eb09b63b8230ac17b035e331c2ee8c770c2a13c4307893310de4864494895319f6334441889bb07925d044de8a8d1892304c38a49bb99a231dc6638615174a26ec0f983b5189258041de8bfd296e3e7267dd11317a653ac6104ccd83e621c41eb881f0e4e2374082895314aa0be230bc5ed0c2e1882665c3b52c1d31ae0f983b12c1d306e4388dc7103d24feac8893f181b1f544194ac1a9d628369cf88da8ea311949c8874d0ea256dc32890bf28f125cea6f91330f821aba28bc3c70065087e1bd821e82f705ec664425784ae4fc217cd40b195505ee56f82f918ee05ec28b8c4912e630841bf8a0c92e731dc0bd82f90a2e312496d8cd1174a06841da8ccb2c65145e5608ba5254633443e983b30a2e0dec1c18bd3036e0f2413d837707ae1ee44b9451787661f4c1ea88db22de441c4088cbb0e4e04640938a55151a145c6554ac1917e3082506d73f151a48ec08287e7290e0e8405b83db01ba2374470895310d6083409c817d09d2306a505d60707b518ce093943521a50be656f82f918ee18cc3c2817b198e282c11f9161174a06844c38c20941743f4494895325062e940f996011ff90be617c8ade8a2f07e4ae142f9998e0be46244197836e065c08b81130a2e256238dc8df0ae2) (ReplayFast.packedGroup 6 0x5a4a05ac05b016a2ebc0f98021043e2bac2d38c2b250a21ec88287a1152e242c66d892d196a10ec4a28cc519461d245f185f9248924b60f99285110a260c43f891510f644140c285e30bda46b44158cdd2a061e7c2b187eb0a924efc36f83e7219e3312485c05b016a2ebc3d08a9703e630ac942895311ba061410f8aeb144a28a401094eb07ae2f6c1d88c55121632d421d894517e6331465181050a1225cc3a690d69217016c05a8baf185607cc942895311ba53ac5ed890b063a301a485c0210bda016c05a8baf03e630ac942895311ba1e8454b83db06f6087c57581af07ae0ebca758bdb04f60ddc2c488851306220443585a7144a28a4af68cdd1216135427484fb198a1d44651490b8042016c35a960b020a43d466247a180b602d45d781f318564a144a988dd043e2bac01086890f0b53ac5ed45f999ba0414a818563043510563a487b6843f016c10f8c2a816b016c5128a290042178c05a8185082a17e462a91c312a6237455e45f98042476420ac0b500b6288c5758263152e036e1bf8597030a178c1ed890b130e237403e806f033e254c354820d1b763e643d080da87bf17e49c34263ae6a008205ac05b185500860108785125a0f7c3c285930bc6098c85c89290d5224b40c2929907ce254c010820d01a6386c3d0928503ea16cc0f8873113a230e462989332432249c48181b7131a2994a3083c91c2202d45f4822d1882049c38c84ad188e135420a498d84c626343c2492d8f0a098c0108fcb18111e161318021189a3094398c7d3076606142f191c310f62334864895311ba45bc40783d50ac20d2ca2d42638042016c2f18cd718562f2c62a40219ffa098c85c89291266254c90c80210e62061461c93d3175a0e845bc892d17a51cc62c985e316fa0ed469445e1ae3e3752010c2631ffa42f40d58dd72476041485c89290d52254c49389030b26178ca438021030a30e49428e1b041a4a642d981f50f420f9c2f083a1143e2a5466184e7082b522c25c841501b5178606985e10e620374ba48a8929163f5453d926115251cc652f8bf91c22522c7ea8bf517e2498460145e1980a037454a4021a17224cc90c89292216254c49385e314c2271c4e58c1d0bc2139c16983a11d9a30a439887330e5e1f2c3f687ef0f0a00822f0ca61183a17845f0426b94c2309c60e8e1f17c1098e7fe8263174e33346124263878608143028c25030a284450a805b0a7e4a0c8b0923b290e06dc3258a91020a32fc8238c0105920e844178cd50f62540c3cf825b0b22165479c8dad066632740ea81d325722b848f9839f246e1f94131826aa08f037470f820d19a6254c46e83db06fa0c945ea4ffd80b6335c6158ffd27a62eba7fec05b19ae30ac61c8cdd030a0e8460390b900b624a44a9820d01ba4a0c54b4fcb8b26178c1d98d289f4b0ecc1da8b829f3707cc0fc8b82931b06dc85c892912a64a0cba083c90c9626f40f8898d15893e563b395aa9893028cad5497d9cf2399c463c2d71d410d7619083a284b7178c0c295030f3e16548bf898112fa220c48c88c7041a1524624835d01ba037c1be825a88c316549ae41a389c61044986972d2b3a11840d14f73937e59227aec07d06fe1f627a9c4ef00fe51a21e8c3d123853c1e3ca94249deb15ec03b4eef892603fa275c37f02fe597c1ea857109d52f2e0c28bca9dc30dfc1ed4eaf8bea4e3a5f3c1f3076a2f9a0dec1f90fa60ecc0de4e1f89d2387a090c7db0bea04948bd8027024238ca70fc6b50e5e3b344324e158e5e3922383c5f5239512be1da972687ef1c1c25684af07ee4c82666c3b5030a5c9a5f3cbe7016d3116b0195a48f6f140c3db4be58afa43d25e8c57111b623748b7895315bf498c40647f18bc61fc2557cf71016d1fc63f892ed1b7526fe0c28ccc911f049cb8447df82465c223cbc3b303d11bee0db83c91379192e1e486fa84af178c3cf8e1511a5087e0f985971dc101de10283c308b50196125864a80b7016c95283a700b63e5402d92db00ee01940f9928512a6237443d821f04ae56c425dc72722261d4c25d94eb17ad12eea758a5b273e2f42032c53f0f6201dc0c2821f04ae016c49785a7049626ccb2789b7175a2ea452889852a0623744ae859529d60f5c1ed8b9716ea0ebc1bd80a9035e1f1493c95b115c649d48b883770e4e18746938f070d224bcc0cc8a35173a013c25683f90e0e019203bc05b1f2a016c96d821f14c2309c12b805b125e2df40f989cb138e169c2f18c29035e56c488987530e4e2edc60e8077021613a49cf821111b62194622421f843e095c02d892f097607cc3449285110a260c4a988dd10fe24540c2853f04ae016c11a94d90f6252343cb85e30e4225143ef954519b2327c3f585490a4256e23efd4eb17b21e7c3734721a9d62f3a25dc53f04ae016c11a94d90f6252343cb964f175a2ea45ce8fbf0dd21c847dc421f80b6087c2e68c1c843f095c02d8797184e08d4a6c8c29291a306437485a70c06178c26d95b10e4e3d7460a84bb014a1484082926f02c234dc12c8fa880b7016c4df821f07be223a10fca0724ae223c4df818500b6087c11d8a0704ae178c9e990b91752294449484fd2d4e38444a987df25f60df45ce8bd301a60f9c5ba8b7924ea32224dfc05b184a2df44df8961181126fe02d8b7d184a087c530824b0bc61f14ad8875326be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2baa3cbc13f0aba1e5c4c3971f0bef17dc61549878b3617746ea47978aba20c409f8239174e56f466b455d8aba00840bd8987133a2b9c91a87c524f206e44e8922915a22aec3cb4987a4f2157487e8933243200840bd8797906617cc1e283db0ff61bee1bd82a723e6550ca1e455d827e2b945d381a1142228543f0802102f648bc61281b92bce48a464e859d130d04fe2ae8831027e08fc37d8aab032e17745758a3715ce1e5c5624aab989a5ce466b46fb827e182a2aec13f049608fcb1d9516827f04fc2ae85dd022e4a0c0cb8aeb158a02c40db83c906f60a9c8619570832f177487e892912a6065c1c586fb18551576941813f0aba2b9c613838b189d157609f85dd0aba2afc3e2889915b613943078933243253ac1918aaa8abb04fc94185dd21fa24a44998953243243840cb838b06462eda0cbc55d181104fe9418c4d15ca30941bf817d027e335c1d9855e827f2b94612817d06fe192c2e883c9250631346698a11142a1f1448688990e4e32fc1ed88db11ba240c4a991c30b56179c6578197027e3272708c567101d34a6ac586e699f72b8c1de8d0510c31f94430865084ff134c13f91b3009a4e52666c5eb11561a8ca1e816706e930f69d7917b1c15307e46d88dd1206254c8f44c15846a5622609c3b517a130160f9951b2cbd28262ee8a0923852fce1da96bb06fe05f42d684a297e30dfcae0894897c32f845464be98bba40bc49389292cee1fb64a9910b2c321fb25f0c86301352f460d0837f12792f2e26b930c893f177424f4bb3831e1002567c3e1004d2aee8b98dc0955b0f2cac890ab189528c61bf8a1f8b3a0ce24e8cc4b2b5d08768d5821d12a6158c81945f7834217da4e5c37f0abd271e3ca95e2931b0ecc25ecea90481097620887cb097a3b34482887504ba070c2b8935492e706fc2d993b910e9251618590c292735ae44898e1112520f9c0b9910b1272156247ac205078623d249dd6b91c22218c489892902e616d41f3910b187a1fb2489c0df216e5ae247ad6f522a5232e3f28ace90fb06340c7812284bb14dc2d9845d04ba174a3eec0df0fba4e32398c799108117e61d985dd0fa65c348e144eb8fa60ecc275455fac7a128a2aec64b02fa493a275c17d06fe128e89c83d50ae2158492f405180a2115224fc4f10c1e24a406dc95311fa442c06d426b983e592212bc45f09b6157a06dc6e70f2a1ba43f792c524c60f9c88f40b590b215748e640998a4a128a02dc59509ae23d2010c05b09d602d402d8ccd004202642f180b500b63b3c614809d87422f9a02dc0b50042016c12b809d0bde036c2d38231256a1884135873113a627549a78abd03e2304a135c099016a00842f18c09184e07e41d98e492c1e1cbc06f8c1d0a06306206dc099016a09ac3988ac513a2036a135c0b5157e302443e83b312a6090212bc0b516fa1cc45c1409d874e016e02d83a10042095c8ec8b7d077a061404c805b0fb61f9c29f80b7155e0374440895310d6257c46e83db06f60df45ba827b29be47cc3e387c1067e02741928ba8813b06bc2d3809d22e256ac5cb806d09f604f204ec757136626dc2d385ef146a0664026809d009e0aec0f686991c562e7485f84ad0c3a144cb2b425780b60e8424f80210132016c3f380b5016e2abc06e888112a621ac46e83db06f60a9caa1825b2476095c082813909aa3dbc4158c2706fe2b9a12dcb7d06fe2a9212bc75701ba04aca43923b020a04e470f826b2e322b6a02dc099016a008402d91d916fa2eb412b825b1ee60ebc199837b06fa47cc5ba405b8132016c6148a1f01b62ba202dc49f0a7e065402d83ad11960c842fc48cb816a1f2c24f853f032a1ec404c812b0042016c3ab8abb105a232c79c90d10f3e0c7405990ff054e0e1c70748cb9832244c56b45f98f6220b4aa28f3889d702d41da81f3013200842f1972f10e2207cb078727020a042c06f8c4714aa310204cc0b500420264530873114ca13ac8ec8ccd14a113ae04c8a61016a1cc45328185004217fc2f1853f146e06542cb96e306fe13aca818a51075e2a5410281b7247617bc3ed8127023a2a241318a931056347c7918df50ba60e1c3ca942104f6232c2388333235a15e41bc426386fe0f6c3978bd1130d026613185f903e6008411a85a7016a02644a285ef256a1884288893b0e624a146278c47266621ea4a2c3a7013302d42fc8021046a169c04c85ef256a18842888ccd1277309c60e892d8e5e21c204cc0b50bf20ed40f98099016a008412b928512a61a2446e927f17b1026605a85f9076a008411a948d0a7e3064614952506f606bc1de809912763e4c60a45f9804208d4a4685a7016a17e42f792b5250e18842889741125917e61d38021046a52342d380b50bf217bc95a92870c4214448ec892d96fa2e745d48b9717460614324c72f146117e601080b500b6178cb9f8bad064e17e224fc18519f5098e05a8263076a127c6668abe84c714fc0ca802106460a9c1c3892d04c62ab44158ed916f9098e1318387054e14fc0ca80b500422df45528ba916ea06142cb94eb1e463bb446d88dd130e1ff430e916f12a615c478f86491e3924b605a8263125919269318648925b2df45d68aa512171f2c48947a1803a50c22fcc7e7046a20b42fc92a92db917e63f3948d173a2ea44168bb311de2e8a1c6c38d043f203c1ea83330f72) (ReplayFast.packedGroup 6 0x45ea1e8c2770bba083c10e812b047604fcafd80b1032e168c273860f07a20ff495984c587422de449992191252254c0958bd32bc20f6a1fec725027d0f462ee84e70c1e249c5d7960b2ce6301c65a8be90742337213bc20f043a04ac11d83bd027e57ec05881970b46335c5d383b51d9e2ddc7ce8cd507421ffc3f98c011e220374723421d877a0f441fe8277041e02c40cb85a3047629448cc83b5152a08747ce87ff02e61fec8e743fd827e57ec1938a9687a32a4413bc327027d083e10785dd07a248ec08280b1032e168c09f888f04ee13141fe84d9195213cc49c972519860e845fc44d9a476041410780b1032e177413b897f0162065c10785dd04ee139c91d81052e4a04fc44784c507fa0c845fa44c59402139cb92832113810ff6447801d247608142d1887d27ea10045094277911e007491d81051bae081430281af0b4614dc4cb8a8910fa4fd4509840115061364307892712064ba4a3a840f14f6163c1fe809f204a1f042ac84570be65b3a107c0b11bae2a445088a152476041410281970b46223c43e8cbf27ea284c2008caf09ba083c66a85f3204a09dc64e420f8162223c65f8dd7152248ec0cb8a15142221f42d1820527ea284c2008caf07a204fc3e5820f064230021e8c13f0162065c1e885dd09d648ec08281af0b4657ec4478a29144a331443e84e7098a183a275cdd72bf62a5a1e8c13f2bf6335a1e3c46910b20fd428a818d2db50ab610287e1078e5bd42d28708836b117c5e541978042331c04d85dd032e2a3427980df10c607cc5d2923b020a51aa0cbc0211842331c2ee80b1027e375c5d295fb19a2112c1da83d506fa1862087c1ab045e043c15640b180420be40da80b10472065c5728aa515d617748cc844b076a4f041e88ac5157e0f5410e837b054e0d4c1d083bd2a8635920cbc0b1032e13ac2ee859b0bc113ae0cb80b1184a2fcc5d34197816206d466b85f7175d02c60da819715ca2bac2ee90bd158a02c41d987d30bf22afc1a490c911a2233c8e389892e15127e0a4923a832f06d485e8197036a335c62684eb18490f4657491ed17590f3e5d18411172d06d63a3813f836a00840bd813f0b460f3c6698cdb0bba0f445d4844b076a309c10e83d502e60dec1be81af245607ac3b38bd687a30f3c66985dd036a336c09f802102f606acba083c915260f4462781f90bf226f443181730c1a32c442c948487a35d045498a1d143200840bd85a3040a5c24447810510fa33049fa84e714265c942008c0319620e8449c8cd8879f06d409f802102f60f3c24f855d04760f442ee89611f4a07a453293c114a11576010817b027e06d41e7849f035e168c4a885dd0aba3e943a1844b278208741ea8c0902e60dec1be81eb01462eea3a1cfa50bba2e0c5be87430bf202c43e9892706921e8a4a8c1b5079e0f4424fc02102f604fc0da8831079e168c1de849f0bba254411d8f9d12c20ed45288b7d17ee24a4b53895306f60df49158b7502e60c745e98b7892c317745d78a9717ee5a9c494837b1bb925462d1855d0bba25444acc44b076a0f5a4a8c5dd16fa25443a1c60f1b8213942788b97174647c45ce455d8bba2ebc615855d0c1e370427284f1194633148f88cb48abb24a44998953243246aca75817318922f6a24fccd7184a2e9c76783b519aa3e7411d83a1117230047ff825306462f521e8ccd7189a5cbc5d343cf836a20c4010817b027e168c0d5974107920f3c1e885dd093e157427e8bf72d4e24cc1bd921910de07ac8558743020a430c116956f0b82080c141855523662b3a2aec5dd14ca298454b80b1137a0df46e08a5b22e229ea24fc5dd07925d040d58173031e063424f8bf72d4e24a41bd8953215655bc8e1828313aa5d0a24fca650bf22a5a1e8ccd7184a31341d98f9d037a0e8c18e82ed06662f54792837d0ab90f3e010817b027e06d441897410356168c447801d07a20f3c9fa849f0be60e843ed88f5236656ac198449f911e0074b8481050356168c24f84fd17ee1316499921910de1d0a24fc205132e127c200818a879f223c00e81ab031e06341e787db11e90f46447801d2e1220c45088cd7152232fc43e872f09d250e418990a4879f5c248ed887d03aa093c124957b15c227220dac4c5079e334c62781b512c22ea20dac13f079e287450c802102f6168c0da8797140d0f3e262802102f604fc2d18a070faa06bc3e2937b07965644b2087530f2e05cc0da8f9b079e177410889531252183c2728ba31412311a1e7c5a326f60f2c0d787c52c821e5c0da8f9b02e61f54ac887532226180c29b8c4d184a2e9c65f8bd507620f3caed837d11b62a441e888cd0b5a179c8648caf06664c3c22947978faa17cc5549625239d06d61e581af0f8a59042d1937b031e21f44ac81b5050607544b147058e0a487a262c02102f64b4c09f85f30fc2168c2628aa9239e15543d483e1035e5a5a262c3c50be6180c2d18537031e06bc3e292792b6206e4b2089d10ea648a43d58453098a1a9c1cb801707fe205a24fca95093e2a0a2aec1d520dd04fe09f855d133a1e5c2ee8987154a2bac9e08ac4933b157409f87970bba092c11c8987154a2b1455f83b114a628241e5922f20563e724c3c5dd1f3643f44938929220a254c108817d16fa46ec604479795ca2e9c62688bf184915762ae8831027e08e43cb8aa52b7a)) (q (ReplayFast.packedGroup 6 0xecc10f8eb681b3049c3a4850f286d02765418a65152e0ecc3e981f90bce02c44c68a95105656a46c68a8907be46d2049c257027e069413b80db03e602c406c83cf254a024c4fd89f9196232d460c83b5176a12bc43883d7236e207c654817302ea060c39387290e56236c46f85630ade15c40d38105020e538486b916f11f2203c1f38c8f0fa213ec217869b1081024e05892a50fce07cca05888112a6237404e8cdb1452289461580930f0902762f387e701390f3e06c84d92b62444c3938753079e17846588c191952283439044d98162136465984ff196913660f985e701be13646658cdc89b3179c05884ff0fba336a06cc1f301622a0c4ca89991526179c26c8a95254a2a5c53083b5095e21c48db960f103e05d40c1872f034e036442f44d98162167c27f8a972b621c9c3a986191511036e0588257046e09dc0f981a5027e036c26c92a52b621d4c1e785e115ae2fc460c45e18bd210ec3ee8cc089b3095c09f81a504ee08dc06d80b1042e07cc41687e709b217843b38ad68bc307cc05885eb0b3e179c06f82bd2c1e12f61da860115d5036e058889709aa167c5418a930bce12f495295b1152a1c9c06d44bd946e2a5c20e96e284ef069409f8257016217ac2cf8b9d14a22ea42f382bd0fba096c0d7837b04ae29445ce80df136626dc05885eb0b3e2eb45be837d16ea024c440820d02e609dc0f54093a9be16243ed80df09ea179c2f5859f0a6e17fc43588ff0e2a04f4082806d012656ac0c7917b0742174cac780b6857b037c27a85e707b6237447189530bc1069609f82570162069415e92a50d1212f46598c530bce037c63544bd816217a425e8c4f0fba3102344c0b1152a12f453242bd84ae04fc0d28f9b0d120af454b46899f363e94344972f18811a262f386892c22299215ecc55196a037c1d885e72c1d06967cd80b1173a29445c185e701be0694952960f1f4a2eba09fc25701624f2c09f83bd057a1bc43f3882b2b520e8407f80b72e923a4c1da8f9e8de30af405893cb04ae1bc454a8cb319ba179c1908be68de30af40f980b12796095c2f484ff152e32d4a0580df09161bc4396c321180d13fe2f481f3076a37ec3e58795115605cc45142bd857a02c49e5813f04ae167c5ce8a5101be13fc5d6882b074203fc05b88b916fa399c1928d6c89ff037c2f380b127962ebc2f5859f09fe2e8c26e95e30f2a45fc4c088830bc324049a4820c89ff26cc4db856b016217ac3a4850f09fe5914236456b831a4fd227fc0b127962ebc5cb84ef22a21bc41e8c32116f10af605882bd04ae08dc3bf8896827f095c27f8f9b016217842b58be32b523e7c09f8f9b1f4a53bc758868911b630646548c8f15060f541a483d0827f04fc53246898bce53bc75888db10f60f54a05945f042115ae54a8cb318a63374a0583b112a615aa2f0c0b11d9e12f462a44ff9f362e745288baf0bce037c7d2960e879f2a54659843b1985022e397808b23c1095e19380b10bd6167c3968257035e08d460a8689250e5b7444b93ef2ca213540b98567079e07cc058859f0bd659440b9889709aa17843d192a5063e12bc05b8cb5198a328c37684fe8f4732cc6148cc317b2328441685e729d61044ad88727183d17860588cd9184e2f5c952837d19b60ed460243cf81622e745d68ba916fa2e8c5ba83cf0bce4a94a758baf0e5e307a2b3c31f0745095e2b3872d064e02c426c85e103e6095c56b8ae90bce4a9457583b507422ac4071960e84af07cc05881a104ae4a943b383a1016e282c8db83b50c011d9e65a8c131831095e0f980b1196630a42f3837f02fa5b8c1088cdd10f621fcad885cd120621e43938cc304ae49f22f0c72d0ace02c45ce8bad154a096c5be817d074202dc071971a8acf1cb40588f9b0bc2159c56b8ae9158a179c95283b115d653bc75888db10f60f541088349157d159e2f085670bce310445f8c188acf0c9c39684d90bc202c42b392a518a622fc61445678ace31543a1c8bf1855159e0d085fd1f3602c47d296e3281e2f444448891131e302491e87d3220e159c408835d108a1c9c22e879a89b302c466c92a509b2336a2f0c72d01622e745d68aa51706179c9528baf1f4a1d0c4a985e08e8748e45be45e18bc22a92396c7e70c630c7c1d6461989b6036a300c37f185517e63f0859f0a6e44fc11b92731766107a25ec3b10979107e705841f22f5045628d85eb0a6e11947058115040e400cb0a917a81b71ba42f4876101b625722fbca97105a08cc10b45e191122374a07855d84b60f5228ec5e912a6442cb89895489d70dfc0be83db11ba237c4a98879041a06fc069807d19464344289925089b302c42628cb117522b9c2f384b92dc5131641582bc89732b9c0be8c26883b28dc0be8a6086bb2b6c0be8c1c827f1cb45c140b181620d7409f43fd8642102a1e8c9f70216138c2088889111a254c48491c30b5612e210ec18f035e0f2410e8bfe84ef02a441f421d8356063c0c681d52e860a0cab7420f8e1a065e28a83c72e05043e972810e824b147489841218c021f1c20e40b184ee17740928959016206bc107821d025608ec0cb83fd0be64fbc1e88277027e26dc4d98ba302422e7426296b882431d243188207024104961e88277041e0874095823b027e57ec05881af032e2ebc5148a25198a07cc3a48863196a17c4318812527de) (q (ReplayFast.packedGroup 6 0x20b4ad8874b0b9a1d3c0bb81110a3652342f5944700f202f40b982791c820f6c46e8953041a034c256831f260d02f63e285eb0b3e17fc15080bd0f1a3c8205ec53710b21004211848c80f31f14ae98ae313a101ce2ce817d0f9617ec2f489490fb248fc43d888500e601e42b48571033e45bc4c185b70d8e20348bf84630e661e74398409380de02c42cf8f9b074e4a947268093017a313c5c18a6518aa2ed47d28c1b188d02f604980b100de167c1d38e4d254a3e6c2f580d9035e041c1d881372e5e2a5c5148a252bb60f5c40f8cc511b62374470810508ca140c3a88921119a254c4af90f514aa328c2c4872709f61d8c3b0869d0dbe2f6c1c294d7017a0ccc2d690c8826f5cbc66d410780de0e9c05892a5012603640d7859f1c9a17ac4db89b314a22ebc5d481071f4a140c3a88e4907ae06f45cb872711c20ccc27d8a550f6e21ac08285892792535c5ba40d98162167c7268f9b046e44fc08383b12e5e036454b4107975e2ea45d18fa51c29024e058806f074e4a94a46809317062b1462a81a11f4a5aa2049c06f016252342cf83a71c9a4a94049972f0e862baa049d48d175e3e943e981070126263c90c855c820f141c3938ab681b3576c6624093975e2ea48838ba280eb1d4c125959080df02c40499735079217ac2cf85370bfe01d48ec9487040a48ec08e95eb00de1f9c3ed83a10ba622e405b86db08e25d241cf86d1287a1fec4be406f8a6e02c42f580750126081491d811d01b2167cb9a95eb020a521c8ec806f036e17fc416861f09aa14a495c90f3020e04dc6588cb5195232cc56b935b1832236c770413781be3a8c1e480df1d26179c058859f0bd6187c26a948723b20e2410c83ad05a60b2473c82c11162235c1dd81370fba1cbc66141378bce336466084b92bc608343ca9022820f167c2f5882d0c3e13545418a9315122a543f485f681b349e440b95b080eb01bc0588075254a03640838c41196232d42998ca8820f02c4049973500de01d495280d9026e00741e481b70bd604fc11893ef17fe274c0838a24827f02c4049973500de01d495280d9026e02c495285eb0b3e04fc0838c4f158a0af41bf8c08827f02c42f5859f19b62bac30082bc820f037c2f381f9020d04de5418a6515262a245458a970bce07e43e984db08be1cbc8838989131621144848565096d03660588075254a01bc04983c9036e049c31996b3045a07c406c8137191e2b5c03e883d183104de06f85e728162204435813f020e313c5628137187d04fe66d8ca315d604de27a840c820f0eccb0740d980ea02c404983c9024e5acc9529735013b299454b8a370766298420e89ca80eb01bc04983c9036e02c403a801d013a03643e29641020e31046598ea911ba0f6c55e837b15ae57941c18bce820f06dc05887c50792590400e85eb0b3e179c06f810718a633649f482bd12a60dec46e95e5157a0a9a083c0df0bce1f746278cc101b71b8c26e89c681b3027403a806f012602c409b80b10bd620b417380db19b6041c62a409d80ea01bc05880932e6a2a0c5328a9315122a5404e85e703f23aa476084db08be14d43e789051dba159489a407580de02c40499735079206dc2f5859f024e08b40f882032bd601d404e80d9026f310465a898d1965036641680df1d2603641d98cdb020f1f2466e40d9989e4e34629409d81625cd41e481b714ca2a5409b85f680eb1f1444c406f8162024c08383c901b25cd404e923b023a01bc2cf85eb2bd6081429b85ff0fce20ac1d087db117202dc2e997490db611c47338e790dfa231a037c0b101265cd408393cb00de2b5c65a8cb30f9630641bf832117ea5d240ad406f827e02c40498107013a4f2c0378c2b15d633741bf826b0e5901be05883c901b2037c91d810500de2ba46618c2902fa0834b5a888080df02c41e480d901be48ec08287cb0a3a21dc43381a50b6607d40fb925b01be179c058802115b627fc501835d183a08341bf97191102122c0df88ff0dde01d403e806f289a12120d2c0b101be1f2c28e88dd079217aca058885130645fc3ca86fb07b504fe04980b1020e027491d810507920364b9a8a831512107409f83a10fce2f8c05b8a7b2e9206d4adf820c827f02c404981072e6a28dc9e58a9714c20dfc54a87cb027e056e28e9648827f5d241908a5e820f0f2406c801d036e17ac2cf82312d66225ca0f93ef256a147c75c8122813b024c1e480b12e6a4f2c04e80d90bd6167c0838c55196a2bac66281f90bce037c26e940b2bc62204442879511fe260c82d971119ba0f9c5f18555194630ac0b98f5c820f024c0db83c901625cd49e5809d0bd6167c0838ad718820ecc09b8cb310562f8c95a861f191e01f4709832502b504de1d987d303f23aa476088dd131223341c64107812606dc1e480b12e6a4f2c04e80d90bd6167c06f80db10562f8c95a861f09aa041caf187a90f5618b46b5813f03e207e41168ac5187e04140da9289026d04fe22f80df0bce17eca05887b110223fcb8883e70aaa134caf58d0b1d263a8c405891c820f17ac2cf8adb188e325c1d9807d1d26384c8778e1919fd036e06f810703f22b1462980db041a05f460441078bce502c43d916f01b6314c66187d3076638441ef40db910a260c4a988dd110223fc43d916f119a037c2f383c9036e02c43e5917f0f2a53f41f390dd188e) (ReplayFast.packedGroup 6 0x9de05c8a3283eb0b6c0fa426f82963ec2135c75d2975098e26e967284bf1f84664425d85d6345a12dc02f121d096624083ee84af178c7cc42498b462eca06bc02b01ad08a601f83ec843f11cc454420387c611b20fbc7b504b107d605c8a2e8387196c1d241bd80da385a0dad0b52bd506ce03e84e30009069e03681be81b7037c06d41a58fca1d1437f419f8b121f0439e41778bd6167c2ff8537287a1a8c57195d3040e06cc09b413f896a4682058c5eb0bfe538445580b107fe4e9c13a8122826f21843e38428824708242349200817b17ac3518207036602f2058c5eb0b3e17fc29b88ab054210043e0878d221a114204ed2d1229d01e603e84e3027901ce102822880df08d471f402180e6008403780b102f60be42d38607174a0ae41e4889f256a0e9a039c06f004201cc54680b102f64f2c66882f90b4e3b3c66785ef1c9a20ac655861f0a1e10ec65d4073804201bc193817a80df01e403780b1013a01ca083c38f0d6d0276b9a83c9036e167c8ec823117665accaf9920b227e507c30b8105003a048c4e9899714322894b208a0113e61f4c3dc899a80e702c403c973500de167c0398107254a393404e813702ee04fc6048c2707663924393872f14ea30720bbc0b115ce2b141d98e490e4e1cbc53a8ada827f02c41bf817d0abe0ecc1ed883d11ba01f44a98c3f21a2144c09f413781622bac2758c2a820f0e9c039c0b100f25cd41e481b700de167c29b9487040a007403987e72a020e843ed81b908ce5bd405e87950f56194414287c71a0a0ddc199833f06f6284c200817307b623744a988c5155e0d6c53040738e4a01ca05ec5eb0b3e14dc2ff95d3287a33ea039c0b100de01e45ef94872e6a11cc010882d21a201cc5448cc113fe280c56d8c1d192e0dfc65c40738162167c2f5806f00f22f7c416861f09aa434491d8105040a5cd405e8107142e286c66d8cd915ce309c25c8c9f06fe01f4208897300e5041e058859f0bd6187c26a806f21a201e45ef923b020a0f2423981070e5e3b3446d886512b60f6c09d876306f61bec153806d0d3247ccaa39394820f00845118a2715d6328c3008cb8817b02c42cf85eb105a187c26a85ff146e2a542fb8a9314c2107453d859d0e5e0dfc12e40938f8a0f2c40e4079812601e43ed80b1254a0ef403785eb0b3e14dc05e948d1766041c09b946702ee30f41f086c10ff247220bbc7db0fce17ac2cf85ff0492093451283a1076a1ff405b8f1115a504de03780b1026e43443fd91cc826f07cc058859f00de523472692a5026e2a246608cc5192e0ed427d84af07ae46dc40f817311b6237c2b1856f0ae253848b788f907ce203c21885ad025a583a09bc0b1291a1f9c09b8a93193e138cb0583a1180504de09b84e92c1618520adce17000904de952892d152d041e058859f00de02f45d9809300f21f6c29b89b7136630f40838ba2822b17ac29b85ff21a20fd4b22851324a242d4b6d4107816201e49528baf00de167c7268ba90e5e02f4a468a5101261f6c3f385eb0bfe041c10b83a1117202dc78880dd1ca20c1c3fe889a820f02c403c92a5175e01bc2cf8e4d17521cbc05e948d14a213a40498b7d136626dc3ed87e70bd617fc1d088b9016e3c4406e833103721f6c1de85eb0b3e14dc2ff94df070a1f1c8f980d922063a8c19e865081b318749d687fb1d3102f6058806f0b3e01e472680bd046e482c89f80d901624a940f98107026d03665288b7d154a2e5c03e883c817b01e4058859f0906024c3ed806f1c9a4a941de851b137602f40f9813701b223744a9813f020e4af408a858b0b12590209fc8592cce494209bccdb15ce304c613410781b2236c46f8879026e2bac3008106826f12bc999835c820f2bac6158ca3034205f42ce81c281b30f6c25e83d6817b02c403c809300de167c24187db1c9a4a944d98ba9175e2df4552825b022a0f6c0be8ba311b62374131872f22de254c2b08ade80f302f403780b100f24f2c19280d903e6041c66e8a95076a207c082810b21ce330a083c0b10bd213fc54b8c2b17b60df41ed88dd12a633cc39640d9816229445d68baf16fa1f2c5ba837d07b6237428e80dd07a101e605e806f0162167c06c8079105a519c08380b109fe33646618bb51529041e058859f0bd620b430f84d500de519c8688a97198a328c615810b2c16301c18e8bdb0e2e53aa03cc0932b621d4c39387c501b202f41de806f016217ac2cf85ff020e06bc889964100f21e5409b8173027e33646618c29152a2b045ec413f8ea61c9c0f985e9130a084446e887b0976309c530939f183904de29b885904de1e342294107812656c43a987270e9e036405e806f016217ac2cf8237288e482c03c87952182056c0838ae919862a544458ca0820f041c09b813f07b5056e1bd82a70bd6167ca2395b10ea600743e283bd23e609fc1a082a0827f236c46e939f06ba261209bcae70972330438f8c9e820f28dc5308a3114f5036603780b10bd6167c5d68ba901b220b45d7861f21a2519c3e584d517461cbc4d78b7916fa0c745ba87792a7e53aa06cc06f012602f45d680d90bd229444d989b70162167c29b95b10bf201e4621872717461e54889927316fa2dd420794eb06fa236c12f89032885036652889b5136211cc0588021046e2a9412d920b19722e5a05ec093064e02c42cf806f1376)))) (q (q (ReplayFast.packedGroup 6 0xf762f7802107da29c461b8c67046a58d49438c1518fe317c63891e1242e3d0a079c5a7004203cc60781f300420f740bd92851a5630da1eec12b0432008441591ad085e0f74295887b087653bc61740f383e600840798c6718f230da079c50b0b4e17bc10c80210e3230dc1db822118e2371ca3380f30a6e1fcc3fd92332d9a155a285c12b043200842858533085e14ac21d8c668a6707cc0108c3518f23192295c1f3004230c463c8c608a1704ac10c8021085231fa283cc67250e144462f864918e111e6010823514e106d629b81b4871b008463f4201a9de18ea08ac9df18ba04540c6885880df0094058802107e20e3426c8c830f9617a40f985fd004201bc10095fd0f6205ec8bf8dab030a234c4bb8981123a1654441891918be08542a490d108f1080601085eb2dba29c40f980210402319c9c68c7e8403169c0f9802128ce31c41008c7e80df169c01091ad013201bcafe917f1302220c53883dd83e60f72037c5a7235a008488a806f0a1e13fe633843b18e10e361c6882c88f311e463343ed80425234538406f804201bc53843dda8164a1465543b98042317a1c6c02106422faa130d4ef1d8108062a2872f277e3c0c2b8890913164cb2012c02501630084607402587da009426d80b104c20dec0108beb074208040dd82f92e6a178c0be8021071a2f8c61b8a7118be07e41ee438d8bc605f401083f1186e29c463f81f90fa608443ec887b10fe01b403e916f10f2245462f920f04ae15c41f3880d2b365352100c02117d60e841bd85ef0b3e080410b9115046613546428c3714e20e340fc87d318fe0ee463385070bce502cad2887b079f31c43978edc8773008463f8c3703f205f4868946718be14ac63881bf0fb21cbc20888750b564b1a100c3a10bde17fc0dd802110561fec3f994fd0d4622ac1f382011ace1174b9a8a71186e31fc0fc853318ce47342478c5f109a14ac27d8ded1c3a0d3c6ff4261804209845f5438d8b3e2f8c726850685f71194b81426180422e3c1d083cf071a0ee41f881bb032a0e040db83a10bde05f40108bc913d6279c61b82f90fa6165c0fc8ceb1b721e5433c834b10f6098417d88cd100e43243eb83af09710ee60dd83cf070217bc2ff817d00421fcc5e48c8505f2165c2f18531004230dc3e981f90bf633ac6dc834b10f6233448e90c908ba0ebc8f9827b0326506448f438d879e0e042f7817d00422f2464289e513d230dc0fc838d042e08cc53884ff18ce502c43d888111fe141c5f195a518fe0ee46384507804229c463380df03760d742838c5e89ff008410b823314e232142cf8537036e17bc2ff81bb21a2519c7268c5f18e231fc03e872f09fe0f2425c91f321e62884a1e438d83f200844f381bb0e4606dc2f785ff10561fec3f98c7f29fa1a8c455838d07ce013c00c801f04020d0c6b3845d0a16319c299973514e114ce2f380df281613d499f43cf82fa06ec01083f1079e065417c8f2310561ff463f8c371e3e07e43e98f2303763bb46dc861d10f621fc78e916f10f21d6c9d5920e879f17bc2ff81bb0a6e0f3c08c823321f2460410b87fb0fe653f4455896b009e18dc3e143cf82fa00841e7853314e217bc0dd8f2309a6167caf58e8f0042037c633453382fa3c8c0dd802121a221347078a710a57008428ec07d18bd0f3e0dd87230b3e06dc2f785ff00421fec3f994fd0d4622ac0278019003e008c10083431ace0e3428595eb14e206ec391850b1056008463f8c6701be13d41e78e448a17574c990438d8b3e14dc2ff838c8913008461b4413a62a259a1dcc90309ea037c2f380210e5e117c696856d259612243e987d108261b841dc450781f6189a27fcf37109a3892275c5972a0500961f680210162009463e40b180422e3a012c02117d606ec01282f92bfa1fc4641402587e2167c2f581bb0042320c2f48321105a31fc3119115046629c43ee8c670a0643446388c5f0e5e0e9c1e490d1222a140c2cf85eb0c4608cca2380250a6e17fc10280bd01624e9c8608279109a43cc84d44bd8f820d0490d43f1804232121f6c4bd07da136a0cfc50b033e552a1f6c02109b22e3c2d385ef0fce02dc0109281074208c4415862109aa0fb40bd97410bc630dc6428c0f18fe29c40fc81852a2e0fc40828127070a31c45e4872f1d9a21ec4ad82150ec6037c34e8c670a26317a1f6c231004227ac4f383c90356466c1f644bd897a136e0108c7c897b12f41d344d980422b3225ec021171e00848ec8acc897731fc3748c6689731f1c29544b78f56589222dc5f1096106c60d8820108b512d6191823a895f0e142d18f952455123607f85f11e21122e40088051be9120e1c786b888db20d40a4858c88c71f54ae644518e5e410a218c5e30bce32aa217c82b0a1e1c72214c82b0a321c7220ec37b07e30f2485583f08283012c0a0440da6121a7c738440194ba201a1f8d6b31a92239a1f7c37b06dd0286357851301420fe2112c22505cd0fb69f783e383560f245ff43d18b3e0f8400e86c11efa1fe4a3343cf8c3a3a121ddd22904071424328874d04050e963ed8e6710023a8416b8f171cf10e363e3869319990e0eae2893486bb21343d240fb8b3e17ac87780fb09a633fa19ec7591f8d0bae14592aa824b03c409242c18c6a4ffa15ec65512490ae616b9496856300c4158414182824e6213fc65907e1) (ReplayFast.packedGroup 6 0x322a21dc2a707022b32218c6830cb61a84a15949087e302e409683f0825344341ba40678252019c8b442bda55e02aa043c02b010d0896118822484b71b1409f406780ce04a2077c6850e7252a2076c6c905b21132073c02b025a039a075c0eb28065242075c03501d9039e5de95a701cd000e32a82bd01de2534001912b01d503960ee823e805f00bc072825a87a30f44214c4f31919104e4f78a8081230a34048942b22e90f461e884f114f103be077912d2dd910060ae852e87e31954240912887a32a0427b8a728777165c4b443b78e7622ec92096a4874b0f5440988da86b70b4c19842258356089219ad483192613b4652433389da29fa130cb690e5e2d52123c52316a905562f2969c8273055409c8c51190105565c68bab07662e0209cc3b5076e30d209bc0011f6d04d601085e70bd231a2079c0011ded036603e859d11f221e4209409d8042320c61b8261171d009601080f2804702c406c802509b600841f8813500460e041918bc880470b4c1d181352e7e05f40dd802100460be42cb8b8f03e649f48df8db880470b4c1d18135075a17bc2ff87db004214dc2cf809d00465b7c9029115220626ec288815512d60e94079c0e318cd008e16983ad0ff653f42ff85370bde0e8c3ed88ab03761a8c0b48251004604d4b9f84c50e4602742cf817d00422e3c63f80f3075e05dc63380e30dda04e209ac2d3075a05f40dd8021026a08dc5388b8f01ba07cc0d0820d10f621fc8828879277e259c638887318bd04d616983ad0bde0e8c3ed817d03760084800923b077e08140db81052dea04dc1bd8381097a2f2453884b901ba083443f8881122a21ac12382f904ae36ec1f38795026a31fc4158400826b037401086b51c3e04d427d8c7100da566c62f4247840a1f6c1df96f50bde40042ff82d30a6e167c04e848d1ace091c3d587fb1196194423583a4826f48ec082817d0376008409b82f914e20374106887f10f224540df825700da01f41f38c5f2b362f8c6388e1f18fd04de10287db077e5bd40db85ef200217fc0be81bb004214dc2cf81b91ace091c3ca87ab026e0ccc1ad88c91106098e10680dd14e1091e2cf8205077e5bd4800943d02ee0e7ca4386da84434734426421f848e447402681e4840718e432341c98f8e304206cc0d909b504563768ea081b30fc40128335032e17bc010811507a20364218817b09b2169c0e49287046a303c63f8c5f18ce18840c286ed09da3714288845f18e107260108c0f044207cc0108185042a21ec440886b11fe257c63f8a7118ce1bb46af82631c5613d4a348c5f2a7631c206cc3d10bde008406c81c9182a4a1c63f8c6718be31c437685e701c613b422f90e523c1072606c82d3013a167c1e885ef03e617fc0108ab315962b1c37685e701c6084c43d94ef15861f6c3a0859f0bde04e4b6f91031d4220044b541398ff61ff4a1e8e9f1cc60d3c73e40d98b3e0f44010821f181e03642cf920504420b4c07f809d07461fec3fe8e3d1ca6226c1a783951c85036611082d301fe02740f9802101b229a453786ed2c02220447f8139222a3a8426a88012a1e121a09cc7fb0ffa22ac74f8e6303aa0d5474440d985a60e8c3ed822101fe02742cf85ef07760364733910306620724ad2896b10023a8416b81391cf1072688a822105a603fc29b85ef0bfe14a41d2964501520e14a7e92d9272903662cf85370bfe00843fd88ab29fa07540e4818d031e0f8406c84f509f613a44ec8c5718c206e491492b904050eee1d187db01fe02742cf85ef0042278c4ef8c65087606bc0dc856b18de24841dd91032b4a19444b582cf0e9a11ac8ce86dc8777277c4f187fb115607540c780d9077643c210fc2d3043200845658237145a2b1c90286ed0ffa087a1e8c5ef004220ac1e896dd15990f4610c882b0bde10bc26c9495004213fc23c438d804231da08ac197004204541e882190852008426c8c0f0bde0e342d38021227e188426a8a712c1631c21c6c17b030a169c2f185ef03e6008423c9285071a279c4f5887b10fe06bc8828903122a3c0c638850328ce11943a887fd0952118462f4115804204541e8d48d159904560108c0f0432065c21484d905a6027401083a3022a29c209ccfa107260e541c2836e822b03742cf85ff05a61f6c24685070042045409c820d10f644144818f0318e104e60b988ab0ff6399c1a98331070a3a3a08ac0dd0b3e141c3ed83d100420454637810b09c6142c440886b0271142e08580dd03e657c42d5966310ca04e2283c5ef28ce1ff46e34429804220ac214809915990fb60b58a3487bb0084538433580422e3c012833509b108860108220866b0b4c8ec83a2844303740718a68832f0b4c1d640bd8492065a012c02500df00845f54025804a01bc1f880bd09b503ce0d081f312e20cd42d690ca817b008460781bb004202f417c88a501e657f41d08c36817b02f40dd82190042167c10084c50742088463f8c3710724d642f3889118ce263cafc8f4318e108860dd8219004208dc5388c7f186e20e41db85e70442319c89f8c708403008464140bd8042303c3e585e9037607cc01084eb129220e44f589e705f2221461b898322fe1fbc3ca80bd064212ea079c1f3040101be26d802500de1f9c05b83f10bde008426c85a7102a03cc60783dd18ee061423c92b50c4231fc538948d0a0d)) (q (ReplayFast.packedGroup 6 0x3de06d856918fe181c0118827074e092c02a837b01b615a407b823703e64e346078c67024605ec4bc8fb3137e158c62f888904364efc08290d918e103de1bd85e9159a15145c78a710b62067463340d5962a2a8c4858b6c814302ec884407386160aea02ac0db1656036c3038023104e320c2b480db0c0e008c413805501420e9c1d6824b181e2b3406a859f0bd601cc30e8233171e0ce40f98f610b3a25241d78c5f110a260c07b84bb0fd61e54a1d943d05c2081c1cf40f781ee0fd417a84ac80e717ac29b85ff2c0a575c0398c5f143e2e3a06acacd18ee188cb9f8b8e814308d41d38607004624bc641948d026a0eb42a28c6709762e3c0f980a10bd6575c62f88fb1d223ebc34e8329179102866078c772bfa1ec40c287eb1302220c48c82150a8e152462f847d0a420bd485040558c0e008c41383a701b615a40d48055070e320c53883c10a8a27ac4f38c0f159a0c540be84eb02f605dc3ca898510ee06fc03e8c5f2416216411b84d3014101563038023104e036c64180db14e2181c0118827074e06a406d85690bd224bc2d3824b104e17fc2a289eb13ca27a44f38c0f171e07cc2d88c670bda06b430e81cf03aa0db429b82490c5a22ac150885910f625dc3ca93a727521e0c3df8c5f0422084c4aa87eb25ae13ec0c1817501aa1f34372841f084631c4b5e805500d2042c4208edb0d063b2a1b6c1f3181e31dcafe87b1137e25ec0c28f2d1112158cac28dce835b24bc5c781f3181e17a42d3920b18be3ecc0bd862d10f617dc10841a98352181c0118827074e0eb406d856914e2320c2a28c0f159a0c54275817b035a187411b861b18be144c8e68c170f1a18620d6cdd9241614720d4c6070046209c1d380db0ad224bc125882714e2320c2a28c0f171e17a40f985b118ce067430e812318ee57f43d8836d137e383483c856311125612091c5ed125e2e3c0f98c830bd2279c4f585a70bfe0924316887b042205cc45594e103d609d49d38677035a06a409180268c5b092429b892f171e279c4f585a72b6249cc393841f273e31c20cec1f30b4e07940f6913f02e606744568c708c4706840f996288c3713ec03e8e08862b319c59585b114e1036e06d87e70c62036c3f38569105a188c18a84d70fce1322289c5132bb913261d38021162a291c57d84c9004256c439381af0c36236c9cf875316a9186e01083db29d60decaf28b088993008457d8a47046e185c905837f03420f6c5538b3a862b15a406d87e7105a188c31384d6814314dc10285ed0bfe1f148b095b1247606dc30d90f70daa132418a833f06820282313c7e7074e0814497824b0bda00842ff8b15148e2a8c1bf83db11b6237448186a9269a2d7429b85d31c1611745aa84e92b6248ec39392fc8c47036c2b4861f8fce0e9c41684d72b621c9c0108b15148e2d2427a92f312ba442c2fe91210dcd1866164825e8c2f00845514615ae92393a300d10b0bfa00840aa86e716321e7c5b045fd8dd2442c69481c48ac31f2c1da81a1236e0f5c2d791e2838b23f488592c482ab1ba40aa414187ae1ba446e910b02a9036e0e2882701b604660108b6c81b707143ff85610b4e036c118862126ce15a426b81410232052c8b641198b4e08c49b38141250e0464a468021163e2d545a4826116763bc488341418462476c1bd823100422c7c52383b307a6236c6968db116a9036e01085fd15f607141d080b7104e1ffc2b085a7004215a40a0948d046a4a1c5a486210a8a2db459d86ed0a22036c5aa4141838a209c0108b6d038a0e8405b87fd0ac2169c0108569076a135c5238bb510e20f5c5aa88e112be0ef40a08f97227e1bb45a441418e4e1ffc3fe861d211238ac5a4850708ca12a40a08a548bfb0714413802115f600845b680212e5e2c7a2dfd1d915f915860108569154607143fd882716da07ec57d83eb162a5cfc0cfc54500420dfc52383db11b648ec082819f0947049c5aa43eb80422db458f83eb07f70dfc58a43eb804207f4b9a8a4683fb1f4c1d9802107ae44e455b88df0ae2098443c81b7079248443198b3a83f700841da8b1506fe17e45e88b5d0b6a16fc45541c580422daa0cfc4e92d9100b61da81a1004226ac4d49537127a0f542b087bb0f7a16bc2d985b503f607f446d88dd11be128c8829333102623f443c969b16ae1c9c39481c5020a015c01690d714aa210459e83eb1695036e8f088492a2502762cf853718ce2b345958c8313d6279c61b81f9013a45e453880df2816036c371887f18e21e5445594fd02e60f9c0db8121033e317c2c580d8833f0fec0cf409d813a2caa2fcc3b506fe06045e885b5094517de0b9926e8bc3181c2e6c023165516ae2d58db68b7f05cc25145ab968637e22c6c2f9164d162e5388c5f09de319a2b7cdb31b7a0b5c6da456d80023782134c05704d115a641587248acb13c4534455f88262a3a13fc03104fd157626e84f318d9151663f84d780422da221cd481193632b426b8cbc866b00845b241cb990e0cd2022c449008a1aec3d681cb087114d62c081ea857b010415e4533a2c60962295ca3f004229a2135c8d904d513fe16b84fe85d3031417493dc8a170bbc9ee44ff8c5e224c4cf44db948a008453744c585a603e2043c059010d02ae0eb86670155121e2df934488f306ac1164461978e0084583445f98f600845b1444d89f6) (q (ReplayFast.packedGroup 6 0x6c5a48b6d0a46022203cc0210256006c06184e301aa1f9c1d080b715462d2458a974900fa0dfc33d80791cba2d741c1886881ab1c9426b40c3803600b426b80930a3e02cc26e83210166008409580ff1d36038458740b380422d22049c0211675006e00d802d0125006e07b8b2b005a006c2f696dd148e00b400d85a728ce2d5406180b32a6a2c7a061c02d24f22cac016801b0bda5b7452380b3005a006c2d39467235a2d542a28bb516d902ce016801b0bda0b9c57d40ada4f20e9a00dc01b09b22a8a00dc02d003626ec2c8857b0af25034119851b222a028c05680210bc605fc5c78c0f21b625c41bd8381075e0ddc13d8bc8815b26ec2bc940d04662c545958afb07562c7c2fc8dc316d9028e17c8b5c811308045b5405587961c1200dc5ed005a006c02a850328ce189488785770cc501560448021159a0224010802d014608dc10b858d21a20152051c08900364a8c07b408996562a8c01680890146006c8688a47005a1c7426a8237167615145aa8afb00fa2ed42a7870b16d9022655180a30036022400d80a32546029a044cb1f01124a8c5b640898fa60222053cb15033e2db2051c01b0bda00b4726870d0a324fcc2bb910f0146217428290f50096047c17980f8814700b400d85191c9a167c2f690d10146163459580a7159a1c340bf80ad12362214946820d03f2034c6168c31095a0f9c531841100fa138c47b40ad8e1a095c6dd83e71e0d029e2c6870d07421f6c5f592530f2a2b340bf8dbb1236221413140a3805a43440108b3b148e2a8c5aa84e307f600845238aa3005a434459d807d003639342cf8b5d0a32065458a81811e3a372c045c2b3070d01560bf8a7118be31c438f8b8e80370e9c00d802d24f1006e2f085ed005a006c28194670c4a15dc33182368037006c0108b6b02321f2c02a808980422c7c13083b3156d015601690d10042006c00e8089042e08dc59d8a471546098403e923b00aa0c4c7124055840a167c2f691b300a90226010807181aa2d7200dc02d235a15dc20a801b005a146401090d11546008459d8a4703662d5200dc02d235a15ec9f982370a3201c486880b300360cac1d4401b840a0eb43889329015a006400d818a80c30dfc030402d8ad200b2030c787011501560568019003601840c5402d8a8a022402a8021005a5cd457d408b87aa1c6c89c408980aa008401680890eae022c5518afb148e2db458a837f03fa067c58f408b80aa00840168757035a2bec313861e80ab2cac02a86070269015659587e7005a022402a860700460e9c5c7973f159a303c0be85e900da0c540ba87d92dae06fc2da82f910ee442c4c289550f2a0882016c02d104e0eb418f808b004200b40d6882704321d5c264861e805b022c01080890c2e028c01687fb03f62db2016c021162e2dbc1bf802c81471d5c3f3882c8117181c0e7808900aa2cac0e6821900da07cc2f48acd181e06840be89490fb221fc1c08879179207042ce90fb014e08dc09140898146022c04488270ffe058c0108055162a2db457d80c30042268c4d385a7046218840a383b31b620084523875716aa14a469680a911b649fc58440a38116022441387ff0fce058c01085a700aa01b45b68b49076a5cbc58f83a1016e028c523823502a1028e27a80e107ae21b409e408b8112209c0b1808b291a00842d38b6d148e2bec118913f16aa028c061d1d9163d028e1d98d2d11b610741e9408ba91a022441387ff0fe61ff40b180210b4e01545b68a47176a2d54b978503163e0e840614089874e058c010805500da022405180a5291a022c0d68b4916122cec37484ed0d3a1d944ae85fd22460712045d48d0042036c58b8b6f169608445858b3d076a0df4276869d07a6022c46f8b5711f230545af960d0b2a10d206dd48d00425cfc10a80db15da2bc41038af2842b00845a68b0d167e081e37484ed0d3a1804acf40db8eae08d4a4687cb076a081c2888c15184616f42ea821502aa25dc8b780db102108560108b11160232ac1be879f07a6490445d42078f960084103852302aa2c4c581898306fa491a103c02116222d04580872f06fa0f62044c16300421d5c10380890c3e06b2108c0210b7d081e1d38163011224bc26441638c0e073c0b18055046a523405280a30b4e1d5c35f8bc918be319c276869d02a217ac30995fd0f6242720b1c60702c6073e41385cc82c7073418a81cd074e47640b141cd8c0e2cb409ac1350045058e1d38055165617b42d386070046092c4f589e714e22e3c0f981630c3a07340e981cf0a6e46cc45394e10c821efc87b841f2a09073e4f389eb181e57f43d88c7729d2061462f8d1d1e5a027c04a84e922f648cc638416383e6303c2f685a700da44fc905862118e2317c26a810b1f6631dc316959881874ca42ff84650a0e12a43d380f901862f940b141ad904e2daa0d4cb8900422bd20ceca49004228e20c1cb8500422bc20bbca67004228f206dc7270f35015606d80551655035606a8b6a80ab015441380f680ab18c402a40f78c0e008a02ac0db165603dc02a80db0c0e008c41383a702eb24bc1bd8c0f159a0e040db95e5179104d64138c8281ef036c59580db0c0e008c4138c8300aa036c2b480f7037608dc63f8b8f024729c40d081f30376303c18a894902fa482c43f8ee921f503de06d812301ee2e3a091c0db14e1) (ReplayFast.packedGroup 6 0x7401081ad025606cc2ee83a12e1243545f5810518c20374273946a83670e84992401d816e068c0d681c50b522024010801d13da06cc09e89d8836755ec8e64115834606b40e285a90282081430280b7022a1f6c6b3845d036617cc2ee96b909e6037c49488fd090a0f9c5158554836706b40e281a3022a17ccb2281410b4a1f6c05b812b0356181c010888f11ea063442c943918ca07340d94115816e050440481ad004200744ef84fd111e045205bc1a3035a07140a08809004202dc00e85f32c8a16942b580b70fbd068e0f481ad0282068c04d9709020a25fa0d1c1e9217224a44a98141034607c40d6802107425c245f5810503f625fc60541f1828206b44478473013607a485c81f1028224cc43781ad004207e41d0970917d6041435a41fb830a3dc20fcc4e7038107c62c98809004200744f687cb21be27120e2c141035a223c0e241cf830a4dda0e2c1e90042050409581cf022a0e845f585dd0c1e03740d69709020a249c481892912a607041dc9213291507060108c70836706b42d18141022a1f6c09588090c0a181c01083a117d6123406e88311d3504562ee860f124e050440481ad004200744ee9709020a11441d6832113bd02de6eb8992803b008464281e90346050404481ad2e12223c00e887d020a168c0dd85dd004202dc27382ff0e5e303c08a813d10b2319a0d1c089004231dc2c988d3181d050605a8488827b177449d41158256177401081cf0c1e249c494890312a6442cb4e96830f2a1e642ac91d107ce244c63089d713b6315ca4581a30b66045207cc5a9027a14542f883f5239a050425595d12346123205ac02113ce06cc0f481c1038a07e40d68021016a04f407c40b5836607a40e081f90042218c04480b518cd07060d681b30b4607140fc85dd004207a462f84f905ee5cf4494886317d6254c63387110426470c2f880d302e614142aa8c7107ce211c036807f2b562f220d9c1c103f22f8401081b3181d07a60e083dc839f5a1cb4741cd89fa15920e2c021038229c463f8bf71252254c7ac8beb03f2177460781b32386218c63b817318ce216462f81c5063a2f220e2cbf7126621bc49588f909fa177401085990d3a01fc0e28f53251610cc3938c6718e2103c9ed41cb89ce31ba0e2c60909ee1a748b341c1ae8206b20dfd4571f0906d6185964682ab26b40aa41b3830a2fb20d6c6070c9607c426c80b1a1fa24a44a985dd23f202c20cfc28d0861062e143843a82830f940a0413d93e204f20bfc13104d105d614584fe82c7072c21c4151825611320a3c01b1819042e3d5810a828309241e3413d8492083a09ac53d1931048e1518228823f19341a14119890223b208ac5e92be1042e201855a81ff2e3c9568c8481ab0ed406a40fb80422c7a07cc86318cd03de73c82db1fb9036e5c5802115ed036600d8c7c81ab236c225910522de16bc2d694ec81874ab45c740b7959a223c63840ad8042006c5b240a78bae07a2051cd370b1d0266127824d04be273a02ac0550132007204ec01b246901f600d92d2805b00047dd401b80fa006c01680ac81331d4cac3407da54a006a038c3bd073d016e6cb8da70902343200dc607004600b400d805b148e2db403885ef2dba2a8cb6f8b1500fa445410b85250a2208cc1308afb16560dfc1da83a480fb2cec5518b1516922d740ca818107d23cac9d2936d080a101cad68f391e1218e40088807069e1f6c1a28f1880e32d245b585e5162a2db44d289a1165601f45518071076e085c1198afa80fb026447782470a89018677e975b1f7d016e30385cd00c2169c016812b003617fc0108b6d169201f42f792811ede2bec02d8b5d013a1514b978bb5163e2d543ed83a10a1206d471c8b0f10025d2408a409d805a01840108b6d00fa016c5ae928115f60ed42d38f6f09aa2f8cad48b3b16aa042c973886527920c94584405b805a00849408afb076a169c7b784d50256006c5a4805b0a8a5cbc5da83d7163e2d5446e83a10a1222dc3548b0f162a2cec2ef8a852e921bb41ac82dc80b72bec2d3812b17c610bc59d8b5502164b9c02d891100da01fc5428c3b161101f60168061003600845a48b6d011201f488a821709aa08c457d83b5013a15142fe8240813b147c2878b3b16aa10449da95a3121215c44c592f880fb022400d8021169201f457d83b5075a0c840a0854480fb00b4044801b00422d24112807d0a8a148c251407d805a08c498e8b5d00362d2428f8b3b081a501a03cc94f2dd101860308c8500f230dc3e985fb159a006c633812b005a2cac2f380df03f2502c43d887f1102221448a886b0146162c62f8f4900fa163404e8c0f06ba03ec0be8cdf01b216dc1f3847729fa20046de409d803632146418315013a31fa051cb2b0bce17ec56680a30b1a445426a851f0a120f3c2a240a381be179c29882570b6e0f7c1f3847518e23114995959a80c3028c0108b6d00f22c7c3e983b315462c5403088bf00fa2bec1f58be31675028e1d380798bc201e4010801b01462a8c5a48b6d16aa029c3748561290e2bea053c0a300422a8c3ab812b003600b404483a1014e03fc05b82372e923952051c079004215145aa8021154600b42879115014601c400d802116922f8c58a867b167501e6010812b003600b403c875701861f9c1d080b701fe2a8cba480a7046e3952061c0790042))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc00192b9295a19fc3f385b91b5217fc3028425037614fc1d182d305e60b841768d0f1ae6355c36480350cc204646cc8551095e061c009836106be35746c782eb16e233bc14684491b41004e0d785a303d652d49154003821e042c00a85a30a6e06bc090864300060cc400986450c8218d46b5828500361f1c1d1823b0fb60ef41cb83950636019c2c186970ef6350a033c5371ace032c0334013801a06bc1d187db0ad623d2001c01b021e17cc08581f1002a168c29b81af024219fc320800d0fce0b4c1d082f305ea0b84ab183450aae1554b28801902de4afc06e87fb0fea11cc11d836106be01ac302822d27f2359c1908313091e06b40018a470106004c002408397fa5aac64a83b316cd000e8499091211e3a4c846952101e2020c001410f835e1f1c8af810f077a0e8a087c10f002a168c29b81af0242006c17982f506420d9c187852d06220f241e5823b10623ef47b28ebf1caa3eec8d48fac821f1f1c0d7810e822b06bc0e4410b803619041c287c7035e0a041ba94df2ac6042c25c4111a2c20d1200ac323002903460a9814f24dd01ae3e392730d1e4b3200ac5f3035e191432186410c6a003429b80150ff6155c353818d253e159c142811103ae08ca00ac5f3035e191432185a30a6e003400a96d527f21a2c34686bf0b860cb41d1856b01a20cb40929215004e023c205806a802b17cc0d787c7001a168c29b80150d221a3c2c7811500f2155c4008164822b06bc2d180d1aca201e611991971a85005603c80150aae200400685a30be659443228643084206f4068821881e31d643ad909e81a303c423488f0802b04542f981f1035e19143218537001a063403c858308421a5401382332eae03443fa88010aa242d42b38bfb07420054a658a8704620b6407b40d1831a06bc3e38635001a168c2f986a701a24a7a08ac7c7001a168c2f981150fea2004114965124ce06bc00685f30b061a5400a8233232e159c1d0802d176108ce3e3864106ee0dd41c8956284531f1c08a8801035e1914321800d0b4614dc0b2858f084208a40c68551004e400c5fd4229835e14dc2d187c70c8a190c08a880102ca163c210800d037a1e04230891702a623c42348219804e15ac2b3420180422bb20dec15d02be49b20b2c5c31a86057c0a988f0822b17cc0f881af0f8e18d400685a30aae1a9c0c6929f01a2350c0ea811481a3191432185f30a6e163c2108027200611a406882f5260245ec1d140d188d2201c47885d10fb6052c068813985c20e8a08acd8b1b5e355c1aa8bb6821f0a141ba410b879212ba041c6f5067a1b144a384e3010501e63e39266802b168c29b81af02421b6c3e386450c864ae42c785d32ca210840669230802741248039029214a241c74d400f82be18748c5400d831e17cc0d78201001a0e8c10c83850b4646cc00981bc801b063c2ab88010fea1fec00d810b0be6591429b81af0b4608041c282190d7a1ea48d9944927de092401480150022004c007800d03760e848928079021e082c6b382290ca21b5c235881b08464b5c196815f06d2058c851908d214a427c3ac813880f3006c29b86bd04760454169853f150e01e48058f3102ca419203cc2d30a6e14fc1198dd11c0e37c41a680792bed08ce14c82931f9e0d9c1b5830b061a0c842979436846336fc73382991d3908660c785570be606bc10083850b4651248778029002206ec29f87fb1002086416983a1224a061e6ab8d211b5236040b2c1650cc20d34b25818684330864a6541bd8be6168c2aa804b2c8a09241f0855710021fec55483bd03721f6c6b1801b035e14dc35e82310b9e0e6c1cb8d050ca21b7439f874d0a4e058c1b5800512ae06f45d842318be65914124800f001a168c2aa83e1155206e43ed81af0a6e359c114865110c211ac1b293b6845318fc0908470844b168c2aa83e10ad606bc29b811b02225944089917b004e0b34068846f0b86109a088c11b077a06bc0888027298a0a0cb378421119616241cb837884430df4584421ba9a2355a10ccd57299a343a05ac0b51dd9085e1a78f40842b12041f9421386aa3efa100c5a304010846185923a841f3d447dd82db1ca908360d7824b1bb5081e2cd8599153508060c795b283fb06bc6b0836e83f7008c5b241f98be21a9a08dc11b0f4105460a883d114ee0ccc54741f18b464564a24954f0d4d069e28082fa82a310a40a88c9b09de32b20b9c173034d07a68108df7052a3f3a0e2d01d20ee0a4c7044103837a040a0e0cdad1b2e150468f41b3851237c207cc0f916c506b604c8022834713cc27e8b4682ab40a4149909e82832394875413da43a4cda08acbd501322c2207ccb5315f212fc52240df89ca13f452040dda286449400c81ea816f13c40aa401980320cea05ac3551dc902660d68141111e17740f481c109ce183c49389030282181c095801d0a2e041406e80b7055a092c05a8021013208140d685a30a6e1814641813d18ce17c407c85d32e56317a06ec0b701ba4a9c00e40dd804231dc6418c39181d02de0d681e9003a181c0a093510a2e041401085dd016e0e845f580dd18fe13f4a3540b7803a050430392d2803b008464281ad035618142ee8141040a07142d481a3016e00743ed85a50be6359cb22845d022a5ae427980df125223f424283e70aaa063447a4115828207140d18115016e) (ReplayFast.packedGroup 6 0x32c1bf8079004202745b7418d8c2e06341d780cb06fe008406e801b0fb60fec16e85450e9e56440dc83db06621d4c4719229238e0fac10343fb8196185c1bf83f287ef53ac065418d8196166c0d0837f27d5009e0c6802687e7008403c8b6c8197032c60743e99866008458e411787d2045c91d83a687d30bb42fa83e906460a2a1f5c3eb16a2138459b43eb89ee1394599401d8a8a007458d8b29165e2c942eb8da4840f081c30843e9864e006c418401d964e007463943e78c7e119c164435d9d0238ec1a88ea485a70b4c1ae43e585a61baa0e3c2d3038d0a2e169828a84070b4c10143e385a65192052c2d30a9501a60528068843f0b4c10f43e185a63bba1efc2d323890f761698d6287b30b4c99143d585a61232080c2d302010f4e16994fe87a30b4c55a43cf85a617121e6c2d327b90f1e644806887830b4c6a3408185a602021ddc2d32c990ee6169913c800f0b4c00343b785a646721d6c2d30815002e169800a87570b4c3d3425185a60942060c2d301810ea6169883a874b0b4c8dc43a385a64fea136c2d304d90e861699564871f0b4ca91438385a64e621c0c2d315a90db616993fc866f0b4c19b436b85a6446a178c2f100d10bd617a806885db0bb403442ef85de01a2179c2f300d10b7e16f806885970b2c03442e185c201a2133c2d304cd0da6169911c865b0cb4034432b865601a2190c32100d10ca6194806886cf2d6c0108c7486bb4c8c3da8d270be242d21a1c82110610cf60bd8b5c838f053c0e3433b9b7e3a5473589911d390a2e88d8ad528ca0a2a19cc0011e95086610c8fd11fb60d2c7e9433394ae026451d40a5814a0fda09ec0a502790cc605291d68253029409440bd814a02f218fc0a510c10c7605283e2843b029410e41a5814a069218ac0a510f90c4605288f485ff02947f942fb814a297217cc0a51d5d0bde0528d3485d70294b6d42e7814a579a16ec0a50e110b2605293308577029435742ad814a1f5a047c0a5011d0a9e052921c8543029485f4109814a1942013c0a5004d03de084968905ae03da0f6c5730b0207b2145c4872a4506460c88195009e3df2142c2c900d10a0e5c3802115e50a064918c5b18da138463d426982a251ca131c23928fd02d605a826306a635a2131cf8f06b23d0205ac0b51df5073e00d8021048e2f145e181cf177d091e00d8021048e2f12130c2a7179108c61188d8a84bf08ec1268f9084af5a14b558a6c849b08ec0df42478042026c9e98b72848308dc6a68d87069e35d211bc2371a22354211bc34706aa35f211acd8b1aae0d1c6c042319aae0d546d742139f22084c7a8422b84563a341a78e7a84570d1c1aa8e7e8453404c16a8ea4844b3a7480582d52095086610c903f068e40d210cc355069e40c20f4c7751ff506ce0f489fd051e06ca105c3511f1d06f60de820b20aa0d44841420b837a0d5c1a4906683e33cd41a49068837b3ccc78a834b1e3d06ee1ca889a83470d541ac8f1e830f061c77f416f82de3f6a0c3cf0505b238c20b7d00d05b239920b2cfe3200a0d2c7f8408d811a05940b784dd09ce32b20b7c55f011b02340b784e509d229fa0b7c08d14fa13f46524165997a104c2798ca6826b410484282d91d1d04960008fa882430b547fd411f8e1e01a206ec0dd13cd04567bb8f5105aa3952089d0b923ce0eea087c1af06f1042e7a88f85069e3efa083c7fd15c1040e1498de681e30c7403440dd8042268a067ca0513e903361d080688197008458a40c98476226a052c9a7004227aa041c31f00d101e606a927a80df1fec035d6d11ea101a60378b0e80ab1f2c4ba401791b6238c48191c72945004e22f86ed002d00168e081af0faa004c1e58004802f318c0108b44801b00845a040058faa24343e28603002e106c0d7954b245201542d191c10006006c03592b1001a17cc29b927322261e5c25b8c4b0d4e47343c9811f2a0a10dca9680691ace131c067800480d300343e28603002e106c3ea91c100064ac40d7954b096e48a44868c4b023e54b429b85a324e617cc35384372a0a1e4c8e687972226015400d806b01920334002cddb0b4617cc001848303e20d840ea81610ffa001403481cd18f901a60818f471c963db415c8fa8800b0584010801500d22ee4002406989ea068c5a2401788c6000c29b85a324e61f1430181af026a108cb5e8069002e48ec1e689630456114c0ea91250aad005e29b85a324e6000c21180690f8a180c8d28017035e5af409a805523824ac42f98107003601ac3ea91130f2e12dc1e595911e4207c435383770e4e075403c820b1ace205c24b848f02c2020c700869d0127024c62f40839792008400a8aed160a12fc58140798faa56442f9853703725a5c1ff8397102d01563ea85a322060152035d2b10a89019e2f987ab071e0ffc33e403581f630da00ac021148d004e327863d2d2d000e00685f30006004c00a8385074215ac3228643050a0ef401a86870d560cc408994312c3e009a01ac6410c8a106414285370b4606bc95c87c70c6a1a5c6b594ad0662029403c80d10449005600983bd0229004e00a80130006106432086430c7e1914b4887c70c6a019c01a877124cd019e3e3876924cd00d66b58780802b190400184190026190c31f86452d221f1c3b792668027000c31f85f30026005417a8552802b2004009c5370b46)) (q (ReplayFast.packedGroup 6 0x1062007c0911fd60bd47f3837b05c208640228fe5001e3fa43ac86810056108417a8fe70d92091432e86a1128224dc86387992616135c4f0402b85ea3f9c7f5837b0056059402fc77f15c100ae05d865d08fe5bb49f38946801f0dec007876f15c1003e0488feb008a3f9417a8fe70cba003c01583131d8500ae086830d1f85003e04880451fca0dec170821901760bd47f3801b0ebe05947f6802b08e612041378fe11d8652fc457884f00be003c79f405f884a11146f4829b2bd100ae00d809105ea0b841bd8219008a3f947f3875f02ca00ac05d86c91fd61974780819f00bd00ae7f3802b006e37a47f0815d061a11147e1852d05221a0c26180ed1d85017e05d80e8808b0bd4170837b043202447f38feb00363c040e982370eae011412a8fe904ba017a12ac0bb0d921974a558fed116a457437c87e70de5017e05d805f1fc200dc074c0e902560c4c761812d04a9017e336844322ca0ca415b852d1bd2130c0158ec3025a03a2022c2370eae0dec04882f51fce074c17082190176034c780816500be0974074802b006e37a47f082b70cda011212ec37b01220bd47f381d305c2086405d86c91fd619740cfc85510b644ec8ae96fd033e1be202fc12b026604bc6f48f3f1d860adc02f946c846f0dec04882f51fce0b8410c80bb0d9208dc16141d39e0211cc24081d2846f3fac32e8f01115e22d4893915d0dee455c11b42559e7e104c6f4423788e6074e23f8fe11bbe0592048c355068e031411b809103a60b8481a41d386f6106417a9191068e0d5400d8f0103a6381412a8ed504ba057483082770eb60a24835830d203509762098f8284ab0d1c1aa82b905120c2c80d41d385ea0ac48c8409186f608dc20c80c505ea4644330834706aa3c0417082190d9202ec12e8ed503a602447028295133e224c44e913b22ba5bf4863819f87120952048c34706aa024415b82a3081e067c80d409180be05141a3835529721094185901b0512024488c8a59081e417c35596e083a70d1c1aa801b0256074c11f8f8283a73e0c0e98e0505630a5415c425d86aa0d1c17a919100360ac4095812d04b90ac6158832d06521184210c37d18fd0ac615c837d14e109767c184131c0908de17980c586aa0d1c1bd8f010842011c1d68ed5046e065c8c687db0846464416b8429206a1ffc062839b04ba0c1c12881c70ba6124c835905f1c0a0ac48304429900e494c213c5f30201108e1bd810688430d1c1aa837b08320b6c0839066883f107c1aa83471afd107e6a9834b1a9510661158418820f041c0cb82f483e700840d3c07915f502de3f382f500360e9c190883324f2176c0658b2b0a8a026461c817b190a2e3c3e580b70162319c56685a303e624a4307860909ca317c0d38c7083e7176c3f640b183e602c20dfc1bf1f21107602c8ff88837077412d44199cb20d2c73244159fd20d2c808441383a608fa208c8932921103e1a3835520c510366558a8d09e6137465b440b8a72032a203c0cb10021ff406744059fba3c3c1ac905082230d7ca0f8110844f0d8c510835f044d100e12d80ca839f032c0e783fa8483064c12042179f1e085c7bc43ff8f1e558a04dc09b18e50fee5e4807915d9091e06581ad048d0fce6c08d57069e36ba1f2cfab1f120d547a343d78036531a1dac06b01950ec606783af83aa042a0e6c7c506f1033e0678fed039a41b212dcd911ea1095e80390a706b23cba0e6c3591e31072e0e681cb04ad07360e68a6d09ea334a0e6c4f309e229ba0e5c25b03964e440e68c6483970e940e58a6e84b7334c6319391074900363ab84f109ca003412d41b980360e9403c81b909fa139452643a5874a31b42748a6c874b13f42728a6a837306e427482208663032c9e9809a85030a0401083ea84b7150c2728c60840f006c1408079040e334c5ca84df1741081e00d8207037213845c9420789ee13945c841b980362e7c03c8c6c827f006c5cc807918c5012e179804b00020c0c18381ff04ca0c9c000918d072a06e2025c2f30002031418381ff04ca032c1ad8757060a0c048c681972e8e13140e3839b073a0e542fa804b040e0b742e983e10662094c09f834d1dce3be4753825b1de50cc67a68f451d5a374c1588f46827f094c0008301060a0d6c3ab8eb31f023d54362813f1ef60f94b6842dd9a46344c1a68d2e8443006c527807914d9081e6928d15069a34c20dcc1b9074a24320dcc0cb003606e20ffc32305e60004179918d072a0c1c17483250196006cad881b9906201aa0c6c395231902f605e8fd905b639d205ec2d705b2398203ed03b20fa0b64743407980fa032c03c88bf0c2d01e603e8389074e02f4056807d03fe0ec403c8021148e33a42a24079864602b403e80cb034201e41d8802116da00148c7818c83430084110418d80422d7205ec3270179047e1ee910082270d5c07940fbaa52226a05ec02125622db403e8389231a047c056802101ba4f0446185d70bb2291c5ae8b4909f202f459d407d80fa02b206ac1e911a901f601080cb01aa044c06a80fb00fa57ec93c801b106600140108b09013a2d7206ac07d222600845b683b501aa0f5a089cb0906fa0fca04ed0b922e60fda03ec07d00422d7404e80210196044c551409d8042006c5508b59019606841bf81810b2e4a7203ec0fb015a0fecafd809d0fce01f204ec18d0c2e) (q (ReplayFast.packedGroup 6 0x17602d80d70642032c00b8253064e012e00d8197231a08ecba387db1a4a1c34169804b1e95016e06b80ad0196005c1be832104a6008406e801b064e03b40cb918d0fb60f0c019830506160c4c093811d073e016c1d5974707820ff438680d501c20174000823f03c2092403e877f013a056c1fc8255151901f606582530f0201f40428ce505263512070c70d0ef6494cac9878d0cd609243d940d58196094c507877b1ff5016e190918d064e006c1e18033060a035c065801706fa094c06a8321064e006c00b80cb04a60df406b918d078600cc182830b024e016c0cb80ed023a038432587db2582077402e87750e1a1bf4402847105110386ba680e080b71b7c00088d5047e077402d80e18ef603da02dc6df00b502f602e805b80b602f416c81031f81035e19283210e4a02fc1b583a90776156c0568017064e02745468cab2e520fda05fc5f505161dfc11040178042006c1928b050042032c00d8327064a02fc08280d7024e0ccc58184e7002e06841ed40d7864a01e410040bf80420c9c1908325003646340cd83fa810b409c065407d80365d1c0cb918d04760f84a80405d9f9240241498dee80b7398472b82930add015e7eb82d91cbd00f646a807d007a469c2d5403d807a016c46a80310856017405f82d904b24054479829d10a6032c1dd8f0d06163b44096805707e205f404240bf9cd239bc14e80cb07520eec13383691d1a38d431c801106a23d9c1858e7b11d20c34714834522763a2c1c480be80bb00f4172805b91aa016c16c83d12071016e46a83d11d0500f646a903d1d12091406591a707a216ac838842b0cb200f4841896506da0a1c14e8f1f203e016412188a101ae23ac0bc827e807b0f44838865901961e5401e83bb04ce0da478f81bd0c7200447b3834511d20e248ad913b0486407c185830d1dae02fc840403d88560a1c14e901f00771a0c352842b1282250c47588510f16038404340398cb2195c32a9096802b00545384009858e016c00482ab029e5bc4285400980b60124086800902a6006c01d823e8013016c3da8039064e002201cc05b007a14dc16391410b8e15f42dd857300ba12a43108039001251bc0b18d3680bb04340f6805b0a6e14f40ab922d0013043402d82ef009200f400481ed0a6e0ac4171829080b700f40048537058e450402d85370679016e29b85c70b7612c4655805d0efe016a02ec05d19fa341c23d8d0080c70c8c11f403d821a032c41b8319007a051c6c48d1f06ae36b201ec2f105fa006c0048537058e45042e3857d0b761da43ba8777065e132c25583cc801314dc1639141001200f418c8063001200f418c8537058e45040a381c080c71dd40e0403d906e002629b853d2cb6018c01e810d0a6e0b1c8a0853b0a7a15fc2c082ed020e461c1c1800906ee0b6414e8cfd19e20ea42a08d0880c700f40868537058e450429e857f0b0200e4031912517ba537201ec10d007a360c6bc80cb05da074c1a5836d1b4500f60b2803d053a0c0400480cb05da0eec4b282d9066100f6086803c82cb1ed417780490a6e0b1c8a081070746018a083c10d003609948d381ff020e4792086c10d05520992086c2a90a6e0b1c8a085cb0b8e14ec2c085bb05e212c406582ed12ca469c1dd83b905a20ba408682d90012215c1c9830505ba08b42408cab050604fc03c93d31645043606585cb0b92171c2dd8cfd06620434681836102c90ba629b82c72282364c1748ced00c6367c1b0842b1ab60a4c5e642d18776032c29d853d068a0b44174833105b20022178c38105e10b1e16383d18ca60bb21e6c40d1b390466364811887070e440c9433199e234241a88cf885d3346c6d183511af10b766ca8d1906a235da163c57d0ae6469c22b82c381fa0bb2158cac900422a7a151c2b105fa0a8a158cd2301961ed48c6819705ba344c1ca8359000234f44008d3885470ba40008d38845710641158e5a85372db404c8cd6851335546ab85d2801f3f7c6a5800e840719c4a20939d094e080a06fc28901be13a45a842958a7a05a425042918002556a147c4d5011a111c0a8428981be290a13bcf3b051e374a130c63707cd03ae16a80ea80cf1c4c033408181020bd2127c24f0f1a042212ecc5900422cca12acb4f09c62cd211bd0b5079908868ac83e3070212b210cc05f1b35081604c8afe817f1b2c05f82c683a735e41a48d1a833f2cac04c8c7c833b3a041a48e3a82cb0b9467a410d99c2338c2e941078ae614d2076c205231903a6157839881cf109c1e840b985a65d1a023c02106fe2a8a007c091001e011c0ac8f3e80bf062c1304047801e02441bd8f011e7e00ae00d8412801f011c1bd8091005605940078f01032e46343ed805f08460b4c7f38e6d08320c1418083071d863f0c8d48fe880bf0decba397490831011e048800f008e108c73681531e7d011e1bd8091005605946f4832706460c1c083804708c23fa43ad8fe6808f0a3c1808fc280570dec780800f008e1064074974901d20dec780800f008e00ac048837b00be065c2398de91d860dec20c812d0172006c2fa8107231a0d6c736839d07260e6c1808307050e38cc0198fc31fd25bec0ce82210662039a074c09102be3cfa023c15707b25d1c69384d3093a07e2022c39306dd00ae007830506f6052c0158047070500ae1bd81071cd9003e1bd800f05e6) (ReplayFast.packedGroup 6 0x3e347ab81751bb1041e08383551eea3af46f18fb902ea3d8a083cead1e7609dc15f8f3c82030dec4e1835706963c4a07cccd309b603e40108c6f097e2e3207dc0df00420e92007c3550696003a077c0ef1cfe0d2474640ef86ae0d4473d40e78ba60a241ac8d1e817f051c0874057908602fc16d805681c3006c0cb8239000a2e3c59580d58196006c038817a807710ac01d40c99cee0b5c74f40bf9cbe3a5c16b8e72817b00a44184081832e46343ed801b0c0601741548081017e5d1c05c9255019208ec0ff80bd1f7103268c683c50036145c18987c5104102fe02e82a9003603240768385017d02060cb87fb010102fe00d823f254102f600080cb0672226c1ac80b91ded020602e8385003608fc016404b8052012c8c6808110061fec40080bf070e55ac8cb81d703b604e405e800309060bcc7dd8f771bca3d4472a8fb505320ae205ec081009602fc1c391970272463417988030ff6200400d808301aa25bcb45852f0179035640080830ff615143f3842501aa3eec7bb8e5502323e9a06ac7fb01ba25b433b804f230a55343d99541063a05a40dc86411f5a350c24782c881831eac3d48003021102fe025918d01e101c69e98c7c8097030469380bf03aa476c0388081019a0db43fd880101aa04041ec8029005a11cc3fd80cd01960e4c183830106464b840a0804b048e0fea06ac7fb1002083c06640c181ba02043fd87ab0f5202fc0ea80cd1002000c08482cf005902fe04080cd06da1fec4008803003603740ca85370f561ea41c383bd04f602fc8c980c101da192a060c3d7041d02fe0b4816702d60de46828585063d01c604087f501ba075c673819502ce05ac3d587a900e20b3c6828108817b05447d6408181020e1c0cb80f081031ec413c827503aa00a404080bd032e0bca05ec53f074e0e2400d819710660a147bb8fbb1f4e395449891630e0101c60b4807080ff46340cb908500fb1f6c0658d851b063fd43fd87ff2106068c1a79055072a05ac1cb88d504a2039c51a81f923250176014835a80a308a4828404380860142025c25302f100a619283270052012c19081970432005c8c687db234e0dec06e81af077a38bc0e482fb00ba168c08383011e9d01761de81af234e01742c2937f008202e40cc889b067e0dc202ec3bd234e03eca6e837307da048a00bc327002e0172025c0cb0052012c0c580290196012c190825306f60c9c00b8015064a06bc02e821f21d2317c03f8dd280bb006c0cf823a8097012c014837b064e005c00a801b064a017403e87750eee086405e8bc5110e477c5df405d864a00a4181830100ba08641bd83ef072a07f203ec325064e005c00a801b064202fc1898771017a01f205fc017064a0c9c00a801b178a0c843ab805d000215b46ac81370d9600b43bf807d024a0c2c27380ef1ebd01761928327002e02fa025c029064e005c00d8321064a1dec3b9876d0efa012c02e8305017a00b202ec01500ba02fc03e8303031a0fba05fc01b017b038411d405d86020c2c02e407d824a00042b681311d75017600d918d01c20e2411d8125000215b46ac813702fe3aea025c32506420ee43be876d0ee6032c00d832704a601741858309231a00cc025405d864a0c841dc802906f61dec0d94029802e032c00d832706420c943ab805d0c0a03b405f8197231a1f9c3ed83c300660c141858313023a0e7c070825300fa3fdc6a68fd303d21b2c46a8ff5075a071c06097470052283c7f784732aba17d43bd8629100e14fc33582c1049d01f6192801b002e01740708321231a065c3ed83c301da0c9c0198305073e047409383130616041405f86050e8e005406e934f01ca08fc0f0807d01aa059405e86ab0d620d040d2810c817b032c129918d032e1f6c22c84550afa030405e8775091501f606582530eee1df43bf807d01790356192805d064203b48c6934f064e006c1e1803301ca005c070830b017e03540ad40e1840a2f1206ac01700ba006c19080ed231a065c3ed83c3064e00cc182839f067e06dc18881050e8e0054070810c817f0c8402e8325064e005c06a81050e8e005400d8197017e04360d68b292d862c8a06ac0ed257501761938017002a032c00d8321064a01743938769060e0c34189876f0ee21d243b6810d04a6055c0aa812f0aba03541b5839904ca0cea0aad00702aa0e6436941579dc63b2476982d904ca38b2086c01b178a2dcc25f8bc080bb005c0658321064a055c02e817d064e006c19080d50eea012e025810c82fb017400d832704760c84193877700961dfc1074179a0163f3c1498df082cb5bcc27c968c82af094c5e441078002226c69d83d480bb0174083832506420c9c0ab819704ca0e0405f80010c29055e1938084828f0d7416c90af20d20d4479a410fa06e3c3c1a89050820f0c8419282670c720eec1cc801b064e0c0c180885701ae15e41c3823b24dd040e6b88e3681af043c1c3405d86420c94133863904ca0e041d483bb07320dac07e80cb00360c9c01e830110ae06f402e823b043d017611e8f8b1f0e3d5c1728dd880b7034c46a8ff71fe23fd418091a91f89005e02e805b01ae032c00b832104a6006c1938103020e1dbc3bf810d8476226c71e8f4b1e9a3d1c18283011d5a46a479d410786420c9c00b80d700b6032c12980d48207032c129877501ab3d44042c01b0475)))) (q (q (ReplayFast.packedGroup 6 0xc601887fd0fe61ffc3fd80cb1f7234ec69c8f4b06b20d3c77b8f7f031a226c85a83ed00720cdc8c6854d2c7d00e61f686a7232900c63fe87f30ffe1fec02b865301360a1c7d78d3b1a723e8c01c80e31f1a0abc14f8de11ebe00ec0248031025656d423989908077378401d8e4e81c73ee432980cb06ae0d2c77b8f7f009a05ac39b4031806210ac36c40a589a60f74693409b8ffa015c052809b1f5d0296095805c813746341f1839907761ff43fd80570196026c1ca80a506c203aa052c03d02263ee204dc3e307320eec32987fd0ff6032c0818119024635bc3fe8f5f06020eec3fe80cb0ff6194c09183e302061ffc05287e7003603cc092802101c6061404d40f387761ff407941259f7206247bf4123a12e3ca41a8905c823338846e683511c0503ae000889b0ada3ebc7278f5f0ca65d2c45940e1851a0ae204bc153005900de06582351b52355c1ca91f6804f015c065801b01c2046406681232286009c041825e804f0bcc1708123004e1a3409240278036032c02b8119019a03840919143012e1f9c17a8027006e06840cf40379ff642148208e8f0cc202ec364803720ea25b44b7844908e606cc0754097a69606b2013c2f506560a1c02b80cb01c204640668123228608d440180271ff642148208e8f0cc203ac239896d2a55009e15b91430cd603740658107036e37ac119837506de35ec860878905fe0c3c11180970f661b5421e80268247046406680e105ea015c065801b15c20ffcab18791100e17042f98195025e048c1e492bb061655ca097c0e100ae032c5708119019a04bcab1412581e200a4139411b8cd615fc0f782fe8233038402b80cb074e046408d8ae102d604941f681990082013c04182f500ae032c570839507220e2400d8123035a00cc18581b3026204dc7ee835520a104de09b8df1201e10747e7413786aa42bc15c8ea48263421c7fd90411d1e54ac33280ea825f190431c832d06521ae2092c3a700ae046c07080830196037400d812322c248ec18a823e824708ec109411d8476585a08dc01b02320e9c02b80cb0cd61f8c888811b24360cb411d824d2c2d009e0c7802682374e9c078827282330e9c02b80dd0196092c08c8ae10cd60bda08cc39125b9038602b80cb0d660384510866b2222015c066878d0f66064c1a2816d0232032c00d826301c219ac88880cd0f1a006c51087b303260d140b6864b0233200c06e801b0006030480c85a303d61024b7082610c0a12ba070c057081503260b780c905aa0b6c82640a38236058202bc77b01c2028c00d88310496015c1af890c80af028c02b82b522a9043601080708213155c077c1f300e32cac0388c76816b03bc61b40a381c2028c3c68c168147006cb0987f300ae006c08c82c3021a038400d80a3016a58bc08e81092bc902d602b80b50c820492087c605021d02d605182c3021a03840659563016a015c00d823b024604963bd86b682471ab4343893f1061028e3bd80a2823b04742d48110821b048c2b340a3858604340708057003620c435c91550d7e2394345893f2ac6460c05141238fe6015c00d811995c61dec556883081c304643fd801b0ef60384418411980ae037400d83a7032e20cc417876b049604641658393054e208a08cc3a7003620bc419824b032e0bd402b80dd02321b0a08ec5a90b42065208cc819054e0e7c2e7827c821305b408481af03210446065801b047e02d2087c0cb003608ec69f8d2506aa34ca086c241019504260db81af0145041e0238b2a81ff069c5954037806e197c240912e81f341cc78d835120a503be4128c7d01fe2caa070c0dd0fe6015c8e982e6816f006c63e80b70111035607789b881a303545c740a38196006c11c80b480e3032c00d8021033e01c45c74075871a2d7202fc01b106220cc002833c80af19ac02f866d0036584c3ff86a70ef620c412594ad00ea19a43378f6b035e083415a8109021a015ca8e81cc80af16a415a824b121a1c9c0d786690cde18e400d95cd00ae079c938947b0222559c07c80fb0145015e125890d060e5734b1d86390036015c8c683450106430c11d40578b52006c066923b00ba0384068815f004201e492c810700ad043600d883104963dac31c81d52a3a035cab183ed03760332083caf9001a2bda03ac01b0ef60f2c418405f80be0f2403a405f80ea032c083805f0ef6006c55c8830820f564c03a866d0cd619a433780cb0036041c0cb918d021a3c040ca8ef51ef904368c6801b072a48ec46a81430c15041eac980750036041c0ca90bd0ef619ac33786390196006c78083451ed62514aac41078ef619b4335866f0c72032c00d8107074e48a42ad81092ac61afc194823f042d041e00d80cd2c2501d63bd866d0cd619a433786390196006c11c810d021202d40ca8075021e085c0b59563232a0e54673838911aa046408e8106821f006c065866b0cde08e40868109016a06543bd866d0cd2043c0918197231a00047be8393060e15e41a141238036032c335866f0472043408480b5032a1dec08e866d0cd618e400d96131efa0334ab19560823b0a9435f411982965bec29784c108b5043e7dc83551e9501d63bd810d019619bc335801b047204241f2820700ea20c2086c01b047219ac33786390c6e037406582bb2c260e1c9148195016904263bd95ce820f041c7a08f691d6a) (ReplayFast.packedGroup 6 0x458403b4045a34e0004065804505665d5c20d8386808b00cc8d3800101961acc0158212807b003c0008050805300048d3800f01a603dc01980cb00ba0acc8cf803d0d660b540158f50801b00cc00682b700b9003601991a701a6006c17a82b7001a1db434395670d7e0c4c212844f089211042568045011a13342de80290096120c15e4029856e00343b686bf013e0254014404585ea003c00080448097000417a80d3117a12b400780cb003602344e684cd0b7a155465581811e123c3c79a8eab014207d2014c001234e0adc006876d0d0e032c013975704e63d6c12d400d8052003400780d305ea0adc01980012ace1afc2128449095a22f40258045808a4122025c01b0396023403c81271736292c27e813e808b02ec85190950a6652fa006c00f01a60bd415b80330002006c01495670d7e1094224800d2146429484a8259224e4124457862b1dbd00ce02282f5000200cc0ac8fba808b012c8d380d3001e037400080f7028a0adc3348773233e01148bb831b0d9a0f7c343917d2a9a1d52025c04b234e000402b82d502b23d4202bc04b0066469c00082f502ba403c85481452146196c7718057215a0c34816828d0c5e104202bc26b0c55012e01991a701a6003c000904f05ea056408a403d801e00047ee80cb20a210141aa9757208100ce8d3800f01a61b7c00080f7010500c640083190405003e00782e0802700040658daf05120d64690400f802646341db800e80274634007918d073a0e6c1c9839501ba000406582cd00520b3c1808305060e004c0cb88030a8a00c4ab6853900660c8c1c380d702e25c24047811b0182016c03f803d07f500ce065801b006608ec037403180960dba009c9650552463418083950061003e00983950196015c0118057001e0b7c1ca839323e60eea02bc00f05be026c00782df01d2004c1ca839306020aa41c3938501ad004e00782df072a0e4c02b83bb0026065a02bc057001e0b7c329839b0726065c2ad830508f203ba02bc057003601ea02bc01b047d003e142800101960e540678393032e015c007810a80af00041ca80cb00ae033a03fcf351e6e1d64798404580fe020c00080cb032e46341c8804515c101fe1af807f077a463203fc3870002032c17683b080ef450ca3f405b8002032c0bc8df300b60d341468f3080c700041da405f81762dec162405b9be60d3478582991b91015e1d78ae080930004065801b0476096a023c001080501161328001019603341c8839307020eec05f4023808a008c77d83491f05008e1a583571dd5003626a84ad051d0006000801b10661d1c41740018046032c006800101e20682006c01b066a0124412800d00b6135c00d8047105203ec02f9249278d012600d80bc808f0004041400d815a1fec000800d0a7e0654a69802105da032c1bd837f06fa04441948a98801b032c023802100020bcc3fe87ff0ff6015c00d804900420f6c46f88e310f2471c30686110bb213540068cab251e2d3c27384e5151a0cb41b3400d89aa018c006884b00ee2a72006c00d239a0fac12e8b3909ce0cb40bb400d801a2d045a384e7065a28fa03bc84b1662168489b8173239d018e26a84f709f2137c031884b147e0cb45a3406394820cb45a9405b83e62cac00080cd0196036402d8acd00362cac03180771061018e412806280ef0014039c02101a1018e00080cd0042006c05a883080b70e2c02d40498b362a8a011c01b00922cac011882518fa026400280d080472cac00080cd190a30dc01181ad018501265958001019a006c02483e91586026402dc0b116fd0126065801b159a0e2c63e403d830a05ea009c00f03aa47ca007c01b047206c403f8076800300048c68013093e015c3fd87fd0002018c00980490ffe1fcc02d800f234e03b48c6801b047e01741ee829d078606ac1cf965d096607aa007c03d01da4634065801b01920d5400783570722061c0b58cf700e60524117822d00ff15ec0c8407380ba01cc019405b8c0a4634065801b02a6017405c805b229a00cc1d5807280b7002411b4049802603b48c680010fe6006c1c98305002e0c1c46088308027463403180010ffa1fec02b801b0476057c0a98149010201fc024805b231a006c11d8153007a0e540a4815902be08e4065865306020eec110845526de03e406a81bd002e0c1c0e78481002613440e28cab013a248a024c07f0102000400d823b02b2054c0af80630ffa1fec02b80cb0092036c32980c481b7032c0648355001e0d5c0c3816b0332013c062c455039e0df403840498102000400d823b029205640af8239231a018c3fd8057072a01240658653077611549b78101002e0c1c2688206809346341ca80010292054c0af812b00c61fec06580490456003c20f80c5060e0c047639005082a07647e6407f8036000411c80050179016e065803d00fe0e5411582db1d8a0c1c02d406380c6036c040c001003612d2031c0010ffa006c031822f231a005cb848831060a0202031c0db0002006c03140db800201740a4918d247600043fd801b298e08e42ab810d07f6036c03c8b2a81b7006c06d81a9013a2bba04dc2a9077500068c680010726006c01483072b9620c2048c18300f22c82022cf7904163bb2018c04523190006000803080fb0e5c8c6404981961ff43fd8d4f231a01f4048800f201900ee98f86a715b9)) (q (ReplayFast.packedGroup 6 0x3d42fa918d0fb6000406587b5007200ec1f984a68033000c0088017801e000404b40118006003c0008011002e0c8c00c82191d1e04848204019832e0004007801101ee2004065801715c24634389839101ba2b8c0d781c905f1005e00b81970002003c00880f7043646343ed8003001a03741918019052a013c24d9197014500660cb8001001e004407b8801231a000c1c3928303f203ba00bc011032e000400780f7100200f4386821b0bea46343ed800d01ba032c00d8679080e0e5c073846509221254234854504ae014c1408455056a0e1c9fa82ea8023065c001800f0002194c3838011100212b40af802c80230004001918d0032065c2fa828b05520cbc07e86530fb6201c38987030742156c00b8391002100662368116802f000c00680010196006c011823902be509c1038015820241ea008c001231a000c06e813d022e03ba001c019003608ec0cf80170006065c8c687db0032006c11d80ed005206b400a823f0356004400780dd0002032c018837b03420efc91d84bd09720e7c08296c3169217d415080f7023e201a018c029002a000c00b81970032006c11d81ad047e0044007800107b6534c4718075238e0f74b5c947701ee2d2459d88012399005e00d802903f5000e00c801b047600a40d68b65002e033400c801b047600a400a80030062067c0d680cb0036068414d803516ba0ecc053832b0a8900c600c801b047608fc001837b002e03340d5800d01ba168c10e81ea8007006400d823b033e000ca6980748007005c17a80150032006c11f8011001e037400085a30be6000c17683db11c6471cb5c94770166019c15688070182557436b84b107ea024a00bc019003608ec1d3923b0032006c11d8029035a2d9400c801b047600a40d6823f001a0374065801700a20a6c044805516ba168c18a95aa802f006400d823b005206b400a8b2b0112176cb5380170a8900a6014801880570f44007800105da0b6482280fd20965abc479885308560a1c14e8087202d0076006800f000237f416c8e2280330044006800f000239547bb8de500320e2400a812d1d7e007408a8f5105ea3eecb7f88af222e06d48ba401d85da003c0008197005a194c40083a10ab6018403a4019874e00440008e55001a37948c680191d7e04b400a40198fce0bb400082f51f7600346f2800f1eee004472a8f5100323ef400e84731e4e252c88b9175062e591a00ec00d000237940088e55003609bc7d6813308fe14aa00cc90706163d92008c011231a0bca008c03100560074008800d0002032c6a08d4300324e140f2926d00d6089c1b1858f0b4603ba00cc2f30002350c0078019005900c6179802b003a0044000819707825d1c15187db24a61264252950103f228d4024402b80020bbc1e782fd231a065cba387db24a5007600e82f28053000400d80650475007e0068001019637c46e883591c4d0076a4f9747231a065c3ed82d3003608ec008801d070a004400680010196006c5f785390af20e4410895728023003c000801b047e004400f82ef05fa00b200fc00d000237946a1800f01963d4412d947f00d628841c38361050e3d9402c82711142225400f80310059007e00680011bca0bd44cf8fba8023134c1ec82f2801b0044179800c8023469c00680110002032c014801f029e46340cb81c72e8e00dc10487db018e0f4c2fa82d305120d4c68f401f801a053c8d3800d0022007c0cb80191002043a00fd1a70022000400f80ca8053469c0068011001e00040658d8b20823fec16b9085029e006400fd19f0d6500660cb87f7017100368d3800d0022000474780cb1cce0d4c1a38e3b1d0205ac67b8e54802300440a780190115007602e82f28033004400f80192baa5d5c00080cb003a089c035401d870a07440f18011003e575401f97570002032c7a8806b1a82350c1b08365234a3d942c780af084a110420b843f1f6a529c7d68ebf0372070a00cc019003a007e00d80e4803b000406597570022575412d401980225754bab814d008d00461598387001a00040ee8e54801b0044bab8019001e00a417a91a70022003401980010196006c11d8f771f6a3eec7a8806b06c203847b2401980220acc0198019008202aa00cc011008a006c01980e5044e469c03140118066469c00080cb002214e401581be802301140698029001a00cc036801b1442012c01580850c0a08fc0ef8057019a200c3fa91251922007c22e80110032016c80c9421003a49848de8470803b00040328015035a032c00d85452576049c08280df003a04ec0d0926880b701140148057019a012c019801b047e077c3c6802b010a18140d58193224a004400c92b910061fd464882f5001a469c06980dd0002032c33b8445049e51cc03486d708d61e040464011808a00a402b80cd224a00440c988030066006c025823f005602143028a2101a6469c06e832b0152016c9be92eb04c2030202dc2f50002032c00d83c7219a09a202bc0290066006c0258045047e1e3401591a70002032c1d387af0f620e2433b88a700ae014419580a9080209a202bc2f5001e00040659085208241d479186c900bd014606581a1016d012e022878d00520bd40068033234e000400d804b00a20104ab1816b019a49e48c28199023a14fc7da8fa71f763d4414b821480a30004a3f80ca809701148d380010196) (q (ReplayFast.packedGroup 4 0x1e00380190006065c8c6800b072e200440287db0012004c19183808013000c00886d100120e0433a832f0a1900260038017001e000408a4007832e0054400918d00160044001800d0002032c0a480090d66001c197838724760422003c197002a200400680030022002c004801f02be00040658257001e005c8c687db100a0e5c00986d1000e089421681490722143433995550e6a11540398090801305240cb8805231a0e441cb87db00360e0433a8009065e0aa428686d10d9e1cd42ba8587294900568c6800b0722005c0cb8003001e000407b8653029200542ad923b01dd00564b283a310064404154829d09665122005c0170022065c8c687db000604ac00780010196008c00580f7002a25941548135033a007401581f0802b003c00080bf0195002e00080cb003620144008407071e09b433a832f055203f40a4815f0016143402186d1099e058c00a4023832e46343ed8001019600644028801080e0e3c154802280330004007802c802f006400b8002803300440cb80010196006c17e8801003207dc3028231298e350a00cc19705fa200406580010006054c12d40138002032c00980310ba500460cb918d0fb6000406585f50022006417e8499100200a4203807d0026129c018c0e71b5900a60088019094a065c40082fd0006) (ReplayFast.packedGroup 3 0x280032e82002400380030196041c0008329070d000600380030256003400780011c1e410417982ed1d1e009c7fd80bb005e41fa004c005000201940d6400581fe001c010801b00e22e3c63e80b1016e2b340668c37255a001464240078002032c0cb8011002e001c009800b0012005440083a1007a0d54733802501fd00560058007002e00440cb918d0fb6000c00780dd000203dc32980a507760db4026829d100e17cc0ca965d02522b6445e810d1691002e0038017001e0004005801b000e004ca638017001e00041d0811480274634001849f22c24632005c09b01ed00260078001026a3a3c82083a10241)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35542 : (runProg 6 (evenMask 217) (s35542,get4 s35542 0) p35542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h94 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 Z3202 94),Z7474,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R (R Z4662 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1775,(R (R Z5500 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6834,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z161,Z3455,Z7763,Z161⟩,⟨(R u91 Z971 91),Z4879,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1962,(R Z5785 u96 96),Z1962,Z1962⟩,⟨(R u49 Z2576 49),(R Z6991 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3677,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5080 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2076,Z6078,Z2076,Z2076⟩,⟨Z2764,Z7191,Z2764,Z2764⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨Z1427,Z5264,Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R Z6532 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,(R Z7350 u16 16),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3262,(R Z7530 u64 64),(R u65 Z30 65)⟩,⟨(R Z749 u16 16),(R (R Z4724 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1830 107),(R (R (R Z5640 u60 60) u90 90) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2483,Z6879,Z2483,Z2483⟩⟩,⟨⟨Z183,Z3500,Z7838,Z183⟩,⟨(R u88 Z1020 88),(R Z4916 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1986,(R (R Z5814 u60 60) u124 124),Z1986,Z1986⟩,⟨(R Z2650 u60 60),(R Z7033 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z342 87),Z3739,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5148 u78 78) u96 96),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2093,(R Z6232 u64 64),Z2093,Z2093⟩,⟨Z2784,Z7255,Z2784,Z2784⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1554 94),Z5294,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2270 107),(R Z6688 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2966,(R Z7378 u16 16),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R Z7596 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z5729 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2512 113),(R Z6919 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1064 u23 23),(R Z4989 u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2026,(R (R Z5847 u60 60) u124 124),Z2026,Z2026⟩,⟨(R Z2680 u124 124),Z7068,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z381,Z3794,Z381,Z381⟩,⟨(R u91 Z1293 91),(R Z5165 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2175,(R (R Z6290 u16 16) u64 64),Z2175,Z2175⟩,⟨Z2818,(R Z7297 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4358 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1611 91),(R Z5375 u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2317 109),(R Z6732 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7398,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3388,Z7721,(R u65 Z116 65)⟩,⟨Z922,(R (R (R Z4835 u60 60) u90 90) u124 124),Z922,Z922⟩,⟨(R u45 Z1904 45),(R Z5761 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2529 49),Z6941,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3617,Z263,Z263⟩,⟨(R u94 (R u88 Z1123 88) 94),Z5046,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2055,Z5954,Z2055,Z2055⟩,⟨Z2737,Z7164,Z2737,Z2737⟩⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,⟨(R u91 Z1388 91),(R Z5182 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2213 43),Z6410,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7317 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z610,(R Z4575 u96 96),Z610,Z610⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5440 u60 60) u90 90) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2335 45),(R Z6775 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3147 109),Z7437,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3211,Z7479,(R u1 Z8 1)⟩,⟨(R u109 Z664 109),Z4679,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1780,(R (R (R Z5605 u60 60) u90 90) u124 124),Z1780,Z1780⟩,⟨(R Z2456 u64 64),Z6842,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z165,Z3462,Z7804,Z165⟩,⟨Z991,(R (R Z4886 u60 60) u124 124),Z991,Z991⟩,⟨Z1967,Z5790,Z1967,Z1967⟩,⟨(R u113 Z2603 113),Z6997,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z304,Z3684,Z304,Z304⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2080,Z6094,Z2080,Z2080⟩,⟨Z2771,(R Z7201 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨Z1466,(R Z5271 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z6566 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2921 113),(R Z7356 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3298,(R Z7556 u64 64),Z35⟩,⟨Z774,(R (R Z4728 u60 60) u124 124),Z774,Z774⟩,⟨Z1850,(R (R (R Z5650 u60 60) u90 90) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2490 49),Z6891,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3506,(R Z7845 u64 64),Z187⟩,⟨(R u88 Z1026 88),Z4946,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1990,(R (R Z5820 u60 60) u124 124),Z1990,Z1990⟩,⟨(R Z2654 u60 60),Z7039,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z348,Z3759,Z348,Z348⟩,⟨(R u88 Z1239 88),(R (R Z5152 u78 78) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2098,(R Z6240 u16 16),Z2098,Z2098⟩,⟨Z2789,Z7274,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z542 107),(R Z4181 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R Z5307 u60 60) u124 124),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u107 Z2277 107),(R Z6700 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R Z7384 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R Z7622 u64 64),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4774 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R (R Z5740 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2516 113),(R Z6925 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3569,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1070 87),(R Z5015 u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2041,(R (R Z5857 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u49 Z2688 49),(R Z7081 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z387 88),Z3811,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1310,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1310,Z1310⟩,⟨Z2180,Z6306,Z2180,Z2180⟩,⟨(R u87 Z2823 87),(R Z7302 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z592,(R (R (R Z4458 u60 60) u90 90) u124 124),Z592,Z592⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R (R Z5379 u60 60) u96 96) u124 124),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2323 109),Z6750,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7407,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3394,(R Z7729 u64 64),(R u65 Z127 65)⟩,⟨Z932,(R Z4860 u96 96),Z932,Z932⟩,⟨(R u109 Z1925 109),(R Z5766 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2549 113),Z6949,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z270,Z3632,Z270,Z270⟩,⟨Z1127,(R (R Z5054 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2059,Z6006,Z2059,Z2059⟩,⟨Z2748,(R Z7175 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2218 43),Z6430,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u88 Z2870 88),(R Z7322 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z614,(R (R (R Z4579 u60 60) u96 96) u124 124),Z614,Z614⟩,⟨Z1742,(R (R Z5461 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u45 Z2339 45),Z6782,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),Z7441,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u64 64),Z7486,(R u65 Z21 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4698 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z5617 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6857,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3467,(R Z7814 u64 64),Z174⟩,⟨Z998,(R (R Z4895 u60 60) u124 124),Z998,Z998⟩,⟨Z1972,Z5794,Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z7012,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3707,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5119 u78 78) u90 90),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2084,Z6118,Z2084,Z2084⟩,⟨Z2776,Z7238,Z2776,Z2776⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z3962 u60 60) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u94 Z1493 94),Z5278,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨(R u113 Z2937 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3315 u96 96) u124 124),Z7578,(R u1 Z39 1)⟩,⟨Z810,Z4745,Z810,Z810⟩,⟨Z1859,(R Z5710 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2496 49),Z6902,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z191,Z3522,Z191,Z191⟩,⟨Z1031,(R (R Z4963 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1994,(R (R Z5832 u60 60) u124 124),Z1994,Z1994⟩,⟨Z2666,(R Z7055 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z5157 u78 78),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2801,(R Z7286 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4241 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R (R Z5324 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R Z6715 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7389 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R Z7632 u64 64),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4781 u60 60) u124 124),Z883,Z883⟩,⟨Z1884,Z5749,Z1884,Z1884⟩,⟨(R u113 Z2521 113),(R Z6929 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨Z1093,(R (R Z5026 u60 60) u124 124),Z1093,Z1093⟩,⟨Z2047,(R (R Z5861 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2713 113),Z7097,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z3818,Z392,Z392⟩,⟨Z1317,(R Z5173 u78 78),Z1317,Z1317⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨(R u87 Z2832 87),(R (R Z7306 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z599,(R (R Z4541 u60 60) u124 124),Z599,Z599⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5400 u60 60) u124 124),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2327 109),(R Z6763 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),Z7412,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z148,Z3417,Z7750,Z148⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4865 u60 60) u96 96) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1939,(R (R (R Z5771 u60 60) u96 96) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3639,Z277,Z277⟩,⟨(R u88 Z1134 88),(R Z5064 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2063,Z6034,Z2063,Z2063⟩,⟨Z2754,(R Z7181 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨(R u91 Z1408 91),Z5197,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2224 43),(R Z6446 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u88 Z2876 88),(R Z7328 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1755,(R (R Z5478 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2360 109),(R Z6792 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7447,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3244,Z7517,(R u65 Z25 65)⟩,⟨Z724,(R (R Z4710 u60 60) u124 124),Z724,Z724⟩,⟨(R u107 Z1818 107),(R (R (R Z5629 u60 60) u90 90) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2479,Z6870,Z2479,Z2479⟩⟩,⟨⟨Z178,Z3493,(R Z7829 u64 64),Z178⟩,⟨Z1005,(R Z4905 u78 78),Z1005,Z1005⟩,⟨Z1979,(R (R Z5804 u60 60) u124 124),Z1979,Z1979⟩,⟨Z2628,Z7025,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3713,Z335,Z335⟩,⟨(R u87 Z1194 87),(R (R Z5126 u78 78) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2089,Z6206,Z2089,Z2089⟩,⟨Z2780,(R Z7247 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4039 u60 60) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 Z1499 94),Z5287,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2247 43),(R Z6652 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2953,(R Z7374 u16 16),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z7590,(R u1 Z43 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4751 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1866,Z5718,Z1866,Z1866⟩,⟨(R u113 Z2508 113),Z6915,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3553,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,(R Z4985 u90 90),Z1035,Z1035⟩,⟨Z2018,Z5839,Z2018,Z2018⟩,⟨(R Z2676 u124 124),(R Z7062 u16 16),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3769,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1278 u27 27),(R Z5161 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2810 u23 23),(R Z7292 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4304 u60 60) u124 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5363 u96 96),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2313 109),Z6723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z7393 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R Z7696 u64 64),(R u1 Z91 1)⟩,⟨Z905,Z4795,Z905,Z905⟩,⟨Z1888,(R Z5754 u96 96),Z1888,Z1888⟩,⟨(R u49 Z2525 49),Z6935,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z256,Z3613,Z256,Z256⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z2051,(R (R Z5869 u60 60) u124 124),Z2051,Z2051⟩,⟨(R u113 Z2720 113),Z7155,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3825,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1327,(R Z5178 u78 78),Z1327,Z1327⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨Z2841,(R Z7313 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z606,(R Z4558 u96 96),Z606,Z606⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5415 u60 60) u124 124),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6769 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3139 109),Z7418,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z156,Z3434,Z7757,Z156⟩,⟨(R (R Z962 u23 23) u27 27),Z4872,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1950,(R Z5778 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2557 113),(R Z6970 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3654,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1138 94),(R Z5069 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨Z2759,(R Z7185 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z469,Z3874,Z469,Z469⟩,⟨(R u91 Z1412 91),(R (R Z5219 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2229 107),Z6518,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,(R Z7343 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4637 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1770,(R (R Z5491 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6808,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3195,Z7451,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u94 Z3203 94),Z7475,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R (R Z4663 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1777,(R (R Z5503 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6835,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z162,Z3456,Z7764,Z162⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4880 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1964,(R (R (R Z5786 u60 60) u96 96) u124 124),Z1964,Z1964⟩,⟨(R u49 Z2579 49),Z6994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3680,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5081 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2077,Z6082,Z2077,Z2077⟩,⟨Z2768,Z7192,Z2768,Z2768⟩⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,⟨Z1430,(R (R Z5265 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u107 Z2235 107),Z6554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,(R Z7351 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,Z7547,(R u65 Z31 65)⟩,⟨Z753,(R (R Z4725 u60 60) u124 124),Z753,Z753⟩,⟨Z1833,(R Z5642 u90 90),Z1833,Z1833⟩,⟨Z2484,(R Z6880 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z184,Z3501,(R Z7839 u64 64),Z184⟩,⟨(R u88 Z1021 88),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1987,(R (R Z5815 u60 60) u124 124),Z1987,Z1987⟩,⟨Z2651,(R Z7035 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z343 87),Z3741,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5149 u78 78) u96 96),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2094,(R Z6234 u16 16),Z2094,Z2094⟩,⟨Z2785,(R Z7256 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R Z5295 u60 60) u124 124),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1566 u78 78) u90 90) 94) u96 96)⟩,⟨(R u107 Z2272 107),Z6694,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2968 u60 60),(R Z7379 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3326,Z7608,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,Z5733,Z1875,Z1875⟩,⟨(R u113 Z2513 113),(R Z6921 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3561,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1065 u23 23),(R Z5002 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2032,(R (R Z5850 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2681,Z7071,Z2681,Z2681⟩⟩,⟨⟨(R u88 Z382 88),Z3799,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u91 Z1296 91),(R Z5166 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2176,(R (R Z6292 u16 16) u64 64),Z2176,Z2176⟩,⟨Z2819,(R Z7299 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4360 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1612 87),(R Z5376 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),Z6742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),Z7400,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,Z7725,(R u65 Z117 65)⟩,⟨Z928,(R Z4849 u96 96),Z928,Z928⟩,⟨(R u45 Z1905 45),(R Z5763 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2530 49),Z6942,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,⟨(R u88 Z1124 88),Z5047,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2056,Z5956,Z2056,Z2056⟩,⟨Z2743,(R Z7169 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨(R u91 Z1389 91),(R Z5183 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2214 43),Z6418,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7318 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z611,(R Z4576 u96 96),Z611,Z611⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5455,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2336 45),(R Z6777 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3150 109),Z7438,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3226,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨(R Z665 u78 78),(R (R Z4681 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1781,(R (R Z5609 u90 90) u96 96),Z1781,Z1781⟩,⟨(R Z2457 u16 16),Z6844,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z166,Z3463,Z7805,Z166⟩,⟨Z992,Z4888,Z992,Z992⟩,⟨Z1968,Z5791,Z1968,Z1968⟩,⟨(R u113 Z2604 113),Z6998,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3686,Z309,Z309⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5086 u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2081,(R Z6097 u64 64),Z2081,Z2081⟩,⟨Z2772,Z7210,Z2772,Z2772⟩⟩,⟨⟨Z485,Z3884,Z485,Z485⟩,⟨Z1477,(R Z5272 u96 96),Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6568 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2924 113),(R Z7357 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3304,Z7558,(R u1 Z36 1)⟩,⟨Z775,Z4732,Z775,Z775⟩,⟨Z1853,(R (R (R Z5651 u60 60) u90 90) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2491 49),Z6898,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z3517,(R Z7847 u64 64),Z188⟩,⟨(R u88 Z1027 88),(R (R Z4949 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1991,(R (R Z5825 u60 60) u124 124),Z1991,Z1991⟩,⟨Z2660,(R Z7052 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z353,Z3760,Z353,Z353⟩,⟨(R u88 Z1240 88),(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2099,(R Z6242 u16 16),Z2099,Z2099⟩,⟨Z2792,(R Z7277 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z545 107),(R Z4183 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5309,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u45 Z2299 45),(R Z6709 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R Z7386 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R Z7626 u64 64),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4776,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,Z5743,Z1880,Z1880⟩,⟨(R u113 Z2517 113),(R Z6926 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,(R Z5017 u96 96),Z1077,Z1077⟩,⟨Z2043,Z5858,Z2043,Z2043⟩,⟨(R u49 Z2694 49),Z7089,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3813,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1311,(R Z5170 u78 78),Z1311,Z1311⟩,⟨Z2195,Z6308,Z2195,Z2195⟩,⟨(R u87 Z2828 87),(R Z7303 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z593,(R (R (R Z4459 u60 60) u90 90) u124 124),Z593,Z593⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5381 u96 96),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2324 109),Z6758,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),Z7408,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z139,Z3395,Z7730,Z139⟩,⟨(R Z933 u90 90),(R Z4861 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1930 109),(R Z5768 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2550 113),(R Z6958 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z271,Z3633,Z271,Z271⟩,⟨(R u94 Z1129 94),(R (R Z5055 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2060,Z6008,Z2060,Z2060⟩,⟨Z2749,(R Z7177 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1394 91),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2221 43),Z6434,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2871,(R Z7325 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z615,(R (R (R Z4580 u60 60) u96 96) u124 124),Z615,Z615⟩,⟨Z1743,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1743,Z1743⟩,⟨(R u109 Z2356 109),Z6783,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7442,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3236 u64 64),(R Z7488 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4699 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),(R Z5619 u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2475,(R Z6862 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z175,Z3488,(R Z7816 u64 64),Z175⟩,⟨Z999,(R (R Z4898 u60 60) u124 124),Z999,Z999⟩,⟨Z1973,Z5797,Z1973,Z1973⟩,⟨(R u113 Z2616 113),(R Z7015 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3708,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5120 u78 78) u90 90),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2086,(R Z6170 u16 16),Z2086,Z2086⟩,⟨Z2777,Z7242,Z2777,Z2777⟩⟩,⟨⟨(R Z507 u78 78),(R Z4010 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1494 94),Z5280,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2243 43),Z6638,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z7370 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3316 u96 96) u124 124),Z7584,(R u1 Z40 1)⟩,⟨Z812,Z4746,Z812,Z812⟩,⟨Z1862,(R Z5712 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2505 49),Z6906,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3524,Z192,Z192⟩,⟨(R u88 Z1032 88),(R (R Z4981 u90 90) u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1995,(R (R Z5835 u60 60) u124 124),Z1995,Z1995⟩,⟨Z2670,(R Z7057 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2804,Z7288,Z2804,Z2804⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4242 u60 60) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1576,(R Z5344 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2310 45),Z6716,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7390 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3359,Z7690,Z87⟩,⟨Z894,Z4792,Z894,Z894⟩,⟨Z1885,(R (R Z5750 u60 60) u124 124),Z1885,Z1885⟩,⟨Z2522,(R Z6930 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z247,Z3608,Z247,Z247⟩,⟨Z1095,Z5031,Z1095,Z1095⟩,⟨Z2048,(R (R Z5863 u60 60) u124 124),Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R Z7106 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3820,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1321,(R Z5174 u78 78),Z1321,Z1321⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨(R u87 Z2833 87),(R Z7307 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z602,(R (R Z4542 u60 60) u124 124),Z602,Z602⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5405 u60 60) u124 124),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R Z6764 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3121 45),Z7413,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z150,Z3418,Z7752,Z150⟩,⟨(R (R Z958 u23 23) u27 27),Z4868,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1943,(R Z5774 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2554 113),Z6965,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨(R u94 (R u88 Z1135 88) 94),(R Z5065 u78 78),(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z2064,(R Z6037 u16 16),Z2064,Z2064⟩,⟨Z2755,(R Z7182 u16 16),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u91 Z1409 91),(R Z5198 u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2226 107),(R Z6448 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2879 88),(R Z7329 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4610 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨(R u109 Z2361 109),Z6795,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u94 Z3188 94),Z7448,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3258,Z7520,(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R (R Z4711 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5632 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2480,Z6871,Z2480,Z2480⟩⟩,⟨⟨Z180,Z3495,(R Z7831 u64 64),Z180⟩,⟨Z1009,(R Z4912 u78 78),Z1009,Z1009⟩,⟨Z1981,Z5807,Z1981,Z1981⟩,⟨Z2640,(R Z7026 u64 64),Z2640,Z2640⟩⟩,⟨⟨(R u87 Z336 87),Z3715,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),(R (R Z5138 u78 78) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2090,Z6218,Z2090,Z2090⟩,⟨Z2781,Z7250,Z2781,Z2781⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4040 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 Z1500 94),Z5288,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2249 43),Z6658,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2963,(R Z7375 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z7592,(R u1 Z44 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4752 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1867,Z5720,Z1867,Z1867⟩,⟨(R u113 Z2509 113),(R Z6916 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3555,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1039,(R Z4986 u90 90),Z1039,Z1039⟩,⟨Z2020,(R (R Z5840 u60 60) u124 124),Z2020,Z2020⟩,⟨Z2677,(R Z7064 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3773,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1279,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2815,(R Z7293 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z565,Z4345,Z565,Z565⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5370 u60 60) u124 124),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2314 109),Z6725,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R (R Z7394 u16 16) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,(R Z7711 u64 64),(R u1 Z92 1)⟩,⟨Z906,(R (R Z4796 u60 60) u124 124),Z906,Z906⟩,⟨Z1889,(R Z5756 u96 96),Z1889,Z1889⟩,⟨(R u49 Z2526 49),Z6936,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z258,Z3614,Z258,Z258⟩,⟨Z1114,(R (R Z5039 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2052,(R (R Z5870 u60 60) u124 124),Z2052,Z2052⟩,⟨(R u113 Z2726 113),Z7158,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z397,Z3826,Z397,Z397⟩,⟨(R Z1330 u30 30),(R Z5179 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2206,Z6386,Z2206,Z2206⟩,⟨Z2843,(R Z7314 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z607,(R Z4559 u96 96),Z607,Z607⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5416 u60 60) u124 124),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6772 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3141 109),Z7421,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z158,Z3451,(R Z7758 u64 64),Z158⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z4873 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1955,(R Z5779 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z6982,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3671,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1139 94),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2068,Z6073,Z2068,Z2068⟩,⟨Z2760,(R Z7186 u16 16),Z2760,Z2760⟩⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,⟨Z1413,(R Z5241 u90 90),Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z6520,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u88 Z2884 88),(R Z7347 u16 16),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4639 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6812,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u94 Z3197 94),(R Z7452 u64 64),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3204 94),Z7477,(R u1 Z5 1)⟩,⟨(R u109 Z660 109),(R (R Z4664 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1778,(R (R Z5506 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6837,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z163,Z3458,(R Z7765 u64 64),Z163⟩,⟨(R u91 (R u87 Z980 87) 91),Z4884,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1965,(R (R (R Z5787 u60 60) u96 96) u124 124),Z1965,Z1965⟩,⟨(R u49 Z2588 49),Z6995,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3682,Z300,Z300⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5083 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2078,Z6085,Z2078,Z2078⟩,⟨Z2769,Z7198,Z2769,Z2769⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u91 Z1447 91),(R Z5268 u96 96),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2236 107),Z6556,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3292,Z7549,(R u65 Z32 65)⟩,⟨Z772,(R (R Z4726 u60 60) u124 124),Z772,Z772⟩,⟨Z1837,(R (R (R Z5644 u60 60) u90 90) u124 124),Z1837,Z1837⟩,⟨Z2485,(R Z6882 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z185,Z3503,(R Z7841 u64 64),Z185⟩,⟨(R u88 Z1022 88),(R (R Z4934 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1988,Z5818,Z1988,Z1988⟩,⟨(R Z2652 u60 60),(R Z7036 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),Z3756,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5150 u78 78) u96 96),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2095,(R Z6236 u16 16),Z2095,Z2095⟩,⟨Z2786,(R Z7271 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u96 96),(R (R Z5300 u60 60) u124 124),(R (R u94 (R Z1567 u90 90) 94) u96 96),(R (R u94 (R Z1567 u90 90) 94) u96 96)⟩,⟨(R u107 Z2273 107),Z6696,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2971,(R Z7381 u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R Z7617 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,Z5734,Z1876,Z1876⟩,⟨(R u113 Z2514 113),(R Z6922 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1067,(R (R Z5009 u60 60) u124 124),Z1067,Z1067⟩,⟨Z2034,(R (R Z5851 u60 60) u124 124),Z2034,Z2034⟩,⟨(R u49 Z2682 49),Z7072,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3800,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1305 u90 90),(R Z5167 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨(R u87 Z2820 87),(R Z7300 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4430 u90 90) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1613 87),(R Z5377 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),Z6745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7401,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3392,(R Z7726 u64 64),(R u65 Z118 65)⟩,⟨(R Z930 u90 90),(R (R Z4856 u60 60) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1918 109),(R Z5764 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2531 49),Z6944,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3619,Z268,Z268⟩,⟨(R u88 Z1125 88),(R (R Z5048 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2057,Z5970,Z2057,Z2057⟩,⟨Z2745,(R Z7173 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1390 91),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2216 43),Z6422,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7319 u16 16) u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z612,(R (R (R Z4577 u60 60) u96 96) u124 124),Z612,Z612⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5456,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2337 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3151 109),Z7439,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u64 64),Z7484,(R u65 Z19 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4683 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1782,(R (R Z5611 u90 90) u96 96),Z1782,Z1782⟩,⟨(R (R Z2458 u16 16) u64 64),Z6846,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z167,Z3464,(R Z7807 u64 64),Z167⟩,⟨Z993,(R (R Z4891 u60 60) u124 124),Z993,Z993⟩,⟨Z1969,Z5792,Z1969,Z1969⟩,⟨(R u113 Z2605 113),Z6999,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3688,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z5087 u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2082,(R Z6098 u64 64),Z2082,Z2082⟩,⟨Z2774,Z7217,Z2774,Z2774⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨(R Z1489 u30 30),(R Z5273 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6625 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2928 113),(R Z7358 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3312 u96 96) u124 124),(R Z7563 u64 64),(R u1 Z37 1)⟩,⟨Z776,(R Z4741 u96 96),Z776,Z776⟩,⟨Z1856,(R Z5708 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2492 49),(R Z6900 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z189,Z3519,(R Z7850 u64 64),Z189⟩,⟨(R u88 Z1028 88),Z4955,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1992,Z5828,Z1992,Z1992⟩,⟨Z2661,(R Z7053 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z354,Z3761,Z354,Z354⟩,⟨(R u88 Z1243 88),(R (R Z5155 u78 78) u96 96),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2100,(R Z6244 u16 16),Z2100,Z2100⟩,⟨Z2793,Z7281,Z2793,Z2793⟩⟩,⟨⟨(R u107 Z547 107),Z4229,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R Z5310 u60 60) u124 124),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1571 u78 78) u90 90) 94) u96 96)⟩,⟨(R u45 Z2300 45),(R Z6710 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u124 124),(R (R Z7387 u16 16) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z7628,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4777,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R (R Z5744 u60 60) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2518 113),(R Z6927 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3589,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2044,Z5859,Z2044,Z2044⟩,⟨(R u113 Z2708 113),Z7090,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,Z3816,Z390,Z390⟩,⟨Z1315,(R Z5171 u78 78),Z1315,Z1315⟩,⟨Z2196,Z6310,Z2196,Z2196⟩,⟨(R u87 Z2829 87),(R Z7304 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z596,(R (R (R Z4460 u60 60) u90 90) u124 124),Z596,Z596⟩,⟨(R u91 Z1617 91),Z5384,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2325 109),Z6760,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3113 45),Z7409,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z141,Z3397,(R Z7732 u64 64),Z141⟩,⟨(R Z934 u90 90),(R Z4863 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1931 109),(R Z5769 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2551 113),Z6960,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,Z3635,Z272,Z272⟩,⟨(R u94 (R u88 Z1132 88) 94),(R Z5057 u78 78),(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2061,Z6014,Z2061,Z2061⟩,⟨Z2750,(R Z7178 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1395 91),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2222 43),Z6438,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2873 88),(R Z7326 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z616,(R Z4582 u96 96),Z616,Z616⟩,⟨Z1752,Z5473,Z1752,Z1752⟩,⟨(R u109 Z2357 109),Z6787,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7443 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,Z7491,(R u65 Z23 65)⟩,⟨(R Z696 u30 30),(R (R Z4700 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1802 43),(R (R (R Z5622 u60 60) u90 90) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2476,Z6863,Z2476,Z2476⟩⟩,⟨⟨Z176,Z3489,(R Z7822 u64 64),Z176⟩,⟨Z1003,(R (R Z4901 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1975,Z5798,Z1975,Z1975⟩,⟨(R u113 Z2617 113),(R Z7021 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3710,Z333,Z333⟩,⟨(R u87 Z1187 87),(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2087,(R Z6172 u16 16),Z2087,Z2087⟩,⟨Z2778,Z7244,Z2778,Z2778⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4037 u60 60) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 Z1497 94),Z5281,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2244 43),Z6646,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R Z7372 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z7586,(R u1 Z41 1)⟩,⟨Z821,Z4747,Z821,Z821⟩,⟨Z1863,(R Z5713 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2506 113),Z6907,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3525,Z193,Z193⟩,⟨(R u88 Z1033 88),(R Z4982 u90 90),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2006,(R (R Z5836 u60 60) u124 124),Z2006,Z2006⟩,⟨Z2673,(R Z7058 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3765,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1275 u27 27),(R Z5159 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2808,(R Z7289 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4243 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z5346 u90 90),Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z6718,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2997 u90 90),(R (R Z7391 u16 16) u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z3372,Z7693,Z88⟩,⟨Z896,Z4793,Z896,Z896⟩,⟨Z1886,(R (R Z5751 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2523 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3609,Z249,Z249⟩,⟨Z1101,Z5032,Z1101,Z1101⟩,⟨Z2049,(R (R Z5866 u60 60) u124 124),Z2049,Z2049⟩,⟨(R u113 Z2718 113),Z7126,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z394,Z3821,Z394,Z394⟩,⟨Z1322,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1322,Z1322⟩,⟨Z2203,(R Z6346 u64 64),Z2203,Z2203⟩,⟨Z2834,(R Z7309 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z603,(R (R Z4544 u60 60) u124 124),Z603,Z603⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5409 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2329,(R Z6765 u16 16),Z2329,Z2329⟩,⟨(R u109 Z3134 109),Z7415,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z152,Z3432,(R Z7753 u64 64),Z152⟩,⟨(R Z959 u23 23),Z4870,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1944,(R Z5775 u96 96),Z1944,Z1944⟩,⟨(R u113 Z2555 113),Z6966,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3652,Z286,Z286⟩,⟨(R u94 (R u88 Z1136 88) 94),(R Z5067 u78 78),(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨Z2065,Z6046,Z2065,Z2065⟩,⟨Z2756,(R Z7183 u16 16),Z2756,Z2756⟩⟩,⟨⟨Z465,Z3868,Z465,Z465⟩,⟨(R u91 Z1410 91),(R (R Z5205 u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2227 107),Z6494,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u88 Z2881 88),(R Z7330 u16 16),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4612 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1768,(R (R Z5485 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u109 Z2363 109),Z6800,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u94 Z3191 94),Z7449,(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3260,Z7525,(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R (R Z4712 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R (R (R Z5635 u60 60) u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2481,Z6872,Z2481,Z2481⟩⟩,⟨⟨Z181,Z3496,Z7835,Z181⟩,⟨(R u88 Z1016 88),(R Z4913 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1982,(R (R Z5808 u60 60) u124 124),Z1982,Z1982⟩,⟨Z2647,(R Z7030 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z340 87),Z3733,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5143 u78 78),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2091,Z6226,Z2091,Z2091⟩,⟨Z2782,Z7251,Z2782,Z2782⟩⟩,⟨⟨Z512,(R (R Z4110 u60 60) u124 124),Z512,Z512⟩,⟨(R u94 Z1501 94),(R (R Z5289 u60 60) u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2251 43),(R Z6670 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2964,(R (R Z7376 u16 16) u64 64),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z7593,(R u1 Z45 1)⟩,⟨(R Z828 u96 96),(R Z4759 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1869,Z5721,Z1869,Z1869⟩,⟨(R u113 Z2510 113),(R Z6917 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3557,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1050,(R Z4987 u90 90),Z1050,Z1050⟩,⟨Z2021,Z5843,Z2021,Z2021⟩,⟨(R Z2678 u124 124),(R Z7066 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3774,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1280 u27 27),(R Z5163 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2816,(R Z7294 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z579,Z4347,Z579,Z579⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5372,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2315 109),Z6727,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R (R Z7396 u16 16) u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,Z7714,(R u1 Z100 1)⟩,⟨Z907,Z4802,Z907,Z907⟩,⟨Z1890,(R Z5757 u96 96),Z1890,Z1890⟩,⟨(R u49 Z2527 49),Z6938,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3615,Z261,Z261⟩,⟨(R (R Z1121 u24 24) u30 30),Z5043,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2053,(R (R Z5872 u60 60) u124 124),Z2053,Z2053⟩,⟨Z2731,Z7160,Z2731,Z2731⟩⟩,⟨⟨(R u88 Z398 88),Z3827,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1332 u30 30),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2210 43),(R Z6400 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2846,(R Z7315 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z608,(R Z4562 u96 96),Z608,Z608⟩,⟨Z1678,(R Z5435 u90 90),Z1678,Z1678⟩,⟨(R u45 Z2333 45),(R Z6773 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),(R Z7422 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z159,Z3452,Z7759,Z159⟩,⟨(R u87 Z968 87),Z4876,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1956,(R (R (R Z5780 u60 60) u96 96) u124 124),Z1956,Z1956⟩,⟨Z2574,Z6988,Z2574,Z2574⟩⟩,⟨⟨Z296,Z3672,Z296,Z296⟩,⟨Z1140,(R Z5071 u78 78),Z1140,Z1140⟩,⟨Z2069,Z6074,Z2069,Z2069⟩,⟨Z2762,(R (R Z7187 u16 16) u64 64),Z2762,Z2762⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1424,(R (R (R Z5244 u60 60) u90 90) u124 124),Z1424,Z1424⟩,⟨(R u107 Z2232 107),Z6526,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2885 88),(R Z7348 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4640 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1772,(R (R Z5496 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6817 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u94 Z3199 94),Z7464,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3205,(R Z7478 u64 64),(R u1 Z7 1)⟩,⟨(R u109 Z663 109),Z4677,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1779,(R (R Z5507 u60 60) u124 124),Z1779,Z1779⟩,⟨Z2435,(R Z6838 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3460,(R Z7768 u64 64),Z164⟩,⟨Z989,Z4885,Z989,Z989⟩,⟨Z1966,Z5789,Z1966,Z1966⟩,⟨(R u113 Z2602 113),Z6996,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,Z3683,Z302,Z302⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5084 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2079,Z6086,Z2079,Z2079⟩,⟨Z2770,Z7200,Z2770,Z2770⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z5269 u96 96),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u107 Z2237 107),Z6562,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2908 49),(R Z7355 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3293,Z7552,(R u65 Z34 65)⟩,⟨Z773,(R (R Z4727 u60 60) u124 124),Z773,Z773⟩,⟨Z1849,(R (R (R Z5647 u60 60) u90 90) u124 124),Z1849,Z1849⟩,⟨Z2486,(R Z6883 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z186,Z3505,(R Z7842 u64 64),Z186⟩,⟨Z1024,(R Z4939 u90 90),Z1024,Z1024⟩,⟨Z1989,Z5819,Z1989,Z1989⟩,⟨(R Z2653 u60 60),(R Z7037 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3758,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5151 u78 78) u96 96),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2096,(R Z6238 u16 16),Z2096,Z2096⟩,⟨Z2787,Z7272,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R Z5304 u60 60) u124 124),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96),(R (R u94 (R (R Z1568 u78 78) u90 90) 94) u96 96)⟩,⟨(R u107 Z2275 107),(R Z6698 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2972 u60 60),(R (R Z7382 u16 16) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,Z7619,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R (R Z5735 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2515 113),(R Z6924 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1068 u23 23),(R Z5013 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,(R (R Z5854 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u49 Z2687 49),Z7080,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z386,Z3810,Z386,Z386⟩,⟨Z1309,(R Z5168 u78 78),Z1309,Z1309⟩,⟨Z2178,Z6298,Z2178,Z2178⟩,⟨(R u87 Z2822 87),(R Z7301 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4457 u60 60) u90 90) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1614,(R Z5378 u96 96),Z1614,Z1614⟩,⟨(R u109 Z2322 109),(R Z6748 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7405,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3393,Z7728,(R u65 Z125 65)⟩,⟨(R Z931 u90 90),(R Z4859 u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1924 109),(R (R (R Z5765 u60 60) u96 96) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2532 49),(R Z6945 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z269,Z3620,Z269,Z269⟩,⟨(R u94 Z1126 94),(R (R Z5051 u60 60) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2058,Z5978,Z2058,Z2058⟩,⟨Z2746,(R Z7174 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R Z5186 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2217 43),Z6426,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,(R Z7321 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z613,(R (R (R Z4578 u60 60) u96 96) u124 124),Z613,Z613⟩,⟨Z1731,Z5459,Z1731,Z1731⟩,⟨(R u45 Z2338 45),Z6780,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z7440,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u64 64),(R Z7485 u64 64),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),(R (R Z4684 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,(R (R (R (R Z5614 u60 60) u90 90) u96 96) u124 124),Z1784,Z1784⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3465,(R Z7811 u64 64),Z172⟩,⟨Z997,Z4894,Z997,Z997⟩,⟨Z1970,(R (R Z5793 u60 60) u124 124),Z1970,Z1970⟩,⟨(R u113 Z2613 113),(R Z7000 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3691,Z328,Z328⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨Z2775,(R Z7226 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,⟨(R Z1490 u30 30),(R (R (R Z5274 u60 60) u96 96) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6628 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2934 113),(R Z7360 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3313 u96 96) u124 124),Z7564,(R u1 Z38 1)⟩,⟨Z808,Z4743,Z808,Z808⟩,⟨Z1858,(R Z5709 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2495 49),(R Z6901 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3521,(R Z7851 u64 64),Z190⟩,⟨Z1029,Z4957,Z1029,Z1029⟩,⟨Z1993,(R (R Z5829 u60 60) u124 124),Z1993,Z1993⟩,⟨Z2664,(R Z7054 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u88 Z1246 88),(R (R Z5156 u78 78) u96 96),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2101,(R Z6250 u16 16),Z2101,Z2101⟩,⟨Z2795,(R Z7282 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4231,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1572,(R (R Z5311 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2301 45),(R Z6712 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7388 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R Z7629 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4779,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,(R (R Z5747 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u113 Z2519 113),(R Z6928 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1083 87),Z5023,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2046,(R (R Z5860 u60 60) u124 124),Z2046,Z2046⟩,⟨(R u113 Z2712 113),Z7092,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3817,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1316,(R Z5172 u78 78),Z1316,Z1316⟩,⟨Z2200,Z6336,Z2200,Z2200⟩,⟨(R u87 Z2831 87),(R Z7305 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z597,(R Z4514 u96 96),Z597,Z597⟩,⟨(R u87 Z1618 87),(R (R Z5394 u60 60) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2326 109),Z6762,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),(R Z7410 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z146,Z3399,(R Z7747 u64 64),Z146⟩,⟨Z936,(R Z4864 u96 96),Z936,Z936⟩,⟨(R u109 Z1936 109),(R Z5770 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2552 113),Z6961,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z273,Z3637,Z273,Z273⟩,⟨(R u88 Z1133 88),(R (R Z5063 u78 78) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2062,(R Z6028 u64 64),Z2062,Z2062⟩,⟨Z2751,(R Z7180 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1407 91),(R Z5192 u78 78),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2223 43),Z6442,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u88 Z2875 88),(R Z7327 u16 16),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z617,Z4592,Z617,Z617⟩,⟨Z1754,Z5475,Z1754,Z1754⟩,⟨(R u109 Z2358 109),Z6789,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7446,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3239,(R Z7500 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4709 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R Z5628 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2478,Z6869,Z2478,Z2478⟩⟩,⟨⟨Z177,Z3491,Z7828,Z177⟩,⟨Z1004,(R (R Z4902 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1976,(R (R Z5799 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2626,Z7023,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z334 87),Z3712,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1193 87),(R (R Z5125 u78 78) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2088,Z6182,Z2088,Z2088⟩,⟨Z2779,Z7246,Z2779,Z2779⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4038 u60 60) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1498 94),(R (R Z5282 u60 60) u124 124),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2246 43),(R Z6650 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2952,(R Z7373 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R Z7587 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4748 u60 60) u124 124),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1864,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2507 113),Z6913,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3528,Z194,Z194⟩,⟨(R u88 Z1034 88),(R Z4983 u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2017,Z5838,Z2017,Z2017⟩,⟨(R Z2675 u124 124),(R Z7060 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3767,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1276 u27 27),(R Z5160 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6270 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2809 u23 23),(R Z7291 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4244 u60 60) u124 124),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1588,(R (R (R Z5349 u60 60) u90 90) u124 124),Z1588,Z1588⟩,⟨(R u45 Z2312 45),Z6721,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7392 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,Z7695,(R u1 Z89 1)⟩,⟨Z904,Z4794,Z904,Z904⟩,⟨Z1887,(R Z5753 u96 96),Z1887,Z1887⟩,⟨(R u49 Z2524 49),Z6932,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z251,Z3610,Z251,Z251⟩,⟨Z1102,(R (R Z5033 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2050,(R (R Z5867 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u113 Z2719 113),Z7133,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3823,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1323,(R Z5176 u78 78),Z1323,Z1323⟩,⟨Z2204,(R Z6348 u64 64),Z2204,Z2204⟩,⟨Z2840,(R Z7310 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z605,(R Z4557 u96 96),Z605,Z605⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5412 u60 60) u124 124),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6766 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3137 109),Z7417,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z153,Z3433,Z7754,Z153⟩,⟨(R Z960 u27 27),Z4871,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1949,(R (R (R Z5776 u60 60) u96 96) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2556 113),Z6969,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3653,Z289,Z289⟩,⟨(R u88 Z1137 88),(R Z5068 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2066,Z6050,Z2066,Z2066⟩,⟨Z2757,(R Z7184 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,⟨(R u91 Z1411 91),Z5207,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2228 107),Z6506,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2882 88),(R (R Z7331 u16 16) u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u45 Z627 45),Z4624,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1769,Z5488,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6805 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u94 Z3193 94),Z7450,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3261,Z7527,(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R (R Z4721 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5639 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2482,(R Z6873 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z182,Z3498,(R Z7836 u64 64),Z182⟩,⟨Z1017,(R Z4915 u78 78),Z1017,Z1017⟩,⟨Z1984,(R (R Z5811 u60 60) u124 124),Z1984,Z1984⟩,⟨(R Z2649 u60 60),Z7032,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z341,Z3735,Z341,Z341⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2092,(R Z6230 u64 64),Z2092,Z2092⟩,⟨Z2783,Z7253,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4112 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6674,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2965,(R Z7377 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,Z7595,(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4760 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1870,(R (R Z5722 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2511 113),(R Z6918 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3559,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z4988 u60 60) u90 90) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2022,(R (R Z5844 u60 60) u124 124),Z2022,Z2022⟩,⟨(R Z2679 u124 124),(R (R Z7067 u16 16) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z380,Z3793,Z380,Z380⟩,⟨(R u91 Z1292 91),(R Z5164 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2155,(R Z6288 u16 16),Z2155,Z2155⟩,⟨(R u87 Z2817 87),(R Z7296 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4357 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1610 91),(R Z5373 u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2316 109),(R Z6730 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R (R Z7397 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,Z7716,(R u65 Z115 65)⟩,⟨Z908,(R (R Z4810 u60 60) u124 124),Z908,Z908⟩,⟨(R u45 Z1892 45),(R (R (R Z5758 u60 60) u96 96) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2528 49),Z6940,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3616,Z262,Z262⟩,⟨(R u88 Z1122 88),(R (R Z5044 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2054,Z5953,Z2054,Z2054⟩,⟨Z2734,(R Z7162 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u88 Z399 88),Z3829,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u91 Z1387 91),(R Z5181 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2212 43),Z6406,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,(R Z7316 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z609,(R Z4574 u96 96),Z609,Z609⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5437 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2334 45),(R Z6774 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),Z7434,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z160,Z3454,(R Z7762 u64 64),Z160⟩,⟨(R u91 Z970 91),Z4878,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1959,(R (R (R Z5783 u60 60) u96 96) u124 124),Z1959,Z1959⟩,⟨Z2575,Z6990,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3675,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1141 94),(R (R Z5078 u78 78) u96 96),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2072,Z6077,Z2072,Z2072⟩,⟨Z2763,Z7189,Z2763,Z2763⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨Z1425,(R Z5258 u96 96),Z1425,Z1425⟩,⟨(R u107 Z2233 107),Z6528,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u88 Z2886 88),(R Z7349 u16 16),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4661 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1774,Z5498,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6833,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u94 Z3200 94),(R Z7467 u64 64),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35542 ok35542)
